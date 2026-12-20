module
public import OAI.NumberTheory.BSD.Cat.Compose
public import OAI.NumberTheory.BSD.Cat.XferAttr
public import OAI.NumberTheory.BSD.Cat.FunDefs
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Exact sequences, additive functors, links and commutative squares
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj


open HeckeWeil.AR
variable {C : Stage} {W X Y Z : C.Obj}

namespace Iso

theorem ext_hom {e f : X ≅ₒ Y} (h : e.hom = f.hom) : e = f := by cases e; cases f; cases h; rfl

@[simp] theorem symm_symm (e : X ≅ₒ Y) : e.symm.symm = e := by
  ext x; apply e.symm.injective; simp

@[simp] theorem symm_refl (X : C.Obj) : (Iso.refl X).symm = Iso.refl X := by
  ext x; exact symm_apply_apply ..

@[simp] theorem symm_trans (e : X ≅ₒ Y) (e' : Y ≅ₒ Z) :
    (e.trans e').symm = e'.symm.trans e.symm := by
  ext x
  apply (e.trans e').injective
  rw [apply_symm_apply]
  simp

@[simp] theorem refl_trans (e : X ≅ₒ Y) : (Iso.refl X).trans e = e := rfl
@[simp] theorem trans_refl (e : X ≅ₒ Y) : e.trans (.refl Y) = e := rfl
@[simp] theorem trans_symm (e : X ≅ₒ Y) : e.trans e.symm = .refl X := by ext; simp
@[simp] theorem symm_trans_self (e : X ≅ₒ Y) : e.symm.trans e = .refl Y := by ext; simp
theorem trans_assoc (e : X ≅ₒ Y) (f : Y ≅ₒ Z) (g : Z ≅ₒ W) :
    (e.trans f).trans g = e.trans (f.trans g) := rfl

@[simp] theorem refl_hom (X : C.Obj) : (Iso.refl X).hom = X.id := rfl
theorem trans_hom (e : X ≅ₒ Y) (f : Y ≅ₒ Z) : (e.trans f).hom = f.hom ∘ₒ e.hom := rfl

@[simp] theorem symm_hom_comp (e : X ≅ₒ Y) : e.symm.hom ∘ₒ e.hom = X.id :=
  Hom.ext (symm_apply_apply e)
@[simp] theorem hom_symm_comp (e : X ≅ₒ Y) : e.hom ∘ₒ e.symm.hom = Y.id :=
  Hom.ext (apply_symm_apply e)
@[simp] theorem ker_hom (e : X ≅ₒ Y) : e.hom.ker = ⊥ := Hom.ker_eq_bot.mpr e.injective
@[simp] theorem range_hom (e : X ≅ₒ Y) : e.hom.range = ⊤ := Hom.range_eq_top.mpr e.surjective

@[simp] theorem symm_hom_map (e : X ≅ₒ Y) (u : X.Cut) :
    e.symm.hom.map (e.hom.map u) = u := by rw [← Hom.comp_map]; simp
@[simp] theorem hom_symm_map (e : X ≅ₒ Y) (v : Y.Cut) :
    e.hom.map (e.symm.hom.map v) = v := by rw [← Hom.comp_map]; simp

attribute [simp] hom_apply

end Iso

namespace Hom

@[simp] theorem comp_neg (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) : g ∘ₒ -f = -(g ∘ₒ f) := by ext; simp
@[simp] theorem neg_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) : -g ∘ₒ f = -(g ∘ₒ f) := rfl
theorem comp_sub (g : Y ⟶ₒ Z) (f f' : X ⟶ₒ Y) :
    g ∘ₒ (f - f') = g ∘ₒ f - g ∘ₒ f' := by ext; simp
theorem sub_comp (g g' : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g - g') ∘ₒ f = g ∘ₒ f - g' ∘ₒ f := rfl

@[simp] theorem range_id : X.id.range = ⊤ := id_map _
@[simp] theorem ker_id : X.id.ker = ⊥ := id_comap _
@[simp] theorem range_zero : (0 : X ⟶ₒ Y).range = ⊥ := zero_map _
@[simp] theorem ker_zero : (0 : X ⟶ₒ Y).ker = ⊤ := zero_comap _

theorem range_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) : (g ∘ₒ f).range = g.map f.range :=
  g.comp_map f _
theorem ker_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) : (g ∘ₒ f).ker = f.comap g.ker := rfl

theorem ker_top_iff (f : X ⟶ₒ Y) : f.ker = ⊤ ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ ker_zero⟩
  ext; exact mem_ker.mp (h.symm ▸ Cut.mem_top)

theorem range_bot_iff (f : X ⟶ₒ Y) : f.range = ⊥ ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ range_zero⟩
  ext x
  exact Cut.mem_bot.mp (h ▸ f.range_mem x)

variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

theorem range_le_ker : f.range ≤ g.ker ↔ g ∘ₒ f = 0 := by
  rw [← range_bot_iff, range_comp, ← le_bot_iff, gc]
  rfl

theorem cancel_left (h : Function.Injective g) {f' : X ⟶ₒ Y} :
    g ∘ₒ f = g ∘ₒ f' ↔ f = f' := by
  refine ⟨fun he => ?_, by rintro rfl; rfl⟩
  ext x; apply h; exact DFunLike.congr_fun he x

theorem cancel_right (h : Function.Surjective f) {g' : Y ⟶ₒ Z} :
    g ∘ₒ f = g' ∘ₒ f ↔ g = g' := by

  refine ⟨fun he => ?_, by rintro rfl; rfl⟩
  ext y
  obtain ⟨x, rfl⟩ := h y
  exact DFunLike.congr_fun he x

/-- Turn a map into iso onto a given subobject. -/
def subIso (f : X ⟶ₒ Y) (h : Function.Injective f) {u : Y.Cut} (hu : f.range = u) :
    X ≅ₒ u.sub :=
  ⟨f.restrict u hu.le,
    fun _ _ he => h (congrArg u.incl he),
    fun y => by
      obtain ⟨x,hx⟩ := mem_range.mp (show u.incl y ∈ f.range from hu.ge (u.incl_mem y))
      exact ⟨x,u.incl_injective hx⟩⟩

@[simp] theorem incl_subIso (f : X ⟶ₒ Y) (h : Function.Injective f)
    {u : Y.Cut} (hu : f.range = u) (a) :
    u.incl (f.subIso h hu a) = f a := rfl

/-- Iso from a quotient. -/
def quotIso (f : X ⟶ₒ Y) (h : Function.Surjective f) {u : X.Cut} (hu : f.ker = u) :
    u.quot ≅ₒ Y :=
  ⟨f.descend u hu.ge, by
    constructor
    · intro x y he
      obtain ⟨a,rfl⟩ := u.proj_surjective x
      obtain ⟨b,rfl⟩ := u.proj_surjective y
      rw [descend_proj,descend_proj] at he
      apply (u.proj_eq_proj a b).mpr
      apply hu.le
      rwa [mem_ker, map_sub, sub_eq_zero]
    · intro y
      obtain ⟨x,rfl⟩ := h y
      exact ⟨_,descend_proj ..⟩⟩

@[simp] theorem quotIso_proj (f : X ⟶ₒ Y) (h : Function.Surjective f)
    {u : X.Cut} (hu : f.ker = u) (a) :
    f.quotIso h hu (u.proj a) = f a := descend_proj ..

def toRange (f : X ⟶ₒ Y) : X ⟶ₒ f.range.sub := f.restrict _ le_rfl
@[simp] theorem incl_toRange (f : X ⟶ₒ Y) (a) : f.range.incl (f.toRange a) = f a := rfl
theorem toRange_surjective (f : X ⟶ₒ Y) : Function.Surjective f.toRange := by
  intro y
  obtain ⟨x,hx⟩ := mem_range.mp (f.range.incl_mem y)
  exact ⟨x,f.range.incl_injective hx⟩

@[simp] theorem ker_toRange (f : X ⟶ₒ Y) : f.toRange.ker = f.ker := by
  ext x
  rw [mem_ker,mem_ker, ← f.range.incl_injective.eq_iff,incl_toRange,map_zero]

def isoRange (f : X ⟶ₒ Y) : f.ker.quot ≅ₒ f.range.sub :=
  f.toRange.quotIso f.toRange_surjective f.ker_toRange
@[simp] theorem isoRange_proj (f : X ⟶ₒ Y) (a) :
    f.isoRange (f.ker.proj a) = f.toRange a := quotIso_proj ..

namespace Exact
theorem range (h : f.Exact g) : f.range = g.ker := h
theorem comp_zero (h : f.Exact g) : g ∘ₒ f = 0 := range_le_ker.mp h.range.le
theorem apply_eq_zero (h : f.Exact g) (x) : g (f x) = 0 :=
  DFunLike.congr_fun h.comp_zero x

theorem exists_eq (h : f.Exact g) {y} (hy : g y = 0) : ∃ x, f x = y :=
  mem_range.mp (h.range.ge hy)
end Exact

theorem exact_iff : f.Exact g ↔ ∀ y, (∃ x, f x = y) ↔ g y = 0 := by
  simp_rw [← mem_range, ← mem_ker]
  exact ⟨fun h => h.range ▸ fun _ => .rfl, Cut.ext⟩

theorem LExact.injective (h : f.LExact g) : Function.Injective f := h.1
theorem RExact.surjective (h : f.RExact g) : Function.Surjective g := h.2
theorem Short.injective (h : f.Short g) : Function.Injective f := h.1
theorem Short.surjective (h : f.Short g) : Function.Surjective g := h.2.2
theorem LExact.exact (h : f.LExact g) : f.Exact g := h.2
theorem RExact.exact (h : f.RExact g) : f.Exact g := h.1
theorem Short.exact (h : f.Short g) : f.Exact g := h.2.1
theorem Short.lexact (h : f.Short g) : f.LExact g := ⟨h.injective,h.exact⟩
theorem Short.rexact (h : f.Short g) : f.RExact g := h.2

theorem Short.vol (h : f.Short g) : Y.vol = X.vol + Z.vol := by
  have i := len_map_of_injective h.injective ⊤
  rw [map_top,h.exact.range,len_top] at i
  have t := g.rank ⊤
  simp [range_eq_top.mpr h.surjective] at t
  rw [← i]
  linarith

theorem lexact_ker (f : X ⟶ₒ Y) : f.ker.incl.LExact f :=
  ⟨f.ker.incl_injective,f.ker.range_incl⟩
theorem rexact_range (f : X ⟶ₒ Y) : f.RExact f.range.proj :=
  ⟨f.range.ker_proj.symm, f.range.proj_surjective⟩

end Hom

theorem Cut.short (u : X.Cut) : u.incl.Short u.proj :=
  ⟨u.incl_injective,u.range_incl.trans u.ker_proj.symm,u.proj_surjective⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D E : Stage} {X Y Z : C.Obj} {x y z : D.Obj}
variable (F : AddFun C D)

def mapAdd (X Y) : (X ⟶ₒ Y) →+ (F.obj X ⟶ₒ F.obj Y) :=
  AddMonoidHom.mk' F.map F.map_add

@[simp] theorem map_zero : F.map (0 : X ⟶ₒ Y) = 0 := _root_.map_zero (F.mapAdd X Y)

@[simp] theorem map_neg (f : X ⟶ₒ Y) : F.map (-f) = -F.map f := _root_.map_neg (F.mapAdd X Y) f

theorem map_sum {ι : Type*} (s : Finset ι) (f : ι → X ⟶ₒ Y) :
    F.map (∑ i ∈ s, f i) = ∑ i ∈ s, F.map (f i) :=
  _root_.map_sum (F.mapAdd X Y) _ _

theorem map_injective [F.LExact] {f : X ⟶ₒ Y} (h : Function.Injective f) :
    Function.Injective (F.map f) :=
  (F.map_lexact (g := f.range.proj) ⟨h, f.rexact_range.exact⟩).1

theorem map_surjective [F.RExact] {f : X ⟶ₒ Y} (h : Function.Surjective f) :
    Function.Surjective (F.map f) :=
  (F.map_rexact (f := f.ker.incl) ⟨f.lexact_ker.exact, h⟩).2

def mapIso (e : X ≅ₒ Y) : F.obj X ≅ₒ F.obj Y where
  hom := F.map e.hom
  bijective := by
    have lp : Function.LeftInverse (F.map e.symm.hom) (F.map e.hom) := by
      intro a
      change (F.map e.symm.hom ∘ₒ F.map e.hom) a = a
      rw [← map_comp]
      simp
    have rp : Function.RightInverse (F.map e.symm.hom) (F.map e.hom) := by
      intro a
      change (F.map e.hom ∘ₒ F.map e.symm.hom) a = a
      rw [← map_comp]
      simp
    exact ⟨lp.injective,rp.surjective⟩

@[simp] theorem mapIso_hom (e : X ≅ₒ Y) : (F.mapIso e).hom = F.map e.hom := rfl

@[simp] theorem root_cut (U : X.Cut) : (F.root X).cut U = F.cut U := Hom.id_map _

@[simp] theorem root_map (f : X ⟶ₒ Y) : (F.root X).map (F.root Y) f = F.map f := by
  simp [Link.map, root]

namespace Link

variable {F} (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

theorem relHom_iff {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} :
    l.relHom m f f' ↔ m.iso.hom ∘ₒ F.map f = f' ∘ₒ l.iso.hom := by
  unfold relHom map
  rw [← Hom.cancel_right l.iso.surjective (g := m.iso.hom ∘ₒ _), Hom.assoc, Hom.assoc,
    Iso.symm_hom_comp, Hom.comp_id]

@[simp] theorem map_id : l.map l X.id = x.id := by
  rw [map,F.map_id,Hom.id_comp,Iso.hom_symm_comp]

@[simp] theorem map_zero : l.map m 0 = 0 := by simp [map]
@[simp] theorem map_add (f g : X ⟶ₒ Y) : l.map m (f+g) = l.map m f + l.map m g := by
  simp [map,Hom.add_comp, Hom.comp_add]

theorem map_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    l.map n (g ∘ₒ f) = m.map n g ∘ₒ l.map m f := by
  ext; simp [map]

@[xfer] theorem rel_id : l.relHom l X.id x.id := l.map_id
@[xfer] theorem rel_zero : l.relHom m 0 0 := l.map_zero m

@[xfer] theorem relHom.comp {l m n} {g : Y ⟶ₒ Z} {g' : y ⟶ₒ z}
    {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} (hg : relHom (F := F) m n g g') (hf : relHom l m f f') :
    relHom l n (g ∘ₒ f) (g' ∘ₒ f') := (l.map_comp m n g f).trans (congr (congrArg Hom.comp hg) hf)

theorem map_injective [F.LExact] {f : X ⟶ₒ Y} (h : Function.Injective f) :
    Function.Injective (l.map m f) :=
  m.iso.injective.comp ((F.map_injective h).comp l.iso.symm.injective)

theorem map_surjective [F.RExact] {f : X ⟶ₒ Y} (h : Function.Surjective f) :
    Function.Surjective (l.map m f) :=
  m.iso.surjective.comp ((F.map_surjective h).comp l.iso.symm.surjective)

variable {U : X.Cut} {u : x.Cut}

section
variable [F.LExact]

@[xfer] def sub (h : l.relCut U u) : F.Link U.sub u.sub where
  iso := Hom.subIso (l.iso.hom ∘ₒ F.map U.incl)
    (l.iso.injective.comp (F.map_injective U.incl_injective))
    (by rw [Hom.range_comp]; exact h)

@[xfer] theorem rel_incl (h : l.relCut U u) :
    (l.sub h).relHom l U.incl u.incl :=
  (relHom_iff _ _).mpr (by ext; rfl)

end

section
variable [F.RExact]

theorem ker_proj (U : X.Cut) :
    (F.map U.proj ∘ₒ l.iso.symm.hom).ker = l.cut U := by
  have h := (F.map_rexact U.short.rexact).exact.range
  rw [Hom.ker_comp, ← h]
  ext a
  rw [Hom.mem_comap, cut, Hom.mem_map]
  exact ⟨fun ha => ⟨_,ha,l.iso.apply_symm_apply a⟩, by
    rintro ⟨b,hb,rfl⟩; simpa [AddFun.cut] using hb⟩

@[xfer] def quot (h : l.relCut U u) : F.Link U.quot u.quot where
  iso := (Hom.quotIso (F.map U.proj ∘ₒ l.iso.symm.hom)
    ((F.map_surjective U.proj_surjective).comp l.iso.symm.surjective)
    ((l.ker_proj U).trans h)).symm

@[xfer] theorem rel_proj (h : l.relCut U u) :
    l.relHom (l.quot h) U.proj u.proj := by
  ext a
  simp only [map, quot, Hom.comp_apply, Iso.hom_apply]
  have aux {e : u.quot ≅ₒ F.obj U.quot}
      (he : e (u.proj a) = F.map U.proj (l.iso.symm a)) :
      e.symm (F.map U.proj (l.iso.symm a)) = u.proj a := by rw [← he]; simp
  exact aux (Hom.quotIso_proj _ _ _ a)

end

end Link

private theorem lift_bijective (X Y : D.Obj) (f : X ⟶ₒ Y) (g : Y ⟶ₒ X)
    (hl : g ∘ₒ f = X.id) (hr : f ∘ₒ g = Y.id) :
    Function.Bijective f :=
  have lp : Function.LeftInverse g f := fun a => DFunLike.congr_fun hl a
  have rp : Function.RightInverse g f := fun a => DFunLike.congr_fun hr a
  ⟨lp.injective,rp.surjective⟩

def prodIso (X Y : C.Obj) : F.obj (X ×ₒ Y) ≅ₒ F.obj X ×ₒ F.obj Y where
  hom := (F.map (fst X Y)).prod (F.map (snd X Y))
  bijective := by
    apply lift_bijective _ _ _ (F.map (inl X Y) ∘ₒ fst _ _ + F.map (inr X Y) ∘ₒ snd _ _)
    · change (F.map (inl X Y) ∘ₒ F.map (fst X Y) +
          F.map (inr X Y) ∘ₒ F.map (snd X Y)) = _
      have : (inl X Y ∘ₒ fst X Y + inr X Y ∘ₒ snd X Y) = (X ×ₒ Y).id := by
        ext a; simp; exact Prod.ext (add_zero _) (zero_add _)
      rw [← map_comp, ← map_comp, ← map_add, this, map_id]

    · have ap {A B C' : C.Obj} (g : B ⟶ₒ C') (f : A ⟶ₒ B) (a) :
          F.map g (F.map f a) = F.map (g ∘ₒ f) a := by simp
      have ll : fst X Y ∘ₒ inl X Y = X.id := rfl
      have lr : fst X Y ∘ₒ inr X Y = 0 := rfl
      have rl : snd X Y ∘ₒ inl X Y = 0 := rfl
      have rr : snd X Y ∘ₒ inr X Y = Y.id := rfl
      ext; simp [ap, ll,lr,rl,rr, -map_comp]

namespace Link

variable {F} (l : F.Link X x) (m : F.Link Y y)

@[xfer] def prod : F.Link (X ×ₒ Y) (x ×ₒ y) where
  iso := (F.prodIso X Y).trans {
    hom := l.iso.hom.prodMap m.iso.hom
    bijective := by
      apply lift_bijective _ _ _ (l.iso.symm.hom.prodMap m.iso.symm.hom)
      · ext; simp
      · ext; simp }

@[xfer] theorem rel_fst : (l.prod m).relHom l (fst X Y) (fst x y) :=
  (relHom_iff _ _).mpr rfl

@[xfer] theorem rel_snd : (l.prod m).relHom m (snd X Y) (snd x y) :=
  (relHom_iff _ _).mpr rfl

end Link

variable {ι : Type} [Finite ι]

def piIso (X : ι → C.Obj) : F.obj (C.pi X) ≅ₒ D.pi (fun i => F.obj (X i)) where
  hom := Hom.pi (fun i => F.map (eval _ i))
  bijective := by
    classical

    let := Fintype.ofFinite ι
    apply lift_bijective _ _ _ (∑ i, F.map (single X i) ∘ₒ eval _ i)
    · rw [Hom.sum_comp]
      change (∑ i, F.map (single X i) ∘ₒ F.map (eval _ i)) = _
      simp_rw [← F.map_comp]
      have : (∑ i, single X i ∘ₒ eval X i) = (C.pi X).id := by
        apply Hom.ext; intro a; rw [Hom.sum_apply]; exact sum_single a
      rw [← F.map_sum, this, F.map_id]
    · have ap {A B C' : C.Obj} (g : B ⟶ₒ C') (f : A ⟶ₒ B) (a) :
          F.map g (F.map f a) = F.map (g ∘ₒ f) a := by simp
      apply Hom.ext; intro a; funext i
      rw [Hom.comp_apply, Hom.pi_apply, Hom.sum_apply, _root_.map_sum, Finset.sum_eq_single i]
      · have : eval _ i ∘ₒ single X i = (X i).id := by ext; simp
        rw [Hom.comp_apply, ap, this]; simp
      · intro j _ h
        have : eval _ i ∘ₒ single X j = 0 := by ext; simp [Ne.symm h]
        rw [Hom.comp_apply, ap, this]; simp
      · simp

namespace Link
variable {F} {X : ι → C.Obj} {x : ι → D.Obj}
variable (l : ∀ i, F.Link (X i) (x i))

@[xfer] def pi : F.Link (C.pi X) (D.pi x) where
  iso := (F.piIso X).trans {
    hom := Hom.piMap (fun i => (l i).iso.hom)
    bijective := by
      apply lift_bijective _ _ _ (Hom.piMap (fun i => (l i).iso.symm.hom))
      · apply Hom.ext; intro; funext; simp
      · apply Hom.ext; intro; funext; simp }

@[xfer] theorem rel_eval (i : ι) : (pi l).relHom (l i) (eval _ i) (eval _ i) :=
  (relHom_iff _ _).mpr rfl

end Link
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D E : Stage}

namespace NatTrans
variable {F G H : AddFun C D}

def id (F : AddFun C D) : F.NatTrans F where
  app X := (F.obj X).id
  naturality _ := by simp

def comp (t : G.NatTrans H) (s : F.NatTrans G) : F.NatTrans H where
  app X := t.app X ∘ₒ s.app X
  naturality f := by rw [Hom.assoc, s.naturality, ← Hom.assoc, t.naturality, Hom.assoc]

theorem naturality_apply (t : F.NatTrans G) {X Y} (f : X ⟶ₒ Y) (a) :
    t.app Y (F.map f a) = G.map f (t.app X a) :=
  DFunLike.congr_fun (t.naturality f) a

def whiskerRight (t : F.NatTrans G) (K : AddFun E C) :
    (F.comp K).NatTrans (G.comp K) where
  app X := t.app (K.obj X)
  naturality _ := t.naturality _

def whiskerLeft (K : AddFun D E) (t : F.NatTrans G) :
    (K.comp F).NatTrans (K.comp G) where
  app X := K.map (t.app X)
  naturality {X Y} f := by
    change K.map _ ∘ₒ K.map (F.map f) = K.map (G.map f) ∘ₒ _
    rw [← map_comp,t.naturality,map_comp]

@[simp] theorem id_app (X) : (id F).app X = (F.obj X).id := rfl
@[simp] theorem comp_app (t : G.NatTrans H) (s : F.NatTrans G) (X) :
    (t.comp s).app X = t.app X ∘ₒ s.app X := rfl

end NatTrans

namespace NatIso
variable {F G H : AddFun C D}

def hom (e : F.NatIso G) : F.NatTrans G where
  app X := (e.app X).hom
  naturality := e.naturality

theorem naturality_apply (t : F.NatIso G) {X Y} (f : X ⟶ₒ Y) (a) :
    t.app Y (F.map f a) = G.map f (t.app X a) :=
  t.hom.naturality_apply f a

def refl (F : AddFun C D) : F.NatIso F where
  app _ := .refl _
  naturality := (NatTrans.id F).naturality

def trans (s : F.NatIso G) (t : G.NatIso H) : F.NatIso H where
  app X := (s.app X).trans (t.app X)
  naturality := (t.hom.comp s.hom).naturality

def symm (e : F.NatIso G) : G.NatIso F where
  app X := (e.app X).symm
  naturality {X Y} f := by
    ext a
    apply (e.app Y).injective
    simp [e.naturality_apply]

def whiskerRight (e : F.NatIso G) (K : AddFun E C) :
    (F.comp K).NatIso (G.comp K) where
  app X := e.app (K.obj X)
  naturality := (e.hom.whiskerRight K).naturality

def whiskerLeft (K : AddFun D E) (e : F.NatIso G) :
    (K.comp F).NatIso (K.comp G) where
  app X := K.mapIso (e.app X)
  naturality := (e.hom.whiskerLeft K).naturality

@[simp] theorem refl_app (X) : (refl F).app X = .refl _ := rfl
@[simp] theorem symm_app (e : F.NatIso G) (X) : e.symm.app X = (e.app X).symm := rfl

@[simp] theorem trans_app (s : F.NatIso G) (t : G.NatIso H) (X) :
    (s.trans t).app X = (s.app X).trans (t.app X) := rfl
@[simp] theorem hom_app (e : F.NatIso G) (X) : e.hom.app X = (e.app X).hom := rfl

end NatIso

instance (C : Stage) : (id C).Exact where
  map_lexact h := h
  map_rexact h := h

instance (G : AddFun D E) (F : AddFun C D) [F.LExact] [G.LExact] :
    (G.comp F).LExact where
  map_lexact h := G.map_lexact (F.map_lexact h)

instance (G : AddFun D E) (F : AddFun C D) [F.RExact] [G.RExact] :
    (G.comp F).RExact where
  map_rexact h := G.map_rexact (F.map_rexact h)

instance (G : AddFun D E) (F : AddFun C D) [F.Exact] [G.Exact] :
    (G.comp F).Exact where

instance (C : Stage) : (id C).Faithful where
  injective_map := fun h => h

instance (G : AddFun D E) (F : AddFun C D) [F.Faithful] [G.Faithful] :
    (G.comp F).Faithful where
  injective_map := fun h => F.injective_map (G.injective_map h)

namespace Link
variable {F G : AddFun C D} {K : AddFun D E}
variable {X X' : C.Obj} {Y Y' : D.Obj} {Z Z' : E.Obj}

/-- Identity link over the identity functor. -/
def id (X : C.Obj) : (AddFun.id C).Link X X := root _ _

def comp (k : K.Link Y Z) (l : F.Link X Y) : (K.comp F).Link X Z where
  iso := (K.mapIso l.iso).trans k.iso

/-- Change choice of target representative. -/
def relink (l : F.Link X Y) (e : Y ≅ₒ Y') : F.Link X Y' := ⟨l.iso.trans e⟩

/-- Pullback a link along natural isomorphism of functors. -/
def pull (e : F.NatIso G) (l : G.Link X Y) : F.Link X Y := ⟨(e.app X).trans l.iso⟩

end Link

section
variable {A B : Stage}
variable (L : AddFun A C) (R : AddFun B D) (T : AddFun A B) (S : AddFun C D)

/-- Commutative square of additive functors:
```
        T
    A ----> B
  L |       | R
    v       v
    C ----> D
        S
```
-/
@[ext] structure Square extends (R.comp T).NatIso (S.comp L)

namespace Square
variable {L R T S}

/-- The two paths induce the same identification, up to the square iso. -/
def Compat (σ : Square L R T S) {a b c d}
    (l : L.Link a c) (r : R.Link b d)
    (t : T.Link a b) (s : S.Link c d) : Prop :=
  r.comp t = (s.comp l).pull σ.toNatIso

def symm (σ : Square L R T S) : Square T S L R := ⟨σ.toNatIso.symm⟩

def refl (L : AddFun A C) : Square L L (id A) (id C) :=
  ⟨show L.NatIso L from .refl _⟩

variable {M : AddFun B D}

def horiz (σ : Square L M T S) {G : Stage}
    {R : AddFun E G} {T' : AddFun B E} {S' : AddFun D G}
    (τ : Square M R T' S') :
    Square L R (T'.comp T) (S'.comp S) :=
  ⟨(τ.toNatIso.whiskerRight T).trans (σ.toNatIso.whiskerLeft S')⟩

def vert (σ : Square L R T S) {G : Stage}
    {L' : AddFun C E} {R' : AddFun D G} {S' : AddFun E G}
    (τ : Square L' R' S S') :
    Square (L'.comp L) (R'.comp R) T S' :=
  ⟨(σ.toNatIso.whiskerLeft R').trans (τ.toNatIso.whiskerRight L)⟩

end Square
end
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
