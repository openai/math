module
public import OAI.NumberTheory.BSD.Cat.Ultra.Defs
public import OAI.NumberTheory.BSD.Cat.Compose
public import OAI.NumberTheory.BSD.Cat.XferAttr
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Links and additivity
The `Link.relHom`, `Link.relIso`, `Link.relCut` predicates are often
more convenient than the underlying `Link.map`, `Link.mapIso`, `Link.cut`,
for proving compatibility with new constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}

variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

namespace Link

@[simp]
theorem map_id : l.map l (fun i => (X i).id) = x.id := by
  rw [map, P.map_id, Hom.id_comp]
  exact Hom.ext l.iso.apply_symm_apply

theorem map_comp (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    l.map n (fun i => g i ∘ₒ f i) = m.map n g ∘ₒ l.map m f := by
  rw [map, map, map, P.map_comp _ m.adm]
  apply Hom.ext
  intro t
  simp only [Hom.comp_apply, Iso.hom_apply, Iso.symm_apply_apply]

theorem map_add (f g : ∀ i, X i ⟶ₒ Y i) :
    l.map m (fun i => f i + g i) = l.map m f + l.map m g := by
  change l.map m (f + g) = _
  rw [map, map, map, P.map_add, Hom.add_comp, Hom.comp_add]

@[simp] theorem map_zero : l.map m 0 = 0 := by
  have h : l.map m (0 + 0) = l.map m 0 + l.map m 0 := l.map_add m 0 0
  apply add_left_cancel (a := l.map m 0)
  rw [← h, add_zero, add_zero]

def mapAdd : (∀ i, X i ⟶ₒ Y i) →+ (x ⟶ₒ y) where
  toFun := l.map m
  map_zero' := l.map_zero m
  map_add' := l.map_add m

theorem map_neg (f : ∀ i, X i ⟶ₒ Y i) :
    l.map m (fun i => -f i) = -(l.map m f) :=
  (l.mapAdd m).map_neg _

theorem map_sub (f g : ∀ i, X i ⟶ₒ Y i) :
    l.map m (fun i => f i - g i) = l.map m f - l.map m g :=
  (l.mapAdd m).map_sub _ _

theorem map_sum {α : Type*} (s : Finset α) (f : ∀ _ : α, ∀ i, X i ⟶ₒ Y i) :
    l.map m (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, l.map m (f j) := by
  rw [show (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, f j from
    funext fun _ => (Finset.sum_apply ..).symm]
  exact _root_.map_sum (l.mapAdd m) f s

theorem relHom_iff {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y} :
    l.relHom m f g ↔ m.iso.hom ∘ₒ P.map l.adm m.adm f = g ∘ₒ l.iso.hom := by
  constructor
  · rintro rfl
    apply Hom.ext
    intro t
    simp only [map, Hom.comp_apply, Iso.hom_apply, Iso.symm_apply_apply]
  · intro h
    rw [relHom, map, ← Hom.assoc, h]
    exact Hom.ext fun t => congrArg g (l.iso.apply_symm_apply t)

@[xfer]
theorem rel_id : l.relHom l (fun i => (X i).id) x.id := l.map_id
@[xfer]
theorem rel_zero : l.relHom m (fun _ => 0) 0 := l.map_zero m
theorem rel_map (f : ∀ i, X i ⟶ₒ Y i) : l.relHom m f (l.map m f) := rfl
theorem rel_cut [P.Exact] (U : ∀ i, (X i).Cut) : l.relCut U (l.cut U) := rfl

variable {l m n}
variable {f f₁ : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, Y i ⟶ₒ Z i}
variable {a a₁ : x ⟶ₒ y} {b : y ⟶ₒ z}

namespace relHom
theorem eq (h : l.relHom m f a) : l.map m f = a := h
theorem comm (h : l.relHom m f a) :
    m.iso.hom ∘ₒ P.map l.adm m.adm f = a ∘ₒ l.iso.hom :=
  (l.relHom_iff m).mp h
theorem apply (h : l.relHom m f a) :
    ∀ t, m.iso (P.map l.adm m.adm f t) = a (l.iso t) :=
  DFunLike.congr_fun h.comm
theorem unique (h : l.relHom m f a) (k : l.relHom m f a₁) : a = a₁ :=
  h.eq.symm.trans k
theorem congr (h : l.relHom m f a) (e : ∀ i, f i = f₁ i) : l.relHom m f₁ a :=
  (funext e) ▸ h
theorem congr_eq (h : l.relHom m f a) (k : l.relHom m f₁ a₁) (e : ∀ i, f i = f₁ i) : a = a₁ :=
  (h.congr e).unique k

@[xfer]
theorem comp (k : m.relHom n g b) (h : l.relHom m f a) :
    l.relHom n (fun i => g i ∘ₒ f i) (b ∘ₒ a) := by
  rw [← k.eq, ← h.eq]
  exact l.map_comp m n _ _

@[xfer]
theorem add (h : l.relHom m f a) (k : l.relHom m f₁ a₁) :
    l.relHom m (fun i => f i + f₁ i) (a + a₁) := by
  rw [relHom, map_add, h.eq, k.eq]

@[xfer]
theorem neg (h : l.relHom m f a) : l.relHom m (fun i => -f i) (-a) := by
  rw [relHom, map_neg, h.eq]

@[xfer]
theorem sub (h : l.relHom m f a) (k : l.relHom m f₁ a₁) :
    l.relHom m (fun i => f i - f₁ i) (a - a₁) := by
  rw [relHom, map_sub, h.eq, k.eq]

@[xfer]
theorem sum {α : Type*} {s : Finset α} {f : ∀ _ : α, ∀ i, X i ⟶ₒ Y i} {a : α → x ⟶ₒ y}
    (h : ∀ j ∈ s, l.relHom m (f j) (a j)) :
    l.relHom m (fun i => ∑ j ∈ s, f j i) (∑ j ∈ s, a j) := by
  rw [relHom, map_sum]
  exact Finset.sum_congr rfl fun j hj => (h j hj).eq

theorem of_comp_injective (k : m.relHom n g b) (hb : Function.Injective b)
    (h : l.relHom n (fun i => g i ∘ₒ f i) (b ∘ₒ a)) : l.relHom m f a := by
  have e := (k.comp (l.rel_map m f)).unique h
  exact Hom.ext fun t => hb (DFunLike.congr_fun e t)

theorem of_comp_surjective (h : l.relHom m f a) (ha : Function.Surjective a)
    (k : l.relHom n (fun i => g i ∘ₒ f i) (b ∘ₒ a)) : m.relHom n g b := by
  have e := ((m.rel_map n g).comp h).unique k
  apply Hom.ext
  intro t
  obtain ⟨t, rfl⟩ := ha t
  exact DFunLike.congr_fun e t

end relHom

variable (l m)

include l in
/-- If the input objects are zero so is the output object. -/
theorem subsingleton (h : ∀ i, Subsingleton (X i)) : Subsingleton x := by
  have e := l.rel_id.congr_eq (l.rel_zero l) (fun i => Hom.ext fun _ => (h i).allEq _ _)
  have z (t : x) : t = 0 := DFunLike.congr_fun e t
  exact ⟨fun t t' => (z t).trans (z t').symm⟩

theorem map_bijective (f : ∀ i, X i ⟶ₒ Y i) (hf : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (l.map m f) := by
  let e (i) : X i ≅ₒ Y i := ⟨f i, hf i⟩
  let g i := (e i).symm.hom
  let a := m.map l g
  have h : m.relHom l g a := rfl
  have k := l.rel_map m f
  have e₁ := (h.comp k).congr_eq l.rel_id (fun i => Hom.ext (e i).symm_apply_apply)
  have e₂ := (k.comp h).congr_eq m.rel_id (fun i => Hom.ext (e i).apply_symm_apply)
  have s : Function.LeftInverse a (l.map m f) := DFunLike.congr_fun e₁
  have t : Function.RightInverse a (l.map m f) := DFunLike.congr_fun e₂
  exact ⟨s.injective, t.surjective⟩

def mapIso (e : ∀ i, X i ≅ₒ Y i) : x ≅ₒ y :=
  ⟨l.map m (fun i => (e i).hom), l.map_bijective m _ fun i => (e i).bijective⟩

@[simp] theorem mapIso_hom (e : ∀ i, X i ≅ₒ Y i) :
    (l.mapIso m e).hom = l.map m (fun i => (e i).hom) := rfl

theorem rel_mapIso (e : ∀ i, X i ≅ₒ Y i) : l.relIso m e (l.mapIso m e) := rfl
@[xfer]
theorem rel_refl : l.relIso l (fun i => .refl (X i)) (.refl x) := l.rel_id

variable {l m}
namespace relIso
variable {e e₁ : ∀ i, X i ≅ₒ Y i} {p p₁ : x ≅ₒ y}

@[xfer]
theorem hom (h : l.relIso m e p) : l.relHom m (fun i => (e i).hom) p.hom := h

theorem eq (h : l.relIso m e p) : l.mapIso m e = p :=
  Iso.ext (without_expected_type DFunLike.congr_fun h.hom.eq)

theorem unique (h : l.relIso m e p) (k : l.relIso m e p₁) : p = p₁ :=
  h.eq.symm.trans k.eq

theorem congr (h : l.relIso m e p) (he : ∀ i, e i = e₁ i) : l.relIso m e₁ p :=
  (funext he) ▸ h

theorem congr_eq (h : l.relIso m e p) (k : l.relIso m e₁ p₁) (he : ∀ i, e i = e₁ i) : p = p₁ :=
  (h.congr he).unique k

@[xfer]
theorem trans {g : ∀ i, Y i ≅ₒ Z i} {q : y ≅ₒ z}
    (h : l.relIso m e p) (k : m.relIso n g q) :
    l.relIso n (fun i => (e i).trans (g i)) (p.trans q) :=
  k.hom.comp h.hom

@[xfer]
theorem symm (h : l.relIso m e p) : m.relIso l (fun i => (e i).symm) p.symm := by
  apply h.hom.of_comp_injective p.bijective.1
  rw [show p.hom ∘ₒ p.symm.hom = y.id from Hom.ext p.apply_symm_apply]
  exact m.rel_id.congr fun i => (Hom.ext (e i).apply_symm_apply).symm
end relIso

variable (l)

def relink (p : x ≅ₒ y) : P.Link X y := ⟨l.adm, l.iso.trans p⟩

theorem rel_relink (p : x ≅ₒ y) :
    l.relIso (l.relink p) (fun i => .refl (X i)) p := by
  apply (relHom_iff ..).mpr
  change _ ∘ₒ P.map _ _ (fun i => (X i).id) = _
  rw [P.map_id]; rfl

theorem eq_of_rel_id {l m : P.Link X x} (h : l.relHom m (fun i => (X i).id) x.id) :
    l = m := by
  rw [relHom_iff, P.map_id, Hom.comp_id, Hom.id_comp] at h
  apply Link.ext
  exact Iso.ext (without_expected_type DFunLike.congr_fun h.symm)

/-- Two links agree if they are compared with a fixed third link
via a monomorphism. -/
theorem eq_of_mono {l l' : P.Link X x} (h : l.relHom m f a)
    (k : l'.relHom m f a) (ha : Function.Injective a) : l = l' :=
  eq_of_rel_id (k.of_comp_injective ha h)

theorem eq_of_epi {m m' : P.Link Y y} {l : P.Link X x} (h : l.relHom m f a)
    (k : l.relHom m' f a) (ha : Function.Surjective a) : m = m' :=
  eq_of_rel_id (h.of_comp_surjective ha k)

theorem root_rel : (P.root l.adm).relIso l (fun i => .refl (X i)) l.iso :=
  (P.root _).rel_relink _

/-- Canonical isomorphism comparing links on the same input. -/
def change (m : P.Link X y) : x ≅ₒ y := l.iso.symm.trans m.iso

theorem rel_change (m : P.Link X y) :
    l.relIso m (fun i => .refl (X i)) (l.change m) :=
  (l.root_rel.symm.trans m.root_rel).congr fun i => Iso.ext fun t => by simp

/-- Move both source and target by chosen isomorphisms. -/
def move (e : ∀ i, X i ≅ₒ Y i) (p : x ≅ₒ y) : P.Link Y y :=
  let m := P.root (P.adm_iso l.adm e)
  m.relink ((l.mapIso m e).symm.trans p)

theorem rel_move (e : ∀ i, X i ≅ₒ Y i) (p : x ≅ₒ y) :
    l.relIso (l.move e p) e p := by
  let m := P.root (P.adm_iso l.adm e)
  have h := (l.rel_mapIso m e).trans (m.rel_relink ((l.mapIso m e).symm.trans p))
  rw [show (l.mapIso m e).trans ((l.mapIso m e).symm.trans p) = p from Iso.ext fun t => by simp] at h
  exact h

/-- Precompose with a family of isomorphisms. -/
def pre (e : ∀ i, Y i ≅ₒ X i) : P.Link Y x :=
  l.move (fun i => (e i).symm) (.refl x)

theorem rel_pre (e : ∀ i, Y i ≅ₒ X i) :
    (l.pre e).relIso l e (.refl x) := by
  have h := (l.rel_move (fun i => (e i).symm) (.refl x)).hom
  apply h.of_comp_surjective (Iso.refl x).surjective
  exact l.rel_id.congr fun i => (Hom.ext (e i).apply_symm_apply).symm

end Link

variable (P)

theorem root_rel_map (h : P.adm X) (k : P.adm Y) (f : ∀ i, X i ⟶ₒ Y i) :
    (P.root h).relHom (P.root k) f (P.map h k f) :=
  (Link.relHom_iff ..).mpr rfl

@[simp]
theorem root_map (h : P.adm X) (k : P.adm Y) (f : ∀ i, X i ⟶ₒ Y i) :
    (P.root h).map (P.root k) f = P.map h k f :=
  P.root_rel_map h k f

def mapIso (h : P.adm X) (k : P.adm Y) (e : ∀ i, X i ≅ₒ Y i) :
    P.obj h ≅ₒ P.obj k :=
  ⟨P.map h k (fun i => (e i).hom), by
    rw [← root_map]
    exact ((P.root h).mapIso (P.root k) e).bijective⟩

theorem root_rel_mapIso (h : P.adm X) (k : P.adm Y) (e : ∀ i, X i ≅ₒ Y i) :
    (P.root h).relIso (P.root k) e (P.mapIso h k e) :=
  P.root_rel_map h k _

@[simp] theorem map_zero (h : P.adm X) (k : P.adm Y) : P.map h k 0 = 0 := by
  rw [← root_map, Link.map_zero]

namespace Link

variable {P}

theorem exists_prod :
    ∃ k : P.Link (fun i => X i ×ₒ Y i) (x ×ₒ y),
      k.relHom l (fun i => (X i).fst (Y i)) (x.fst y) ∧
      k.relHom m (fun i => (X i).snd (Y i)) (x.snd y) := by
  obtain ⟨t, ⟨k⟩⟩ := P.has (P.adm_prod l.adm m.adm)
  let a := k.map l (fun i => (X i).fst (Y i))
  let b := k.map m (fun i => (X i).snd (Y i))
  let p := l.map k (fun i => (X i).inl (Y i))
  let q := m.map k (fun i => (X i).inr (Y i))
  have ha : k.relHom l _ a := k.rel_map _ _
  have hb : k.relHom m _ b := k.rel_map _ _
  have hp : l.relHom k _ p := l.rel_map _ _
  have hq : m.relHom k _ q := m.rel_map _ _
  have h := ((hp.comp ha).add (hq.comp hb)).congr_eq k.rel_id (fun _ => Hom.ext fun _ =>
    Prod.ext (add_zero _) (zero_add _))
  have hi : Function.Injective (a.prod b) := by
    intro u v e
    rw [← id_apply u, ← id_apply v, ← h]
    exact congrArg (fun w : x ×ₒ y => p w.1 + q w.2) e
  have hs : Function.Surjective (a.prod b) := by
    rintro ⟨u,v⟩
    refine ⟨p u + q v, ?_⟩
    rw [Hom.prod_apply, _root_.map_add, _root_.map_add,
      ← Hom.comp_apply, ← Hom.comp_apply, ← Hom.comp_apply, ← Hom.comp_apply]
    rw [(ha.comp hp).unique l.rel_id, (ha.comp hq).unique (m.rel_zero l),
      (hb.comp hp).unique (l.rel_zero m), (hb.comp hq).unique m.rel_id]
    simp
  let e : t ≅ₒ (x ×ₒ y) := ⟨a.prod b, hi, hs⟩
  have he := (k.rel_relink e).hom
  exact ⟨k.relink e, he.of_comp_surjective e.surjective ha, he.of_comp_surjective e.surjective hb⟩

/-- The product link. -/
@[xfer]
def prod : P.Link (fun i => X i ×ₒ Y i) (x ×ₒ y) :=
  (l.exists_prod m).choose

@[xfer]
theorem rel_fst :
    (l.prod m).relHom l (fun i => (X i).fst (Y i)) (x.fst y) :=
  (l.exists_prod m).choose_spec.1

@[xfer]
theorem rel_snd :
    (l.prod m).relHom m (fun i => (X i).snd (Y i)) (x.snd y) :=
  (l.exists_prod m).choose_spec.2

theorem rel_prod_of {f : ∀ i, X i ⟶ₒ Y i ×ₒ Z i} {a : x ⟶ₒ y ×ₒ z}
    (h : l.relHom m (fun i => (Y i).fst (Z i) ∘ₒ f i) (y.fst z ∘ₒ a))
    (k : l.relHom n (fun i => (Y i).snd (Z i) ∘ₒ f i) (y.snd z ∘ₒ a)) :
    l.relHom (m.prod n) f a := by
  have g := l.rel_map (m.prod n) f
  exact Hom.ext fun t => Prod.ext
    (DFunLike.congr_fun (((m.rel_fst n).comp g).unique h) t)
    (DFunLike.congr_fun (((m.rel_snd n).comp g).unique k) t)

variable {l m n}

@[xfer]
theorem relHom.prod {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, X i ⟶ₒ Z i}
    {a : x ⟶ₒ y} {b : x ⟶ₒ z} (h : l.relHom m f a) (k : l.relHom n g b) :
    l.relHom (m.prod n) (fun i => (f i).prod (g i)) (a.prod b) :=
  l.rel_prod_of _ _ h k

@[xfer]
theorem relHom.prodMap {W : ∀ i, (C i).Obj} {w : D.Obj} {t : P.Link W w}
    {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, Z i ⟶ₒ W i}
    {a : x ⟶ₒ y} {b : z ⟶ₒ w} (h : l.relHom m f a) (k : n.relHom t g b) :
    (l.prod n).relHom (m.prod t) (fun i => (f i).prodMap (g i)) (a.prodMap b) :=
  (h.comp (l.rel_fst n)).prod (k.comp (l.rel_snd n))

variable (l m)

@[xfer]
theorem rel_inl :
    l.relHom (l.prod m) (fun i => (X i).inl (Y i)) (x.inl y) :=
  l.rel_id.prod (l.rel_zero m)

@[xfer]
theorem rel_inr :
    m.relHom (l.prod m) (fun i => (X i).inr (Y i)) (x.inr y) :=
  (m.rel_zero l).prod m.rel_id

theorem eq_prod {k : P.Link (fun i => X i ×ₒ Y i) (x ×ₒ y)}
    (h : k.relHom l (fun i => (X i).fst (Y i)) (x.fst y))
    (g : k.relHom m (fun i => (X i).snd (Y i)) (x.snd y)) :
    k = l.prod m :=
  eq_of_rel_id (h.prod g)

end Link

variable {P}
variable {κ : Type} [Finite κ]
variable {A B : κ → ∀ i, (C i).Obj} {a b : κ → D.Obj}

theorem _root_.OAI.NumberTheory.ShaFiniteness.Stage.Admission.adm_pi (Q : Admission C) (h : ∀ j, Q.adm (A j)) :
    Q.adm (fun i => (C i).pi (fun j => A j i)) := by
  have hfin (n : ℕ) (W : Fin n → ∀ i, (C i).Obj) (g : ∀ j, Q.adm (W j)) :
      Q.adm (fun i => (C i).pi (fun j => W j i)) := by
    induction n with
    | zero => exact Q.adm_zero fun _ => ⟨fun _ _ => funext fun j => Fin.elim0 j⟩
    | succ n ih =>
      refine Q.adm_iso (Q.adm_prod (g 0) (ih (fun j => W j.succ) (fun _ => g _))) ?_
      exact fun i => Iso.symm ⟨(eval _ 0).prod (Hom.pi fun j => eval _ j.succ),
        (Fin.consEquiv (fun j => W j i)).symm.bijective⟩
  let := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  refine Q.adm_iso (hfin _ (fun j => A (e.symm j)) (fun _ => h _)) ?_
  exact fun i => Iso.symm ⟨Hom.pi (fun j => eval _ (e.symm j)),
    (Equiv.piCongrLeft' (fun j => A j i) e).bijective⟩

namespace Link
variable (k : ∀ j, P.Link (A j) (a j))

theorem exists_pi :
    ∃ p : P.Link (fun i => (C i).pi (fun j => A j i)) (D.pi a),
      ∀ j, p.relHom (k j) (fun i => eval (fun t => A t i) j) (eval a j) := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨t, ⟨p⟩⟩ := P.has (P.adm_pi fun j => (k j).adm)
  let f := fun j => p.map (k j) (fun i => eval (fun t => A t i) j)
  let g := fun j => (k j).map p (fun i => single (fun t => A t i) j)
  have hf j : p.relHom (k j) _ (f j) := p.rel_map _ _
  have hg j : (k j).relHom p _ (g j) := (k j).rel_map _ _
  have hs : ∑ j, g j ∘ₒ f j = t.id := by
    refine (relHom.sum (fun j _ => (hg j).comp (hf j))).congr_eq p.rel_id ?_
    intro i
    ext
    rw [Hom.sum_apply]
    exact sum_single _
  have hi : Function.Injective (Hom.pi f) := by
    intro u v h
    rw [← Obj.id_apply u, ← Obj.id_apply v, ← hs, Hom.sum_apply, Hom.sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (g j) (congrFun h j)
  have hj : Function.Surjective (Hom.pi f) := by
    intro u
    refine ⟨∑ j, g j (u j), funext fun j => ?_⟩
    rw [Hom.pi_apply, _root_.map_sum, Finset.sum_eq_single j]
    · have h := ((hf j).comp (hg j)).congr_eq (k j).rel_id (fun i =>
        Hom.ext (single_apply_same (A := fun t => A t i) j))
      exact DFunLike.congr_fun h _
    · intro j' _ hne
      have h := ((hf j).comp (hg j')).congr_eq ((k j').rel_zero (k j)) (fun i =>
        Hom.ext (single_apply_of_ne (A := fun t => A t i) (Ne.symm hne)))
      exact DFunLike.congr_fun h _
    · simp
  let e : t ≅ₒ D.pi a := ⟨Hom.pi f, hi, hj⟩
  exact ⟨p.relink e, fun j => (p.rel_relink e).hom.of_comp_surjective e.surjective (hf j)⟩

/-- The link of any finite product. -/
@[xfer]
def pi : P.Link (fun i => (C i).pi (fun j => A j i)) (D.pi a) :=
  (exists_pi k).choose

@[xfer]
theorem rel_eval (j) :
    (pi k).relHom (k j) (fun i => eval (fun t => A t i) j) (eval a j) :=
  (exists_pi k).choose_spec j

theorem rel_pi_of {f : ∀ i, X i ⟶ₒ (C i).pi (fun j => A j i)}
    {g : x ⟶ₒ D.pi a}
    (h : ∀ j, l.relHom (k j) (fun i => eval (fun t => A t i) j ∘ₒ f i) (eval a j ∘ₒ g)) :
    l.relHom (pi k) f g := by
  have r := l.rel_map (pi k) f
  exact Hom.ext fun t => funext fun j =>
    DFunLike.congr_fun (((rel_eval k j).comp r).unique (h j)) t

theorem eq_pi {p : P.Link (fun i => (C i).pi (fun j => A j i)) (D.pi a)}
    (h : ∀ j, p.relHom (k j) (fun i => eval (fun t => A t i) j) (eval a j)) :
    p = pi k :=
  eq_of_rel_id (p.rel_pi_of k h)

@[xfer]
theorem rel_single [DecidableEq κ] (j) :
    (k j).relHom (pi k) (fun i => single (fun t => A t i) j) (single a j) := by
  apply rel_pi_of
  intro j'
  rcases eq_or_ne j' j with rfl | h
  · rw [show eval a j' ∘ₒ single a j' = (a j').id from Hom.ext (single_apply_same _)]
    exact (k j').rel_id.congr (fun i =>
      (Hom.ext (single_apply_same (A := fun t => A t i) j')).symm)
  · rw [show eval a j' ∘ₒ single a j = 0 from Hom.ext (single_apply_of_ne h)]
    exact ((k j).rel_zero (k j')).congr (fun i =>
      (Hom.ext (single_apply_of_ne (A := fun t => A t i) h)).symm)

variable {l k}

@[xfer]
theorem rel_pi {f : ∀ j i, X i ⟶ₒ A j i} {g : ∀ j, x ⟶ₒ a j}
    (h : ∀ j, l.relHom (k j) (f j) (g j)) :
    l.relHom (pi k) (fun i => Hom.pi fun j => f j i) (Hom.pi g) :=
  l.rel_pi_of _ h

@[xfer]
theorem rel_piMap {k' : ∀ j, P.Link (B j) (b j)}
    {f : ∀ j i, A j i ⟶ₒ B j i} {g : ∀ j, a j ⟶ₒ b j}
    (h : ∀ j, (k j).relHom (k' j) (f j) (g j)) :
    (pi k).relHom (pi k') (fun i => Hom.piMap fun j => f j i) (Hom.piMap g) :=
  rel_pi fun j => (h j).comp (rel_eval k j)

end Link

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
