module
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Link API and commutative squares
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj

variable {C D E : Stage}
variable {X Y Z : C.Obj} {x y z : D.Obj} {F : AddFun C D}

class Vol (F : AddFun C D) : Prop where
  vol_obj (X : C.Obj) : (F.obj X).vol = X.vol

export Vol (vol_obj)

instance : (id C).Vol where
  vol_obj _ := rfl

instance {K : AddFun D E} [F.Vol] [K.Vol] : (K.comp F).Vol where
  vol_obj X := (K.vol_obj _).trans (F.vol_obj X)

attribute [simp] Vol.vol_obj

@[simp] theorem root_iso (F : AddFun C D) (X : C.Obj) : (F.root X).iso = .refl _ := rfl

@[simp] theorem mapIso_refl (F : AddFun C D) (X : C.Obj) :
    F.mapIso (.refl X) = .refl _ := Iso.ext_hom (F.map_id X)

@[simp] theorem mapIso_trans (F : AddFun C D) (e : X ≅ₒ Y) (e' : Y ≅ₒ Z) :
    F.mapIso (e.trans e') = (F.mapIso e).trans (F.mapIso e') :=
  Iso.ext_hom (F.map_comp _ _)

@[simp] theorem mapIso_symm (F : AddFun C D) (e : X ≅ₒ Y) :
    F.mapIso e.symm = (F.mapIso e).symm := by
  have h : (F.mapIso e.symm).trans (F.mapIso e) = .refl _ := by
    simp [← F.mapIso_trans]
  rw [← Iso.trans_refl (F.mapIso e.symm), ← (F.mapIso e).trans_symm,
    ← Iso.trans_assoc, h, Iso.refl_trans]

namespace Link

variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)

include l in
theorem vol [F.Vol] : x.vol = X.vol := l.iso.vol_eq.symm.trans (F.vol_obj X)

def mapAdd : (X ⟶ₒ Y) →+ (x ⟶ₒ y) := AddMonoidHom.mk' _ (l.map_add m)

def mapIso (e : X ≅ₒ Y) : x ≅ₒ y := l.iso.symm.trans ((F.mapIso e).trans m.iso)

@[simp] theorem mapIso_hom (e : X ≅ₒ Y) : (l.mapIso m e).hom = l.map m e.hom := rfl

@[simp] theorem mapIso_refl : l.mapIso l (.refl X) = .refl x := Iso.ext_hom l.map_id

theorem mapIso_trans (e : X ≅ₒ Y) (e' : Y ≅ₒ Z) :
    l.mapIso n (e.trans e') = (l.mapIso m e).trans (m.mapIso n e') :=
  Iso.ext_hom (l.map_comp m n _ _)

@[simp] theorem mapIso_symm (e : X ≅ₒ Y) :
    m.mapIso l e.symm = (l.mapIso m e).symm := by simp [mapIso, Iso.trans_assoc]

@[simp] theorem root_mapIso (F : AddFun C D) (e : X ≅ₒ Y) :
    (F.root X).mapIso (F.root Y) e = F.mapIso e :=
  Iso.ext_hom (F.root_map _)

theorem rel_map (f : X ⟶ₒ Y) : l.relHom m f (l.map m f) := rfl

theorem rel_cut (U : X.Cut) : l.relCut U (l.cut U) := rfl

theorem rel_mapIso (e : X ≅ₒ Y) : l.relIso m e (l.mapIso m e) := rfl

@[xfer] theorem rel_refl : l.relIso l (.refl X) (.refl x) := l.rel_id

theorem relHom_iff_apply {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} :
    l.relHom m f f' ↔ ∀ a, m.iso (F.map f a) = f' (l.iso a) := by
  rw [relHom_iff]
  exact ⟨fun h a => DFunLike.congr_fun h a, fun h => Hom.ext (fun a => h a)⟩

theorem relIso_iff {e : X ≅ₒ Y} {e' : x ≅ₒ y} :
    l.relIso m e e' ↔ l.mapIso m e = e' :=
  ⟨fun h => Iso.ext_hom h, fun h => by subst h; rfl⟩

namespace relHom
variable {l m} {f g : X ⟶ₒ Y} {f' g' : x ⟶ₒ y}

theorem eq (h : l.relHom m f f') : l.map m f = f' := h

theorem comm (h : l.relHom m f f') : m.iso.hom ∘ₒ F.map f = f' ∘ₒ l.iso.hom :=
  (l.relHom_iff m).mp h

theorem apply (h : l.relHom m f f') : ∀ a, m.iso (F.map f a) = f' (l.iso a) :=
  (l.relHom_iff_apply m).mp h

theorem unique (h : l.relHom m f f') (k : l.relHom m f g') : f' = g' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relHom m f f') (k : l.relHom m g g') (e : f = g) :
    f' = g' := h.unique (e.symm ▸ k)

end relHom

namespace relCut
variable {l} {f g : X.Cut} {f' g' : x.Cut}

theorem eq (h : l.relCut f f') : l.cut f = f' := h

theorem unique (h : l.relCut f f') (k : l.relCut f g') : f' = g' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relCut f f') (k : l.relCut g g') (e : f = g) :
    f' = g' := h.unique (e.symm ▸ k)

end relCut

namespace relIso
variable {l m n} {f g : X ≅ₒ Y} {f' g' : x ≅ₒ y}

@[xfer] theorem hom (h : l.relIso m f f') : l.relHom m f.hom f'.hom := h

theorem eq (h : l.relIso m f f') : l.mapIso m f = f' := (l.relIso_iff m).mp h

@[xfer] theorem trans (h : l.relIso m f f')
    {g : Y ≅ₒ Z} {g' : y ≅ₒ z} (k : m.relIso n g g') :
    l.relIso n (f.trans g) (f'.trans g') := k.hom.comp h.hom

@[xfer] theorem symm (h : l.relIso m f f') : m.relIso l f.symm f'.symm :=
  (m.relIso_iff l).mpr (by rw [mapIso_symm,h.eq])

theorem unique (h : l.relIso m f f') (k : l.relIso m f g') : f' = g' :=
  h.eq.symm.trans k.eq

theorem congr_eq (h : l.relIso m f f') (k : l.relIso m g g') (e : f = g) :
    f' = g' := h.unique (e.symm ▸ k)

end relIso

section

variable {x' y' : D.Obj} (l' : F.Link X x') (m' : F.Link Y y')

/-- Change of target representative. -/
def change : x ≅ₒ x' := l.iso.symm.trans l'.iso

@[simp] theorem change_self : l.change l = .refl _ := l.iso.symm_trans_self
@[simp] theorem symm_change : (l.change l').symm = l'.change l := by simp [change]
@[simp] theorem change_trans {x'' : D.Obj} (l'' : F.Link X x'') :
    (l.change l').trans (l'.change l'') = l.change l'' := by ext; simp [change]

theorem rel_change : l.relIso l' (.refl X) (l.change l') :=
  (relIso_iff _ _).mpr (by simp [mapIso,change])

@[simp] theorem change_iso : l.iso.trans (l.change l') = l'.iso := by ext; simp [change]

@[simp] theorem change_iso_apply (a) : l.change l' (l.iso a) = l'.iso a := by simp [change]

theorem change_root : l.change (F.root X) = l.iso.symm := rfl
@[simp] theorem root_change : (F.root X).change l = l.iso := by simp [change]

@[simp] theorem change_cut (U : X.Cut) :
    (l.change l').hom.map (l.cut U) = l'.cut U := by
  rw [cut,← Hom.comp_map,← Iso.trans_hom,change_iso]; rfl

theorem change_map (f : X ⟶ₒ Y) :
    (m.change m').hom ∘ₒ l.map m f = l'.map m' f ∘ₒ (l.change l').hom :=
  ((m.rel_change m').hom.comp (l.rel_map m f)).unique
    ((l'.rel_map m' f).comp (l.rel_change l').hom)

@[simp] theorem relink_change : l.relink (l.change l') = l' := Link.ext (change_iso _ _)

@[simp] theorem change_relink (e : x ≅ₒ x') : l.change (l.relink e) = e := by
  ext; simp [change,relink]

theorem eq_of_rel_id {l l' : F.Link X x} (h : l.relHom l' X.id x.id) : l = l' := by
  apply Link.ext
  ext a
  simpa using (h.apply a).symm

end

section

variable {K : AddFun D E} {a b : E.Obj}

theorem comp_iso (k : K.Link x a) (l : F.Link X x) :
    (k.comp l).iso = (K.mapIso l.iso).trans k.iso := rfl

theorem comp_iso_apply (k : K.Link x a) (l : F.Link X x) (u) :
    (k.comp l).iso u = k.iso (K.map l.iso.hom u) := rfl

theorem id_iso (X : C.Obj) : (id X).iso = .refl X := rfl

@[simp] theorem id_map (f : X ⟶ₒ Y) : (id X).map (id Y) f = f := root_map (AddFun.id C) _

@[simp] theorem id_cut (U : X.Cut) : (id X).cut U = U :=
  (root_cut (AddFun.id C) U).trans U.range_incl

theorem id_comp : (id x).comp l = l := rfl

theorem comp_id : l.comp (id X) = l := by
  apply Link.ext
  change (F.mapIso (.refl X)).trans _ = _
  simp

theorem assoc {E' : Stage} {M : AddFun E E'} {a' : E'.Obj}
    (m : M.Link a a') (k : K.Link x a) (l : F.Link X x) :
    (m.comp k).comp l = m.comp (k.comp l) := by
  apply Link.ext
  change (M.mapIso (K.mapIso l.iso)).trans ((M.mapIso k.iso).trans m.iso) =
    (M.mapIso ((K.mapIso l.iso).trans k.iso)).trans m.iso
  simp [Iso.trans_assoc]

variable {l m}

theorem relHom.trans {k : K.Link x a} {k' : K.Link y b}
    {f : X ⟶ₒ Y} {f' : x ⟶ₒ y} {f'' : a ⟶ₒ b}
    (h : l.relHom m f f') (h' : k.relHom k' f' f'') :
    (k.comp l).relHom (k'.comp m) f f'' := by
  apply (relHom_iff _ _).mpr
  change (k'.iso.hom ∘ₒ K.map m.iso.hom) ∘ₒ K.map (F.map f) =
    f'' ∘ₒ k.iso.hom ∘ₒ K.map l.iso.hom
  rw [Hom.assoc, ← K.map_comp, h.comm, K.map_comp, ← Hom.assoc, h'.comm, Hom.assoc]

theorem relIso.trans_link {k : K.Link x a} {k' : K.Link y b}
    {e : X ≅ₒ Y} {e' : x ≅ₒ y} {e'' : a ≅ₒ b}
    (h : l.relIso m e e') (h' : k.relIso k' e' e'') :
    (k.comp l).relIso (k'.comp m) e e'' := h.hom.trans h'.hom

@[simp] theorem comp_map (k : K.Link x a) (k' : K.Link y b)
    (l : F.Link X x) (m : F.Link Y y) (f : X ⟶ₒ Y) :
    (k.comp l).map (k'.comp m) f = k.map k' (l.map m f) :=
  ((l.rel_map m f).trans (k.rel_map k' _)).eq

end

theorem cut_eq_range (U : X.Cut) :
    l.cut U = (l.iso.hom ∘ₒ F.map U.incl).range :=
  (Hom.range_comp _ _).symm

theorem cut_eq_map_incl {U : X.Cut} {u : D.Obj} (k : F.Link U.sub u) :
    l.cut U = (k.map l U.incl).range := by
  rw [cut_eq_range,map, ← Hom.assoc, Hom.range_comp _ k.iso.symm.hom]
  simp

section
variable {G : AddFun C D}

@[simp] theorem pull_map (e : G.NatIso F) (f : X ⟶ₒ Y) :
    (l.pull e).map (m.pull e) f = l.map m f := by
  apply (relHom_iff _ _).mpr
  change (m.iso.hom ∘ₒ (e.app Y).hom) ∘ₒ _ = l.map m f ∘ₒ l.iso.hom ∘ₒ (e.app X).hom
  rw [Hom.assoc, e.naturality, ← Hom.assoc, (l.rel_map m f).comm, Hom.assoc]

@[simp] theorem pull_cut (e : G.NatIso F) (U : X.Cut) :
    (l.pull e).cut U = l.cut U := by
  let k := F.root U.sub
  rw [l.cut_eq_map_incl k, (l.pull e).cut_eq_map_incl (k.pull e), pull_map]

@[simp] theorem pull_relHom (e : G.NatIso F) (f : X ⟶ₒ Y) (f' : x ⟶ₒ y) :
    (l.pull e).relHom (m.pull e) f f' ↔ l.relHom m f f' := by simp [relHom]

@[simp] theorem pull_relIso (e : G.NatIso F) (f : X ≅ₒ Y) (f' : x ≅ₒ y) :
    (l.pull e).relIso (m.pull e) f f' ↔ l.relIso m f f' := by simp [relIso]

@[simp] theorem pull_relCut (e : G.NatIso F) (U : X.Cut) (u : x.Cut) :
    (l.pull e).relCut U u ↔ l.relCut U u := by simp [relCut]

@[simp] theorem pull_symm (e : G.NatIso F) : (l.pull e).pull e.symm = l := by
  ext; simp [pull]

@[simp] theorem symm_pull (e : F.NatIso G) : (l.pull e.symm).pull e = l := by
  ext; simp [pull]

end

end Link

theorem root_rel_map (F : AddFun C D) (f : X ⟶ₒ Y) :
    (F.root X).relHom (F.root Y) f (F.map f) := F.root_map _

theorem root_rel_cut (F : AddFun C D) (U : X.Cut) :
    (F.root X).relCut U (F.cut U) := F.root_cut _

theorem root_rel_mapIso (F : AddFun C D) (e : X ≅ₒ Y) :
    (F.root X).relIso (F.root Y) e (F.mapIso e) := F.root_map _

namespace Link
variable {K : AddFun D E} {a : E.Obj}

/-- Complete a composable pair, given composite and first link. -/
def factor (p : (K.comp F).Link X a) (l : F.Link X x) : K.Link x a where
  iso := (K.mapIso l.iso).symm.trans p.iso

@[simp] theorem factor_comp (p : (K.comp F).Link X a) (l : F.Link X x) :
    (p.factor l).comp l = p := by
  apply Link.ext
  change (K.mapIso l.iso).trans ((K.mapIso l.iso).symm.trans p.iso) = _
  rw [← Iso.trans_assoc, Iso.trans_symm, Iso.refl_trans]

@[simp] theorem comp_factor (k : K.Link x a) (l : F.Link X x) :
    (k.comp l).factor l = k := by
  apply Link.ext
  change (K.mapIso l.iso).symm.trans ((K.mapIso l.iso).trans k.iso) = _
  rw [← Iso.trans_assoc, Iso.symm_trans_self, Iso.refl_trans]

@[simp] theorem comp_inj {k k' : K.Link x a} {l : F.Link X x} :
    k.comp l = k'.comp l ↔ k = k' :=
  ⟨fun h => by rw [← k.comp_factor l, ← k'.comp_factor l, h], by rintro rfl; rfl⟩

theorem pull_comp (k : K.Link x a) (l : F.Link X x) {K' : AddFun D E} (e : K'.NatIso K) :
    (k.pull e).comp l = (k.comp l).pull (e.whiskerRight F) := by
  apply Link.ext
  apply Iso.ext_hom
  exact congrArg (k.iso.hom.comp ·) (e.naturality l.iso.hom)

theorem comp_pull (k : K.Link x a) (l : F.Link X x) {G : AddFun C D} (e : G.NatIso F) :
    k.comp (l.pull e) = (k.comp l).pull (e.whiskerLeft K) := by
  apply Link.ext
  apply Iso.ext_hom
  exact congrArg (k.iso.hom.comp ·) (K.map_comp l.iso.hom (e.app X).hom)

theorem pull_trans (l : F.Link X x) {G H : AddFun C D} (e : G.NatIso H) (e' : H.NatIso F) :
    l.pull (e.trans e') = (l.pull e').pull e := rfl

end Link

@[simp] theorem NatIso.symm_symm {G : AddFun C D} (e : F.NatIso G) :
    e.symm.symm = e := by ext; simp

namespace Square
variable {A B : Stage}
variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable {a a' : A.Obj} {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}
variable (σ : Square L R T S)
variable {l : L.Link a c} {r : R.Link b d} {t : T.Link a b} {s : S.Link c d}

theorem compat_iff :
    σ.Compat l r t s ↔
    r.iso.hom ∘ₒ R.map t.iso.hom = s.iso.hom ∘ₒ S.map l.iso.hom ∘ₒ (σ.app a).hom :=
  ⟨fun h => congrArg (fun k => k.iso.hom) h, fun h => Link.ext (Iso.ext_hom h)⟩

theorem Compat.eq {σ : Square L R T S} (h : σ.Compat l r t s) :
    r.comp t = (s.comp l).pull σ.toNatIso := h

theorem Compat.comm {σ : Square L R T S} (h : σ.Compat l r t s) :
    r.iso.hom ∘ₒ R.map t.iso.hom = s.iso.hom ∘ₒ S.map l.iso.hom ∘ₒ (σ.app a).hom :=
  σ.compat_iff.mp h

theorem Compat.apply {σ : Square L R T S} (h : σ.Compat l r t s) (u) :
    r.iso (R.map t.iso.hom u) = s.iso (S.map l.iso.hom (σ.app a u)) :=
  DFunLike.congr_fun h.comm u

@[simp] theorem symm_symm : σ.symm.symm = σ := Square.ext (congrArg NatIso.app σ.toNatIso.symm_symm)

theorem Compat.symm {σ : Square L R T S} (h : σ.Compat l r t s) :
    σ.symm.Compat t s l r := by
  change s.comp l = (r.comp t).pull σ.toNatIso.symm
  rw [h.eq, Link.pull_symm]

@[simp] theorem compat_symm : σ.symm.Compat t s l r ↔ σ.Compat l r t s :=
  ⟨fun h => by simpa only [symm_symm] using h.symm, fun h => h.symm⟩

section
variable (l r t s)

def right : R.Link b d := ((s.comp l).pull σ.toNatIso).factor t

def bottom : S.Link c d := σ.symm.right t l r

theorem compat_right : σ.Compat l (σ.right l t s) t s :=
  ((s.comp l).pull σ.toNatIso).factor_comp t

theorem compat_bottom : σ.Compat l r t (σ.bottom l r t) :=
  σ.compat_symm.mp (σ.symm.compat_right t l r)

end

theorem Compat.right_unique {σ : Square L R T S} {r' : R.Link b d}
    (h : σ.Compat l r t s) (h' : σ.Compat l r' t s) : r = r' :=
  Link.comp_inj.mp (h.eq.trans h'.eq.symm)

theorem Compat.bottom_unique {σ : Square L R T S} {s' : S.Link c d}
    (h : σ.Compat l r t s) (h' : σ.Compat l r t s') : s = s' :=
  h.symm.right_unique h'.symm

variable {σ} {l' : L.Link a' c'} {r' : R.Link b' d'} {t' : T.Link a' b'} {s' : S.Link c' d'}

theorem Compat.map (h : σ.Compat l r t s) (h' : σ.Compat l' r' t' s') (f : a ⟶ₒ a') :
    r.map r' (t.map t' f) = s.map s' (l.map l' f) := by
  rw [← Link.comp_map, h.eq, h'.eq, Link.pull_map, Link.comp_map]

theorem Compat.relHom (h : σ.Compat l r t s) (h' : σ.Compat l' r' t' s')
    {f : a ⟶ₒ a'} {g : b ⟶ₒ b'} {k : c ⟶ₒ c'} {m : d ⟶ₒ d'}
    (hl : l.relHom l' f k) (ht : t.relHom t' f g) :
    r.relHom r' g m ↔ s.relHom s' k m := by
  unfold Link.relHom
  rw [← hl.eq, ← ht.eq, h.map h']

theorem compat_refl (l : L.Link a c) :
    (refl L).Compat l l (.id a) (.id c) := by
  unfold Compat
  rw [Link.comp_id]
  rfl

variable {G : Stage} {e : E.Obj} {g : G.Obj}

theorem Compat.horiz (h : σ.Compat l r t s)
    {R' : AddFun E G} {T' : AddFun B E} {S' : AddFun D G} {τ : Square R R' T' S'}
    {r' : R'.Link e g} {t' : T'.Link b e} {s' : S'.Link d g} (k : τ.Compat r r' t' s') :
    (σ.horiz τ).Compat l r' (t'.comp t) (s'.comp s) := by
  unfold Compat
  rw [← r'.assoc, k.eq, Link.pull_comp, s'.assoc r, h.eq, Link.comp_pull, s'.assoc]
  rfl

theorem Compat.vert (h : σ.Compat l r t s)
    {L' : AddFun C E} {R' : AddFun D G} {S' : AddFun E G} {τ : Square L' R' S S'}
    {l' : L'.Link c e} {r' : R'.Link d g} {s' : S'.Link e g} (k : τ.Compat l' r' s s') :
    (σ.vert τ).Compat (l'.comp l) (r'.comp r) t s' := by
  unfold Compat
  rw [r'.assoc, h.eq, Link.comp_pull, ← r'.assoc, k.eq, Link.pull_comp, s'.assoc]
  rfl

end Square

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun
