module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedCore

/-!
# Extending a map out of K to D

Small tool to construct induced maps out of the derived category,
e.g. pullback and cohomology. Input: arrows on homotopy groups,
respecting composition; target Hom complexes with associative composition.
On the objects whose injective resolution is seen as an isomorphism,
extend by ordinary roofs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X : Land} {A B C : Box X}

def kembed (A : Box X) : (A.raw A.resolve).H :=
  (A.raw A.resolve).cl A.embed A.closed_embed.cyc

@[simp] theorem deg_kembed (A : Box X) : (A.raw A.resolve).H.Deg 0 A.kembed :=
  A.closed_embed.deg.cl _

@[simp] theorem toD_kembed (A : Box X) : toD A.kembed = dcl A.embed := toD_cl _

def representative : (A.D B).Hom (A.raw B.resolve).H :=
  (toDHom.inverse₀ (B.inj_resolve.bij_toD A)).comp ((deg_dcl_embed B).post A)

@[simp] theorem toD_representative (f : A ⟶ B) :
    toD (representative f) = f ≫ dcl B.embed :=
  toDHom.apply_inverse₀ ..

structure Localize (X : Land) where
  target : Box X → Box X → DG
  mul {A B C : Box X} : (target B C).Pair (target A B) (target A C)
  assoc {A B C S : Box X} (h : target C S) (g : target B C) (f : target A B) :
    mul (mul h g) f = mul h (mul g f)
  entry {A B : Box X} : (A.raw B).H.Hom (target A B)
  entry_comp {A B C : Box X} (g : (B.raw C).H) (f : (A.raw B).H) :
    entry (kcomp g f) = mul (entry g) (entry f)

namespace Localize

variable (L : Localize X)

/-- Condition on the target of an arrow for `extend` to make sense. -/
def Good (B : Box X) : Prop :=
  ∀ A, Function.Bijective (L.mul (A:=A) (L.entry B.kembed))

theorem exists_extend (A B : Box X) :
    ∃ F : (A.D B).Hom (L.target A B), L.Good B → ∀ f,
      L.mul (L.entry B.kembed) (F f) = L.entry (representative f) := by
  by_cases h : L.Good B
  · let g : (L.target A B).Hom (L.target A B.resolve) :=
      L.mul.left (L.entry B.kembed) (L.entry.deg₀ (deg_kembed B))
        (L.entry.cycle (DG.cycle_H ..))
    exact ⟨(g.inverse₀ (h A)).comp (L.entry.comp representative),
      fun _ _ => g.apply_inverse₀ ..⟩
  · exact ⟨0, fun hf => (h hf).elim⟩

opaque gate (A B : Box X) :
    { F : (A.D B).Hom (L.target A B) // L.Good B → ∀ f,
      L.mul (L.entry B.kembed) (F f) = L.entry (representative f) } :=
  ⟨_, (L.exists_extend A B).choose_spec⟩

def extend : (A.D B).Hom (L.target A B) :=
  (L.gate A B).1

theorem extend_spec (h : L.Good B) (f : A ⟶ B) :
    L.mul (L.entry B.kembed) (L.extend f) = L.entry (representative f) :=
  (L.gate A B).2 h f

theorem extend_toD (h : L.Good B) (f : (A.raw B).H) :
    L.extend (toD f) = L.entry f := by
  apply (h A).1
  rw [L.extend_spec h, ← L.entry_comp]
  refine congrArg L.entry ((B.inj_resolve.bij_toD A).1 ?_)
  simp

theorem extend_dcl (h : L.Good B) {u : A.raw B} (hu : (A.raw B).Cycle u) :
    L.extend (dcl u) = L.entry ((A.raw B).cl u hu) := by
  rw [← toD_cl hu, L.extend_toD h]

theorem extend_comp (hb : L.Good B) (hc : L.Good C)
    (f : A ⟶ B) (g : B ⟶ C) :
    L.extend (f ≫ g) = L.mul (L.extend g) (L.extend f) := by
  let u := representative (inv (dcl B.embed) ≫ g)
  have hu : representative g = kcomp u B.kembed := by
    apply (C.inj_resolve.bij_toD B).1
    simp [u]
  apply (hc A).1
  rw [L.extend_spec hc, ← L.assoc, L.extend_spec hc, hu, L.entry_comp,
    L.assoc, L.extend_spec hb, ← L.entry_comp]
  refine congrArg L.entry ((C.inj_resolve.bij_toD A).1 ?_)
  simp [u]

end Localize

/-! ## DG functors -/

variable {Y : Land}

/-- DG functor on raw Boxes. `act` derived action on clean objects. -/
structure RawOp (obj : Box X → Box Y) where
  map {A B : Box X} : (A.raw B).Hom ((obj A).raw (obj B))
  map_rid (A : Box X) : map (rid A) = rid (obj A)
  map_comp {A B C : Box X} (v : B.raw C) (u : A.raw B) :
    map (v.comp u) = (map v).comp (map u)

namespace RawOp

variable {obj : Box X → Box Y} (F : RawOp obj)

@[simp] theorem kmap_kcomp (g : (B.raw C).H) (f : (A.raw B).H) :
    F.map.H (kcomp g f) = kcomp (F.map.H g) (F.map.H f) := by
  induction g using DG.H_induction
  induction f using DG.H_induction
  simp [F.map_comp]

@[simp] theorem kmap_kid (A : Box X) :
    F.map.H (kid A) = kid (obj A) := by simp [kid, F.map_rid]

@[instance_reducible]
def loc : Localize X where
  target A B := (obj A).D (obj B)
  mul := composition
  assoc h g f := (Category.assoc f g h).symm
  entry := toDHom.comp F.map.H
  entry_comp := by intros; simp

/-- Acyclic for this functor: its resolution is sent to a quasi-isomorphism. -/
def Clean (A : Box X) : Prop := IsIso (dcl (F.map A.embed))

theorem good (hb : F.Clean B) : F.loc.Good B := by
  have : IsIso (toD (F.map.H B.kembed)) := by simpa [Clean, kembed] using hb
  exact fun _ => bij_post _ (toD (F.map.H _))

theorem clean_of_inj (h : A.Inj) : F.Clean A := by
  obtain ⟨u, hu⟩ := (h.bij_toD A.resolve).2 (inv (dcl A.embed))
  have hl : kcomp u A.kembed = kid A := (h.bij_toD A).1 (by simp [hu])
  have hr : kcomp A.kembed u = kid A.resolve := (A.inj_resolve.bij_toD _).1 (by simp [hu])
  suffices IsIso (toD (F.map.H A.kembed)) by simpa [Clean, kembed]
  refine ⟨toD (F.map.H u), ?_, ?_⟩
  · rw [← toD_kcomp, ← kmap_kcomp, hl, kmap_kid, toD_kid]
  · rw [← toD_kcomp, ← kmap_kcomp, hr, kmap_kid, toD_kid]

def actHom : (A.D B).Hom ((obj A).D (obj B)) := F.loc.extend

def act : (A ⟶ B) →+ (obj A ⟶ obj B) := F.actHom.toAddMonoidHom

@[simp] theorem actHom_apply (f : A ⟶ B) : F.actHom f = F.act f := rfl

theorem deg_act {f : A ⟶ B} {k : ℤ} (df : Deg k f) : Deg k (F.act f) :=
  F.actHom.deg₀ df

@[simp] theorem part_act (i) (f : A ⟶ B) : part i (F.act f) = F.act (part i f) :=
  F.actHom.part_apply₀ ..

@[simp] theorem odd_act (f : A ⟶ B) : odd (F.act f) = F.act (odd f) :=
  F.actHom.odd_apply₀ ..

@[simp] theorem par_act (i) (f : A ⟶ B) : par i (F.act f) = F.act (par i f) :=
  F.actHom.graded.par ..

theorem act_toD (hb : F.Clean B) (f : (A.raw B).H) :
    F.act (toD f) = toD (F.map.H f) :=
  F.loc.extend_toD (F.good hb) f

theorem act_dcl (hb : F.Clean B) {u : A.raw B} (hu : (A.raw B).Cycle u) :
    F.act (dcl u) = dcl (F.map u) := by
  rw [← toD_cl hu, F.act_toD hb, DG.Hom.H_cl, toD_cl]

theorem act_id (ha : F.Clean A) : F.act (𝟙 A) = 𝟙 (obj A) := by
  rw [← toD_kid, F.act_toD ha, kmap_kid, toD_kid]

theorem act_comp (hb : F.Clean B) (hc : F.Clean C) (f : A ⟶ B) (g : B ⟶ C) :
    F.act (f ≫ g) = F.act f ≫ F.act g :=
  F.loc.extend_comp (F.good hb) (F.good hc) f g

theorem isIso_act (ha : F.Clean A) (hb : F.Clean B) (f : A ⟶ B) [IsIso f] :
    IsIso (F.act f) :=
  ⟨F.act (inv f), by rw [← F.act_comp hb ha, IsIso.hom_inv_id, F.act_id ha],
    by rw [← F.act_comp ha hb, IsIso.inv_hom_id, F.act_id hb]⟩

end RawOp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
