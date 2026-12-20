module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Rings

/-!
# Multiplicative low cochains

* `X.Gerb` is the multiplicative group of 2-cocycles in units. Here a cocycle
  is defined as an étale-local coboundary. Think rigidified Gm gerbe; with
  the condition g^n=1, think rigidified μₙ gerbe (n invertible).
* `X.TL` is the multiplicative group of 1-cochains. Think twisted lines.
  The curvature L.curv is the **negative** coboundary.
* Strict pullbacks `f.gerbMap`, `f.tlMap`.
* Principal TL `X.prTL u` for u a unit in X.R0; the (+) coboundary
  so that u is a horizontal frame.

We don't need an interpretation as stacks or any 2-category machinery.
Instead we work with actual cochains; products correspond to contracted
products, equalities are stronger than chosen isomorphisms.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}}

def TL (X : Scheme.{0}) : Type 1 := X.R1ˣ
instance : CommGroup X.TL := inferInstanceAs (CommGroup X.R1ˣ)

def TL.unit (L : X.TL) : X.R1ˣ := L
def TL.ofUnit (u : X.R1ˣ) : X.TL := u
def TL.mat : X.TL →* X.R1 := Units.coeHom _

lemma TL.ext {L M : X.TL} (h : L.mat = M.mat) : L = M := Units.ext h

lemma TL.isUnit (L : X.TL) : IsUnit L.mat := L.unit.isUnit

def Hom.tlMap (f : X ⟶ Y) : Y.TL →* X.TL := Units.map f.r1.toMonoidHom

@[simp] lemma Hom.mat_tlMap (f : X ⟶ Y) (L) : (f.tlMap L).mat = f.r1 L.mat := rfl

@[simp] lemma tlMap_id (L : X.TL) : Hom.tlMap (𝟙 X) L = L :=
  TL.ext (by rw [Hom.mat_tlMap, r1_id, RingHom.id_apply])

lemma Hom.tlMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (L) :
    (f ≫ g).tlMap L = f.tlMap (g.tlMap L) :=
  TL.ext (by rw [mat_tlMap, mat_tlMap, mat_tlMap, r1_comp, RingHom.comp_apply])

/-- Negative boundary, as raw unit. -/
def curb (X : Scheme.{0}) : X.TL →* X.R2ˣ :=
  Units.map X.e02.toMonoidHom / (Units.map X.e12.toMonoidHom * Units.map X.e01.toMonoidHom)

lemma curb_eq_iff (L : X.TL) (g : X.R2ˣ) :
    X.curb L = g ↔ X.e02 L.mat = g.val * (X.e12 L.mat * X.e01 L.mat) := by
  change Units.map _ _ / _ = _ ↔ _
  rw [div_eq_iff_eq_mul, Units.ext_iff]
  rfl


lemma Hom.curb_tlMap (f : X ⟶ Y) (L) :
    X.curb (f.tlMap L) = Units.map f.r2.toMonoidHom (Y.curb L) := by
  rw [curb_eq_iff, mat_tlMap, ← r2_e02, ← r2_e12, ← r2_e01,
    (curb_eq_iff L _).mp rfl, map_mul, map_mul]
  rfl

/-- Étale locally in the image of curb. We quantify universally to make
passing to a common refinement and base change formal. -/
def IsGerb (g : X.R2ˣ) : Prop :=
  ∀ ⦃Y : Scheme.{0}⦄ (f : Y ⟶ X) (y : Y),
    ∃ (U : Scheme.{0}) (i : U ⟶ Y), Etale i ∧ y ∈ Set.range i ∧
      ∃ L, U.curb L = Units.map (i ≫ f).r2.toMonoidHom g

lemma isGerb_curb (L : X.TL) : IsGerb (X.curb L) :=
  fun Y f y ↦ ⟨_, 𝟙 Y, inferInstance, ⟨y, rfl⟩, _, (𝟙 Y ≫ f).curb_tlMap L⟩

lemma IsGerb.pull {g : X.R2ˣ} (h : IsGerb g) (k : Y ⟶ X) :
    IsGerb (Units.map k.r2.toMonoidHom g) := by
  intro Z f z
  obtain ⟨U,i,hi,u,L,hL⟩ := h (f ≫ k) z
  rw [← Category.assoc, Hom.r2_comp] at hL
  exact ⟨_,i,hi,u,L,hL⟩

def gerbSubgroup (X : Scheme.{0}) : Subgroup X.R2ˣ where
  carrier := {g | IsGerb g}
  one_mem' := by change IsGerb _; simpa using isGerb_curb (1:X.TL)
  mul_mem' := by
    intro a b ha hb Y f y
    obtain ⟨U,i,hi,⟨u,rfl⟩,L,hL⟩ := ha f y
    obtain ⟨V,j,hj,⟨v,rfl⟩,M,hM⟩ := hb (i ≫ f) u
    refine ⟨_,j ≫ i,inferInstance,⟨v,rfl⟩,j.tlMap L * M, ?_⟩
    rw [map_mul, Hom.curb_tlMap, hL, hM, map_mul, Category.assoc, Hom.r2_comp j]
    rfl
  inv_mem' := by
    intro a ha Y f y
    obtain ⟨U,i,hi,u,L,hL⟩ := ha f y
    exact ⟨_,i,hi,u,L⁻¹, by rw [map_inv,hL,map_inv]⟩

def Gerb (X : Scheme.{0}) : Type 1 := X.gerbSubgroup

instance : CommGroup X.Gerb := inferInstanceAs (CommGroup X.gerbSubgroup)

def Gerb.mk (u : X.R2ˣ) (h : IsGerb u) : X.Gerb := ⟨u,h⟩

def Gerb.unit : X.Gerb →* X.R2ˣ := X.gerbSubgroup.subtype

def Gerb.mat : X.Gerb →* X.R2 := (Units.coeHom X.R2).comp Gerb.unit

lemma Gerb.ext {g h : X.Gerb} (e : g.mat = h.mat) : g = h := Subtype.ext (Units.ext e)

lemma Gerb.isUnit (g : X.Gerb) : IsUnit g.mat := g.unit.isUnit
lemma Gerb.isGerb (g : X.Gerb) : IsGerb g.unit := g.2

def Hom.gerbMap (f : X ⟶ Y) : Y.Gerb →* X.Gerb :=
  MonoidHom.codRestrict ((Units.map f.r2.toMonoidHom).comp Gerb.unit) X.gerbSubgroup
    (fun g ↦ IsGerb.pull g.isGerb f)

@[simp] lemma Hom.mat_gerbMap (f : X ⟶ Y) (g) : (f.gerbMap g).mat = f.r2 g.mat := rfl

@[simp] lemma gerbMap_id (g : X.Gerb) : Hom.gerbMap (𝟙 X) g = g :=
  Gerb.ext (by rw [Hom.mat_gerbMap, r2_id, RingHom.id_apply])

lemma Hom.gerbMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (u) :
    (f ≫ g).gerbMap u = f.gerbMap (g.gerbMap u) :=
  Gerb.ext (by rw [mat_gerbMap, mat_gerbMap, mat_gerbMap, r2_comp, RingHom.comp_apply])

def TL.curv : X.TL →* X.Gerb :=
  MonoidHom.codRestrict X.curb X.gerbSubgroup isGerb_curb

lemma TL.curv_eq_iff {L : X.TL} {g : X.Gerb} :
    L.curv = g ↔ X.e02 L.mat = g.mat * (X.e12 L.mat * X.e01 L.mat) :=
  Subtype.ext_iff.trans (curb_eq_iff ..)

@[simp] lemma Hom.curv_tlMap (f : X ⟶ Y) (L : Y.TL) :
    (f.tlMap L).curv = f.gerbMap L.curv := Subtype.ext (f.curb_tlMap L)

lemma Gerb.exists_local (g : X.Gerb) (x : X) :
    ∃ (U : Scheme.{0}) (i : U ⟶ X), Etale i ∧ x ∈ Set.range i ∧
      ∃ L : U.TL, L.curv = i.gerbMap g := by
  obtain ⟨U,i,hi,u,L,hL⟩ := g.isGerb (𝟙 X) x
  rw [Category.comp_id] at hL
  exact ⟨_,i,hi,u,L,Subtype.ext hL⟩

def TL.Reg (L : X.TL) (x : X.R0) := X.v1 x = L.mat * X.v0 x

lemma TL.Reg.pull {L : X.TL} {x} (h : L.Reg x) (f : Y ⟶ X) :
    (f.tlMap L).Reg (f.r0 x) := by
  rw [TL.Reg, Hom.mat_tlMap, ← f.r1_v0, ← f.r1_v1, ← map_mul]
  rw [show X.v1 x = _ from h]

lemma TL.Reg.mul {L M : X.TL} {x y} (hx : L.Reg x) (hy : M.Reg y) :
    (L*M).Reg (x*y) := by
  rw [TL.Reg] at *
  rw [map_mul, map_mul, map_mul, hx, hy, mul_mul_mul_comm]

lemma TL.reg_one {x} : (1:X.TL).Reg x ↔ X.v1 x = X.v0 x := by
  rw [TL.Reg, map_one, one_mul]

def prTL (X : Scheme.{0}) : X.R0ˣ →* X.TL := Units.map X.v1.toMonoidHom / Units.map X.v0.toMonoidHom

lemma TL.reg_unit {u : X.R0ˣ} {L : X.TL} : L.Reg u.val ↔ X.prTL u = L :=
  by
    change _ ↔ Units.map X.v1.toMonoidHom u / Units.map X.v0.toMonoidHom u = L.unit
    rw [div_eq_iff_eq_mul, Units.ext_iff]; rfl

lemma reg_prTL (u : X.R0ˣ) : (X.prTL u).Reg u.val := TL.reg_unit.mpr rfl

@[simp] lemma Hom.tlMap_prTL (f : Y ⟶ X) (u : X.R0ˣ) :
    f.tlMap (X.prTL u) = Y.prTL (Units.map f.r0.toMonoidHom u) :=
  (TL.reg_unit.mp (show (f.tlMap (X.prTL u)).Reg (Units.map f.r0.toMonoidHom u).val
    from (reg_prTL u).pull f)).symm

@[simp] lemma curv_prTL (u : X.R0ˣ) : (X.prTL u).curv = 1 := by
  rw [TL.curv_eq_iff, map_one, one_mul]
  have h := reg_prTL u
  unfold TL.Reg at h
  apply ((u.isUnit.map X.v0).map X.e02).mul_right_cancel
  rw [← map_mul, ← h, X.e02_v1, X.e02_v0, mul_assoc, ← map_mul X.e01, ← h,
    ← X.e12_v0, ← map_mul, ← h]

def TL.Isomorphic (L M : X.TL) := ∃ u, X.prTL u = M / L

namespace TL.Isomorphic

variable {L M N L' M' : X.TL}

@[refl] lemma refl (L : X.TL) : L.Isomorphic L := ⟨1, by simp⟩

@[symm] lemma symm (h : L.Isomorphic M) : M.Isomorphic L := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u⁻¹, by rw [map_inv, hu, inv_div]⟩

lemma trans (h : L.Isomorphic M) (k : M.Isomorphic N) : L.Isomorphic N := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨v*u, by rw [map_mul, hu, hv, div_mul_div_cancel]⟩

instance : Trans (TL.Isomorphic (X := X)) TL.Isomorphic TL.Isomorphic := ⟨trans⟩

lemma mul (h : L.Isomorphic M) (k : L'.Isomorphic M') : (L*L').Isomorphic (M*M') := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨u*v, by rw [map_mul, hu, hv, div_mul_div_comm]⟩

lemma pow (h : L.Isomorphic M) (n : ℕ) : (L^n).Isomorphic (M^n) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u^n, by rw [map_pow, hu, div_pow]⟩

lemma zpow (h : L.Isomorphic M) (n : ℤ) : (L^n).Isomorphic (M^n) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u^n, by rw [map_zpow, hu, div_zpow]⟩

lemma inv (h : L.Isomorphic M) : (L⁻¹).Isomorphic (M⁻¹) := by
  simpa using h.zpow (-1)

lemma div (h : L.Isomorphic M) (k : L'.Isomorphic M') : (L/L').Isomorphic (M/M') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul k.inv

lemma pull (h : L.Isomorphic M) (f : Y ⟶ X) : (f.tlMap L).Isomorphic (f.tlMap M) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨Units.map f.r0.toMonoidHom u, by rw [← Hom.tlMap_prTL, hu, map_div]⟩

lemma curv_eq (h : L.Isomorphic M) : L.curv = M.curv := by
  obtain ⟨u,hu⟩ := h
  apply Eq.symm
  rw [← div_eq_one, ← map_div, ← hu, curv_prTL]

end TL.Isomorphic

end AlgebraicGeometry.Scheme
