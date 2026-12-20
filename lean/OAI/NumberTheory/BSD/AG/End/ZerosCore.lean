module

public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.VB.LineSection
public import OAI.NumberTheory.BSD.AG.VB.LineFactor
import OAI.NumberTheory.BSD.AG.Space.Closed
import OAI.NumberTheory.BSD.AG.Space.OpenMap
public import OAI.NumberTheory.BSD.AG.End.FLF
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.BSD.AG.End.FLFMore
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG
open Function

variable {X : Space} {L : Line X} {s : Val X}

namespace Line.Section

@[expose] public section

/-- Vanishing piece of a section. -/
@[implicit_reducible] def zeros (hs : L.Section s) : Piece X where
  has x := s x = 0
  stable h f := (hs.map_eq_zero _ f).mpr (by rw [h, map_zero])

theorem zeros_has (hs : L.Section s) {R : LR} (x : X R) :
    hs.zeros.has x ↔ s x = 0 := Iff.rfl

/-- Multiplication by a section, from L to 2L. -/
def mul2 (hs : L.Section s) (A : Type) [CommRing A] [Over A X] :
    L.Γ →ₗ[A] ((2 : ℕ) • L).Γ :=
  ΓmulEq A (two_nsmul L).symm ⟨s,hs⟩

theorem mul2_val (hs : L.Section s) (A : Type) [CommRing A] [Over A X] (t : L.Γ) :
    (hs.mul2 A t).val = s * t.val := rfl

end
end Line.Section

/-- Two-open raw form of H¹ vanishing. Every raw discrepancy
regular on the intersection can be written as a difference
of sections regular respectively on the two opens. -/
@[expose] public def Line.Patches (L : Line X) : Prop :=
  ∀ U V : Open X, (∀ p : Point X, p ∈ U ∨ p ∈ V) →
    ∀ c : Val X, L.SectionOn (U ⊓ V : Open X) c →
    ∃ a, L.SectionOn U a ∧ L.SectionOn V (a-c)

namespace ZerosImpl

open Line

/-! ## Affine neighborhood of zeros -/

theorem affine_principal {D : Space} {f : Hom D X} [Affine X]
    (hf : f.IsEmbedding) (g : O X)
    (h : ∀ {R : LR} (x : X R), (∃ y, f y = x) ↔ g.val x = 0) :
    Affine D ∧ Surjective f.reg ∧ ∀ a, f.reg a = 0 ↔ g ∣ a := by
  let j := (zeroLocus g).lift f (fun x => (h _).mp ⟨x,rfl⟩)
  have e : (zeroLocus g).incl.comp j = f := rfl
  have hj : j.IsIso := by
    have he : ((zeroLocus g).incl.comp j).IsEmbedding := e.symm ▸ hf
    refine he.of_comp.isIso fun x => ?_
    obtain ⟨y,hy⟩ := (h _).mpr x.property
    exact ⟨y,Subtype.ext hy⟩
  rw [← e, Hom.reg_comp]
  refine ⟨hj.affine_iff.mpr inferInstance, hj.bijective_reg.2.comp (zeroLocus.surjective g), fun a => ?_⟩
  rw [RingHom.comp_apply, map_eq_zero_iff _ hj.bijective_reg.1, zeroLocus.reg_eq_zero_iff]

variable {U : Open X}
variable (hs : L.Section s) (hcv : ∀ p : Point X, IsUnit (s p.x) ∨ p ∈ U)
variable (v : (Val X)ˣ) (hv : L.SectionOn U v.val)

def func {q : Val X} (hq : ∀ p ∈ U, AG.RegAt p q) : O U.space :=
  ⟨U.incl.val q, reg_open_iff.mpr hq⟩

theorem lift (a : O U.space) :
    ∃ q, (∀ p ∈ U, AG.RegAt p q) ∧ U.incl.val q = a.val := by
  obtain ⟨q,hq⟩ := U.isOpenImmersion_incl.toIsEmbedding.surjective_val a.val
  exact ⟨q,reg_open_iff.mp (hq.symm ▸ a.reg),hq⟩

include hv in
theorem inverse {p : Point X} (hp : p ∈ U) : (-L).RegAt p (v⁻¹).val := by
  rw [← val_inv_unit]
  exact (hv p hp).inv (v.isUnit.map (Val.eval p.x))

def into (hcv : ∀ p : Point X, IsUnit (s p.x) ∨ p ∈ U) :
    Hom hs.zeros.space U.space :=
  U.lift hs.zeros.incl fun p =>
    (hcv _).resolve_left (fun hu => hu.ne_zero p.x.property)

def equation (hs' : L.Section s) (v : (Val X)ˣ) (hv : L.SectionOn U v.val) : O U.space :=
  func (q := s * (v⁻¹).val) fun p hp => zero_regAt_iff.mp (by
    simpa only [add_neg_cancel] using (hs' p).mul (inverse v hv hp))

theorem geometry [Affine U.space] :
    Affine hs.zeros.space ∧ Surjective (into hs hcv).reg ∧
      ∀ a, (into hs hcv).reg a = 0 ↔ equation hs v hv ∣ a := by
  have he : (U.incl.comp (into hs hcv)).IsEmbedding := hs.zeros.isEmbedding_incl
  refine affine_principal he.of_comp _ fun x => ?_
  change _ ↔ s x.val * (v⁻¹).val x.val = 0
  have hu : IsUnit ((v⁻¹).val x.val) := Units.isUnit _ |>.map (Val.eval x.val)
  rw [hu.mul_left_eq_zero]
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x.val,hx⟩, rfl⟩

local notation "twice " L:arg => ((2 : ℕ) • L)

theorem neg_twice (L : Line X) : -L + twice L = L := by rw [two_nsmul, neg_add_cancel_left]

def ratio (hv : L.SectionOn U v.val) (t : (twice L).Γ) : O U.space :=
  func (q := t.val * (v⁻¹).val ^ 2) fun p hp => zero_regAt_iff.mp (by
    have h := (t.isSection p).mul ((inverse v hv hp).pow 2)
    rwa [smul_neg, add_neg_cancel] at h)

def restrict (hcv : ∀ p : Point X, IsUnit (s p.x) ∨ p ∈ U)
    (v : (Val X)ˣ) (hv : L.SectionOn U v.val)
    (A : Type) [CommRing A] [Over A X] :
    (twice L).Γ →ₗ[A] O hs.zeros.space where
  toFun t := (into hs hcv).reg (ratio v hv t)
  map_add' _ _ := O.ext (Val.ext _ _ fun _ => add_mul ..)
  map_smul' _ _ := O.ext (Val.ext _ _ fun _ => mul_assoc ..)

variable (A : Type) [CommRing A] [Over A X]

theorem restrict_val (t : (twice L).Γ) {R : LR} (x : hs.zeros.space R) :
    (restrict hs hcv v hv A t).val x = t.val x.val * ((v⁻¹).val x.val) ^ 2 := rfl

/-! ## Kernel -/

include hcv in
theorem divide_of_local (t : (twice L).Γ) {a : Val X}
    (ha : L.SectionOn U a)
    (he : ∀ p ∈ U, t.val p.x = s p.x * a p.x) :
    t ∈ Set.range (hs.mul2 A) := by
  let b := a + s.inv * (t.val - s * a)
  have bu (p : Point X) (hp : p ∈ U) : a p.x = b p.x := by
    simp [b,he p hp]
  have bv (p : Point X) (hp : IsUnit (s p.x)) :
      (s.inv * t.val) p.x = b p.x := by
    have ee : s.inv p.x * s p.x = 1 := Ring.inverse_mul_cancel _ hp
    simp only [b, Val.mul_apply, Val.add_apply, Val.sub_apply]
    rw [mul_sub, ← mul_assoc _ (s _), ee, one_mul]
    exact (add_sub_cancel ..).symm
  have hu := ha.congr U.isOpen bu
  have hv : L.SectionOn hs.basic b := by
    refine SectionOn.congr ?_ hs.basic.isOpen bv
    intro p hp
    have h := ((hs p).inv hp).mul (t.isSection p)
    rwa [neg_twice] at h
  have hb : L.Section b := fun p => (hcv p).elim (hv p) (hu p)
  refine ⟨⟨b,hb⟩, Γ_ext fun p => ?_⟩
  change s p.x * b p.x = _
  rcases hcv p with hp | hp
  · have ee : s p.x * s.inv p.x = 1 := Ring.mul_inverse_cancel _ hp
    rw [← bv p hp, Val.mul_apply, ← mul_assoc, ee, one_mul]; rfl
  · rw [← bu p hp, ← he p hp]; rfl

theorem kernel [Affine U.space] :
    Exact (hs.mul2 A) (restrict hs hcv v hv A) := by
  intro t
  constructor
  · intro ht
    obtain ⟨a,ha⟩ := ((geometry hs hcv v hv).2.2 (ratio v hv t)).mp ht
    obtain ⟨q,hq,e⟩ := lift a
    have h : L.SectionOn U (q * v.val) := fun p hp => by
      simpa only [zero_add] using (zero_regAt_iff.mpr (hq p hp)).mul (hv p hp)
    refine divide_of_local hs hcv A t h fun p hp => ?_
    have ee : t.val p.x * ((v⁻¹).val p.x) ^ 2 =
        (s p.x * (v⁻¹).val p.x) * q p.x := by
      change (ratio v hv t).val (R := p.R) ⟨p.x,hp⟩ =
        _ * U.incl.val q (R := p.R) ⟨p.x,hp⟩
      rw [ha,e]; rfl
    have hu : IsUnit ((v⁻¹).val p.x) := Units.isUnit _ |>.map (Val.eval p.x)
    have hv' : v.val p.x * (v⁻¹).val p.x = 1 := by
      rw [← Val.mul_apply, Units.mul_inv]; rfl
    apply (hu.pow 2).mul_right_cancel
    rw [ee, Val.mul_apply, mul_right_comm (s _), ← mul_assoc (s _) (q _), mul_assoc _ (v.val _),
      sq, ← mul_assoc (v.val _), hv', one_mul]
  · rintro ⟨a,rfl⟩
    refine O.ext (Val.ext _ _ fun x => ?_)
    rw [restrict_val, Section.mul2_val, Val.mul_apply, (show s x.val = 0 from x.property),
      zero_mul, zero_mul]
    rfl

/-! ## Lifting -/

include hs hcv in
theorem adjust (hp : L.Patches) {q : Val X} (hq : (twice L).SectionOn U q) :
    ∃ a : Val X, (twice L).Section (q - s * a) := by
  let c := s.inv * q
  have hc : L.SectionOn (U ⊓ hs.basic : Open X) c := by
    intro p hm
    have h := ((hs p).inv hm.2).mul (hq p hm.1)
    rwa [neg_twice] at h
  obtain ⟨a,hau,hav⟩ := hp U hs.basic (fun p => (hcv p).symm) c hc
  have hu : (twice L).SectionOn U (q - s * a) := fun p hm =>
    (hq p hm).sub (by rw [two_nsmul]; exact (hs p).mul (hau p hm))
  have hv : (twice L).SectionOn hs.basic (q - s * a) := by
    have hf : (twice L).SectionOn hs.basic (-(s * (a-c))) := fun p hm =>
      by rw [two_nsmul]; exact ((hs p).mul (hav p hm)).neg
    refine hf.congr hs.basic.isOpen fun p hm => ?_
    have ee : s p.x * s.inv p.x = 1 := Ring.mul_inverse_cancel _ hm
    simp only [c, Val.neg_apply, Val.mul_apply, Val.sub_apply]
    rw [mul_sub, ← mul_assoc _ (s.inv _), ee, one_mul, neg_sub]
  exact ⟨a,fun p => (hcv p).elim (hv p) (hu p)⟩

theorem surj [Affine U.space] (hp : L.Patches) :
    Surjective (restrict hs hcv v hv A) := by
  intro y
  obtain ⟨a,rfl⟩ := (geometry hs hcv v hv).2.1 y
  obtain ⟨q,hq,e⟩ := lift a
  have ht : (twice L).SectionOn U (q * v.val ^ 2) := fun p hm => by
    have h := (zero_regAt_iff.mpr (hq p hm)).mul ((hv p hm).pow 2)
    rwa [zero_add] at h
  obtain ⟨b,hb⟩ := adjust hs hcv hp ht
  refine ⟨⟨_,hb⟩,O.ext (Val.ext _ _ fun x => ?_)⟩
  rw [restrict_val]
  change (q x.val * (v.val x.val)^2 - s x.val * b x.val) * _ =
    a.val (into hs hcv x)
  have ee : v.val x.val * (v⁻¹).val x.val = 1 := by
    rw [← Val.mul_apply, Units.mul_inv]; rfl
  rw [show s x.val = 0 from x.property, zero_mul, sub_zero,
    mul_assoc, ← mul_pow, ee, one_pow, mul_one, ← e]
  rfl

/-! ## Obtaining the trivialization -/

theorem frame_aux {q : Val X} (hq : L.SectionOn U q) (hu : ∀ p ∈ U, IsUnit (q p.x)) :
    ∃ v : (Val X)ˣ, L.SectionOn U v.val := by
  classical
  let t : Val X := ⟨fun x => if IsUnit (q x) then q x else 1⟩
  have h (p : Point X) : IsUnit (t p.x) := by
    change IsUnit (if _ then q p.x else 1)
    split
    · assumption
    · exact isUnit_one
  let v : (Val X)ˣ := ⟨t,t.inv,
    Val.ext _ _ (fun x => Ring.mul_inverse_cancel _ (h ⟨_,x⟩)),
    Val.ext _ _ (fun x => Ring.inverse_mul_cancel _ (h ⟨_,x⟩))⟩
  exact ⟨v,hq.congr U.isOpen fun p hp => (ite_eq_left (hu p hp)).symm⟩

theorem frame {x y : Val X} (hx : (twice L).Section x)
    (hy : ((3 : ℕ) • L).Section y) :
    ∃ v : (Val X)ˣ, L.SectionOn (hx.mul hy).basic v.val := by
  have h {p : Point X} (hp : p ∈ (hx.mul hy).basic) :
      IsUnit (x p.x) ∧ IsUnit (y p.x) := IsUnit.mul_iff.mp hp
  refine frame_aux (q := y * x.inv) ?_ ?_
  · intro p hp
    have e : (3 : ℕ) • L + -(twice L) = L := by
      rw [show 3 = 2+1 from rfl, add_nsmul, one_nsmul, add_neg_cancel_comm]
    exact e ▸ (hy p).mul ((hx p).inv (h hp).1)
  · intro p hp
    rw [Val.mul_apply, IsUnit.mul_iff]
    exact ⟨(h hp).2, isUnit_iff_exists_inv.mpr ⟨_,Ring.inverse_mul_cancel _ (h hp).1⟩⟩

end ZerosImpl

open ZerosImpl in
public theorem Line.Section.zeros_exact (hs : L.Section s) (A : Type)
    [CommRing A] [Over A X]
    (hp : L.Patches)
    {x y : Val X} (hx : ((2 : ℕ) • L).Section x) (hy : ((3 : ℕ) • L).Section y)
    (haff : Affine (hx.mul hy).basic.space)
    (hcv : ∀ p : Point X, IsUnit (s p.x) ∨ IsUnit (x p.x * y p.x)) :
    Affine hs.zeros.space ∧ ∃ g : ((2 : ℕ) • L).Γ →ₗ[A] O hs.zeros.space,
      Exact (hs.mul2 A) g ∧ Surjective g := by
  obtain ⟨v,hv⟩ := ZerosImpl.frame hx hy
  change ∀ p : Point X, IsUnit (s p.x) ∨ p ∈ (hx.mul hy).basic at hcv
  exact ⟨(geometry hs hcv v hv).1, _, kernel hs hcv v hv A, surj hs hcv v hv A hp⟩

private theorem injective_geometric {A : Type} [CommRing A] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {f : M →ₗ[A] N}
    (hf : ∀ (K : Type) [Field K] [Algebra A K] [IsAlgClosed K],
      Injective (f.baseChange K))
    (k : Type) [Field k] [Algebra A k] : Injective (f.baseChange k) := by
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective k (AlgebraicClosure k),
    ← LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_baseChange]
  rw [LinearMap.coe_comp, LinearMap.coe_comp]
  exact (LinearEquiv.injective _).comp ((hf (AlgebraicClosure k)).comp (LinearEquiv.injective _))

public theorem Line.Section.zeros_flf (hs : L.Section s) (A : Type)
    [CommRing A] [Over A X]
    (hp : L.Patches)
    {x y : Val X} (hx : ((2 : ℕ) • L).Section x) (hy : ((3 : ℕ) • L).Section y)
    (haff : Affine (hx.mul hy).basic.space)
    (hcv : ∀ p : Point X, IsUnit (s p.x) ∨ IsUnit (x p.x * y p.x))
    (d : ℕ) (h1 : FLF A L.Γ d) (h2 : FLF A ((2 : ℕ) • L).Γ (2*d))
    (hm : ∀ (K : Type) [Field K] [Algebra A K] [IsAlgClosed K],
      Injective ((hs.mul2 A).baseChange K)) :
    Affine hs.zeros.space ∧ FLF A (O hs.zeros.space) d := by
  obtain ⟨ha,g,he,hg⟩ := hs.zeros_exact A hp hx hy haff hcv
  have h := h1.cokernel h2 (fun _ => injective_geometric hm _) he hg
  rw [two_mul, Nat.add_sub_cancel] at h
  exact ⟨ha,h⟩

end OAI.NumberTheory.BSD.AG
