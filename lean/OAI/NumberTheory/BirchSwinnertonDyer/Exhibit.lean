module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Quintic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.FieldData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Reduce.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Prior
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex

/-!
# Ready before the BSD formula

The eighty classes in Sha.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CRep BSDSpec.Abelian

/-! ## Bridge -/

namespace Bridge
variable {K : Type} [Field K] [NumberField K]
variable (G : GS K) [G.LocallyFiniteType] (C : Completions K)

def erase : G.galPts.Z1 →+ (Galois K → G.spec.geom) where
  toFun z := z
  map_zero' := rfl
  map_add' _ _ := rfl

def Boundary (z : Galois K → G.spec.geom) : Prop :=
  ∃ x, ∀ g, z g = G.spec.act g x - x

omit [NumberField K] in
lemma boundary (z) : Boundary G (erase G z) ↔ H1.mk z = 0 := by
  rw [H1.mk_eq_zero_iff]
  exact exists_congr fun x => ⟨fun h => Z1.ext fun g => (h g).symm,
    fun h g => congrArg (fun v => v g) h.symm⟩

variable [Places K]

lemma locally (z) : H1.mk z ∈ G.sha → LocallySplit G.spec C (erase G z) :=
  (Sel.locallySplit_iff G C z).mpr

lemma full {I : Type} (f : I → G.galPts.Z1)
    (h : ∀ x : G.Sha, ∃ b, H1.mk (f b) = x.1)
    (w) (hw : LocallySplit G.spec C w) : ∃ b, Boundary G (w - erase G (f b)) := by
  obtain ⟨z,rfl⟩ := Sel.lift_sha G C hw
  obtain ⟨b,e⟩ := h ⟨_,(Sel.locallySplit_iff G C z).mp hw⟩
  exact ⟨b,(boundary G (z - f b)).mpr (by rw [map_sub,sub_eq_zero]; exact e.symm)⟩

end Bridge

/-! ## The curve -/

open P6.Three89
open BSDSpec.Quintic (Model Kernel Coord Coding)
open scoped Classical

def kernel : Kernel fieldData F1.spec (A F1).spec where
  chart := kcoords F1
  injective := kcoords_injective F1
  image := kcoords_image F1
  natural := kcoords_natural F1

private lemma solve_p (p : Nat.Primes) (c : Chart (Ω ℚ_[p])) (x : F1.pts ℚ_[p]) :
    ∃ y : Tuple F1 (Ω ℚ_[p]), ∑ i, y i = F1.extend ℚ_[p] (Ω ℚ_[p]) x ∧
      ∀ g : GalAbs ℚ_[p], c.act c (onQ g) y = y := by
  refine trace_local p F1 c (tamagawa _ _) ?_ x
  rintro h
  obtain rfl : p = ⟨11, by decide⟩ := Subtype.ext h
  exact counts.1

lemma local_trace : ∀ v : Place ℚ, Function.Surjective ((F1.resTrace H).onPts v.Completion) := by
  rintro (p|r)
  · change Nat.Primes at p
    let c : Chart (Ω ℚ_[p]) := Classical.ofNonempty
    change Function.Surjective ((F1.resTrace H).onPts ℚ_[p])
    intro x
    obtain ⟨y,hy,h⟩ := solve_p p c x
    obtain ⟨z,rfl⟩ := (coords F1 c.emb).surjective y
    have h' (g : GalAbs ℚ_[p]) :=
      (coords F1 c.emb).injective ((coords_act F1 (onQ g) c c z).trans (h g))
    obtain ⟨w,rfl⟩ := (X F1).gal_descend_of_tower z h'
    refine ⟨w,F1.extend_injective _ (Ω ℚ_[p]) ?_⟩
    rw [←hy,sum_coords]
    exact ((F1.resTrace H).onPts_mapPts _ w).symm
  · change Function.Surjective ((F1.resTrace H).onPts ℝ)
    intro x
    obtain ⟨c,_⟩ := Point.test
    obtain ⟨z,hz⟩ := (coords F1 c.emb).surjective (Pi.single 0 x)
    refine ⟨z,(sum_coords F1 c.emb z).symm.trans ?_⟩
    simp [hz]

lemma localTrace (C : Completions ℚ) (w) :
    Function.Surjective ((F1.resTrace H).onPts (C.atPlace w).F) := by
  obtain ⟨v,rfl⟩ := placeEquivIndex.surjective w
  let e : (C.atPlace (placeEquivIndex v)).F ≃ₐ[ℚ] v.Completion :=
    {(C.localEquiv v).toRingEquiv with commutes' := by intro; simp}
  intro x
  obtain ⟨z,hz⟩ := local_trace v (F1.mapPts e.toAlgHom x)
  refine ⟨(X F1).mapPts e.symm.toAlgHom z, ?_⟩
  rw [GS.NatHom.onPts_mapPts,hz,GS.mapPts_mapPts, AlgEquiv.symm_comp, GS.mapPts_id]

lemma all_places (p : Nat.Primes) (d : Chart (Ω ℚ_[p])) :
    Solves d (quintic R d) ∧ Solves d (quadratic Point.S d) := by
  constructor
  · obtain ⟨y, hy, e⟩ := solve_p p d (F1.extend ℚ _ R)
    refine ⟨single _ R - y, by simp [single, Finset.sum_sub_distrib, hy, F1.extend_extend],
      fun g => ?_⟩
    rw [map_sub,e]
    exact sub_sub_sub_cancel_right ..
  · by_cases h : p.val = 2
    · obtain rfl : p = ⟨2,by decide⟩ := Subtype.ext h
      exact Point.local_two d
    · exact quadratic_local p F1 d (tamagawa _ _) h Point.S

lemma prior_stable : Function.Surjective (F1.extend ℚ H) := calm.stable.2

lemma prior_free : IsAddTorsionFree (F1.pts H) := calm.free
lemma prior_detect (p : F1.pts ℚ) (n : ℤ) :
    (5:ℤ) • p = n • R → 5 ∣ n := Reduce.detects p n

variable (c : Chart (Ω ℚ))

def recipe : Setup F1 where
  c := c
  p := R
  s := Point.S
  free := prior_free
  detect := prior_detect
  stable := prior_stable
  test := Point.test
  places := all_places

lemma first : Coord shape (F1.extend ℚ (Ω ℚ) R) 13 33 := by
  let j := IsScalarTower.toAlgHom ℚ ℚ (Ω ℚ)
  have h (K : Type) [Field K] [CharZero K] : (Point.V K).Equation 13 33 :=
    Point.eq_iff.mpr (by norm_num)
  have : F1.extend ℚ (Ω ℚ) R = Point.pt 13 33 (h _) :=
    Point.map_pt j (h := h ℚ) (map_ofNat _ _) (map_ofNat _ _)
  rw [this]; exact coord_pt _

lemma second (r) : ∃ y, let t := c.emb (rot r fieldData.b)
    Coord shape (Point.S.S c r) (4*t*(t+2)) y := by
  have : c.emb (rot r fieldData.b) = Point.t c r :=
    congrArg c.emb ((orbit.push r 0).trans (by simp))
  simp only [this]
  rw [show 4*_ * _ = -4*Point.a (Point.t c r) by unfold Point.a; ring]
  rw [Point.S_eq]
  exact ⟨_, coord_pt _⟩

def exhibit : Coding shape kernel where
  P := F1.extend ℚ (Ω ℚ) R
  i := c.emb
  u := c.u
  S := Point.S.S c
  P_eq := first
  sq := c.sq
  S_eq := second c
  rotates g a h r := by
    have e := c.idx_eq c (onQ g) (a := a) (fun x => (h x).symm)
    have k := congrFun (Point.S.natural c c (onQ g)) (r+a)
    rw [Chart.act_apply,e,add_sub_cancel_right,ite_apply] at k
    exact k
  z := (Bridge.erase _).comp (recipe c).z
  formula g a h b r := by
    let d := recipe c
    change d.layout (d.z b g) r = _
    rw [d.layout_z,write_apply,quintic_apply,d.c.idx_eq _ _ (a := a) (fun x => (h x).symm)]
    rfl
  locally C b := Bridge.locally (A F1).toGS C _ ((recipe c).mem_sha b)
  boundary b := (Bridge.boundary (A F1).toGS ((recipe c).z b)).trans ((recipe c).cls_zero b)

lemma optimal : BSDSpec.Quintic.Optimal (exhibit c) where
  split b :=
    (split_iff _ ((recipe c).z b) _).mpr ((recipe c).solution_split b)
  degree := Setup.degree
  period b n := by
    let G := (A F1).toGS
    change Bridge.Boundary G (n • Bridge.erase G ((recipe c).z b)) ↔ _
    rw [←map_nsmul,Bridge.boundary,map_nsmul]
    exact (recipe c).period b n
  index b L _ _ h :=
    (recipe c).index b L ((split_iff _ ((recipe c).z b) _).mp h)

/-- Eighty classes, before the BSD formula. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.prior : BSDSpec.Quintic.Prior :=
  ⟨H,{}, inferInstance,fieldData, F1.spec,(A F1).spec,shape,kernel,
    F1.spec_isAV,(A F1).spec_isAV, _, optimal Classical.ofNonempty⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
