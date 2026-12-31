module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fleet
public import OAI.Geometry.Langlands.TileTransfer.Approach
public import OAI.NumberTheory.Langlands.LandingLow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.BoundPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Local transfer along a fleet

The input room is that of the untwisted row crop (completed, total
units). The target is actual lattices in the final arithmetic.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {R S : Arith}
    {p : Passage U (fun _ => R) S} [Ambient R] [LMS.CompletionTheory.{0}]
    {v : R.Place} {w : S.Place}
    {A : I → Row R.B} {u : ∀ i, (A i).bdl.Cut}

namespace Fleet

open Geometry.Langlands

variable (F : Fleet p u) (br : PlaceBridge p (fun _ => v) w)

def unroll (i) (x : v.Total (F.c i).row) : v.system (F.c i).out :=
  v.system.mul x.val 0

def slides (x : ∀ i, v.Total (F.c i).row) (y : w.Lat F.Y) : Prop :=
  ∃ z : ∀ i, v.Lat (F.c i).out.bdl,
    (∀ i, (z i).pt = F.unroll i (x i)) ∧ br.BoundPair F.q z y

section
variable (i : I) (x y : v.Total (F.c i).row)

section
omit [Ambient R]

lemma unroll_sup : F.unroll i (x ⊔ y) = F.unroll i x ⊔ F.unroll i y :=
  v.system.mul_sup_left x.val y.val _

lemma unroll_inf : F.unroll i (x ⊓ y) = F.unroll i x ⊓ F.unroll i y :=
  v.system.mul_inf_left x.val y.val _

lemma unroll_shift (t) : F.unroll i (shift x t) = shift (F.unroll i x) t :=
  v.system.shift_mul x.val _ t

lemma unroll_zero : F.unroll (v := v) i 0 = 0 := v.system.mul_zero_zero ..

lemma unroll_scalar (t) : F.unroll (v := v) i (shift 0 t) = shift 0 t := by
  rw [unroll_shift, unroll_zero]

lemma unroll_mono : Monotone (F.unroll (v := v) i) :=
  fun {_ _} h => v.system.mul_mono h le_rfl

end

lemma unroll_grow {a b} (hab : a ≤ b)
    (hx : x ∈ Set.Icc (shift 0 a) (shift 0 b)) :
    ∃ z, (v.grow a b (F.c i).out.bdl z).pt = F.unroll i x := by
  let l := v.scalarLat (F.c i).out.bdl
  have hp : F.unroll i x ∈ Set.Icc (l a).pt (l b).pt := by
    unfold l
    rw [Place.Lat.pt_scalarLat, Place.Lat.pt_scalarLat]
    exact ⟨(F.unroll_scalar ..).ge.trans (F.unroll_mono i hx.1),
      (F.unroll_mono i hx.2).trans (F.unroll_scalar ..).le⟩
  obtain ⟨z,hz,he⟩ := (Place.image_pt_Icc ..).ge hp
  have hz' : z ∈ Set.Icc (l (min a b)) (l b) := by rw [min_eq_left hab]; exact hz
  obtain ⟨u,hu⟩ := (v.growEquiv a b _).surjective ⟨z,hz'⟩
  exact ⟨_, (congrArg Place.Lat.pt (congrArg Subtype.val hu)).trans he⟩

omit [LMS.CompletionTheory] in
lemma out_dim :
    (F.c i).out.dim = (F.c i).repeatHom.scale * (F.c i).row.dim := by
  rw [Sieve.repeatScale, mul_comm, Crop.out, Row.dim_mul]
  rfl

lemma unroll_rank (z : v.Lat (F.c i).out.bdl) (h : z.pt = F.unroll i x) :
    rk z = (F.c i).repeatHom.scale * rk x := by
  rw [← (eq_div_iff (F.c i).out.dim_pos.ne').mp z.rank_pt, h, unroll, v.system.rk_mul,
    v.system.rk_zero, Weight.rk_def, F.out_dim]
  change _ = _ * ((F.c i).row.dim * _)
  ring
end

variable [GoodModelAPI]

def bearing : TileTransfer U (fun i => (0 : v.Total (F.c i).row))
    (fun i => (F.c i).repeatHom.scale) (0 : w.Lat F.Y) where
  rel := F.slides br
  nonneg := .of_forall fun i => (F.c i).repeatHom.scale_nonneg
  total x a b h := by
    choose z hz using fun i => F.unroll_grow i (x i) (min_le_right a b)
      ⟨(shift_mono_right _ (min_le_left ..)).trans (h i).1, (h i).2⟩
    exact ⟨_,_,hz,.grow _ _ z⟩
  origin := ⟨fun _ => 0, fun i => by rw [Place.Lat.pt_zero, F.unroll_zero], .zero⟩
  move := by
    rintro x y ⟨z,hz,h⟩ t
    exact ⟨_, fun i => by rw [Place.Lat.pt_shift, hz, unroll_shift], h.shift t⟩
  sup := by
    rintro x y s t ⟨z,hz,h⟩ ⟨u,hu,k⟩
    exact ⟨_, fun i => by rw [Place.Lat.pt_sup, hz, hu, Pi.sup_apply, unroll_sup], h.sup k⟩
  inf := by
    rintro x y s t ⟨z,hz,h⟩ ⟨u,hu,k⟩
    exact ⟨_, fun i => by rw [Place.Lat.pt_inf, hz, hu, Pi.inf_apply, unroll_inf], h.inf k⟩
  rank := by
    rintro x y ⟨z,hz,h⟩
    exact h.latPair.tendsto_rk.congr fun i => F.unroll_rank _ _ _ (hz i)

abbrev land := (F.bearing br).endgame

theorem settles (hy : 0 < F.Y.rank) {a b : ℝ} (hab : a ≤ b)
    {x : ∀ i, v.Total (F.c i).row}
    (hd : Tendsto (fun i => √((F.c i).repeatHom.scale) *
        dist (x i ⊓ shift 0 b) (BT.pan 0 (x i) a b)) U.f (𝓝 0)) :
    Settles br F.q a b (fun i => F.unroll i (x i) ⊓ shift 0 b) ((F.land br).look x a b) := by
  let p₁ i := F.unroll i (x i) ⊓ shift 0 b
  let p₂ i := p₁ i ⊔ shift 0 a
  let q₁ i := x i ⊓ shift 0 b
  let q₂ i := BT.pan 0 (x i) a b
  have h₁ i : p₁ i = F.unroll i (q₁ i) := by
    unfold p₁ q₁
    rw [F.unroll_inf, F.unroll_scalar]
  have h₂ i : p₂ i = F.unroll i (q₂ i) := by
    unfold p₂ q₂ BT.pan
    rw [h₁, F.unroll_sup, F.unroll_scalar]
  constructor
  · have h := hd.div F.q.tendsto_rank.sqrt (Real.sqrt_pos.mpr hy).ne'
    rw [zero_div] at h
    refine h.congr fun i => ?_
    change _ = dist (p₁ i) (p₂ i)
    apply (div_eq_iff (Real.sqrt_pos.mpr (F.c i).out.dim_pos).ne').mpr
    rw [F.out_dim, Real.sqrt_mul (F.c i).repeatHom.scale_nonneg, h₁, h₂,
      unroll, unroll, LMS.dist_mul_left]
    dsimp only
    rw [Weight.dist_eq]
    rw [← mul_assoc, mul_comm]
    rfl
  · have hx i := BT.pan_mem 0 (x i) hab
    choose z hz using fun i => F.unroll_grow i (q₂ i) hab (hx i)
    exact ⟨z, fun i => (hz i).trans (h₂ i).symm,
      (F.bearing br).unique ⟨_,hz,.grow _ _ z⟩ ((F.bearing br).rel_end hx)⟩

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
