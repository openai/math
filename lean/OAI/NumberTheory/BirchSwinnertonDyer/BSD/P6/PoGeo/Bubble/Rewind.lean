module

public import OAI.NumberTheory.BirchSwinnertonDyer.TransportCore
public import Mathlib.Topology.Covering.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Tube
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Basic

/-!
# Rewinding time

We call a family `p : X → ℂ` *rewindable* near zero if,
on a neighborhood of the central fiber, points can be continuously
moved to arbitrary small parameter values (critical: also zero),
with move to the same parameter equal to identity. No requirements
on composition of moves. Think submersion, local isotopy,
or a tube covering central fiber.

Key construction (applied to Betti cohomology later):
let `x` depend on parameter in a space Y, with `p(x)=q^m`,
`q:Y→ℂ`. Near {q=0} but restricting to its complement,
the family `x` factors up to homotopy (in p ≠ 0)
through the base Y times the circle, with circle
direction taken to the m-th power. Indeed rewrite `p(x)`
as radius times direction to m-th power, homotope radius
to some positive function also defined at q=0.

Thus given a mod-m cohomology class on p ≠ 0,
pullback via `x` extends across {q=0} on all Y.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open _root_.Topology Topology

namespace BSD.P6.PoGeo.Bubble

variable {X : Type} [TopologicalSpace X]

structure Rewind (p : X → ℂ) where
  near : Set X
  isOpen_near : IsOpen near
  mem_near (x : X) : p x = 0 → x ∈ near
  radius : near → ℝ
  continuous_radius : Continuous radius
  lt_radius (x : near) : ‖p x‖ < radius x
  go : {w : near × ℂ // ‖w.2‖ < radius w.1} → X
  continuous_go : Continuous go
  over (w) : p (go w) = w.1.2
  diag (w) : w.1.2 = p w.1.1 → go w = w.1.1

variable {p : X → ℂ}

/-- A tube covering the center supplies a rewind. -/
def Tube.rewind {A : Type} [TopologicalSpace A] (T : Tube p A) (h : T.Covers) :
    Rewind p :=
  let e := T.isOpenEmbedding.isEmbedding.toHomeomorph
  { near := range T.τ
    isOpen_near := T.isOpenEmbedding.isOpen_range
    mem_near := by
      intro x hx
      obtain ⟨a, rfl⟩ := h x hx
      exact mem_range_self _
    radius := fun x ↦ T.radius (e.symm x).1.1
    continuous_radius := by fun_prop
    lt_radius := by
      intro x
      obtain ⟨w, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply]
      change ‖p (T.τ w)‖ < _
      rw [T.over]
      exact w.2
    go := fun w ↦ T.τ ⟨((e.symm w.1.1).1.1, w.1.2), w.2⟩
    continuous_go := by fun_prop
    over := fun _ ↦ T.over _
    diag := by
      intro w hw
      let x := w.1.1
      have he : T.τ (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
      apply Eq.trans ?_ he
      apply congrArg T.τ
      exact Subtype.ext (Prod.ext rfl (hw.trans <| (congrArg p he).symm.trans (T.over _))) }

namespace Rewind

variable (r : Rewind p)

attribute [fun_prop] continuous_radius continuous_go

lemma radius_pos (x : r.near) : 0 < r.radius x :=
  (norm_nonneg _).trans_lt (r.lt_radius x)

def turn : r.near × Circle → {x : X // p x ≠ 0} :=
  fun w ↦
    let x := w.1
    let θ := w.2
    let h := half_pos (r.radius_pos x)
    let z := Complex.ofReal (r.radius x / 2) * θ
    let hn : ‖z‖ = r.radius x / 2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    ⟨r.go ⟨(x, z), hn.trans_lt <| half_lt_self (r.radius_pos x)⟩,
     (r.over _).trans_ne (norm_pos_iff.mp (hn.symm ▸ h))⟩

@[fun_prop]
lemma continuous_turn : Continuous r.turn := by
  unfold turn
  dsimp only
  have : Continuous (fun θ : Circle ↦ (θ : ℂ)) := continuous_subtype_val
  fun_prop

variable {Y : Type} [TopologicalSpace Y]

lemma rotate
    {x : Y → r.near} (hx : Continuous x) (hp : Continuous p)
    (hpx : ∀ y, p (x y) ≠ 0)
    {θ : Y → Circle} (hθ : Continuous θ)
    (h : ∀ y, Complex.ofReal ‖p (x y)‖ * θ y = p (x y)) :
    ContinuousMap.Homotopic
      ⟨fun y ↦ ⟨x y, hpx y⟩, by fun_prop⟩
      ⟨fun y ↦ r.turn (x y, θ y), by fun_prop⟩ := by
  let d (w : unitInterval × Y) :=
    ‖p (x w.2)‖ + (w.1 : ℝ) * (r.radius (x w.2)/2 - ‖p (x w.2)‖)
  have hd w : d w ∈ Ioo 0 (r.radius (x w.2)) := by
    have hp := r.radius_pos (x w.2)
    exact (convex_Ioo ..).add_smul_sub_mem
      ⟨norm_pos_iff.mpr (hpx _), r.lt_radius _⟩ ⟨half_pos hp, half_lt_self hp⟩ w.1.2
  let z (w : unitInterval × Y) := Complex.ofReal (d w) * θ w.2
  have hn w : ‖z w‖ = d w := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hd w).1]
  refine ⟨{ toFun := fun w ↦
              ⟨r.go ⟨(x w.2, z w), (hn w).trans_lt (hd w).2⟩, ?_⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · rw [r.over]
    exact norm_pos_iff.mp ((hn w).symm ▸ (hd w).1)
  · have : Continuous (fun θ : Circle ↦ (θ : ℂ)) := continuous_subtype_val
    fun_prop
  · intro y
    apply Subtype.ext
    exact r.diag _ (by simp [z, d, h])
  · intro y
    apply Subtype.ext
    exact congrArg r.go (Subtype.ext <| Prod.ext rfl (by simp [z, d]))

lemma rotate_pow
    {x : Y → r.near} (hx : Continuous x) (hp : Continuous p)
    (hpx : ∀ y, p (x y) ≠ 0)
    (m : ℕ) {q : Y → ℂ} (hq : Continuous q) (hq' : ∀ y, q y ≠ 0)
    (h : ∀ y, p (x y) = (q y)^m) :
    ∃ (θ : Y → Circle) (_ : Continuous θ),
      ContinuousMap.Homotopic
        ⟨fun y ↦ ⟨x y, hpx y⟩, by fun_prop⟩
        ⟨fun y ↦ r.turn (x y, (θ y)^m), by fun_prop⟩ := by
  have hn y : Complex.ofReal ‖q y‖ ≠ 0 := by simp [hq']
  let θ : Y → Circle := fun y ↦ ⟨q y / Complex.ofReal ‖q y‖, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self]
    exact norm_ne_zero_iff.mpr (hq' _)⟩
  have hθ : Continuous θ :=
    Continuous.subtype_mk (hq.div (by fun_prop) hn) _
  refine ⟨θ, hθ, r.rotate hx hp hpx (show Continuous (fun y ↦ θ y ^ m) from hθ.pow m) ?_⟩
  intro y
  rw [h, norm_pow, Circle.coe_pow, Complex.ofReal_pow, ← mul_pow]
  congr 1
  exact mul_div_cancel₀ _ (hn _)

open BSD.Plate

/-- A covering over a neighborhood of zero is rewindable. -/
lemma of_cover {S : Set ℂ} (hS : S ∈ 𝓝 0)
    {ν : X → S} (h : IsCoveringMap ν) :
    Nonempty (Rewind (fun x ↦ (ν x : ℂ))) := by
  obtain ⟨_, U, h0, hU, _, e, he⟩ := h ⟨0, mem_of_mem_nhds hS⟩
  have H := hU.mem_nhds h0
  rw [nhds_subtype_eq_comap] at H
  obtain ⟨V, hV, H⟩ := H
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hV)
  let u (z : ℂ) (hz : ‖z‖ < r) : U :=
    ⟨⟨z, (hr' (mem_ball_zero_iff.mpr hz)).1⟩,
      H (show _ ∈ Subtype.val ⁻¹' V from (hr' (mem_ball_zero_iff.mpr hz)).2)⟩
  let near := {x | ‖(ν x : ℂ)‖ < r}
  let embed (x : near) : ν ⁻¹' U := ⟨x, (u _ x.2).2⟩
  refine ⟨{
    near
    isOpen_near := isOpen_lt (continuous_subtype_val.comp h.continuous).norm continuous_const
    mem_near := fun x hx ↦ show ‖(ν x : ℂ)‖ < r from by rwa [hx, norm_zero]
    radius := fun _ ↦ r
    continuous_radius := continuous_const
    lt_radius := fun x ↦ x.2
    go := fun w ↦ e.symm (u _ w.2, (e (embed w.1.1)).2)
    continuous_go := ?_
    over := ?_
    diag := ?_ }⟩
  · fun_prop
  · intro w
    rw [← he, e.apply_symm_apply]
  · intro w hw
    have hfst : u _ w.2 = (e (embed w.1.1)).1 :=
      Subtype.ext <| (Subtype.ext hw).trans (he _).symm
    rw [hfst, Prod.mk.eta, e.symm_apply_apply]

variable {F : Type} [TopologicalSpace F]
  {a : F → X} {b : F → Y} {q z : Y → ℂ}

private lemma lt_root_iff {v : ℂ} {R : ℝ} (hR : 0 < R)
    {n : ℕ} (hn : 0 < n) :
    ‖v‖ < R ^ (n : ℝ)⁻¹ ↔ ‖v ^ n‖ < R := by
  rw [Real.lt_rpow_inv_iff_of_pos (norm_nonneg _) hR.le (Nat.cast_pos.mpr hn),
      Real.rpow_natCast, norm_pow]

/-- Rewind a pullback. The new base has a coordinate `q` (root parameter),
given by a power relation with the original plane coordinate. -/
lemma of_pullback_pow (r : Rewind p) (s : Rewind q)
    (h : TopPB a b p z)
    (n : ℕ) (hn : 0 < n) (hz : ∀ y, z y = q y ^ n) :
    Nonempty (Rewind (q ∘ b)) := by
  let near := a ⁻¹' r.near ∩ b ⁻¹' s.near
  let x (f : near) : r.near := ⟨a f, f.2.1⟩
  let y (f : near) : s.near := ⟨b f, f.2.2⟩
  let radius (f : near) := min (r.radius (x f) ^ (n : ℝ)⁻¹) (s.radius (y f))
  have hx : Continuous x := (h.continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hy : Continuous y := (h.continuous_snd.comp continuous_subtype_val).subtype_mk _
  let W := {w : near × ℂ // ‖w.2‖ < radius w.1}
  let X' (w : W) := r.go ⟨(x w.1.1, w.1.2^n),
    (lt_root_iff (r.radius_pos _) hn).mp (lt_min_iff.mp w.2).1⟩
  let Y' (w : W) := s.go ⟨(y w.1.1, w.1.2), (lt_min_iff.mp w.2).2⟩
  have eq (w : W) : p (X' w) = z (Y' w) := by
    rw [hz, r.over, s.over]
  refine ⟨{
    near
    isOpen_near := (r.isOpen_near.preimage h.continuous_fst).inter
      (s.isOpen_near.preimage h.continuous_snd)
    mem_near := fun f hf ↦ ⟨r.mem_near _ ?_, s.mem_near _ hf⟩
    radius
    continuous_radius := ?_
    lt_radius := ?_
    go := fun w ↦ h.lift _ _ (eq w)
    continuous_go := h.continuous_lift (by fun_prop) (by fun_prop) eq
    over := ?_
    diag := ?_ }⟩
  · change q (b f) = 0 at hf
    rw [h.w, hz, hf, zero_pow hn.ne']
  · exact ((r.continuous_radius.comp hx).rpow_const (fun _ ↦
      Or.inl (r.radius_pos _).ne')).min (s.continuous_radius.comp hy)
  · intro f
    refine lt_min ((lt_root_iff (r.radius_pos _) hn).mpr ?_) (s.lt_radius (y f))
    rw [Function.comp_apply, ← hz, ← h.w]
    exact r.lt_radius (x f)
  · intro w
    rw [Function.comp_apply, h.lift_snd]
    exact s.over _
  · intro w hw
    apply h.ext
    · rw [h.lift_fst]
      refine r.diag _ ?_
      change w.1.2 ^ n = p (a _)
      rw [h.w, hz, hw, Function.comp_apply]
    · rw [h.lift_snd]
      exact s.diag _ hw

end Rewind
end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer
