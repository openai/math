module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Coil

/-!
# Bounds along the twist trains

Uniform coefficient control in the ladder frame.
Ash on the walk is at most linear by caps.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open _root_.Matrix
open scoped Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

lemma Screen.volume (T : Screen B S) :
    ∃ D, 0 ≤ D ∧ ∀ z, ‖T.audio z‖ ≤ Real.exp (-z.1.toAdd/2)*D := by
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn T.music.continuous_U.continuousOn
  refine ⟨max C 0,le_max_right ..,fun z => ?_⟩
  rw [Screen.audio,Age.rt,←Real.exp_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ←neg_div]
  exact mul_le_mul_of_nonneg_left ((b _ trivial).trans (le_max_left ..)) (Real.exp_pos _).le

namespace Rotor
variable (R : Rotor T)

abbrev frame (k N : ℝ) := Ladder.frame (Entries n) R.t (k*N)

structure Charged (k δ N C : ℝ) : Prop where
  clip {ξ : ℝ} {z : T.music.Time} :
    N ≤ ξ → ξ ≤ k*N → |z.1.toAdd + ξ| ≤ Real.exp (-δ*N) →
      ‖whisk (R.frame k N) (ξ/2) (Ladder.mainA (R.cpx ξ z))‖ ≤ C ∧
      ‖whisk (R.frame k N) (ξ/2) (Ladder.mainB (R.cpx ξ z) (T.audio z⁻¹))‖ ≤ C

lemma charge {k δ : ℝ} (hδ : 0 < δ) (many : k/2 ≤ δ*R.t) :
    ∃ C, ∀ᶠ N in atTop, R.Charged k δ N C := by
  obtain ⟨D,d,b⟩ := T.volume
  obtain ⟨C,-,e⟩ := Ladder.whisk_bound (Entries n) R.t (Nat.cast_nonneg B.d) hδ many d
  refine ⟨C,e.mono fun _ h => ⟨fun {_ z} lo hi r =>
    h lo hi r (by simpa using b z⁻¹)⟩⟩

end Rotor

namespace Sky

open Probability.Langlands

variable (Y : Sky T) (o : Bool)

abbrev stride (N : ℝ) := (Y.G o).walk N

def loadBound :=
  let x := Y.g.o T.nil
  let C := max (bound n m) 0
  2*(C*(C+dist (Y.heat.warm T.nil x 1) x))

namespace Ignited
variable {Y} (h : Y.Ignited)
include h

lemma load {N} (hn : 1 ≤ N) {j : ℕ} (hj : (j:ℝ) ≤ N^3) :
    Y.stride o N j ∈ (Y.g.d T.nil).dom ∧
      Y.ash (Y.stride o N j) ≤ Y.loadBound * N := by
  let x := Y.g.o T.nil
  let y := Y.stride o N j
  let C := max (bound n m) 0
  let D := dist (Y.heat.warm T.nil x 1) x
  have c : 0 ≤ C := le_max_right ..
  have n0 : 0 < N := by linarith
  have s : y ∈ (Y.g.d T.nil).dom ∧ 0 ≤ (Y.g.d T.nil).h y ∧ 0 ≤ (Y.g.d T.nil).v y := by
    have p := (h.cap o).walk_pos n0 j
    cases o
    · exact p
    · exact ⟨⟨p.1.2,p.1.1⟩,p.2.2,p.2.1⟩
  have d : dist y x ≤ C*N :=
    ((h.cap o).walk_dist c (le_max_left ..) n0 j).trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
        (hj.trans (le_of_eq (by ring)))) c)
  have d' : dist (Y.heat.warm T.nil y 1) x ≤ (C+D)*N := by
    rw [add_mul]
    exact (dist_triangle ..).trans (add_le_add
      (((h.hot.iso _ zero_le_one).dist_eq y x).le.trans d)
      (le_mul_of_one_le_right dist_nonneg hn))
  have b (i) (e : y ∈ (side (Y.g.d T.nil) i).dom)
      (p : 0 ≤ side (Y.g.d T.nil) i y) :
      Y.cinder i y ≤ C*((C+D)*N) :=
    (sub_le_self _ p).trans ((h.crown.capped.upper _ i
      (h.hot.raises _ _ zero_le_one _ e).1).trans
      (mul_le_mul (le_max_left ..) d' dist_nonneg c))
  exact ⟨s.1,(add_le_add (b false s.1.1 s.2.1) (b true s.1.2 s.2.2)).trans
    (le_of_eq (show _ = 2*(C*(C+D))*N by ring))⟩

end Ignited
variable (R : Rotor T)

abbrev bay := Join.plain (T.bedPart o) (R.rungs o)

abbrev runner (k N : ℝ) :=
  Ladder.rail (Y.G o) (T.bedPart o) (R.rungs o).stack (k*N)

abbrev testRate (k N : ℝ) (x : Y.g.X T.nil) (t : ℝ) :=
  (Y.finial R o).inflate x (Cov.scale t (R.frame k N • 1))

namespace Ignited
variable [Hearing] [Compression] {Y} (h : Y.Ignited)
include h

abbrev rail := h.railPane o (bay o R)

abbrev rungStop (k N : ℝ) := stop (h.rail o R) N (Y.runner o R k N)

lemma rung_stop (k N j t) :
    h.rungStop o R k N j t =
      Y.testRate o R k N (Y.stride o N j) t := by
  change (Y.finial R o).inflate _ (Cov.scale t (R.frame k N • 1))⁻¹⁻¹ = _
  rw [inv_inv]

omit [Hearing] [Compression] in
lemma all_mass : (Y.G o).mass (R.allR o) = R.t+1 := by
  obtain ⟨w⟩ := h.front_spot
  exact ((h.roof o w).valid.gran _).symm.trans (R.all_grain o)

variable {o R} {r : Ribbon T.music} {v : Y.stage.FaceSpot (some r)}

lemma bill {k δ N C} (cost : R.Charged k δ N C) (hn : 1 ≤ N)
    {ξ} (lo : N ≤ ξ) (hi : ξ ≤ k*N)
    {z} (hz : Y.stage.Near r v z)
    (bz : |z.1.toAdd + ξ| ≤ Real.exp (-δ*N))
    {j : ℕ} (hj : (j:ℝ) ≤ N^3)
    {i : ℕ} {t} (far : 5*i + 1 ≤ t+ξ/2)
    {s} (hs : 0 < s) :
    let g := Y.reflected o v (R.sputter o ξ) s
    let a := h.rungStop o R k N j
    stakeW Y.C i * (g (a (t+1))/s - g (a t)/s + (Y.G o).mass (R.allR o)) ≤
      rateCard C * Y.loadBound * N := by
  obtain ⟨hx,b⟩ := h.load o hn hj
  obtain ⟨e,f⟩ := cost.clip lo hi bz
  rw [←add_sub_cancel_left t (ξ/2)] at e f
  dsimp only
  rw [Y.reel_score,h.rung_stop,h.rung_stop,mul_assoc (rateCard _)]
  exact (h.secant hx ((h.finial R o).openAir v _) (h.reel R o ξ v hz)
    _ e f far hs).trans (mul_le_mul_of_nonneg_left b (rateCard_pos C).le)

variable (o R)

omit [Hearing] [Compression] in
lemma reel_lip (v : Y.stage.FaceSpot (some r)) (ξ) {s} (hs : 0 < s) (x y) :
    let g := Y.reflected o v (R.sputter o ξ) s
    (g x/s - g y/s)^2 ≤ (Y.G o).mass (R.allR o) * dist x y ^ 2 := by
  have k := (h.roof o v).valid
  have e := pow_le_pow_left₀ (abs_nonneg _)
    (k.lip (k.blastDose (Y.reelTag R o ξ v) hs.le) x y) 2
  have p : 0 ≤ Y.g.mass (R.allR o) := by
    rw [show Y.g.mass _ = _ from h.all_mass o R]
    positivity
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at e
  dsimp only
  rw [Y.reel_score, ← sub_div,div_pow,div_le_iff₀ (by positivity)]
  exact e.trans (le_of_eq (by change _ = Y.g.mass _ * _ * _; ring))

abbrev strip (C : ℝ) (c : 0 < C) :=
  (h.rail o R).strip (h.balcony o).ok.left ((h.cap o).reserve _) C c

abbrev ramp {C : ℝ} (c : 0 < C) : Y.Stage o (h.strip o R C c).D :=
  h.stage o (R.allR o)

lemma color {k δ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ) (many : k/2 ≤ δ*R.t) :
    Y.Colored o (h.ports o) k δ := by
  obtain ⟨C,race⟩ := R.charge hδ many
  obtain ⟨L,c,p⟩ := (h.balcony o).ladder _ (h.rail o R) (h.cap o) k
  have m : 0 < (Y.G o).mass (R.allR o) := by rw [h.all_mass]; positivity
  refine ⟨⟨_,h.litFull o⟩,h.strip o R L c,h.ramp o R c,?_⟩
  filter_upwards [p,race,eventually_ge_atTop 1,
    compare_stop (C := rateCard C * Y.loadBound) (h.rail o R) m h.cpos hk zero_le_one]
    with N trains cost hn run
  obtain ⟨tr,eq⟩ := trains
  refine ⟨tr,?_⟩
  intro ξ lo hi
  have mask : (R.sputter o ξ).Masked o true ((Y.G o).mass (R.allR o)) := by
    rw [h.all_mass]; exact R.sputter_masked ..
  refine ⟨_,mask,?_⟩
  intro w z hz bz j j' _ hj t t' _ _ ht _ u hu fee
  obtain ⟨r,v,E⟩ := h.aim hz
  apply h.declareLow _ E hu (.inr (.inr ⟨true,mask,fee⟩))
  have hs := mul_pos (lt_min zero_lt_one (Age.u_pos z)) hu
  have e := run (Y.runner o R k N) (J := fun x => Y.reflected o v (R.sputter o ξ) _ x / _)
    lo hi (h.reel_lip o R v ξ hs)
    (fun _ hj _ _ _ far => h.bill cost hn lo hi E.near bz hj far hs) j j' t t' hj ht
  rw [← sub_div,le_div_iff₀' hs] at e
  dsimp only
  erw [eq]
  exact e

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
