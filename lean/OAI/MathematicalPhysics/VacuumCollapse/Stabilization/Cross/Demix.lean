module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Sings
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Local
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Interaction table on signed waves

Design the amplitude system for a mixed slot coefficient. It accounts
for all assignments of the signs through the partitions, reassembles
exactly to the physical-space expression on the crossing ball, and is
bounded up to subpower losses there. At the event it compares to the
frozen principal symbol.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Set Filter MeasureTheory
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced SmoothBranching.WJ Stabilization.Branching.WJ Stabilization.Beam Stabilization.Sweep
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "H" => Ten ℂ
local notation "U" => Ground (Ten ℝ)
local notation "X" => V 4

open Metric SmoothBranching.Cc
open Stabilization.Branching.Stab.Laser (cVec)

section
variable {J : Type}

/-- Table between rescaled input jets and output. -/
def scaledTable (r : ℝ) (t : Table (JetIx SymIx) J ℝ) : Table (JetIx SymIx) J ℂ :=
  fun n i => (r ^ 2 / r ^ (jetDegree i)) • cVec (t n i)

/-- Signed coordinates of a rescaled wave jet, carrier removed. -/
def tones (r : ℝ) (s : Lens) (S : Slot) (A : Amps H)
    (ε : Signs) (x : X) : JetIx SymIx → ℂ :=
  coords (scaledJet r (diffJet r (s.ψ S ε) (A ε) x))

/-- Amplitude of the interaction (scaled by two powers of r). The
input slots are represented by their respective amplitude systems;
only those at nonempty proper subsets of S are used. -/
def demix (r : ℝ) (s : Lens) (τ : Board J) (A : Slot → Amps H) (S : Slot) :
    Amps (J → ℂ) :=
  fun ε x => mix (scaledTable r (τ.uncurry x))
    (fun R => tones r s R (A R) (mask R ε) x) S 1

/-! ### Algebra of the signed interaction -/

section
variable {I : Type} [Fintype I]

theorem map_mix_one {K L : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (t : Table I J K) (u : Slot → I → K) (S : Slot) (j : J) :
    f (mix t u S 1 j) =
      mix (fun n i j => f (t n i j)) (fun R k => f (u R k)) S 1 j := by
  rw [map_mix]
  congr 2
  funext n p
  exact map_one f

theorem cast_mix (t : Table I J ℝ) (u : Slot → I → ℝ) (S : Slot) :
    cVec (mix t u S 1) =
      mix (fun n i => cVec (t n i)) (fun R => cVec (u R)) S 1 :=
  funext (map_mix_one Complex.ofRealHom t u S)

theorem star_mix (t : Table I J ℂ) (u : Slot → I → ℂ) (S : Slot) :
    star (mix t u S 1) = mix (star t) (star u) S 1 :=
  funext (map_mix_one (starRingEnd ℂ) t u S)

/-- Each part contributes its own carrier, multiplying to the parent carrier. -/
theorem carrier_mix (t : Table I J ℂ) (u : Slot → I → ℂ)
    (r : ℝ) (s : Lens) (S : Slot) (ε : Signs) (x : X) :
    mix t (fun R => carrier r (s.ψ R (mask R ε)) x • u R) S 1 =
      carrier r (s.ψ S ε) x • mix t u S 1 := by
  funext j
  simp only [mix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p hp =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [s.carrier_parts _ _ (mem_parts.mp hp), mul_left_comm]

end

theorem coords_cast (z : Jet2 G) : coords (jetMap cVec z) = cVec (coords z) := by
  funext ⟨i, j⟩; cases i <;> rfl

theorem coords_star (z : Jet2 H) : coords (star z) = star (coords z) := by
  funext ⟨i, j⟩; cases i <;> rfl

theorem coords_scaled (r : ℝ) (z : Jet2 H) (i) :
    coords (scaledJet r z) i = r ^ (Cc.order i.1) • coords z i := by
  rcases i with ⟨i, j⟩
  cases i
  · exact (by rw [Cc.order, pow_zero, one_smul]; rfl)
  · rw [Cc.order, pow_one]
    rfl
  · rfl

theorem rescale_mix {r : ℝ} (hr : r ≠ 0) (t : Table (JetIx SymIx) J ℝ)
    (u : Slot → Jet2 H) (S : Slot) :
    r ^ 2 • mix (fun n i => cVec (t n i)) (fun R => coords (u R)) S 1 =
      mix (scaledTable r t) (fun R => coords (scaledJet r (u R))) S 1 := by
  funext j
  simp only [mix, Pi.one_apply, one_mul, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun i _ => ?_
  simp only [scaledTable, Pi.smul_apply, coords_scaled, Complex.real_smul,
    Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_pow_eq_pow_sum, jetDegree]
  symm
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ (pow_ne_zero _ hr)]

theorem star_scaledTable (r : ℝ) (t : Table (JetIx SymIx) J ℝ) :
    star (scaledTable r t) = scaledTable r t := by
  funext n i j
  simp only [scaledTable, Pi.star_apply, Pi.smul_apply, star_smul, star_trivial (R := ℝ)]
  rw [show star (cVec (t n i) j) = cVec (t n i) j from Complex.conj_ofReal (t n i j)]

theorem Twins.flip_tones (r : ℝ) (s : Lens) {S : Slot} {A : Amps H}
    (h : Twins S A) {ε : Signs} (he : ε ∈ signs S) (x) :
    tones r s S A (flipOn S ε) x = star (tones r s S A ε x) := by
  rw [tones, h ε he, Lens.flip, diffJet_star, scaledJet_star, coords_star, tones]

theorem demix_twins (r : ℝ) (s : Lens) (τ : Board J) (A : Slot → Amps H)
    (h : ∀ R, Twins R (A R)) (S : Slot) :
    Twins S (demix r s τ A S) := by
  intro ε _
  funext x
  rw [demix, Pi.star_apply, demix, star_mix, star_scaledTable]
  refine mix_congr_input (fun R _ hr => ?_)
  rw [mask_flip hr.1]
  exact (h R).flip_tones r s (mask_mem ..) x

theorem demix_congr (r : ℝ) (s : Lens) (τ : Board J) {A B : Slot → Amps H} {S : Slot}
    (h : ∀ R, R.Nonempty → R ⊂ S → A R = B R) :
    demix r s τ A S = demix r s τ B S := by
  funext ε x
  exact mix_congr_input fun R hr hs => by rw [h R hr hs]

/-- Pointwise reconstruction from the signed expansion of all input jets. -/
theorem demix_exact {r : ℝ} (hr : r ≠ 0) (s : Lens) (τ : Board J)
    (p : Slot → U) (A : Slot → Amps H) (S : Slot) (x : X)
    (h : ∀ R, jetMap cVec (j2 (p R).uncurry x) =
      ∑ ε ∈ signs R, carrier r (s.ψ R ε) x •
        diffJet r (s.ψ R ε) (A R ε) x) :
    r ^ 2 • cVec ((interaction τ p S).uncurry x) =
      synth r s S (demix r s τ A S) x := by
  let d R ε := diffJet r (s.ψ R ε) (A R ε) x
  have he (R) : cVec (coords (j2 (p R).uncurry x)) =
      ∑ ε ∈ signs R, carrier r (s.ψ R ε) x • coords (d R ε) := by
    rw [← coords_cast, h]
    change coordsL _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun ε _ => coords_smul _ _
  rw [interaction_at, cast_mix]
  simp only [he]
  rw [mix_signs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [carrier_mix _ (fun R => coords (d R (mask R ε))), smul_comm, rescale_mix hr]
  rfl

/-! ### Smooth bounds -/

private theorem jet_prod {b : Budget} {ι : Type} {u : Finset ι} {f : Hy (ι → X → ℂ)}
    {x : Hy X} (h : ∀ i ∈ u, AllJetAt b 1 (f i) x) :
    AllJetAt b 1 (fun y => ∏ i ∈ u, f i y) x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact .const (.const _)
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (by ugrow [])

variable [Fintype J]

private theorem jet_mix {b : Budget} {I : Type} [Fintype I] {S : Slot}
    {t : Hy (X → Table I J ℂ)} {v : Hy (Slot → X → I → ℂ)} {x : Hy X}
    (ht : ∀ n, 2 ≤ n → ∀ i, AllJetAt b 1 (fun y => t y n i) x)
    (hv : ∀ R, AllJetAt b 1 (v R) x) :
    AllJetAt b 1 (fun y => mix (t y) (fun R => v R y) S 1) x := by
  refine AllJetAt.pi fun j => ?_
  simp only [mix, Pi.one_apply, one_mul]
  refine .sum fun n hn => .sum fun p _ => .sum fun i _ => ?_
  exact (((ht n (Finset.mem_Icc.mp hn).1 i).apply j).mul
    (jet_prod fun l _ => (hv (p l)).apply (i l))).mono (by ugrow [])

variable [Zoom] [Early] {P : Hy ℝ} {s : Hy Lens} {τ : Hy (Board J)} {x : Hy X}
  {A : Hy (Slot → Amps H)}

omit [Zoom.Early] in
private theorem scaled_bound (h : MildBoard P τ) {n : ℕ} {i : Fin n → JetIx SymIx}
    {a : Hy ℝ} (ha : r ^ 2 / r ^ (jetDegree i) ≲[subp] a) :
    AllJetAt subp a (fun y => scaledTable r (τ.uncurry y) n i) x := by
  have hh := ((((h.mild n).apply i).jet x).map cVec).const_smul ha
  simp only [mul_one] at hh
  exact hh

theorem MildBoard.low (h : MildBoard P τ) {n : ℕ} (hn : 2 ≤ n)
    {i : Fin n → JetIx SymIx} (hi : jetDegree i ≠ 2) :
    AllJetAt subp r (fun y => scaledTable r (τ.uncurry y) n i) x := by
  rcases hi.lt_or_gt with hi | hi
  · have hp : r ^ 2 / r ^ (jetDegree i) ≲[subp] r := by
      interval_cases jetDegree i <;> ugrow [Fixed.small, r_pos]
    exact scaled_bound h hp
  · refine AllJetAt.zero.congr ?_
    filter_upwards [h.high n i hn hi] with _ he
    refine .of_forall fun y => ?_
    change scaledTable r (τ.uncurry y) n i = 0
    have hz : τ.uncurry y n i = 0 := he _ _
    rw [scaledTable, hz, map_zero, smul_zero]

theorem MildBoard.scaled (h : MildBoard P τ) {n : ℕ} (hn : 2 ≤ n) (i) :
    AllJetAt subp 1 (fun y => scaledTable r (τ.uncurry y) n i) x := by
  by_cases hi : jetDegree i = 2
  · have hp : r ^ 2 / r ^ (jetDegree i) ≲[subp] 1 := by simp only [hi]; ugrow []
    exact scaled_bound h hp
  · exact (h.low hn hi).mono Fixed.small.bound

theorem demix_soft (hs : Focused s) (h : MildBoard P τ) (ha : ∀ R, Soft s R (A R))
    (S : Slot) : Soft s S (demix r s τ A S) where
  twins := by
    have ha' : Ev (∀ R, Twins R (A R)) := eventually_all.mpr fun R => (ha R).twins
    exact ha'.mono fun he => demix_twins _ _ _ _ he _
  smooth ε _ _ hx := jet_mix (fun _ hn i => h.scaled hn i) fun R =>
    (scaled_diffJet_bound (hs.smooth _ _ hx)
      ((ha R).smooth (mask R ε) (mask_mem ..) hx)).map coordsL.toContinuousLinearMap

theorem interaction_plays {p : Hy (Slot → U)}
    (hs : Focused s) (h : MildBoard P τ) (hp : ∀ R, Sings P s R (p R) (A R)) (S : Slot) :
    Plays P s S (r ^ 2) (interaction τ p S) (demix r s τ A S) where
  toSoft := demix_soft hs h (fun R => (hp R).toSoft) S
  fast := interaction_fast h (fun R => (hp R).fast) S
  expand := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hj : Ev (∀ R, jetMap cVec (j2 (p R).uncurry x) =
        ∑ ε ∈ signs R, carrier r (s.ψ R ε) x • diffJet r (s.ψ R ε) (A R ε) x) :=
      eventually_all.mpr fun R => (hp R).jet hs hx
    filter_upwards [r_pos, hj] with _ hr hj using demix_exact hr.ne' _ _ _ _ _ _ hj

/-! ### Comparison to the frozen algebra -/

omit [Zoom] [Zoom.Early] in
theorem coords_plane (ξ : X) (v : H) :
    coords (plane (fun i => (ξ i : ℂ)) v) = fourier ξ v := by
  funext ⟨i, j⟩
  cases i <;> simp [plane, fourier, fourierFactor, coords, jetProj]

omit [Zoom.Early] in
theorem Leads.fourier_signal {δ : Hy ℝ} {u v : Hy H} (h : Leads δ u v) {ξ : Hy X}
    (hf : ∀ i, ‖ξ i‖ ≲[subp] 1) : Leads δ (fourier ξ u) (fourier ξ v) := by
  refine .pi fun ⟨k, i⟩ => Leads.mul (Leads.refl ?_) (h.apply i)
  change ‖fourierFactor ξ k‖ ≲[subp] 1
  cases k with
  | val => simp only [fourierFactor]; exact .const _
  | d i => simp only [fourierFactor]; vgrow [hf i]
  | dd i j => simp only [fourierFactor]; vgrow [hf i, hf j]

theorem freq_bound (hs : Focused s) (R : Slot) (i) :
    ‖freq s.ξ R i‖ ≲[subp] 1 := by
  simp only [← Lens.ν_plus]
  refine Budget.Bound.trans ?_ (((hs.smooth R plus center).pd i).val)
  exact .of_ev_eq ((hs.grad R plus).mono fun he => by rw [he, Complex.norm_real])

theorem tones_lead (hs : Focused s) {R : Slot} {B : Hy (Amps H)}
    (h : Soft s R B) {v : Hy H} (hv : Leads r (B plus s.y) v) :
    Leads r (tones r s R B plus s.y) (fourier (freq s.ξ R) v) := by
  have hp := hs.smooth R plus center
  have hb := h.smooth _ (plus_mem _) center
  have he : Leads r (scaledJet r (diffJet r (s.ψ R plus) (B plus) s.y))
      (plane (j1 (s.ψ R plus) s.y).2 (B plus s.y)) :=
    ⟨(scaled_diffJet_bound hp hb).val,
      (plane_jet (.pi fun i => hp.pd i) hb).val,
      by simpa only [mul_one] using (scaled_diffJet_error hp hb).val⟩
  refine ((he.map coordsL.toContinuousLinearMap).congr_right ?_).trans
    (hv.fourier_signal (freq_bound hs R))
  filter_upwards [hs.grad R plus] with _ hg
  have hg' : (j1 (s.ψ R plus) s.y).2 = fun i => (s.ν R plus i : ℂ) := funext hg
  rw [hg', Lens.ν_plus]
  exact coords_plane ..

end

variable [Zoom]

/-- Match the operator and interactions at the event with frozen data. -/
structure Snapshot (s : Hy Lens) (l : Hy (X → WaveCoeff))
    (τ : Hy (Board SymIx)) (u : Hy G) : Prop where
  focused : Focused s
  smooth : SmoothBox s.y 1 l
  law : StrongLaw u s.ξ
  table (n : ℕ) (hn : 2 ≤ n) (i : Fin n → JetIx SymIx) :
    Leads r (scaledTable r (τ.uncurry s.y) n i) (Cc.tick (topTable Reduced.form u) n i)
  symbol (S : Slot) (ε : Signs) :
    Leads r (denom l (s.ψ S ε) s.y)
      (Complex.ofReal (charDen (psym u) (twist ε s.ξ) S))

private theorem Leads.div_scalar {d : Hy ℝ} {δ : Hy ℝ} {x y : Hy H}
    (h : Leads δ (d • x) y) (hd : d ≐[subp] 1) : Leads δ x (d⁻¹ • y) := by
  have hn : Ev (d ≠ 0) := by ugrow [hd]
  have hi : Leads δ d⁻¹ d⁻¹ := .refl (by ugrow [hd])
  exact (hi.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h).congr_left
    (hn.mono fun hn => inv_smul_smul₀ hn x)

namespace Snapshot

variable [Early] {s : Hy Lens} {l : Hy (X → WaveCoeff)}
  {τ : Hy (Board SymIx)} {u : Hy G} (h : Snapshot s l τ u)
  {A : Hy (Slot → Amps H)}
include h

local notation "tab" => topTable Reduced.form u
local notation "den" => charDen (psym u) s.ξ

theorem off {S : Slot} (hS : S.card = 2) (ε : Signs) :
    OffShell s.y l (s.ψ S ε) where
  smooth := h.smooth
  phase := h.focused.smooth S ε
  unit := by vgrow! [h.law.pair ε hS, (h.symbol S ε).error, Fixed.small]

theorem at_slot (ha : ∀ R, Soft s R (A R))
    {S : Slot} {v : Hy (Slot → H)}
    (hv : ∀ R : Slot, R.Nonempty → R ⊂ S → Leads r (A R plus s.y) (v R)) :
    Leads r (demix r s τ A S plus s.y) (src tab s.ξ v S 1) := by
  refine Leads.mix (fun n hn i => h.table n (Finset.mem_Icc.mp hn).1 i) (fun R hr hs => ?_)
  simp only [mask_plus]
  exact tones_lead h.focused (ha R) (hv R hr hs)

theorem answered {S : Slot} {F B : Hy (Amps H)} (hans : Answers s l S F B) :
    Leads r (den S • B plus s.y) (F plus s.y) := by
  have hb := hans.smooth plus (plus_mem _) center
  have hsym : Leads r (den S • B plus s.y) (denom l (s.ψ S plus) s.y • B plus s.y) :=
    ((h.symbol S plus).symm.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
      (Leads.refl hb.val)).congr_left
        (.of_forall (fun {_} => Complex.coe_smul (den S) _))
  have herr := (wave_error (h.smooth center) (h.focused.smooth S plus center) hb).val
  simp only [mul_one] at herr
  have hres := (hans.error plus (plus_mem _) center).small
  refine hsym.trans (Leads.of_error ?_ hsym.right Fixed.small.bound).symm
  refine Budget.Bound.norm_gap_trans ?_ herr
  exact Budget.Bound.norm_gap_symm (by ugrow [hres, Fixed.polynomial, subp_poly])

/-- The positive-sign component at each complementary triple agrees
at leading order with the exact frozen cubic crossing symbol, provided
the pair components answer their interactions. -/
theorem cubic {k : Hy (Fin 4 → H)}
    (ha : ∀ R, Soft s R (A R))
    (pair : ∀ S : Slot, S.card = 2 → Answers s l S (demix r s τ A S) (A S))
    (single : ∀ i : Fin 4, Leads r (A {i} plus s.y) (k i))
    (i : Fin 4) :
    Leads r (demix r s τ A (Finset.univ.erase i) plus s.y) (M u s.ξ k i) := by
  have h₁ (S : Slot) (hS : S.card = 1) : Leads r (A S plus s.y) (amp tab s.ξ den k S) := by
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
    simp only [amp_singleton]
    exact single j
  have h₂ (S : Slot) (hS : S.card = 2) : Leads r (A S plus s.y) (amp tab s.ξ den k S) := by
    simp only [amp_step _ _ _ _ hS.ge]
    exact ((h.answered (pair S hS)).trans
      (h.at_slot ha fun R hr hs => h₁ R (by
        have := Finset.card_lt_card hs
        have := hr.card_pos
        omega))).div_scalar (h.law.pair plus hS)
  refine h.at_slot ha (fun R hr hs => ?_)
  have hl := Finset.card_lt_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hl
  have := hr.card_pos
  rcases show R.card = 1 ∨ R.card = 2 by omega with hc|hc
  exacts [h₁ R hc, h₂ R hc]

end Snapshot

/-! ### Providing the snapshot -/

open Stabilization.Branching.Rig.Probe.Gaussian (Kept)

section
variable {E F : Type} [NormedAddCommGroup E] [ProperSpace E]

omit [Zoom] in
private theorem keep_near {Q : E → Prop} (ho : IsOpen {x | Q x})
    {x y : Hy E} (hy : Kept y Q) (hx : ‖x - y‖ ≺[mac] 1) : Kept x Q := by
  obtain ⟨k, hk, hy⟩ := hy
  let ρ (s : Set E) := Classical.epsilon fun δ => 0 < δ ∧ cthickening δ s ⊆ {x | Q x}
  have hp : Ev (0 < ρ k ∧ cthickening (ρ k) k ⊆ {x | Q x}) :=
    hy.mono fun h => Classical.epsilon_spec
      (p := fun δ => 0 < δ ∧ cthickening δ k ⊆ {x | Q x})
      (h.1.exists_cthickening_subset_open ho (fun x => h.2.2 x))
  have hi : (ρ k)⁻¹ ≲[mac] 1 := (hk.map (fun s => (ρ s)⁻¹)).level_bound
  have hd : Ev (‖x - y‖ ≤ ρ k) := by ugrow [hp.left, hi, hx]
  refine ⟨_, hk.map (fun s => cthickening (ρ s) s), ?_⟩
  filter_upwards [hp, hy, hd] with _ hp hy hd
  rw [← dist_eq_norm] at hd
  exact ⟨hy.1.cthickening, mem_cthickening_of_dist_le _ _ _ _ hy.2.1 hd, fun _ hx => hp.2 hx⟩

variable [Early] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem kept_compare {Q : E → Prop} (ho : IsOpen {x | Q x})
    {f : E → F} (hf : ∀ x, Q x → ContDiffAt ℝ ∞ f x)
    {x y : Hy E} (hy : Kept y Q) (hx : ‖x - y‖ ≲[subp] r) :
    Leads r (f x) (f y) := by
  refine Leads.of_error ?_ (((hy.jet hf).mono_budget mac_subp).val) Fixed.small.bound
  refine (PairAt.of_segment (k := 0) (f := f) ?_ hx).val
  intro z hz
  have hd : Ev (‖z - y‖ ≤ ‖x - y‖) := by
    filter_upwards [hz] with _ hz
    rw [← dist_eq_norm, ← dist_eq_norm, ← mem_closedBall]
    exact (convex_closedBall ..).segment_subset (mem_closedBall.mpr le_rfl)
      (mem_closedBall_self dist_nonneg) hz
  have hzk := keep_near ho hy (x := z) (by ugrow [hd, hx, Fixed.small, mac_subp])
  exact ((hzk.jet hf).mono_budget mac_subp) _

end

variable [Early]

theorem table_compare {v u : Hy G} (hu : Kept u Good) (hv : ‖v - u‖ ≲[subp] r) (n : ℕ) :
    Leads r (topTable Reduced.form v n) (topTable Reduced.form u n) :=
  kept_compare isOpen_good (fun _ h => topTable_cd h n) hu hv

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

variable {P : Hy ℝ} {τ : Hy (Board SymIx)} {z : Hy Cell}

theorem WaveBoard.table (h : WaveBoard P z τ) {x : Hy X} {u : Hy G} (hu : Kept u Good)
    (hx : ‖z.u.uncurry x - u‖ ≲[subp] r) (n : ℕ) (hn : 2 ≤ n) (i) :
    Leads r (scaledTable r (τ.uncurry x) n i) (Cc.tick (topTable Reduced.form u) n i) := by
  by_cases hi : jetDegree i = 2
  · have hv := ((table_compare hu hx n).apply i).map cVec
    refine (hv.congr_right (.of_forall ?_)).congr_left ?_
    · intro
      funext j
      rw [Cc.tick, ite_eq_left hi]
      rfl
    · filter_upwards [h.top n i hn hi, r_pos] with _ he hr
      rw [scaledTable, hi, div_self (pow_pos hr _).ne', one_smul]
      exact congrArg cVec (he _ _).symm
  · have hz : Ev (Cc.tick (topTable Reduced.form u) n i = 0) := by
      refine .of_forall ?_
      intro
      funext j
      exact ite_eq_right hi
    refine Leads.congr_right (y := 0) ?_ (hz.mono Eq.symm)
    exact Leads.of_error (by simp only [sub_zero]; exact (h.low hn hi).val)
      .norm_zero_bound Fixed.small.bound

theorem Focused.compare_symbol {s : Hy Lens} (hs : Focused s)
    {l : Hy (X → WaveCoeff)} {a : Hy (Mat 4 4)} (hl : Leads r (l s.y).a a)
    (S : Slot) (ε : Signs) :
    Leads r (denom l (s.ψ S ε) s.y) (Complex.ofReal (charDen a (twist ε s.ξ) S)) := by
  let ζ : Hy (Fin 4 → ℂ) := (j1 (s.ψ S ε) s.y).2
  have hz (i) : Leads r (ζ i) (ζ i) := .refl (((hs.smooth S ε center).pd i).val)
  have he : Leads r (divisor (l s.y).a ζ) (divisor a ζ) :=
    .sum fun i _ => .sum fun j _ =>
      ((hl.apply i).apply j).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) ((hz i).mul (hz j))
  refine he.congr_right ?_
  filter_upwards [hs.grad S ε] with _ hg
  rw [show ζ = fun i => (s.ν S ε i : ℂ) from funext hg, divisor_real]
  rfl

variable {n : ℕ} {b : Hy BackgroundE} {c : Hy (Choir n)}

theorem Sounding.hall (h : Sounding b P c) (a : Fin n) :
    Ev ((c.lens a).y ∈ Sweep.hall) := by
  filter_upwards [h.active.arranged, h.tube a 0 center] with _ harr hx using harr.hall 0 a hx

theorem Sounding.snapshot (h : Sounding b P c) (a : Fin n) {base : Hy Cell}
    {γ : Hy ℕ} {Δ : Hy (X → Mat 4 4)} (ht : Tune b γ P base z Δ)
    (hw : WaveBoard P z τ) :
    Snapshot (c.lens a) (op γ z).uncurry τ (c.u b a) where
  focused := h.focused a
  smooth := fun _ _ => ht.drift.op.jet _
  law := h.law a
  table := hw.table (h.kept a) (ht.close (h.hall a))
  symbol := by
    have hl : Leads r ((op γ z).uncurry (c.lens a).y) (b.L (c.lens a).y) :=
      ⟨ht.drift.op.bound _, ((h.active.base 0 a).L (h.tube a 0 center)).val,
        (ht.drift.close (h.hall a)).val⟩
    exact (h.focused a).compare_symbol (hl.map (ContinuousLinearMap.fst ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
