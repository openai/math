module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook.Green
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.CorrAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Modeling the hard-coefficient symbols

A construction for V.D11. The actual left change for order 2 and the
corresponding parametrix/characteristic changes are built dyad by dyad.
Compare their principal symbols:

* On the scale of subprincipal errors (one order down), replace the
  various smoothed coefficients by the rough ones, to use the exact
  characteristic identity; crossing the dyadic cutoff is affordable
  since it happens below N².
* On the scale of the principal terms, compare to first-order
  linearizations through *two* derivatives, so we can compute the
  subprincipal terms from composition. Those terms are linear in
  hard inputs with straight-segment silence and thus suitable for
  correction.

`Pattern.live`, `lip`, `shadow`, `echo` are the four main estimates;
use `linked`, `Echo.rustle`, `Echo.cross` to then get the conclusions
required in `Plays`. `LowAPI` is used to apply this with the actual
dyadic smoothing. We also construct soft proxies for the silent inputs.

Then the first application, to the left symbol of the patch
operator. This reduces `CheckAPI` to estimates on the right patterns
(see `Right`, `Right.works`) which will depend on more specifics of
the characteristic symbol and residue.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Micro Ultra Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

local notation "N" => Freq.N

section
open scoped Ultra.Auction
variable [Freq]

variable {E F X : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ## Two-scale phase-space jets -/

def Box (z : Hy (PS 4)) (l : Hy ℝ) (j : ℕ) (c : Hy ℝ) (a : Hy (PS 4 → E)) : Prop :=
  JetAt subpow j c (a ∘ zoom l (brk z.2) z) 0

variable {z : Hy (PS 4)} {l c r : Hy ℝ} {j : ℕ} {m : ℝ}
variable {a b : Hy (PS 4 → E)} {M : Hy (PS 4 → F →L[ℝ] E)}

namespace Box

lemma jet (h : Box z l j c a) :
    JetAt subpow j c (a ∘ zoom l (brk z.2) z) 0 := h

lemma mono (h : Box z l j c a) (he : c ≲ₛ r) : Box z l j r a :=
  h.jet.mono he

lemma congr (h : Box z l j c a) (e : Ev (a =ᶠ[𝓝 z] b)) : Box z l j c b := by
  refine h.jet.congr (e.mono fun e => e.symm.comp_tendsto ?_)
  simpa only [zoom_zero] using (hasFDerivAt_zoom l (brk z.2) z 0).continuousAt.tendsto

lemma val (h : Box z l j c a) : ‖a z‖ ≲ₛ c := by
  simpa only [Function.comp_apply, zoom_zero] using h.jet.val

protected lemma zero : Box z l j c (fun _ => (0:E)) := JetAt.zero

protected lemma add (h : Box z l j c a) (k : Box z l j c b) :
    Box z l j c (fun w => a w + b w) := h.jet.add k.jet

protected lemma sub (h : Box z l j c a) (k : Box z l j c b) :
    Box z l j c (fun w => a w - b w) := h.jet.sub k.jet

lemma map (h : Box z l j c a) (L : E →L[ℝ] F) :
    Box z l j c (fun w => L (a w)) := h.jet.map L

protected lemma smul {s : Hy (PS 4 → ℝ)} (hs : Box z l j c s) (ha : Box z l j r a) :
    Box z l j (c*r) (fun w => s w • a w) := hs.jet.smul ha.jet (.const j)

protected lemma clm {g : Hy (PS 4 → F)} (h : Box z l j c M) (k : Box z l j r g) :
    Box z l j (c*r) (fun w => M w (g w)) := h.jet.clm_apply k.jet (.const j)

private lemma deriv (h : Box z l (j+1) c a) (ha : Ev (Differentiable ℝ a))
    (u : PS 4) {v : Hy (PS 4)} (hv : ‖v‖ ≲ₛ r) (he : Ev (boxScale l (brk z.2) v = u)) :
    Box z l j (r*c) (fun w => fderiv ℝ a w u) := by
  refine (h.jet.fderiv.clm_apply_const hv).congr ?_
  filter_upwards [ha, he] with _ ha he
  exact .of_forall fun w => by
    dsimp only
    rw [((ha _).hasFDerivAt.comp w (hasFDerivAt_zoom ..)).fderiv,
      ContinuousLinearMap.comp_apply, he]
    rfl

protected lemma px (h : Box z l (j+1) c a) (ha : Ev (Differentiable ℝ a))
    (hl : Ev (l ≠ 0)) (i : Fin 4) :
    Box z l j (l⁻¹ * c) (px i a) := by
  refine h.deriv ha _ (v := l⁻¹ • ((Pi.single i 1, 0) : PS 4)) (by vgrow []) ?_
  exact hl.mono fun hl => by
    change (_, _) = _
    simp [smul_inv_smul₀ hl]

protected lemma pξ (h : Box z l (j+1) c a) (ha : Ev (Differentiable ℝ a)) (i : Fin 4) :
    Box z l j ((brk z.2)⁻¹ * c) (pξ i a) := by
  refine h.deriv ha _ (v := (brk z.2)⁻¹ • ((0, Pi.single i 1) : PS 4)) (by vgrow []) ?_
  exact .of_forall (by
    intro
    change (_, _) = _
    simp [smul_inv_smul₀ (brk_pos _).ne'])

end Box

lemma Normal.box (ha : Normal m a) (z : Hy (PS 4)) (hl : l ≲ₛ 1) (j) :
    Box z l j (brk z.2 ^ m) a :=
  ha.zoom_at (z:=z) trivial le_top (.of_forall (zoom_zero ..))
    (by simpa using hl) (by simp only [Real.rpow_one]; exact .rfl)

variable [Tone]

def stride (z : Hy (PS 4)) : Hy ℝ := brk z.2 ^ (-δ)

lemma stride_le (z : Hy (PS 4)) : stride z ≲ₛ 1 := by
  simpa only [Real.rpow_zero] using!
    brk_pow_mono (b := subpow) z.2 (neg_nonpos.mpr zone.nonneg)

abbrev PhasePer (a : PS 4 → E) := ∀ ξ, TPer fun x => a (x, ξ)

/-- Symbols supported above N with full jets controlled at stride λ⁻ᵟ. -/
structure Live (m : ℝ) (c : Hy ℝ) (a : Hy (PS 4 → E)) : Prop where
  per : Ev (PhasePer a)
  off (z : Hy (PS 4)) (hz : ¬Active z) : Ev (a =ᶠ[𝓝 z] 0)
  boxOn (z : Hy (PS 4)) (hz : Active z) (j : ℕ) :
    Box z (stride z) j (c * brk z.2 ^ m) a

namespace Live

lemma congr (h : Live m c a) (e : Ev (a = b)) : Live m c b where
  per := (e.and h.per).mono fun p => p.1 ▸ p.2
  off z hz := (e.and (h.off z hz)).mono fun p => p.1 ▸ p.2
  boxOn z hz j := (h.boxOn z hz j).congr (e.mono fun h => h ▸ .rfl)

lemma box (h : Live m c a) (z : Hy (PS 4)) (j) :
    Box z (stride z) j (c * brk z.2 ^ m) a := by
  by_cases hz : Active z
  · exact h.boxOn z hz j
  · exact Box.zero.congr ((h.off z hz).mono fun he => he.symm)

lemma raise (h : Live 1 c a) : Live 2 (N⁻¹ * c) a :=
  {h with boxOn := fun z hz j => (h.boxOn z hz j).mono (by
    simp only [Real.rpow_one, Real.rpow_two]
    ugrow [hz.beyond, big.1])}

lemma sym (h : Live m c a) (hc : c ≲ₛ 1) : Symb subpow 1 δ m a := by
  refine ⟨fun _ => h.per, fun z _ j _ => ?_⟩
  simp only [symZoom, Real.rpow_one]
  exact ((h.box z j).mono (by ugrow [hc])).jet

lemma burst (h : Live m c a) (hc : c ≲ₛ 1) : Burst a :=
  ⟨⟨m, (h.sym hc).weaken zone.le le_rfl⟩, h.off⟩

lemma fleck (h : Live m c a) (hc : c ≺ₛ 1) : Fleck m a where
  toBurst := h.burst hc.bound
  val z := by ugrow [(h.box z 0).val, hc, brk_pow_pos z.2 m]

lemma normalize (h : Live m c a) :
    Symb subpow 1 δ m (c⁻¹ • a) where
  periodic _ := h.per.mono fun hp ξ y k => congrArg (c⁻¹ • ·) (hp ξ y k)
  jetAt z _ j _ := by
    simp only [symZoom, Real.rpow_one]
    exact ((h.box z j).jet.const_smul (.refl c⁻¹)).mono (by ugrow [])

end Live

lemma Burst.diff (h : Burst a) : Ev (Differentiable ℝ a) := by
  obtain ⟨_, ha⟩ := h.tempers
  exact (ha.cd (j:=1) le_top).mono fun h => h.differentiable (by simp)

lemma Live.cost (h : Live m c a) (hc : c ≲ₛ 1) (i) (z : Hy (PS 4)) :
    ‖pξ i a z‖ ≲ₛ c * brk z.2 ^ (m - 1) := by
  simp only [Real.rpow_sub (brk_pos _), Real.rpow_one]
  ugrow [((h.box z 1).pξ (h.burst hc).diff i).val]

/-! ## Extract voices from first-order approximations -/

structure Reed (S : Score X) (θ : Hy (V 4 → F)) : Prop where
  diff : Ev (Differentiable ℝ θ)
  tiny (x : Hy (V 4)) : ‖θ x‖ ≺ₛ 1
  hear (i : Fin 4) : ∃ L : X →L[ℝ] F, ∀ x : Hy (V 4), ‖pd i θ x - L (S.input x)‖ ≺ₛ 1

/-- Small error from the linearized model, measured through `j`
derivatives on hard scale. -/
structure Echo (θ : Hy (V 4 → F)) (m : ℝ) (M : Hy (PS 4 → F →L[ℝ] E))
    (j : ℕ) (a : Hy (PS 4 → E)) : Prop where
  burst : Burst a
  weight : Burst M
  normal : Normal m M
  near (z : Hy (PS 4)) (hz : Active z) :
    ∃ r : Hy ℝ, r ≺ₛ N⁻¹ * brk z.2 ^ m ∧ Box z N⁻¹ j r (fun w => a w - M w (θ w.1))

namespace Echo
variable {θ : Hy (V 4 → F)} {S : Score X} {fade : Prop}

private lemma diff (h : Echo θ m M j a) (k : Reed S θ) :
    Ev (Differentiable ℝ (fun w => a w - M w (θ w.1))) := by
  filter_upwards [h.burst.diff, h.weight.diff, k.diff] with _ ha hm hd
  exact ha.sub (hm.clm_apply (hd.comp differentiable_fst))

private lemma fd (h : Echo θ m M j a) (k : Reed S θ) (v : PS 4) :
    Ev (∀ z, fderiv ℝ (fun w => a w - M w (θ w.1)) z v =
      fderiv ℝ a z v - (M z (fderiv ℝ θ z.1 v.1) + fderiv ℝ M z v (θ z.1))) := by
  filter_upwards [h.burst.diff, h.weight.diff, k.diff] with _ ha hm hd z
  have d := ((hd _).hasFDerivAt.comp z (hasFDerivAt_fst (𝕜:=ℝ)))
  exact DFunLike.congr_fun ((ha z).hasFDerivAt.sub ((hm z).hasFDerivAt.clm_apply d)).fderiv v

protected lemma pξ (h : Echo θ m M (j+1) a) (k : Reed S θ) (i) :
    Echo θ (m-1) (pξ i M) j (pξ i a) where
  burst := h.burst.pξ i
  weight := h.weight.pξ i
  normal := h.normal.pξ i
  near z hz := by
    obtain ⟨r, hr, hb⟩ := h.near z hz
    refine ⟨_, ?_, (hb.pξ (h.diff k) i).congr ?_⟩
    · simp only [Real.rpow_sub (brk_pos _), Real.rpow_one]
      ugrow [hr, brk_ev z.2]
    · refine (h.fd k (0, Pi.single i 1)).mono fun hv => .of_forall fun z => ?_
      simpa using! hv z

lemma strike (h : Echo θ m M (j+1) a) (k : Reed S θ)
    (ht : fade → Taper S.e m M) (i) : Hush S fade m (px i a) where
  toBurst := h.burst.px i
  rep := by
    obtain ⟨L, hL⟩ := k.hear i
    let P := (ContinuousLinearMap.compL ℝ X F E).flip L
    refine ⟨_, h.weight.map P, h.normal.map P, fun p z hz he => ?_, fun z => ?_⟩
    · vgrow [ht p z hz he]
    change ‖px i a z - M z (L (S.input z.1))‖ ≺ₛ _
    by_cases hz : Active z
    · let R : Hy (PS 4 → E) := fun w => a w - M w (θ w.1)
      have eq : Ev (px i a z - M z (L (S.input z.1)) = px i R z +
          (px i M z (θ z.1) + M z (pd i θ z.1 - L (S.input z.1)))) := by
        refine (h.fd k (Pi.single i 1, 0)).mono fun e => ?_
        unfold px R pd
        rw [e z, map_sub]
        dsimp only
        abel
      have hp := big.1
      obtain ⟨r, hr, hb⟩ := h.near z hz
      have hv : ‖px i R z‖ ≺ₛ brk z.2 ^ m := by
        change Box _ _ _ _ R at hb
        ugrow [(hb.px (h.diff k) (by ugrow [hp]) i).val, hp, hr]
      vgrow! [eq, hv, h.normal.val z, (h.normal.px i).val z, k.tiny z.1, hL z.1, brk_pow_pos z.2 m]
    · vgrow! [(h.burst.px i).low hz, h.weight.low hz, brk_pow_pos z.2 m]

lemma cross (h : Echo θ m M 2 a) (k : Reed S θ) :
    Hush S False (m-1) (crossD a) :=
  Hush.sum fun i _ => (h.pξ k i).strike k False.elim i

lemma rustle (h : Echo θ m M 2 a) (k : Reed S θ)
    (ht : fade → Taper S.e m M) (hl : Live m N⁻¹ a) :
    Rustle S fade m a := by
  have hn : N⁻¹ ≺ₛ 1 := by ugrow [big.1]
  exact ⟨hl.fleck hn, hl.cost hn.bound, h.strike k ht⟩

end Echo

/-! ## Cutoff above the gap -/

def U : Hy ℝ := N ^ (1 + Tone.β)
def gate : Hy (PS 4 → ℝ) := fun z => 1 - lpLowSym U z.2

attribute [local price_def] U Active δ stride

section
attribute [local price_def] γ

lemma gap_low : N ≺ₛ U := by aprice [big, Tone.pos]
lemma gap_high : U ≺ₛ N ^ 2 := by aprice [big, Tone.le]
lemma gap_big : 1 ≺ₛ U := by ugrow [big.1, gap_low]
lemma gap_pos : Ev (0 < U) := Freq.huge.rpow_pos _
lemma gap_one : Ev (1 ≤ U) := by ugrow [gap_big, gap_pos]

lemma off_gap (hz : ¬Active z) : Ev (brk z.2 < U) := by
  have h : Ev (brk z.2 < N ^ (1+100*γ)) := (ev_not.mpr hz).mono not_le.mp
  aprice [h, big, Tone.pos]

end

lemma below_gap (hz : Ev (brk z.2 < U)) :
    Ev (∀ᶠ w in 𝓝 z, brk w.2 < U) :=
  hz.mono fun hz => (continuous_brk.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hz)

lemma gate_normal : Normal 0 gate := .sub (.const 1) (symb_lpLow gap_big.bound)

lemma gate_burst : Burst gate := by
  refine ⟨gate_normal.sized.tempers, fun z hz => ?_⟩
  filter_upwards [gap_pos, below_gap (off_gap hz)] with _ hp hw
  exact hw.mono fun _ h =>
    sub_eq_zero.mpr (lpLowSym_eq_one hp ((eucl_le_brk _).trans h.le)).symm

lemma gate_bound (z : Hy (PS 4)) : gate z ≲ₛ 1 := by
  have := gate_normal.val z
  simp only [Real.rpow_zero] at this
  ugrow [this]

lemma gate_stop (z : Hy (PS 4)) : (1 - gate z) * brk z.2 ≺ₛ N ^ 2 := by
  by_cases he : Ev (gate z = 1)
  · ugrow [he, big.1]
  have h : Ev (brk z.2 ≤ 3 * U) := by
    filter_upwards [ev_not.mpr he, gap_one] with _ hn hp
    have hu : lpLowSym U z.2 ≠ 0 := fun e => hn (by rw [gate, e, sub_zero])
    linarith only [brk_le_one_add_eucl z.2, lpLowSym_support (zero_lt_one.trans_le hp) hu, hp]
  ugrow [h, brk_ev z.2, gate_bound z, gap_high]

/-! ## Matching via shadows -/

/-- On the active region we compare to an exact, rough symbol
("shadow"). We need agreement through subprincipal order. -/
structure Shadow (m : ℝ) (b a : Hy (PS 4 → E)) : Prop where
  size (z : Hy (PS 4)) (hz : Active z) : ‖b z‖ ≲ₛ N⁻¹ * brk z.2 ^ m
  near (z : Hy (PS 4)) (hz : Active z) : ‖a z - gate z • b z‖ ≺ₛ brk z.2 ^ (m-1)

section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {ℓ v A D A' D' : Hy (MSym 4 I I)} {q q' : Hy (PS 4 → ℝ)}

omit [Tone] [Freq] in
private lemma expand
    (L V a d a' d' : Matrix I I ℂ) (k s s' : ℝ)
    (h : L*d' + a'*V + a'*d' = inject I s') :
    L*d + a*V + a*d - inject I s =
      L*(d-k•d') + (a-k•a')*V + (a-k•a')*d +
      k • (a'*(d-k•d')) - (k*(1-k)) • (a'*d') -
      inject I (s-k•s') := by
  rw [map_sub, map_smul, ← h]
  simp only [mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul]
  module

omit [Tone] [NormedSpace ℝ E] in
private lemma of_eq {x y : Hy E} (e : Ev (x = y)) (h : ‖y‖ ≺ₛ c) : ‖x‖ ≺ₛ c :=
  fun g => h (g.trans (.of_ev_eq (e.mono fun h => congrArg norm h)))

omit [Tone] [NormedSpace ℝ E] in
private lemma small_add {x y : Hy E} (h : ‖x‖ ≺ₛ c) (k : ‖y‖ ≺ₛ c) : ‖x+y‖ ≺ₛ c := by
  vgrow [h, k]

omit [Tone] [NormedSpace ℝ E] in
private lemma small_sub {x y : Hy E} (h : ‖x‖ ≺ₛ c) (k : ‖y‖ ≺ₛ c) : ‖x-y‖ ≺ₛ c := by
  vgrow [h, k]

lemma linked
    (hl : Normal 2 ℓ) (hv : Normal (-1) v)
    (hA : Shadow 2 A' A) (hD : Shadow (-1) D' D) (hq : Shadow 1 q' q)
    (he : Ev (ℓ*D' + A'*v + A'*D' = eye q')) :
    Linked ℓ v A D q := by
  intro z hz
  have eq := he.mono fun h =>
    expand (ℓ z) (v z) (A z) (D z) (A' z) (D' z) (gate z) (q z) (q' z) (congrFun h z)
  change ‖_ - inject I (q z)‖ ≺ₛ _
  refine of_eq eq ?_
  have l := hl.val z
  have v := hv.val z
  have a := hA.size z hz
  have d := hD.size z hz
  have ea := hA.near z hz
  have ed := hD.near z hz
  have eq := hq.near z hz
  simp only [Real.rpow_sub (brk_pos _), Real.rpow_neg (brk_pos _).le, Real.rpow_one,
    Real.rpow_two] at l v a d ea ed eq
  simp only [show ∀ x y : Matrix I I ℂ, x*y = cmatMulL x y from fun _ _ => rfl]
  have hd : ‖D z‖ ≲ₛ (brk z.2)⁻¹ := by
    vgrow! [ed, d, gate_bound z, big.1, hz.high]
  refine small_sub (small_sub (small_add (small_add (small_add ?_ ?_) ?_) ?_) ?_) ?_
  · vgrow [l, ed, hz.high]
  · vgrow [ea, v, hz.high]
  · vgrow [ea, hd, hz.high]
  · vgrow [gate_bound z, a, ed, big.1, hz.high]
  · vgrow [gate_bound z, gate_stop z, a, d, big.1, hz.high]
  · vgrow [eq, hz.high]

end

/-! ## Dyadic stacking -/

section
omit [Tone] [Freq]

private lemma through_point {u : ℝ} (hu : 1 ≤ u) (z : PS 4) :
    ∃ n, eucl z.2 ≤ step u n :=
  ((step_tendsto hu).eventually (eventually_ge_atTop _)).exists

lemma stack_map {u : ℝ} (hu : 1 ≤ u) (a : ℝ → PS 4 → E) (z : PS 4)
    (L : E →ₗ[ℝ] F) : L (stack u a z) = stack u (fun q w => L (a q w)) z := by
  obtain ⟨n, hn⟩ := through_point hu z
  rw [stack_through hu _ n hn, map_sum, stack_through hu _ n hn]
  simp only [map_smul]

lemma stack_sub {u : ℝ} (hu : 1 ≤ u) (a b : ℝ → PS 4 → E) :
    stack u (fun q w => a q w - b q w) = stack u a - stack u b := by
  funext z
  obtain ⟨n, hn⟩ := through_point hu z
  simp only [Pi.sub_apply, stack_through hu _ n hn, smul_sub, Finset.sum_sub_distrib]

end

def Dyad (q : Hy ℝ) : Prop := Ev (U ≤ q)
def Near (z : Hy (PS 4)) (q : Hy ℝ) : Prop := Dyad q ∧ q ≐ₛ brk z.2

variable {q : Hy ℝ} {g : Hy (ℝ → PS 4 → E)}

lemma Dyad.one (h : Dyad q) : Ev (1 ≤ q) :=
  (gap_one.and h).mono fun p => p.1.trans p.2

lemma Dyad.bound (h : Dyad q) : 1 ≲ₛ q :=
  .of_le (.of_forall zero_le_one) h.one

lemma step_high (n : Hy ℕ) : Dyad (step U n) :=
  gap_one.mono fun hu => le_trans (by linarith) (step_ge hu n)

lemma per_stack (h : ∀ q : Hy ℝ, Dyad q → Ev (PhasePer (g q))) :
    Ev (PhasePer (stack U g)) := by
  have h' : Ev (∀ n, PhasePer (g (step U n))) :=
    ev_forall.mpr fun n => h _ (step_high n)
  filter_upwards [h'] with _ hp ξ y k
  unfold stack
  exact finsum_congr fun n => congrArg _ (hp n ξ y k)

lemma off_stack (hz : Ev (brk z.2 < U)) : Ev (stack U g =ᶠ[𝓝 z] 0) := by
  filter_upwards [gap_one, below_gap hz] with _ hu h
  exact h.mono fun _ hw => stack_zero hu g hw.le

omit [Tone] in
protected lemma Box.sum {ι : Type} {s : Finset ι} {a : Hy (ι → PS 4 → E)}
    (h : ∀ i ∈ s, Box z l j c (a i)) :
    Box z l j c (fun w => ∑ i ∈ s, a i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma box_stack (hl : l ≲ₛ 1)
    (h : ∀ q : Hy ℝ, Near z q → Box z l j c (g q)) :
    Box z l j c (stack U g) := by
  by_cases hz : Ev (brk z.2 < U)
  · exact Box.zero.congr ((off_stack hz).mono fun e => e.symm)
  obtain ⟨n, hn⟩ : ∃ n : Hy ℕ, Ev (BlockFive U z.2 n) :=
    ev_exists.mp ((gap_one.and (ev_not.mpr hz)).mono fun p => block_five p.1 (not_lt.mp p.2))
  refine Box.congr ?_ ((gap_one.and hn).mono fun p => (p.2.stack_eq_near p.1 g z rfl).symm)
  refine Box.sum fun i hi => ?_
  have near : Near z (step U (n+i)) := by
    have hu := (gap_one.and hn).mono fun p => (p.2.scale_step p.1 (Finset.mem_range.mp hi)).2
    have hl := (gap_one.and hn).mono fun p => (p.2.scale_step p.1 (Finset.mem_range.mp hi)).1
    exact ⟨step_high _, by ugrow [hu, hl, brk_ev z.2]⟩
  exact ((Normal.box (symb_lpBand near.1.bound) z hl j).smul (h _ near)).mono (by
    simp only [Real.rpow_zero, one_mul]
    exact .rfl)

lemma box_stack_sub (hl : l ≲ₛ 1)
    (h : ∀ q : Hy ℝ, Near z q → Box z l j c (g q - a)) :
    Box z l j c (stack U g - fun w => gate w • a w) :=
  (box_stack (g := fun q w => g q w - a w) hl h).congr (gap_one.mono fun hu => by
    rw [stack_sub hu, funext (stack_const hu a)]
    exact .rfl)

lemma live_stack
    (hp : ∀ q : Hy ℝ, Dyad q → Ev (PhasePer (g q)))
    (hb : ∀ z : Hy (PS 4), Active z → ∀ q : Hy ℝ, Near z q → ∀ j,
      Box z (stride z) j (c * brk z.2 ^ m) (g q)) :
    Live m c (stack U g) where
  per := per_stack hp
  off _ hz := off_stack (off_gap hz)
  boxOn z hz j := box_stack (stride_le z) fun q hq => hb z hz q hq j

/-! ## Modeling increments -/

abbrev Model (F E : Type) := (V 4 → F) → PS 4 → E

def Close (m : ℝ) (r : Hy ℝ) (f f' : Hy (Model F E)) : Prop :=
  ∀ {z : Hy (PS 4)}, Active z → ∀ {l : Hy ℝ}, l ≲ₛ 1 →
  ∀ {j : ℕ} {k k' : Hy (V 4 → F)},
    Box z l j N⁻¹ (fun w => k w.1) → Box z l j N⁻¹ (fun w => k' w.1) →
    Box z l j r (fun w => k w.1 - k' w.1) →
    Box z l j (r * brk z.2 ^ m) (f k - f' k')

structure Pattern (m : ℝ) (f : Hy (Model F E)) (M : Hy (PS 4 → F →L[ℝ] E)) : Prop where
  per {k : Hy (V 4 → F)} : Ev (TPer k) → Ev (PhasePer (f k))
  zero : Ev (f 0 = 0)
  close (r : Hy ℝ) : Close m r f f
  normal : Normal m M
  taylor {z : Hy (PS 4)} (hz : Active z) {l : Hy ℝ} (hl : l ≲ₛ 1)
      {j : ℕ} {k : Hy (V 4 → F)} (hk : Box z l j N⁻¹ (fun w => k w.1)) :
    Box z l j ((N⁻¹)^2 * brk z.2 ^ m) (fun w => f k w - M w (k w.1))

/-- Input estimates for the dyads. -/
structure Thin (c : Hy ℝ) (t : Hy (ℝ → V 4 → F)) : Prop where
  per (q : Hy ℝ) : Dyad q → Ev (TPer (t q))
  box (z : Hy (PS 4)) (hz : Active z) (q : Hy ℝ) (hq : Near z q) (j : ℕ) :
    Box z (stride z) j c (fun w => t q w.1)

def tear (z : Hy (PS 4)) : Hy ℝ := N / brk z.2 ^ 2

structure Cord (θ : Hy (V 4 → F)) (t : Hy (ℝ → V 4 → F)) : Prop
    extends Thin N⁻¹ t where
  hard (z : Hy (PS 4)) : Box z N⁻¹ 2 N⁻¹ (fun w => θ w.1)
  tail (z : Hy (PS 4)) (hz : Active z) (q : Hy ℝ) (hq : Near z q) :
    Box z N⁻¹ 2 (tear z) (fun w => t q w.1 - θ w.1)

variable {t t' : Hy (ℝ → V 4 → F)} {θ : Hy (V 4 → F)}
variable {f f' : Hy (Model F E)}

omit [Tone] in
lemma inv_small : N⁻¹ ≺ₛ 1 := by ugrow [big.1]

lemma tear_small (hz : Active z) : tear z ≺ₛ N⁻¹ := by
  unfold tear
  ugrow [hz.beyond, big.1]

lemma Cord.partial_sum (h : Cord θ t) (hz : Active z) (hq : Near z q) :
    Box z N⁻¹ 2 N⁻¹ (fun w => t q w.1) :=
  (((h.tail _ hz _ hq).mono (tear_small hz).bound).add (h.hard z)).congr
    (.of_forall (.of_forall fun _ => sub_add_cancel ..))

def weave (u : ℝ) (f : Model F E) (t : ℝ → V 4 → F) : PS 4 → E :=
  stack u fun q => f (t q)

lemma Normal.gated (h : Normal m a) : Normal m (fun z => gate z • a z) :=
  (gate_normal.smul h).cong_order (zero_add m)

lemma Normal.gated_burst (h : Normal m a) : Burst (fun z => gate z • a z) :=
  gate_burst.bilinear h.sized.tempers (ContinuousLinearMap.lsmul ℝ ℝ)

variable {e : Hy (PS 4 → V 4)}

lemma Taper.gated (h : Taper e m a) : Taper e m (fun z => gate z • a z) := by
  intro z hz he
  vgrow [gate_bound z, h z hz he]

namespace Pattern

lemma bound (h : Pattern m f M) (hz : Active z) (hl : l ≲ₛ 1) {k : Hy (V 4 → F)}
    (hk : Box z l j N⁻¹ (fun w => k w.1)) :
    Box z l j (N⁻¹ * brk z.2 ^ m) (f k) := by
  refine (h.close N⁻¹ hz hl (k:=k) (k':=0) hk .zero ?_).congr ?_
  · simpa only [Pi.zero_apply, sub_zero] using hk
  · exact h.zero.mono fun e => by
      change f k - f 0 =ᶠ[𝓝 z] _
      rw [e, sub_zero]

lemma live (h : Pattern m f M) (k : Thin N⁻¹ t) :
    Live m N⁻¹ (weave U f t) :=
  live_stack (fun q hq => h.per (k.per q hq)) fun z hz q hq j =>
    h.bound hz (stride_le z) (k.box z hz q hq j)

lemma lip (h : Pattern m f M) {M' : Hy (PS 4 → F →L[ℝ] E)}
    (h' : Pattern m f' M') (hc : Close m r f f')
    (k : Thin N⁻¹ t) (k' : Thin N⁻¹ t') (d : Thin r (t - t')) :
    Live m r (weave U f t - weave U f' t') := by
  refine (live_stack (g := fun q w => f (t q) w - f' (t' q) w) ?_ ?_).congr ?_
  · intro q hq
    filter_upwards [h.per (k.per q hq), h'.per (k'.per q hq)] with _ hp hp' ξ
    exact (hp ξ).sub (hp' ξ)
  · intro z hz q hq j
    exact hc hz (stride_le z) (k.box z hz q hq j) (k'.box z hz q hq j) (d.box z hz q hq j)
  · exact gap_one.mono fun hu => stack_sub hu _ _

lemma model (h : Pattern m f M) (k : Cord θ t) (hz : Active z) :
    Box z N⁻¹ 2 (tear z * brk z.2 ^ m) (weave U f t - fun w => gate w • f θ w) :=
  box_stack_sub inv_small.bound fun q hq =>
    h.close (tear z) hz inv_small.bound (k.partial_sum hz hq) (k.hard z) (k.tail z hz q hq)

lemma shadow (h : Pattern m f M) (k : Cord θ t) :
    Shadow m (f θ) (weave U f t) where
  size z hz := (h.bound hz inv_small.bound (k.hard z)).val
  near z hz := by
    have hv : ‖weave U f t z - gate z • f θ z‖ ≲ₛ _ := (h.model k hz).val
    unfold tear at hv
    simp only [Real.rpow_sub (brk_pos _), Real.rpow_one]
    ugrow [hv, hz.beyond, brk_pow_pos z.2 m]

private lemma box_taylor (h : Pattern m f M) (k : Cord θ t) (hz : Active z) :
    Box z N⁻¹ 2 ((N⁻¹)^2 * brk z.2 ^ m)
      (fun w => gate w • (f θ w - M w (θ w.1))) :=
  ((gate_normal.box z inv_small.bound 2).smul
    (h.taylor hz inv_small.bound (k.hard z))).mono (by
      simp only [Real.rpow_zero, one_mul]; exact .rfl)

omit [Tone] in
private lemma join {d : Hy ℝ} (hc : c ≺ₛ r) (hd : d ≺ₛ r) :
    ∃ s : Hy ℝ, s ≺ₛ r ∧ c ≲ₛ s ∧ d ≲ₛ s := by
  by_cases h : c ≲ₛ d
  · exact ⟨_, hd, h, .rfl⟩
  · exact ⟨_, hc, .rfl, (show d ≺ₛ c from h).bound⟩

lemma echo (h : Pattern m f M) (k : Cord θ t) :
    Echo θ m (fun w => gate w • M w) 2 (weave U f t) where
  burst := (h.live k.toThin).burst inv_small.bound
  weight := h.normal.gated_burst
  normal := h.normal.gated
  near z hz := by
    have pos := brk_pow_pos z.2 m
    obtain ⟨s, hs, hd, he⟩ := join
      (show tear z * brk z.2 ^ m ≺ₛ N⁻¹ * brk z.2 ^ m by ugrow [tear_small hz, pos])
      (d := (N⁻¹)^2 * brk z.2 ^ m) (by ugrow [big.1, pos])
    refine ⟨_, hs, (((h.model k hz).mono hd).add ((h.box_taylor k hz).mono he)).congr ?_⟩
    exact .of_forall (.of_forall fun _ => by
      simp only [Pi.sub_apply, smul_sub, sub_add_sub_cancel]
      rfl)

end Pattern

/-! ## Inputs and their smoothing -/

section
omit [Tone]

lemma big_one : Ev (1 ≤ N) := by ugrow [big]

lemma jet_rescale {p : Hy ℝ} (h : TorC subpow p j c θ) (hp : Ev (1 ≤ p)) (hl : p * l ≲ₛ 1)
    (x : Hy (V 4)) :
    JetAt subpow j c (fun y => θ (x + l • y)) 0 := by
  have hid : JetAt subpow j 1 (fun y : V 4 => y) 0 := .id (by vgrow [])
  have ha := hid.const_smul hl
  simp only [mul_one] at ha
  refine (ha.comp_left ((h.jet x).congr_point (.of_forall (by simp))) (.const j)).congr ?_
  exact hp.mono fun hp => .of_forall fun y => by
    dsimp only
    rw [smul_smul, inv_mul_cancel_left₀ (zero_lt_one.trans_le hp).ne']

lemma box_input {p : Hy ℝ} (h : TorC subpow p j c θ) (hp : Ev (1 ≤ p)) (hl : p * l ≲ₛ 1) :
    Box z l j c (fun w => θ w.1) := by
  have hid : JetAt subpow j 1 (fun y : PS 4 => y) 0 := .id (by vgrow [])
  exact hid.fst.comp_left (jet_rescale h hp hl z.1) (.const j)

lemma input_diff (h : TorC subpow N 100 N⁻¹ θ) :
    Ev (Differentiable ℝ θ) :=
  ev_forall.mpr fun x =>
    ((JetAt.zoom_iff big_one).mp (h.jet x) 1 (by decide)).cd.mono
      fun hx => hx.differentiableAt (by simp)

lemma input_pd (h : TorC subpow N 100 N⁻¹ θ) (i : Fin 4) :
    TorC subpow N 1 1 (pd i θ) where
  per := by
    filter_upwards [h.per] with _ h x k
    unfold pd
    rw [← fderiv_comp_add_right, show (fun y => θ (y + grid k)) = θ from funext fun y => h y k]
  jet x := by
    refine (JetAt.zoom_iff big_one).mpr fun j hj => ?_
    have hj' := (JetAt.zoom_iff big_one).mp (h.jet x) (j+1) (by omega)
    refine (hj'.fderiv.clm_apply_const (Budget.Bound.const ‖(Pi.single i 1 : V 4)‖)).mono ?_
    simp only [Real.rpow_natCast, pow_succ]
    ugrow []

end

lemma Active.narrow (hz : Active z) : N * Scorebook.stride z ≲ₛ 1 := by
  aprice [hz, glimits, big]

lemma Dyad.band (hq : Dyad q) : Ev (1 ≤ bandSize N q) := by
  have hp := hq.one
  unfold Dyad at hq
  unfold bandSize
  aprice [hq, hp, big, Tone.pos]

lemma Near.band (hq : Near z q) (hz : Active z) : bandSize N q * stride z ≲ₛ 1 := by
  have he : bandSize N q ≲ₛ bandSize N (brk z.2) := by
    unfold bandSize
    aprice [hq.2, big, hq.1.one, brk_ev z.2]
  refine (he.mul (.refl (stride z))).trans ?_
  unfold bandSize
  aprice [hz, big, glimits]

lemma Near.tail (hq : Near z q) :
    (N / bandSize N q)^10 * N⁻¹ ≲ₛ tear z := by
  unfold bandSize tear
  aprice [hq.1.one, hq.2, brk_ev z.2, big]

section

variable [LowAPI] [FiniteDimensional ℝ F]

def spray (p : ℝ) (θ : V 4 → F) (q : ℝ) : V 4 → F :=
  pass (bandSize p q) θ

lemma thin_spray (h : TorC subpow N 100 c θ) :
    Thin c (spray N θ) where
  per _ hq := (LowAPI.bernstein big_one hq.band h 0).per
  box _ hz _ hq j := box_input (LowAPI.bernstein big_one hq.1.band h j) hq.1.band (hq.band hz)

lemma cord_spray (h : TorC subpow N 100 N⁻¹ θ) :
    Cord θ (spray N θ) where
  toThin := thin_spray h
  hard _ := box_input (h.of_le (by decide)) big_one (by ugrow [])
  tail z _ q hq :=
    (box_input (LowAPI.tail big_one hq.1.band h 2 10 (by decide)) big_one (by ugrow [])).mono
      hq.tail

lemma thin_spray_sub {θ' : Hy (V 4 → F)}
    (h : TorC subpow N 100 c (θ - θ')) :
    Thin c (spray N θ - spray N θ') := by
  have ht := thin_spray h
  unfold spray at ht
  simp only [map_sub] at ht
  exact ht

end

variable {I : Type} [Fintype I]

omit [Tone] [Freq] [NormedSpace ℝ F] [NormedAddCommGroup F] in
lemma per_pi {g : Hy (V 4 → I → F)} (h : ∀ i, Ev (TPer (fun y => g y i))) : Ev (TPer g) := by
  have h : Ev (∀ i, TPer (fun y => g y i)) := eventually_all.mpr h
  exact h.mono fun h y k => funext fun i => h i y k

omit [Tone] in
lemma Box.pi {a : Hy (PS 4 → I → F)} (h : ∀ i, Box z l j c (fun w => a w i)) :
    Box z l j c a := JetAt.pi h

lemma Thin.pi {t : Hy (ℝ → V 4 → I → F)} (h : ∀ i, Thin c (fun q y => t q y i)) :
    Thin c t where
  per q hq := per_pi fun i => (h i).per q hq
  box z hz q hq j := Box.pi fun i => (h i).box z hz q hq j

lemma Cord.pi {θ : Hy (V 4 → I → F)} {t : Hy (ℝ → V 4 → I → F)}
    (h : ∀ i, Cord (fun y => θ y i) (fun q y => t q y i)) :
    Cord θ t where
  toThin := Thin.pi fun i => (h i).toThin
  hard z := Box.pi fun i => (h i).hard z
  tail z hz q hq := Box.pi fun i => (h i).tail z hz q hq

omit [Tone] [NormedSpace ℝ F] in
lemma tiny_pi {x : Hy (I → F)} (h : ∀ i, ‖x i‖ ≺ₛ 1) : ‖x‖ ≺ₛ 1 := by
  classical
  have hsum (s : Finset I) : ∑ i ∈ s, ‖x i‖ ≺ₛ 1 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; ugrow []
    | @insert i s hi ih => simp only [Finset.sum_insert hi]; ugrow [h i, ih]
  exact fun k => hsum Finset.univ (k.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).mpr
      fun i => Finset.single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)))))

omit [Tone] in
lemma Reed.pi {S : Score X} {θ : Hy (V 4 → I → F)} (h : ∀ i, Reed S (fun y => θ y i)) :
    Reed S θ := by
  have hd : Ev (∀ i, Differentiable ℝ (fun y => θ y i)) :=
    eventually_all.mpr fun i => (h i).diff
  refine ⟨hd.mono fun h => differentiable_pi.mpr h, fun y => tiny_pi fun i => (h i).tiny y, ?_⟩
  intro a
  choose L hL using fun i => (h i).hear a
  refine ⟨.pi L, fun y => tiny_pi fun i => ?_⟩
  refine of_eq (hd.mono fun hd => ?_) (hL i y)
  rw [show pd a θ y = fun i => pd a (fun t => θ t i) y from pd_pi (fun i => hd i y)]
  rfl

open MeasureTheory

structure Gentle (θ : Hy (V 4 → F)) : Prop where
  jet (j : ℕ) : TorC subpow R j 1 θ
  mute : γ < gap → ∀ z : Hy (PS 4), ‖z.2‖ ≐ₛ d → ‖mean θ z‖ ≺ₛ 1

lemma mute_mean (h : LineMute θ) (hg : γ < gap) (z : Hy (PS 4)) (hz : ‖z.2‖ ≐ₛ d) :
    ‖mean θ z‖ ≺ₛ 1 := by
  unfold mean
  simp only [integral_Icc_eq_integral_Ioc]
  exact h γ γpos hg z.1 z.2 hz

omit [Tone] [Freq] [NormedSpace ℝ F] in
private lemma mean_int {θ : V 4 → F} (h : Continuous θ) (z : PS 4) :
    IntegrableOn (fun t : ℝ => θ (z.1 + t • z.2)) (Set.Icc 0 1) :=
  (h.comp (by fun_prop)).integrableOn_Icc

attribute [local price_def] R

lemma soft_pos : Ev (0 < R) := Freq.huge.rpow_pos _
lemma soft_one : Ev (1 ≤ R) := by aprice [big, glimits]
lemma soft_gain : N / R ≺ₛ 1 := by aprice [big, glimits]

lemma Gentle.hard (h : ∀ j, TorC subpow N j 1 θ) (hm : LineMute θ) : Gentle θ where
  jet j := ⟨(h j).per, jet_rescale (h j) big_one (by ugrow [soft_gain])⟩
  mute := mute_mean hm

section
variable [LowAPI] [FiniteDimensional ℝ F]

lemma mismatch (h : TorC subpow N 1 1 θ) (x : Hy (V 4)) :
    ‖pass R θ x - θ x‖ ≲ₛ N / R := by
  simpa only [pow_one, mul_one] using!
    (LowAPI.tail big_one soft_one h 0 1 le_rfl).val x

lemma Gentle.low (h : TorC subpow N 1 1 θ) (hm : LineMute θ) :
    Gentle (pass R θ) where
  jet := LowAPI.bernstein big_one soft_one h
  mute hg z hz := by
    have hav : ‖mean (pass R θ - θ) z‖ ≲ₛ N/R :=
      .norm_setIntegral (.of_forall measure_Icc_lt_top) fun t _ => by
        simpa using! mismatch h (z.1 + t • z.2)
    have eq : Ev (mean (pass R θ - θ) z = mean (pass R θ) z - mean θ z) := by
      filter_upwards [(LowAPI.bernstein big_one soft_one h 0).cont soft_pos, h.cont big.2]
        with _ hp h
      exact integral_sub (mean_int hp z) (mean_int h z)
    vgrow! [eq, hav, soft_gain, mute_mean hm hg z hz]

lemma reed_low (h : TorC subpow N 100 N⁻¹ θ) (S : Score X)
    (L : Fin 4 → X →L[ℝ] F)
    (e : Ev (∀ i y, L i (S.input y) = pass R (pd i θ) y)) :
    Reed S θ where
  diff := input_diff h
  tiny y := by ugrow [h.val y, inv_small]
  hear i := by
    refine ⟨L i, fun y => ?_⟩
    have eq : Ev (‖pd i θ y - L i (S.input y)‖ = ‖pass R (pd i θ) y - pd i θ y‖) :=
      e.mono fun e => by rw [e i y, norm_sub_rev]
    ugrow [eq, mismatch (input_pd h i) y, soft_gain]

end

section
variable [CompleteSpace F] [CompleteSpace E]

omit [Tone] in
private lemma tiny_map {z : Hy (PS 4)} (hc : Ev (Continuous θ)) (L : F →L[ℝ] E)
    (h : ‖mean (fun y => L (θ y)) z‖ ≺ₛ 1) : ‖L (mean θ z)‖ ≺ₛ 1 :=
  of_eq (hc.mono fun hc => (L.integral_comp_comm (mean_int hc z)).symm) h

lemma Gentle.pi {θ : Hy (V 4 → I → F)} (h : ∀ i, Gentle (fun y => θ y i)) :
    Gentle θ := by
  have jet (j : ℕ) : TorC subpow R j 1 θ :=
    ⟨per_pi (fun i => ((h i).jet j).per), fun y => JetAt.pi fun i => ((h i).jet j).jet y⟩
  exact ⟨jet, fun hg z hz => tiny_pi fun i =>
    tiny_map ((jet 0).cont soft_pos) (.proj i) ((h i).mute hg z hz)⟩

lemma Gentle.prod {η : Hy (V 4 → E)} (h : Gentle θ) (k : Gentle η) :
    Gentle (fun y => (θ y, η y)) := by
  have jet (j : ℕ) : TorC subpow R j 1 (fun y => (θ y, η y)) := by
    refine ⟨?_, fun y => ((h.jet j).jet y).prodMk ((k.jet j).jet y)⟩
    filter_upwards [(h.jet j).per, (k.jet j).per] with _ h k y n
    exact Prod.ext (h y n) (k y n)
  refine ⟨jet, fun hg z hz => ?_⟩
  let x : Hy (F × E) := mean (fun y => (θ y, η y)) z
  have hc := (jet 0).cont soft_pos
  have hx : ‖x.1‖ ≺ₛ 1 := tiny_map hc (.fst ℝ F E) (h.mute hg z hz)
  have hy : ‖x.2‖ ≺ₛ 1 := tiny_map hc (.snd ℝ F E) (k.mute hg z hz)
  change ‖(x.1, x.2)‖ ≺ₛ _
  vgrow [hx, hy]

end

def Gentle.score (h : Gentle θ) (e : Hy (PS 4 → V 4)) : Score F where
  input := θ
  level y := (h.jet 0).val y
  e := e

lemma Gentle.soft (h : Gentle θ) (he : Normal 0 e) (hg : γ < gap) :
    Soft (h.score e) where
  periodic := (h.jet 0).per
  velocity := he
  jet x j := by
    have hj := (h.jet j).jet (R⁻¹ • x)
    refine ((hj.congr_point (y := -x + x) (.of_forall (by simp))).comp_add_left (-x)).congr ?_
    change Ev ((fun y => θ (R⁻¹ • y)) =ᶠ[𝓝 x] _)
    exact .of_forall (.of_forall fun y => by simp [smul_add])
  silent y u hu := by
    refine h.mute hg _ ?_
    change ‖d • u‖ ≐ₛ d
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [hu]

/-! ## Linear model -/

lemma Pattern.linear (hn : Normal m M)
    (he : Ev (∀ k z, f k z = M z (k z.1))) :
    Pattern m f M where
  per hk := by
    filter_upwards [he, hn.per, hk] with _ he hp hk ξ y n
    dsimp only
    rw [he, he]
    exact congrArg₂ (fun (L : F →L[ℝ] E) x => L x) (hp ξ y n) (hk y n)
  zero := he.mono fun h => funext fun z => (h _ _).trans (map_zero _)
  close r z _ l hl j k k' _ _ h := by
    refine (((hn.box z hl j).clm h).mono (by ugrow [])).congr ?_
    exact he.mono fun he => .of_forall fun w => by simp [he]
  normal := hn
  taylor := by
    intro z hz l hl j k hk
    exact Box.zero.congr (he.mono fun he => .of_forall fun _ => by simp [he])

end

/-! ## The left symbol -/

open Render Stat.High Render.High

local notation "D" => Fin 4

abbrev First := D → RM
abbrev Second := D → First

def ma : Model Second CM :=
  fun k z => cpx (∑ i, ∑ j, (z.2 i * z.2 j) • k z.1 i j)

def pick {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : D) :
    (D → F) →L[ℝ] F := .proj i

def weightA (z : PS 4) : Second →L[ℝ] CM :=
  ∑ i, ∑ j, (z.2 i * z.2 j) •
    cpx.comp ((pick j).comp (pick i))

def weightB (z : PS 4) : First →L[ℝ] CM :=
  ∑ i, z.2 i • ((-Complex.I) • cpx).comp (pick i)

def bundleA (K : Ink) (y : V 4) : Second := fun i j => K.a i j y
def bundleB (K : Ink) (y : V 4) : First := fun i => K.b i y
def dyadA (p : ℝ) (K : Ink) (q : ℝ) (y : V 4) : Second :=
  fun i j => spray p (K.a i j) q y

section
variable [Freq]

lemma normal_coord (i : D) : Normal 1 (fun z => z.2 i) :=
  (SymOn.frequency le_rfl).map (pick i)

lemma normal_A : Normal 2 weightA :=
  .sum_apply fun i _ => .sum_apply fun j _ =>
    ((SymOn.mul (normal_coord i) (normal_coord j)).smul (.const _)).cong_order (by ring)

lemma normal_B : Normal 1 weightB :=
  .sum_apply fun i _ => ((normal_coord i).smul (.const _)).cong_order (by ring)

variable [Tone]

lemma pattern_A : Pattern 2 ma weightA := by
  refine .linear normal_A (.of_forall fun k z => ?_)
  simp [ma, weightA, pick]

def marks : Hy (PS 4 → First →L[ℝ] CM) :=
  fun z => gate z • weightB z

lemma first_marks (K : Hy Ink) : Ev (first U K = fun z => marks z (bundleB K z.1)) := by
  refine .of_forall (funext fun z => ?_)
  simp [first, marks, gate, weightB, pick, bundleB, Finset.smul_sum, smul_comm (-Complex.I)]

lemma marks_normal : Normal 1 marks := normal_B.gated
lemma marks_burst : Burst marks := normal_B.gated_burst

variable {r : Hy ℝ} {K : Hy Ink}

lemma first_live (h : InkBounds K r) : Live 1 r (first U K) := by
  refine Live.congr ?_ ((first_marks K).mono Eq.symm)
  constructor
  · have hb : Ev (TPer (bundleB K)) := per_pi fun i => (h.b 0 i).per
    filter_upwards [marks_normal.per, hb] with _ hp hb ξ y k
    exact congrArg₂ (fun (L : First →L[ℝ] CM) x => L x) (hp ξ y k) (hb y k)
  · exact fun z hz => (marks_burst.off z hz).mono fun e =>
      e.mono fun _ hw => by simp [hw]
  · intro z hz j
    have hb : Box z (stride z) j r (fun w => bundleB K w.1) :=
      Box.pi fun i => box_input (h.b j i) big_one hz.narrow
    exact ((marks_normal.box z (stride_le z) j).clm hb).mono (by ugrow [])

lemma first_lip {K' : Hy Ink} (h : InkBounds (K-K') r) :
    Live 1 r (first U K - first U K') := by
  refine (first_live h).congr ?_
  filter_upwards [first_marks (K-K'), first_marks K, first_marks K'] with _ hsub h h'
  rw [hsub, h, h']
  exact funext fun z => map_sub (marks z) (bundleB K z.1) (bundleB K' z.1)

end

lemma principal_real (p u : ℝ) (hu : 1 ≤ u) (K : Ink) (z : PS 4) :
    (principal p u K (z.1, -z.2)).map (starRingEnd ℂ) = principal p u K z := by
  have he : principal p u K = fun z =>
      cpx (stack u (fun q => (draft p K q).princ) z) :=
    funext fun z => (stack_map hu _ z cpx.toLinearMap).symm
  simp only [he, stack, lpBandSym_neg, DiffOp.princ, Pi.neg_apply, neg_mul_neg]
  ext
  exact Complex.conj_ofReal _

lemma first_real (u : ℝ) (K : Ink) (z : PS 4) :
    (first u K (z.1, -z.2)).map (starRingEnd ℂ) = first u K z := by
  have hc (A : RM) (i j) : starRingEnd ℂ (cpx A i j) = cpx A i j := Complex.conj_ofReal _
  simp only [first, lpLowSym_neg, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
    map_neg, smul_neg, neg_neg]
  ext
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    map_mul, neg_mul, mul_neg, Complex.real_smul, Complex.conj_I, Complex.conj_ofReal, hc]

/-! ## Score from the ink -/

abbrev T := EAlg.Ten ℝ
abbrev Instrument := (D → Second) × First × (D → T)

def input (r : ℝ) (K : Ink) (y : V 4) : Instrument :=
  (fun a i j => pass r (pd a (K.a i j)) y,
   bundleB K y,
   fun a => pass r (pd a K.h) y)

def listenB : Instrument →L[ℝ] First :=
  (ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)

def listenA (i j a : D) : Instrument →L[ℝ] RM :=
  (pick j).comp ((pick i).comp ((pick a).comp (.fst ℝ _ _)))

def listenH (a : D) : Instrument →L[ℝ] T :=
  (pick a).comp ((ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _))

lemma principal_weave (p u : ℝ) (K : Ink) :
    principal p u K = weave u ma (dyadA p K) :=
  rfl

variable [Freq] [Tone] {K K' : Hy Ink} {r : Hy ℝ} {P P' : Hy Page} {c : Hy Config}

namespace Input

omit [Tone] in
lemma a (h : Prepared c P K) (i j) : TorC subpow N 100 N⁻¹ (K.a i j) := by
  simpa only [mul_one] using h.bound.a i j

omit [Tone] in
lemma met (h : Prepared c P K) : TorC subpow N 100 N⁻¹ K.h := by
  simpa only [mul_one] using h.bound.h

variable [LowAPI]

lemma gentle (h : Prepared c P K) : Gentle (input R K) := by
  refine Gentle.prod (.pi fun a' => .pi fun i => .pi fun j => ?_)
    (.prod (.pi fun i => ?_) (.pi fun a' => ?_))
  · exact .low (input_pd (a h i j) a') (h.mute_a i j a')
  · exact .hard (fun k => h.bound.b k i) (h.mute_b i)
  · exact .low (input_pd (met h) a') (h.mute_h a')

def score (h : Prepared c P K) : Score Instrument :=
  (gentle h).score (vel P c)

lemma cordA (h : Prepared c P K) : Cord (bundleA K) (dyadA N K) :=
  .pi fun i => .pi fun j => cord_spray (a h i j)

lemma reedA (h : Prepared c P K) : Reed (score h) (bundleA K) :=
  .pi fun i => .pi fun j => reed_low (a h i j) _ (listenA i j) (.of_forall fun _ _ => rfl)

lemma reedH (h : Prepared c P K) : Reed (score h) K.h :=
  reed_low (met h) _ listenH (.of_forall fun _ _ => rfl)

lemma live (h : Prepared c P K) : Live 2 N⁻¹ (principal N U K) := by
  simp only [principal_weave]
  exact pattern_A.live (cordA h).toThin

lemma lip (h : Prepared c P K) (h' : Prepared c P' K') (hd : InkBounds (K-K') r) :
    Live 2 (N⁻¹*r) (principal N U K - principal N U K') := by
  simp only [principal_weave]
  exact pattern_A.lip pattern_A (pattern_A.close _) (cordA h).toThin (cordA h').toThin
    (.pi fun i => .pi fun j => thin_spray_sub (hd.a i j))

lemma left (h : Prepared c P K) : Rustle (score h) False 2 (principal N U K) := by
  simp only [principal_weave]
  exact (pattern_A.echo (cordA h)).rustle (reedA h) False.elim
    (pattern_A.live (cordA h).toThin)

lemma cross (h : Prepared c P K) : Hush (score h) False 1 (crossD (principal N U K)) := by
  simp only [principal_weave]
  exact ((pattern_A.echo (cordA h)).cross (reedA h)).order

lemma shadow (h : Prepared c P K) : Shadow 2 (ma (bundleA K)) (principal N U K) := by
  simp only [principal_weave]
  exact pattern_A.shadow (cordA h)

lemma first_hush (h : Prepared c P K) : Hush (score h) False 1 (first U K) where
  toBurst := (first_live h.bound).burst .rfl
  rep := by
    let L := (ContinuousLinearMap.compL ℝ Instrument First CM).flip listenB
    refine ⟨_, marks_burst.map L, marks_normal.map L, False.elim, fun z => ?_⟩
    change ‖first U K z - marks z (bundleB K z.1)‖ ≺ₛ _
    have eq : Ev (‖first U K z - marks z (bundleB K z.1)‖ = 0) :=
      (first_marks K).mono fun e => by simp only [e, sub_self, norm_zero]
    ugrow [eq, brk_pow_pos z.2 1]

end Input

/-! ## Norms of the changes -/

lemma Live.bd [QTAPI] {m : ℝ} {a : Hy Sym} (h : Live m r a) (hr : Ev (r ≠ 0)) (t s : ℝ) :
    OBd subpow (vsob (s+m)) (vsob s) (qt t a) r := by
  have hs := ((h.normalize.weaken zone.le le_rfl).qt_order zone t).bd s
  have hs := hs.rsmul (.refl r)
  simp only [qt_scale, mul_one] at hs
  exact hs.congr (hr.mono fun h => smul_inv_smul₀ h _)

omit [Tone] in
private lemma ladder {A : Hy Endo} {s t : ℤ → ℝ}
    (h : ∀ j, OBd subpow (vsob (s j)) (vsob (t j)) A r) (S : Finset ℤ) :
    ∃ u : Hy ℝ, u ≲ₛ r ∧ Ev (∀ j ∈ S, Bd (vsob (s j)) (vsob (t j)) A u) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨r, .rfl, .of_forall (by simp)⟩
  | @insert j S _ ih =>
    obtain ⟨u, hu, hd⟩ := ih
    obtain ⟨c, hc, _, hj⟩ := (h j).out
    refine ⟨max u (c * |r|), hu.max (by ugrow [hc]), ?_⟩
    filter_upwards [hd, hj] with _ hd hj i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hj.mono (le_max_right ..)
    · exact (hd i hi).mono (le_max_left ..)

lemma minor [QTAPI] {a b d : Hy Sym}
    (ha : Live 2 r a) (hb : Live 2 r b) (hd : Live (-1) r d)
    (hr : Ev (r ≠ 0)) (s : ℝ) :
    Minor s (alteration a b d) r := by
  have h (j : ℤ) : OBd subpow (vsob (s+j+2)) (vsob (s+j)) (qt 0 (a+b)) r := by
    simp only [map_add]
    exact (ha.bd hr 0 _).add (hb.bd hr 0 _)
  have k (j : ℤ) : OBd subpow (vsob (s+j)) (vsob (s+j+1)) (weyl d) r := by
    simpa only [add_neg_cancel_right] using! hd.bd hr (1/2) (s+j+1)
  obtain ⟨u, hu, hu'⟩ := ladder h (Finset.Icc (-6) 6)
  obtain ⟨v, hv, hv'⟩ := ladder k (Finset.Icc (-6) 6)
  refine ⟨_, hu.max hv, ?_⟩
  filter_upwards [hu', hv'] with _ hu hv
  exact ⟨fun j hj => (hu j (Finset.mem_Icc.mpr (abs_le.mp hj))).mono (le_max_left ..),
    fun j hj => (hv j (Finset.mem_Icc.mpr (abs_le.mp hj))).mono (le_max_right ..)⟩

/-! ## Reduction to two right-hand patterns -/

def Fades {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Hy (PS 4 → V 4)) (m : ℝ) (f : Hy (Model T E)) : Prop :=
  ∃ M : Hy (PS 4 → T →L[ℝ] E), Pattern m f M ∧ Taper e m M

/-- Inputs to the last step of the construction. `f` will change
the parametrix, `g` the characteristic. -/
structure Right (c : Hy Config) (f : Hy (Page → Model T CM)) (g : Hy (Page → Model T ℝ)) :
    Prop where
  nominal {P : Hy Page} : Suitable P → Nominal P c
  residue {P : Hy Page} : Suitable P → Fades (vel P c) (-1) (f P)
  signal {P : Hy Page} : Suitable P → Fades (vel P c) 1 (g P)
  cut {P : Hy Page} : Suitable P → Ev (∀ k, curtain c * f P k = f P k)
  link {P : Hy Page} {K : Hy Ink} : Suitable P → Prepared c P K →
    Ev (ell P c * f P K.h + ma (bundleA K) * vee P c + ma (bundleA K) * f P K.h =
      eye (g P K.h))
  close {P P' : Hy Page} {r : Hy ℝ} : Suitable P → Suitable P' →
    CNice subpow 1 r (P.g - P'.g) → CNice subpow 1 r (P.b - P'.b) →
    Close (-1) r (f P) (f P')

namespace Right

variable {f : Hy (Page → Model T CM)} {g : Hy (Page → Model T ℝ)}

lemma weave_cut (h : Right c f g) (p : Suitable P) (t : Hy (ℝ → V 4 → T)) :
    Ev (curtain c * weave U (f P) t = weave U (f P) t) := by
  filter_upwards [h.cut p, gap_one] with _ hc hu
  funext z
  let L : CM →ₗ[ℝ] CM := (cmatMulL (curtain c z)).toLinearMap
  refine (stack_map hu (fun q => f P (t q)) z L).trans ?_
  exact finsum_congr fun i =>
    congrArg ((lpBandSym (step U i) z.2) • ·) (congrFun (hc _) z)

variable [LowAPI] [QuantAPI]

lemma plays (h : Right c f g) (hg : γ < gap) (p : Suitable P) (k : Prepared c P K) :
    Plays (Input.score k) P c (principal N U K) (first U K)
      (weave U (f P) (spray N K.h)) (weave U (g P) (spray N K.h)) := by
  obtain ⟨_, hf, tf⟩ := h.residue p
  obtain ⟨_, hq, tq⟩ := h.signal p
  have t := cord_spray (Input.met k)
  have n := h.nominal p
  exact {
    smooth := (Input.gentle k).soft (velocity_normal n.ham) hg
    direction := rfl
    left := Input.left k
    cross := Input.cross k
    next_term := Input.first_hush k
    reality := by
      refine gap_one.mono fun hu z => ?_
      simp only [Pi.add_apply, Matrix.map_add _ (map_add _), principal_real N U hu, first_real]
    core := (hf.echo t).rustle (Input.reedH k) (fun _ => tf.gated) (hf.live t.toThin)
    cut := h.weave_cut p _
    signal := (hq.echo t).rustle (Input.reedH k) (fun _ => tq.gated) (hq.live t.toThin)
    link := linked n.left.normal n.core_lead.normal (Input.shadow k)
      (hf.shadow t) (hq.shadow t) (h.link p k) }

section
omit [Freq] [Tone] [LowAPI] [QuantAPI]

def pen (p u : ℝ) (f : Page → Model T CM) : Pen :=
  fun P K => weyl (weave u (f P) (spray p K.h))

lemma pen_draw (p u : ℝ) (f : Page → Model T CM) (P : Page) (K : Ink) :
    draw p u (pen p u f) P K =
      alteration (principal p u K) (first u K) (weave u (f P) (spray p K.h)) :=
  rfl

lemma alteration_sub (a b d a' b' d' : Sym) :
    alteration a b d - alteration a' b' d' =
      alteration (a-a') (b-b') (d-d') := by
  unfold alteration
  rw [sub_add_sub_comm, map_sub, map_sub]
  rfl

end

lemma works [QTAPI] (h : Right c f g) (hg : γ < gap) {τ : Hy ℝ} {m : Hy ℕ}
    (hp : Ev (0 < τ)) (ht : τ ≐ₛ 1) (hm : Huge 0 ↑m) :
    ∃ V, Works Tone.β c τ m V := by
  have hu : ∀ [UIdx], U = N ^ (1+Tone.β) := by intros; rfl
  refine ⟨pen N U f, ?_, ?_⟩
  · intro P K s
    simp only [← hu, pen_draw]
    intro p k
    obtain ⟨_, hf, _⟩ := h.residue p
    have hk (j : ℕ) : Ev (j ≤ m) := (hm _ (.const (j:ℝ))).mono fun h => Nat.cast_le.mp h.le
    refine ⟨(h.plays hg p k).check (h.nominal p) hk hp ht.2 s,
      minor (Input.live k) ?_ (hf.live (cord_spray (Input.met k)).toThin) (by ugrow [big]) s⟩
    simpa only [mul_one] using (first_live k.bound).raise
  · intro P P' K K' s r
    simp only [← hu, pen_draw, alteration_sub]
    intro p p' k k' hr _ hg hb hd
    obtain ⟨_, hf, _⟩ := h.residue p
    obtain ⟨_, hf', _⟩ := h.residue p'
    exact minor (Input.lip k k' hd) (first_lip hd).raise
      (hf.lip hf' (h.close p p' hg hb) (cord_spray (Input.met k)).toThin
        (cord_spray (Input.met k')).toThin (thin_spray_sub hd.h)) (by ugrow [big, hr]) s

end Right

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook
