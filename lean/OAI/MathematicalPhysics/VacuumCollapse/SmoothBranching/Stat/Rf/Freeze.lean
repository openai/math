module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# Freezing the rows (Rf9.1)

A normalized reading of a wave at (b,x) is approximated by
a multiplier on the snapshot at time a ≤ b. Freeze coefficients
at a site z nearby. The multiplier is an observed propagator
(`song`): sum over eigenmodes of slot symbol times mode projector
times exponential. Also insert a smooth frequency cutoff.

* Choose its width M, an integer of subpower size, after fixing
  the wave. The cutoff omits only negligible dyadic pieces
  (`Keeps`, `choose`).
* On a carrier, permitted operators of order m give pointwise cost
  N^m by the dyadic peak bounds. Moreover with leading slice at x
  cheap by factor δ=N^(-.04), we also gain δ in the estimate there.
* `arrival`, `travel`, `hit`: for N*(b-a) subpower. At upper time
  the symbol matches the slot (on the cutoff band); going backwards
  it solves a transport to leading order in the cost at x.
  Indeed there, the product multiplier-times-generator agrees with the corresponding propagation at z
  up to cheap symbol since x is close. Use the ODE for the wave,
  and order calculus: all order-zero errors are readily acceptable.
* `Trust`, `trust`: retain power-small error for N*(b-a) up to
  some scale beyond subpower by elementary enlargement. This avoids
  longer-time symbol classes / counting derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Ultra Micro Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N
local notation "P" => V 3
local notation "D" => Icc (0 : ℝ) 1

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {X : Indices}

variable {paint : Paint}

namespace Carrier

variable {u : Hy (FSeq 3 I)}

lemma band (h : Carrier u) {p : Hy ℝ} (hp : Dyad p) (m : ℝ) :
    Peak subpow (lpBand p u) (N^m / p^m) := by
  by_cases g : p ≐ₛ N
  · have b := g.rpow (Budget.subpow_powers ..) (.const m) hp.pos Freq.huge.pos
    exact (h.peak hp).trans (by fgrow [b, Freq.huge.rpow_pos m])
  · exact (h.tail hp g).shelled_peak (.band hp _)
      ((Freq.tame.rpow_posBase Freq.huge.pos _).div (hp.tame.rpow_posBase hp.pos _))

lemma sob [VertexAPI] (h : Carrier u) (m : ℝ) :
    OBall subpow (vsob m) u (N^m) :=
  RBall.of_dyads_soft h.capped fun _ hp =>
    ((h.band hp m).ball.lpBand_up hp.one_le m).trans (by fgrow [])

lemma price_ink [QTAPI] [paint.Law] (h : Carrier u) {T : Hy (FOp 3 I J)} {m : ℝ}
    (ht : InkOp paint subpow m T) (x : Hy P) (j : Hy J) :
    ‖vsynth (T u) x j‖ ≲ₛ N ^ m := by
  have b (p : Hy ℝ) (hp : Dyad p) : ‖vsynth (T (lpBand p u)) x j‖ ≲ₛ N ^ m :=
    (InkOp.peak_synthesis ht hp (hp.one_le.mono fun hp => supported_lpBand hp _)
      (h.band hp m) x j).trans (by fgrow [])
  have d := GRel.norm_hsum_const (s := dyads N) (f := fun p => vsynth (T (lpBand p u)) x j) b
  have e : Ev (vsynth (T u) x j = ∑ p ∈ dyads N, vsynth (T (lpBand p u)) x j) := by
    filter_upwards [cap_sum_eq h.capped] with _ he
    conv_lhs => rw [← he]
    simp
  vgrow [d, e, dyads_card]

lemma price [QTAPI] (h : Carrier u) {T : Hy (FOp 3 I J)} {m : ℝ}
    (ht : StdOp subpow m T) (x : Hy P) (j : Hy J) :
    ‖vsynth (T u) x j‖ ≲ₛ N ^ m :=
  h.price_ink (paint := .std) ht x j

end Carrier

namespace Freeze
open scoped FilterAll

structure Width (m : Hy ℝ) : Prop where
  one : Ev (1 ≤ m)
  bound : m ≲ₛ 1

lemma pace : Ev (0 < N) ∧ 1 ≺ₛ N := ⟨Freq.huge.pos, Freq.large⟩

omit [Freq] [Fintype I] in
lemma wide {n p m : ℝ} (hn : 0 < n) (hp : 0 < p) (hm : 0 < m)
    (h : 3 * wt n p ≤ m) :
    ann (I := I) 3 p ⊆ ann m n := by
  have h₁ : 3 * p ≤ m * n :=
    (div_le_iff₀ hn).mp (by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (div_le_wt hn.le hp.le) (by norm_num)).trans h)
  have h₂ : 3 * n ≤ m * p :=
    (div_le_iff₀ hp).mp (by
      rw [mul_div_assoc]
      rw [wt_symm] at h
      exact (mul_le_mul_of_nonneg_left (div_le_wt hp.le hn.le) (by norm_num)).trans h)
  have h₃ : n / m ≤ p / 3 := (div_le_div_iff₀ hm (by norm_num)).mpr (by linarith only [h₂])
  exact fun _ hx => ⟨h₃.trans hx.1, hx.2.trans h₁⟩

def Small (w : FSeq 3 I) (r : ℝ) :=
  Fits (vsob 2) w ∧ wnorm (vsob 2) w ≤ r

def Keeps (m : Hy ℝ) (u : Hy (FSeq 3 I)) : Prop :=
  OBall subpow (vsob 2) (u - buf m N u) (N⁻¹ ^ 3)

omit [Fintype I] in
lemma keeps {m : Hy ℝ} (hm : Width m) {u : Hy (FSeq 3 I)} (hu : Carrier u)
    (h : Ev (∀ p ∈ dyads N, ¬ Small (lpBand p u) (N⁻¹ ^ 3) → 3 * wt N p ≤ m)) :
    Keeps m u := by
  apply RBall.of_dyads_soft (hu.capped.mono fun h => h.sub (h.diag _))
  intro p hp
  have e : Ev (lpBand p (u - buf m N u) = lpBand p u - buf m N (lpBand p u)) :=
    .of_forall (by intro; rw [map_sub]; ext k : 1; simp only [Pi.sub_apply, lpBand_apply, buf_apply]; ring)
  refine RBall.congr ?_ (e.mono Eq.symm)
  by_cases g : Ev (Small (lpBand p u) (N⁻¹ ^ 3))
  · have a : OBall subpow (vsob 2) (lpBand p u) (N⁻¹ ^ 3) :=
      RBall.iff.mpr ⟨g.mono And.left, .of_le (.of_forall (wnorm_nonneg ..)) (g.mono And.right)⟩
    have hb : OBd subpow (vsob 2) (vsob 2) (buf (I := I) m N) 1 := by
      refine ⟨1, .of_forall (bd_diagOp zero_le_one (fun k => ?_)), .refl _⟩
      rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Wt.pos _ _).le (abs_bufSym_le_one ..)
    exact RBall.sub a (by simpa only [one_mul] using hb.ap a)
  · refine RBall.zero.congr ?_
    filter_upwards [h, ev_not.mpr g, hp, hp.one_le, hm.one, Freq.huge.one_lt] with _ h g hp hlo hm hn
    have hs := (supported_lpBand hlo u).mono
      (wide (by positivity) (by positivity) (by positivity) (h p hp g))
    rw [buf_eq hm hn.le hs, sub_self]

lemma choose {u : Hy (ℝ → FSeq 3 I)} (hu : ∀ t : Hy ℝ, Ev (t ∈ D) → Carrier (u t)) :
    ∃ m : Hy ℕ, Width (Nat.cast m) ∧ ∀ t : Hy ℝ, Ev (t ∈ D) → Keeps m (u t) := by
  obtain ⟨c, hc, hpos, h⟩ := GRel.uniform (R := subpow.Bound)
    (fun x : ℝ × ℝ => x.1 ∈ D ∧ x.2 ∈ dyads N ∧ ¬ Small (lpBand x.2 (u x.1)) (N⁻¹ ^ 3))
    (fun x => 3 * wt N x.2) (fun _ => 1) (by
      intro x hx
      obtain ⟨ht,hp⟩ := ev_and.mp hx
      obtain ⟨hp : Dyad _, hb⟩ := ev_and.mp hp
      by_cases g : x.2 ≐ₛ N
      · unfold wt
        fgrow [g]
      have b : OBall subpow (vsob 2) (lpBand x.2 (u x.1)) (N⁻¹ ^ 4) :=
        (((hu _ ht).tail hp g).dust_vsob (.band hp _) 2).tiny_big (Freq.tame.inv.pow _)
      obtain ⟨hw,h⟩ := RBall.iff.mp b
      exact (ev_not.mp hb (ev_and.mpr ⟨hw, by fgrow [h, pace]⟩)).elim)
  simp only [abs_one, mul_one] at h
  let m : Hy ℕ := ⌈c⌉₊
  have hm : Width (Nat.cast m) := by
    refine ⟨hpos.mono (fun h => ?_), .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (hpos.mono fun h => (Nat.ceil_lt_add_one h.le).le)) (by fgrow [hc])⟩
    exact_mod_cast (Nat.ceil_pos.mpr h : 1 ≤ m)
  refine ⟨m, hm, fun t ht => keeps hm (hu _ ht) ?_⟩
  filter_upwards [h, ht] with _ h ht
  exact fun p hp hb => ((le_abs_self _).trans (h (t,p) ⟨ht, hp, hb⟩)).trans (Nat.le_ceil _)

/-! ## Leading symbols read at a point -/

omit [Freq] in
lemma annihilate {a : MSym 3 I J} (hp : ∀ ξ, TPer (fun x => a (x,ξ))) (hc : ContDiff ℝ 2 a)
    {x : P} (hz : ∀ ξ, a (x,ξ) = 0)
    {u : FSeq 3 I} (hu : FinSupp u) (j : J) :
    vsynth (qt 0 a u) x j = 0 := by
  rw [← hu.sum_unit, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero ?_
  rintro ⟨l,i⟩ _
  rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
  refine smul_eq_zero_of_right _ ?_
  let f (y : P) := osc l y * a (y, freq l) j i
  have h : pr j (qt 0 a (unit (l,i))) = analyze f := by
    funext k
    change mat (qt 0 a) (k,j) (l,i) = _
    rw [mat_qt, qtCenter_zero]
    exact (analyze_osc_mul ..).symm
  have hf : TPer f := by
    intro y k
    simp only [f, tper_osc l y k, hp (freq l) y k]
  have ha : ContDiff ℝ 2 (fun y j i => a (y, freq l) j i) :=
    hc.comp (contDiff_id.prodMk contDiff_const)
  have hd : ContDiff ℝ 2 f :=
    (contDiff_osc _).mul (contDiff_pi.mp (contDiff_pi.mp ha j) i)
  rw [vsynth_apply, h, synth_analyze hf hd.continuous
    (summable_analyze (k := 2) hf hd (by norm_num))]
  simp [f, hz]

def tolerance : Hy ℝ := N ^ (-0.04 : ℝ)
local notation "δ" => tolerance

lemma slack : Ev (0 < δ) ∧ δ ≺ₛ 1 ∧ N⁻¹ ≺ₛ δ := by
  unfold tolerance
  constructor
  · fgrow [pace]
  exact ⟨by fgrow [pace], by fgrow [pace]⟩

variable {u : Hy (FSeq 3 I)} {T : Hy (FOp 3 I J)}
  {a : Hy (MSym 3 I J)} {m : ℝ} {x : Hy P}

lemma zero [QTAPI] [paint.Law] (hu : Carrier u) (ht : Lead paint subpow m T a)
    (hz : Ev (∀ ξ, a (x,ξ) = 0)) (j : Hy J) :
    ‖vsynth (T u) x j‖ ≲ₛ N ^ (m-1) := by
  have e : Ev (vsynth ((T - qt 0 a) u) x j = vsynth (T u) x j) := by
    filter_upwards [ht.sym.per, ht.sym.cd (j := 2) le_top, hz, hu.capped] with _ hp hc hz hu
    rw [LinearMap.sub_apply, map_sub, Pi.sub_apply, Pi.sub_apply,
      annihilate hp hc hz (hu.finSupp (finite_cap _)), sub_zero]
  vgrow [e, hu.price_ink ht.sub_qt x j]

def Cheap (m : ℝ) (x : Hy P) (a : Hy (MSym 3 I J)) : Prop :=
  ∃ b : Hy (MSym 3 I J), Symb subpow 1 0 m b ∧ Ev (∀ ξ, a (x, ξ) = δ • b (x, ξ))

lemma cheap [QTAPI] [paint.Law] (hu : Carrier u) (ht : Lead paint subpow m T a)
    (ha : Cheap m x a) (j : Hy J) :
    ‖vsynth (T u) x j‖ ≲ₛ δ * N ^ m := by
  obtain ⟨b,hb,e⟩ := ha
  have hb := Leading.qt_left hb
  have hz := zero hu (ht.sub (.of_leading (hb.rsmul slack.2.1.bound))) (x := x)
    (e.mono fun e ξ => by simp [e]) j
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, LinearMap.map_smul_of_tower,
    Pi.sub_apply, Pi.smul_apply] at hz
  have he : Ev (N^(m-1) = N^m * N⁻¹) :=
    pace.1.mono fun hn => by rw [Real.rpow_sub hn, Real.rpow_one, div_eq_mul_inv]
  vgrow! [hz, hu.price hb.std x j, he, slack]

/-! ## Freezing homogeneous data at a point -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Response (m : ℝ) (f : Hy (P → E)) :=
  Symb subpow 1 0 m (fun z : PS 3 => f z.2)

def check (ξ : P) (w : PS 3) := ξ + brk ξ • w.2

lemma profile (f : Hy (P → E))
    (h : ∀ ξ : Hy P, AllJetAt subpow (brk ξ ^ m) (fun w => f (check ξ w)) 0) :
    Response m f where
  periodic _ := .of_forall (by intros; exact fun _ _ => rfl)
  jetAt z _ k _ := by
    simpa only [symZoom, Micro.zoom, Real.rpow_one, check] using h z.2 k

abbrev Site := ℝ × P

def plant (a : ℝ → PS 3 → E) (z : Site) (ξ : P) :=
  homCut (a z.1) (z.2, ξ)

def place (z : Site) (w : PS 3) := (z.1,z.2,w.2)

lemma center (z : Hy Site) :
    AllJetAt subpow 1 (fun w => place z w - place z 0) 0 := by
  have h : AllJetAt subpow 1 (fun w : PS 3 => w) 0 := .id (by vgrow [])
  simpa [place] using
    (AllJetAt.prodMk (AllJetAt.zero (F := ℝ)) (AllJetAt.prodMk (AllJetAt.zero (F := P)) h.snd))

variable [Later] {g : Hy (ℝ → PS 3 → E)} {z z' : Hy Site}

lemma planted (hg : HomGood m g) (z : Hy Site) : Response m (plant g z) := by
  refine profile _ (fun ξ => ?_)
  exact ((hg.cut_zoom z.1 z.2 ξ).mono_budget sharp_le).comp_centered (f := place z) (center z)

def drift (r : ℝ) (g : ℝ → PS 3 → E) (z z' : Site) (ξ : P) :=
  r⁻¹ • (plant g z ξ - plant g z' ξ)

lemma low_drift [CompleteSpace E] (hg : HomGood m g) (h : ‖z-z'‖ ≲ₛ δ) :
    Response m (drift δ g z z') := by
  refine profile _ (fun ξ => ?_)
  have a : AllJetAt subpow δ (fun w => place z w - place z' w) 0 := by
    simp [place]
    change AllJetAt subpow δ (fun _ : PS 3 => ((z-z').1, (z-z').2, (0 : P))) 0
    exact .const (by vgrow [h])
  have b : AllJetAt subpow (brk ξ ^ m * δ)
      (fun w => plant g z (check ξ w) - plant g z' (check ξ w)) 0 := by
    refine a.comp_sub_centered (h := fun v => homCut (g v.1) (v.2.1, check ξ v.2))
      (center z) (center z') ?_
    intro v hv
    refine ((hg.cut_zoom v.1 v.2.1 ξ).mono_budget sharp_le).congr_point ?_
    filter_upwards [hv] with _ hv
    rcases hv with ⟨α,β,-,-,-,e⟩
    rw [← e]
    simp [place]
  exact (b.const_smul (.refl (δ⁻¹))).mono (by fgrow [])

/-! ## Buffer and modal exponentials -/

variable {M : Hy ℝ}

section
omit [Later]

lemma Response.sample {f : Hy (P → E)} (h : Response m f) (ξ : Hy P) :
    AllJetAt subpow (brk ξ ^ m) (fun w => f (check ξ w)) 0 := by
  simpa only [symZoom, Micro.zoom, Real.rpow_one, check] using h.allJetAt (0, ξ) trivial

lemma Width.symbol (h : Width M) : Response 0 (bufSym M N) := by
  have n : Ev (4*M < N) := by fgrow [h.bound, pace]
  have lo : 1 ≲ₛ M*N := by fgrow [h.one, pace]
  have hi : 1 ≲ₛ N/(4*M) := by fgrow [h.bound, h.one, pace]
  refine ((symb_lpLow lo).sub (symb_lpLow hi)).congr ?_
  exact n.mono fun hn => funext fun _ => by beta_reduce; rw [bufSym, ite_eq_left hn]; rfl

lemma Width.leading [DecidableEq I] (h : Width M) :
    Leading subpow 0 (buf (I := I) M N) (fun z => bufSym M N z.2 • 1) :=
  Leading.diag (q := fun ξ => Complex.ofReal (bufSym M N ξ))
    (h.symbol.map Complex.ofRealCLM)

def Patch (n M : ℝ) (ξ : P) := brk ξ ∈ Icc (n / (4*M)) (4*M*n)

variable {ξ : Hy P}

lemma Width.active (h : Width M) :
    Ev (∀ ξ, bufSym M N ξ ≠ 0 → Patch N M ξ) :=
  (h.one.and Freq.huge.one_lt).mono fun h _ => bufSym_support h.1 h.2.le

lemma Width.hard (h : Width M) (hx : Ev (Patch N M ξ)) :
    brk ξ ≐ₛ N := by
  fgrow [h.one, h.bound, pace, (ev_and.mp hx).1, (ev_and.mp hx).2]

def Safe (n M : ℝ) :=
  ∀ ξ, bufSym M n ξ ≠ 0 → ξ ≠ 0 ∧ 2 ≤ eucl ξ ∧ lpLowSym (n^2) ξ = 1

lemma Width.safe (h : Width M) : Ev (Safe N M) := by
  refine ev_forall.mpr fun ξ => ev_imp.mpr fun hn => ?_
  have b := h.hard ((h.active.and hn).mono fun h => h.1 ξ h.2)
  have e : Ev (eucl ξ ≤ N ^ 2) := by
    fgrow [b, pace, Ev.of_forall (eucl_le_brk ξ)]
  have r : Ev (2 ≤ eucl ξ) := by
    fgrow [b, pace, Ev.of_forall (eucl_le_brk ξ), Ev.of_forall (brk_le_one_add_eucl ξ),
      Ev.of_forall (eucl_nonneg ξ)]
  filter_upwards [r, e, pace.1] with _ r e hn
  exact ⟨fun hz => by norm_num [hz, eucl] at r, r, lpLowSym_eq_one (by positivity) e⟩

lemma exp_cost (w : Hy ℂ) (h : Ev (w.re ≤ 0)) : AllJetAt subpow 1 Complex.exp w := by
  have b : ‖Complex.exp w‖ ≲ₛ 1 :=
    .of_le (.of_forall (norm_nonneg _)) (h.mono fun h => by simpa [Complex.norm_exp])
  have e : AllJetAt subpow 1 (fun z => Complex.exp (-w + z)) w :=
    AllJetAt.comp_add_left _ (AllJetAt.of_compact (s := {(0 : ℂ)}) isCompact_singleton
      (fun _ _ => Complex.contDiff_exp.contDiffAt) (.of_forall (by simp)))
  simpa only [one_mul, ← Complex.exp_add, add_neg_cancel_left] using
    ((AllJetAt.const b).mul e)

def beater (n M : ℝ) (e : P → ℂ) (d : ℝ) (ξ : P) : ℂ :=
  bufSym M n ξ • Complex.exp (d • e ξ)

lemma Width.beat (h : Width M) {e : Hy (P → ℂ)} (he : Response 1 e)
    (hn : Ev (∀ ξ, (e ξ).re ≤ 0))
    {d : Hy ℝ} (hd : d ≲ₛ N⁻¹) (hp : Ev (0 ≤ d)) :
    Response 0 (beater N M e d) := by
  refine profile _ (fun ξ => ?_)
  by_cases hx : Ev (Patch N M ξ)
  · have a : AllJetAt subpow 1 (fun w => d • e (check ξ w)) 0 :=
      (he.sample ξ).const_smul hd |>.mono (by simp only [Real.rpow_one]; fgrow [h.hard hx])
    have b := a.comp_left (exp_cost _ (by
      filter_upwards [hn, hp] with _ hn hp
      simpa using mul_nonpos_of_nonneg_of_nonpos hp (hn (check ξ 0))))
    exact ((h.symbol.sample ξ).smul b).mono (by fgrow [])
  · refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr hx, h.active] with _ hx ha
    have hc : IsClosed {w | Patch N M (check ξ w)} :=
      isClosed_Icc.preimage (continuous_brk.comp (by unfold check; fun_prop))
    filter_upwards [hc.isOpen_compl.mem_nhds (by simpa [check])] with w hw
    rw [beater, not_ne_iff.mp (fun hb => hw (ha _ hb)), zero_smul]

end

/-! ## Frozen propagator -/

def seed (s : Sys I X) (S : Slot I J) (z : Site) (i : X.Cluster) (ξ : P) :=
  plant S.top z ξ * plant (s.proj i) z ξ

def mode (s : Sys I X) (S : Slot I J) (n M : ℝ) (z : Site) (d : ℝ) (i : X.Cluster) (ξ : P) :=
  beater n M (plant (s.eig i) z) d ξ • seed s S z i ξ

def song (s : Sys I X) (S : Slot I J) (n M : ℝ) (z : Site) (d : ℝ) (ξ : P) :=
  ∑ i, mode s S n M z d i ξ

variable {s : Hy (Sys I X)} {S : Hy (Slot I J)}

omit [Later] [Freq] in
lemma damp (hs : Modes s) (z : Hy Site) (i : X.Cluster) :
    Ev (∀ ξ, (plant (s.eig i) z ξ).re ≤ 0) := by
  have a : Ev (∀ ξ : P, (s.eig i z.1 (z.2, ξ)).re ≤ 0) := by
    cases i with
    | inl i =>
      exact .of_forall (by intros; simp [Sys.eig])
    | inr i =>
      filter_upwards [(hs.rate i).1, hs.length.nonneg] with _ h nn
      intro ξ
      simpa [Sys.eig] using mul_nonneg h.le (nn (z.2, ξ))
  exact a.mono fun h ξ => by simpa [plant, homCut] using
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (lpLowSym_le_one 1 ξ)) (h ξ)

lemma seed_good (hs : Modes s) (hS : HomGood m S.top) (z : Hy Site) (i : X.Cluster) :
    Response m (seed s S z i) :=
  ((planted hS z).mat_mul (planted (hs.proj i) z)).cong_order (add_zero m)

lemma song_good (hs : Modes s) (hS : HomGood m S.top) (hM : Width M)
    (z : Hy Site) {d : Hy ℝ} (hd : d ≲ₛ N⁻¹) (hp : Ev (0 ≤ d)) :
    Response m (song s S N M z d) :=
  SymOn.sum_apply (f := fun i y => mode s S N M z d i y.2) fun i _ =>
    ((hM.beat (planted (hs.eig i) z) (damp hs z i) hd hp).smul
      (seed_good hs hS z i)).cong_order (zero_add _)

def tree (s : Sys I X) (t : ℝ) := s.G t 0

section

omit [Freq] [Later]

variable {s : Sys I X} (S : Slot I J) {n M : ℝ} (z : Site)
    (hd : ∀ t w, w.2 ≠ 0 → Diagonal s t w) (h : Safe n M)

omit hd h in
lemma quiet (s : Sys I X) (d : ℝ) {ξ : P} (hn : bufSym M n ξ = 0) :
    song s S n M z d ξ = 0 := by
  simp [song, mode, beater, hn]

include hd h

lemma start (ξ : P) :
    song s S n M z 0 ξ = bufSym M n ξ • plant S.top z ξ := by
  classical
  by_cases hn : bufSym M n ξ = 0
  · rw [quiet _ _ _ _ hn, hn, zero_smul]
  obtain ⟨hx,he,-⟩ := h ξ hn
  have a : ∑ i, plant (s.proj i) z ξ = 1 := by
    simp only [plant, homCut_eq (z := (z.2, ξ)) he]
    exact (hd _ _ hx).total
  simp only [song, mode, beater, seed, zero_smul, Complex.exp_zero,
    ← Finset.smul_sum, ← Matrix.mul_sum, a, Matrix.mul_one]
  rw [smul_assoc, one_smul]

lemma song_deriv (ξ : P) (d : ℝ) :
    HasDerivAt (fun t => song s S n M z t ξ)
      (song s S n M z d ξ * plant (tree s) z ξ) d := by
  by_cases hn : bufSym M n ξ = 0
  · simp only [fun t => quiet S z s t hn, Matrix.zero_mul]
    exact hasDerivAt_const ..
  obtain ⟨hx,he,-⟩ := h ξ hn
  unfold song
  rw [Matrix.sum_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have e : plant (s.proj i) z ξ * plant (tree s) z ξ =
      plant (s.eig i) z ξ • plant (s.proj i) z ξ := by
    simp only [plant, homCut_eq (z := (z.2, ξ)) he]
    exact (hd _ _ hx).proj_G i
  unfold mode seed
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, smul_smul]
  refine HasDerivAt.smul_const ?_ _
  have a := (((hasDerivAt_id' d).smul_const (plant (s.eig i) z ξ)).cexp).const_smul (bufSym M n ξ)
  rw [one_smul, ← smul_mul_assoc] at a
  exact a

end

def play (s : Sys I X) (S : Slot I J) (n M : ℝ) (z : Site) (d : ℝ) :=
  mmulOp (fun k => song s S n M z d (freq k))

def play' (s : Sys I X) (S : Slot I J) (n M : ℝ) (z : Site) (d : ℝ) :=
  mmulOp (fun k => song s S n M z d (freq k) * plant (tree s) z (freq k))

section

variable [QTAPI] [paint.Law] (hs : SoundSys paint s) (hS : SoundSlot paint m S) (hM : Width M)
    {t d : Hy ℝ}

include hs hS hM

lemma arrival (hz : ‖(t,x) - z‖ ≲ₛ δ) (hu : Carrier u) (j : Hy J) :
    ‖S.read t (buf M N u) x j - vsynth (play s S N M z 0 u) x j‖ ≲ₛ δ * N ^ m := by
  classical
  have f := (((hS.lead t).mono_budget sharp_le).comp (.of_leading hM.leading)).cong_order (add_zero _)
  have g := song_good hs.toModes hS.top hM z (d := 0) (by fgrow []) (.of_forall le_rfl)
  have b := hM.symbol.smul (low_drift hS.top hz)
  have k := cheap hu (x := x) (f.sub (.of_leading (Leading.freq_mul g)))
    ⟨_, b.cong_order (zero_add _), ?_⟩ j
  · simp only [LinearMap.sub_apply, map_sub, Pi.sub_apply] at k
    exact k
  · filter_upwards [hs.diagonal, hM.safe, slack.1] with _ hd hm hδ
    intro ξ
    rw [Pi.sub_apply, Matrix.mul_smul, Matrix.mul_one, start S z hd hm, drift,
      smul_comm δ, smul_inv_smul₀ hδ.ne', smul_sub]
    rfl

omit hs hM in
lemma cutoff_error (hm : m = -1 ∨ m = 0)
    (hk : Keeps M u) (t : Hy ℝ) (x : Hy P) (j : Hy J) :
    ‖S.read t u x j - S.read t (buf M N u) x j‖ ≲ₛ δ * N ^ m := by
  have a := hS.toSmoothSlot.read_cost (by norm_num : (1.5:ℝ) < 2)
    (hk.vsob_weak (by rcases hm with rfl|rfl <;> norm_num)) t x j
  simp only [Slot.read, map_sub, Pi.sub_apply] at a ⊢
  refine a.trans ?_
  rcases hm with rfl | rfl <;> fgrow [slack, pace]

lemma travel (hd : d ≲ₛ N⁻¹) (hp : Ev (0 ≤ d)) (hz : ‖(t,x) - z‖ ≲ₛ δ)
    (hu : Carrier u) (j : Hy J) :
    ‖vsynth (play s S N M z d (s.lin N t u) - play' s S N M z d u) x j‖
      ≲ₛ δ * N ^ (m+1) := by
  have g := song_good hs.toModes hS.top hM z hd hp
  have b : HomGood 1 (tree s) := hs.tree
  have f := (Lead.of_leading (Leading.freq_mul g)).comp ((hs.lin_lead t).mono_budget sharp_le)
  have f' := Leading.freq_mul (f := fun ξ => song s S N M z d ξ * plant (tree s) z ξ)
    (g.mat_mul (planted b z))
  have k := cheap hu (x := x) (f.sub (.of_leading f'))
    ⟨_, g.mat_mul (low_drift b hz), ?_⟩ j
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply] at k
    exact k
  filter_upwards [hM.safe, slack.1] with _ hm hδ
  intro ξ
  rw [Pi.sub_apply, drift, ← Matrix.mul_smul, smul_inv_smul₀ hδ.ne', Matrix.mul_sub]
  by_cases hn : bufSym M N ξ = 0
  · simp [quiet S z s d hn]
  rw [(hm _ hn).2.2, one_pow, one_smul]
  rfl

end

section

omit [Freq] [Later]

local notation "K" => Λ 3
local notation "B" => K → Matrix J I ℂ

omit [Fintype J] in
lemma concert {R : Finset K} {f : B} (hf : ∀ k ∉ R, f k = 0)
    (u : FSeq 3 I) (x : P) (j : J) :
    vsynth (mmulOp f u) x j =
      ∑ k ∈ R, osc k x * ∑ i, f k j i * u (k,i) := by
  rw [vsynth_apply]
  have a (k) : pr j (mmulOp f u) k = ∑ i, f k j i * u (k,i) :=
    congrFun (vecAt_mmulOp ..) j
  have h (k) (hk : k ∉ R) : pr j (mmulOp f u) k = 0 := by simp [a, hf k hk]
  have hs := hasSum_synth (hasSum_sum_of_ne_finset_zero h).summable x
  simp only [← a]
  exact hs.unique (hasSum_sum_of_ne_finset_zero (by intros; rw [h _ ‹_›, mul_zero]))

lemma recital {R : Finset K} (f : ℝ → B) (g : B) (t : ℝ)
    (hf : ∀ s k, k ∉ R → f s k = 0) (hg : ∀ k ∉ R, g k = 0)
    (hd : ∀ k, HasDerivAt (fun s => f s k) (-g k) t)
    {u v : ℝ → FSeq 3 I} (hu : PathDerivOn D u v) (ht : t ∈ D)
    (x : P) (j : J) :
    HasDerivWithinAt (fun s => vsynth (mmulOp (f s) (u s)) x j)
      (vsynth (mmulOp (f t) (v t) - mmulOp g (u t)) x j) D t := by
  simp only [map_sub, Pi.sub_apply, concert (hf _), concert hg,
    ← Finset.sum_sub_distrib, ← mul_sub]
  refine HasDerivWithinAt.fun_sum (fun k _ => .const_mul _
    (HasDerivWithinAt.fun_sum (fun i _ => ?_)))
  have h : HasDerivAt (fun s => f s k j i) (-(g k j i)) t :=
    (Matrix.entryLinearMap ℝ ℂ j i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (hd k)
  rw [sub_eq_add_neg, add_comm, ← neg_mul]
  exact h.hasDerivWithinAt.mul (hu _ _ ht)

def Confined (n M : ℝ) := ∃ R : Finset K, ∀ k ∉ R, bufSym M n (freq k) = 0

lemma confined {n M : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ M) : Confined n M := by
  have h := finite_fball (I := Unit) (4*M*n)
  refine ⟨(h.image Prod.fst).toFinset, fun k hk => ?_⟩
  by_contra g
  exact hk ((h.image Prod.fst).mem_toFinset.mpr ⟨(k,()), (bufSym_support hm hn g).2, rfl⟩)

lemma temporal {s : Sys I X} (S : Slot I J) {n M : ℝ} (z : Site)
    (hs : ∀ t w, w.2 ≠ 0 → Diagonal s t w) (h : Safe n M) (hc : Confined n M)
    {u v : ℝ → FSeq 3 I} (hu : PathDerivOn D u v)
    (τ : ℝ) (x : P) (j : J) (t : ℝ) (ht : t ∈ D) :
    HasDerivWithinAt (fun t => vsynth (play s S n M z (τ-t) (u t)) x j)
      (vsynth (play s S n M z (τ-t) (v t) - play' s S n M z (τ-t) (u t)) x j) D t := by
  obtain ⟨R,hR⟩ := hc
  refine recital (R := R) (fun t k => song s S n M z (τ-t) (freq k))
    (fun k => _ * plant (tree s) z (freq k)) t
    (fun _ k hk => quiet _ _ _ _ (hR k hk))
    (fun k hk => by rw [quiet _ _ _ _ (hR k hk), Matrix.zero_mul])
    ?_ hu ht x j
  intro k
  have d := (song_deriv S z hs h (freq k) (τ-t)).scomp t
    (h := fun t => τ-t) ((hasDerivAt_id' t).const_sub τ)
  rw [neg_one_smul] at d
  exact d

end

/-! ## The freezing estimate -/

omit [Later] in
lemma glide {a b : Hy ℝ} (ha : Ev (a ∈ D)) (hb : Ev (b ∈ D)) (hab : Ev (a ≤ b))
    {f g : Hy (ℝ → ℂ)} {r : Hy ℝ}
    (h : Ev (∀ t ∈ D, HasDerivWithinAt f (g t) D t))
    (hg : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → Ev (t ∈ D) → ‖g t‖ ≲ₛ r) :
    ‖f b - f a‖ ≲ₛ r * (b-a) := by
  have hs : Ev (Icc a b ⊆ D) := filter_all _i => Icc_subset_Icc (¡ha).1 (¡hb).2
  obtain ⟨C,hC,_,hm⟩ := GRel.uniform (fun t => t ∈ Icc a b) (fun t => ‖g t‖) (fun _ => r)
    (fun t ht => hg t ht (filter_all _i => (¡hs) ¡ht))
  have e : Ev (‖f b - f a‖ ≤ (C * |r|) * ‖b-a‖) := by
    filter_upwards [hs, hm, h, hab] with _ hs hm h hab
    exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (h t (hs ht)).mono hs) (by simpa using hm) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  vgrow [e, hC]

variable {A A' : Hy (ℝ → FSeq 3 I)}

structure Line (s : Hy (Sys I X)) (A A' : Hy (ℝ → FSeq 3 I)) : Prop where
  deriv : Ev (PathDerivOn D A A')
  wave (t : Hy ℝ) : Ev (t ∈ D) → Carrier (A t)
  diff (t : Hy ℝ) : Ev (t ∈ D) → Carrier (A' t - s.lin N t (A t))

omit [Later] in
lemma trans {a b c : Hy ℂ} {r : Hy ℝ}
    (h : ‖a-b‖ ≲ₛ r) (g : ‖b-c‖ ≲ₛ r) : ‖a-c‖ ≲ₛ r :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub a b c))).trans
    (h.add g)

variable [QTAPI]

lemma speed [paint.Law] (hs : SoundSys paint s) (hS : SoundSlot paint m S) (hM : Width M) (h : Line s A A')
    {t d : Hy ℝ} (ht : Ev (t ∈ D)) (hz : ‖(t,x) - z‖ ≲ₛ δ)
    (hd : d ≲ₛ N⁻¹) (hp : Ev (0 ≤ d)) (j : Hy J) :
    ‖vsynth (play s S N M z d (A' t) - play' s S N M z d (A t)) x j‖
      ≲ₛ δ * N ^ (m+1) := by
  have f : StdOp subpow m (play s S N M z d) :=
    (Leading.freq_mul (song_good hs.toModes hS.top hM z hd hp)).std
  have e := (h.diff t ht).price f x j
  have b := travel hs hS hM hd hp hz (h.wave t ht) j
  simp only [map_sub, Pi.sub_apply] at e b ⊢
  have p : N ^ m ≲ₛ δ * N ^ (m+1) := by
    fgrow [pace.1.mono (fun hn => Real.rpow_add_one hn.ne' m), slack, pace]
  exact trans (e.trans p) b

lemma hit [paint.Law] (hs : SoundSys paint s) (hS : SoundSlot paint m S) (hm : m = -1 ∨ m = 0)
    (hM : Width M) (h : Line s A A')
    {a b : Hy ℝ} (hk : Keeps M (A b))
    (ha : Ev (a ∈ D)) (hb : Ev (b ∈ D))
    (hab : Ev (a ≤ b)) (hl : b-a ≲ₛ N⁻¹) (hz : ‖(b,x) - z‖ ≲ₛ δ) (j : Hy J) :
    ‖S.read b (A b) x j - vsynth (play s S N M z (b-a) (A a)) x j‖ ≲ₛ δ * N ^ m := by
  refine trans (cutoff_error hS hm hk _ _ _) (trans (arrival hs hS hM hz (h.wave b hb) j) ?_)
  have he := glide ha hb hab (r := δ * N^(m+1)) (filter_all _i =>
    temporal S z ¡(hs.diagonal) ¡(hM.safe)
      (confined (¡(Freq.huge.one_lt)).le ¡(hM.one)) ¡(h.deriv) b x j) ?_
  · simp only [sub_self] at he
    exact he.trans (by fgrow [hl, pace.1.mono (fun hn => Real.rpow_add_one hn.ne' m)])
  intro t ht ht'
  have hp : Ev (0 ≤ b-t) := ht.mono fun h => sub_nonneg.mpr h.2
  have hd : b-t ≲ₛ N⁻¹ :=
    (Budget.Bound.of_le hp (ht.mono fun h => sub_le_sub_left h.1 b)).trans hl
  apply speed hs hS hM h ht' _ hd hp
  have e : Ev ((t,x) - z = ((b,x) - z) - (b-t, (0 : P))) := by
    exact .of_forall (by intro; ext <;> simp)
  vgrow [e, hz, hd, slack]

/-! ## Enlarge the time range a little (after fixing a trajectory). -/
omit [Later] [QTAPI] in
lemma widen (p : Hy (ℝ → Prop)) (h : ∀ r : Hy ℝ, r ≲ₛ 1 → Ev (p r)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ 1 ≺ₛ r ∧ Ev (p r) := by
  obtain ⟨c, hc, hp, hb⟩ := GRel.uniform (R := subpow.Little) (fun r => ¬ p r) (fun _ => 1)
    (fun r => r) (fun r hr => .inr fun ha => ev_not.mp hr (h r ha))
  let r : Hy ℝ := c⁻¹ / 2
  refine ⟨r, hp.mono (fun h => by unfold r; positivity), by unfold r; fgrow [hc, hp], ?_⟩
  filter_upwards [hp, hb] with _ hp hb
  by_contra hn
  have hr := hb r hn
  unfold r at hr
  rw [abs_one, abs_of_pos (by positivity), ← mul_div_assoc, mul_inv_cancel₀ hp.ne'] at hr
  norm_num at hr

def Trust (s : Hy (Sys I X)) (S : Hy (Slot I J)) (A : Hy (ℝ → FSeq 3 I))
    (m : ℝ) (M r : Hy ℝ) : Prop :=
  ∀ (z : Hy Site) (a b : Hy ℝ) (x : Hy P) (j : Hy J), Ev (a ∈ D) → Ev (b ∈ D) →
    Ev (a ≤ b) → N * (b-a) ≺₀[subpow] r → Ev (‖(b,x) - z‖ ≤ δ) →
    ‖N ^ (-m) • S.read b (A b) x j -
      N ^ (-m) • vsynth (play s S N M z (b-a) (A a)) x j‖ ≺ₛ 1

lemma trust (hs : Good s) (hS : SlotGood m S) (hm : m = -1 ∨ m = 0)
    (hM : Width M) (h : Line s A A') (hk : ∀ t : Hy ℝ, Ev (t ∈ D) → Keeps M (A t)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ 1 ≺ₛ r ∧ Trust s S A m M r := by
  refine Exists.elim (widen (fun r =>
    ∀ a ∈ D, ∀ b ∈ D, a ≤ b → N * (b-a) ≤ r →
    ∀ z x, ‖(b,x) - z‖ ≤ δ → ∀ j,
    ‖N ^ (-m) • S.read b (A b) x j -
      N ^ (-m) • vsynth (play s S N M z (b-a) (A a)) x j‖ ≤ Real.sqrt δ) ?_) ?_
  swap
  · rintro r ⟨hp,hr,hb⟩
    refine ⟨r,hp,hr,?_⟩
    intro z a b x j ha hd hab hl hz
    have hl' : Ev (N * (b-a) ≤ r) := by fgrow [hl, hp]
    have e : Ev _ := filter_all _i => (¡hb) a ¡ha b ¡hd ¡hab ¡hl' z x ¡hz j
    vgrow [e, slack]
  · intro r hr
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha =>
      ev_forall.mpr fun b => ev_imp.mpr fun hb => ev_imp.mpr fun hab => ev_imp.mpr fun hl =>
      ev_forall.mpr fun z => ev_forall.mpr fun x => ev_imp.mpr fun hz =>
      ev_forall.mpr fun j => ?_
    have len : b-a ≲ₛ N⁻¹ := by
      fgrow [hab.mono (fun h => sub_nonneg.mpr h), hl, hr, pace]
    have b := hit hs.sound hS.sound hm hM h (hk b hb) ha hb hab len
      (.of_le (.of_forall (norm_nonneg _)) hz) j
    simp only [← smul_sub]
    vgrow [b, slack, pace.1.mono (fun hn => Real.rpow_neg hn.le m)]

end Freeze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
