module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffBasic
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

open Filter Topology

namespace AnalyticBall

section

namespace AnalyticGauge

/-- A sequence of radii for testing completeness. -/
structure DecayRate (d : ℕ → ℝ) : Prop where
  anti : Antitone d
  tends : Tendsto d atTop (𝓝 0)

theorem DecayRate.nn {d} (h : DecayRate d) (n : ℕ) : 0 ≤ d n :=
  le_of_tendsto h.tends ((eventually_ge_atTop n).mono fun _ hm => h.anti hm)

theorem DecayRate.geom {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) (hlt : c < 1) :
    DecayRate (fun n => c^n * r) where
  anti _ _ hm := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc hlt.le hm) hr
  tends := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hc hlt).mul_const r

theorem DecayRate.scale {d} (h : DecayRate d) {C : ℝ} (hC : 0 ≤ C) :
    DecayRate (fun n => C * d n) where
  anti _ _ hm := mul_le_mul_of_nonneg_left (h.anti hm) hC
  tends := by simpa only [mul_zero] using h.tends.const_mul C

end AnalyticGauge

variable [Scale]

/-- A budget (`B`) together with a notion of analytic plot.
See `AnalyticGauge.Good` for their properties. -/
@[ext] structure AnalyticGauge (X : Type*) where
  B : X → ℝ → Prop
  Plot : (𝓡 → X) → Prop

namespace AnalyticGauge

variable {X Y : Type*} {w : AnalyticGauge X} {v : AnalyticGauge Y}
  {ι : Type*} {Z : ι → Type*}

def prod (w : AnalyticGauge X) (v : AnalyticGauge Y) : AnalyticGauge (X × Y) where
  B x r := w.B x.1 r ∧ v.B x.2 r
  Plot f := w.Plot (fun t => (f t).1) ∧ v.Plot (fun t => (f t).2)

def pi (w : ∀ i, AnalyticGauge (Z i)) : AnalyticGauge (∀ i, Z i) where
  B x r := ∀ i, (w i).B (x i) r
  Plot f := ∀ i, (w i).Plot (fun t => f t i)

/-- Replace the budget (typically making it more stringent). -/
def restrict (w : AnalyticGauge X) (b : X → ℝ → Prop) : AnalyticGauge X := ⟨b, w.Plot⟩

/-- Multiply the allowances by `C` (normally nonnegative). -/
def discount (w : AnalyticGauge X) (C : ℝ) : AnalyticGauge X :=
  w.restrict fun x r => w.B x (C * r)

/-- Pull budget and plot test back along `p`. -/
def pull (w : AnalyticGauge Y) (p : X → Y) : AnalyticGauge X where
  B x := w.B (p x)
  Plot f := w.Plot (fun t => p (f t))

def std (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝓡 E] : AnalyticGauge E where
  B x r := ‖x‖ ≤ r
  Plot := Disc

/-- A function-space budget; plots tested pointwise on `S`. -/
def table {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (S : Set ι) (b : (ι → E) → ℝ → Prop) : AnalyticGauge (ι → E) where
  B := b
  Plot f := ∀ i ∈ S, Disc (fun t => f t i)

/-- Convergence in budget. -/
def Lim (w : AnalyticGauge X) [Sub X] (u : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, w.B (u n - x) ε

/-! ## Budget laws -/

variable [AddCommGroup X] [Module 𝓡 X] [AddCommGroup Y] [Module 𝓡 Y]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Module 𝓡 (Z i)]

/-- Basic laws. Budgets at negative radii are never needed; these may
simply be false (but we don't require this). -/
structure Laws (b : X → ℝ → Prop) : Prop where
  zero : b 0 0
  mono : ∀ {x r s}, b x r → r ≤ s → b x s
  add : ∀ {x y r}, b x r → b y r → b (x + y) r
  smul : ∀ {x r}, b x r → ∀ a : 𝓡, b (a • x) (‖a‖ * r)
  radial : ∀ {x r}, 0 ≤ r → (∀ s > r, b x s) → b x r

/-- Full laws for the analytic solver. In particular, the budget
is complete and we have Cauchy estimates (see `expand`). -/
structure Good (w : AnalyticGauge X) : Prop extends Laws w.B where
  complete : ∀ {r}, DecayRate r →
    ∀ {u : ℕ → X}, (∀ n, w.B (u (n+1) - u n) (r n)) → ∃ x, ∀ n, w.B (x - u n) (r n)
  plot_const : ∀ x, w.Plot (fun _ => x)
  plot_add : ∀ {f g}, w.Plot f → w.Plot g → w.Plot (fun z => f z + g z)
  plot_smul : ∀ {a : 𝓡 → 𝓡} {f}, Disc a → w.Plot f → w.Plot (fun z => a z • f z)
  /-- Plots closed under pointwise budget limits. -/
  plot_lim : ∀ {u : ℕ → 𝓡 → X} {f}, (∀ n, w.Plot (u n)) →
    (∀ z, ‖z‖ < 1 → w.Lim (fun n => u n z) (f z)) → w.Plot f
  /-- A bounded plot admits a series expansion with sharp bounds
  on coefficients and remainders. Coefficients need not be unique. -/
  expand : ∀ {f r}, 0 ≤ r → w.Plot f → (∀ z, ‖z‖ < 1 → w.B (f z) r) →
    ∃ c : ℕ → X, c 0 = f 0 ∧ (∀ n, w.B (c n) r) ∧
      ∀ z, ‖z‖ < 1 → ∀ n, w.B (f z - ∑ k ∈ Finset.range n, z^k • c k) (‖z‖^n * r)

variable {b : X → ℝ → Prop} {r s C : ℝ} {x y z : X} {u : ℕ → X}

namespace Laws
variable (h : Laws b)
include h

theorem zero' (hr : 0 ≤ r) : b 0 r := h.mono h.zero hr

theorem refl (hr : 0 ≤ r) : b (x - x) r := by rw [sub_self]; exact h.zero' hr

theorem neg (hx : b x r) : b (-x) r := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h.smul hx (-1)

theorem sub (hx : b x r) (hy : b y r) : b (x - y) r :=
  sub_eq_add_neg x y ▸ h.add hx (h.neg hy)

theorem symm (hxy : b (x-y) r) : b (y-x) r :=
  neg_sub x y ▸ h.neg hxy

theorem trans (hxy : b (x-y) r) (hyz : b (y-z) r) : b (x-z) r :=
  sub_add_sub_cancel x y z ▸ h.add hxy hyz

theorem of_sub (hxy : b (x-y) r) (hy : b y r) : b x r :=
  sub_add_cancel x y ▸ h.add hxy hy

theorem sum {s : Finset ι} {f : ι → X}
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, b (f i) r) : b (∑ i ∈ s, f i) r :=
  Finset.sum_induction f (fun x => b x r) (fun _ _ => h.add) (h.zero' hr) hf

theorem chain {d : ℕ → ℝ} (hd : DecayRate d)
    (hu : ∀ n, b (u (n+1) - u n) (d n)) ⦃n m : ℕ⦄ (hnm : n ≤ m) :
    b (u m - u n) (d n) := by
  induction m, hnm using Nat.le_induction with
  | base => exact h.refl (hd.nn n)
  | succ m hm ih => exact h.trans (h.mono (hu m) (hd.anti hm)) ih

theorem step (hr : 0 ≤ r) (hx : b x r) {z : 𝓡} (hz : ‖z‖ ≤ 1) : b (z • x) r :=
  h.mono (h.smul hx z) (mul_le_of_le_one_left hr hz)

/-- Normalize to unit. -/
theorem factor (hr : 0 < r) (hx : b x r) :
    ∃ (s : 𝓡) (y : X), ‖s‖ = r ∧ b y 1 ∧ s • y = x := by
  obtain ⟨s, hs⟩ := NormSurj.exists_eq (K := 𝓡) hr
  have h0 : s ≠ 0 := norm_pos_iff.mp (hs.symm ▸ hr)
  refine ⟨s, s⁻¹ • x, hs, ?_, smul_inv_smul₀ h0 _⟩
  simpa only [norm_inv, hs, inv_mul_cancel₀ hr.ne'] using h.smul hx (s⁻¹)

end Laws

variable {f g : 𝓡 → X}

theorem Laws.of_lim (h : Laws w.B) (hr : 0 ≤ r) (hl : w.Lim u x)
    (hu : ∀ᶠ n in atTop, w.B (u n) r) : w.B x r := by
  refine h.radial hr fun ε hε => ?_
  obtain ⟨n, hn, hn'⟩ := (hu.and (hl ε (hr.trans_lt hε))).exists
  exact h.of_sub (h.symm hn') (h.mono hn hε.le)

theorem Laws.lim (h : Laws w.B) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hu : ∀ n, w.B (x - u n) (d n)) : w.Lim u x :=
  fun _ hε => (hd.eventually (ge_mem_nhds hε)).mono fun n hn => h.mono (h.symm (hu n)) hn

theorem Good.plot_congr (hw : w.Good) (hf : w.Plot f) (h : ∀ z, ‖z‖ < 1 → f z = g z) :
    w.Plot g :=
  hw.plot_lim (fun _ => hf) fun z hz _ he => .of_forall fun _ => by
    rw [h z hz]
    exact hw.refl he.le

theorem Good.plot_neg (hw : w.Good) (hf : w.Plot f) : w.Plot (fun z => -f z) :=
  hw.plot_congr (hw.plot_smul (.const (-1)) hf) fun _ _ => neg_one_smul _ _

theorem Good.plot_sub (hw : w.Good) (hf : w.Plot f) (hg : w.Plot g) :
    w.Plot (fun z => f z - g z) :=
  hw.plot_congr (hw.plot_add hf (hw.plot_neg hg)) fun _ _ => (sub_eq_add_neg _ _).symm

theorem Good.schwarz (hw : w.Good) (hr : 0 ≤ r) (hf : w.Plot f)
    (hb : ∀ z, ‖z‖ < 1 → w.B (f z) r) {t : 𝓡} (ht : ‖t‖ < 1) :
    w.B (f t - f 0) (‖t‖ * r) := by
  obtain ⟨c, hc, _, h⟩ := hw.expand hr hf hb
  simpa only [Finset.sum_range_one, pow_zero, one_smul, hc, pow_one] using h t ht 1

/-- Linear approximation and quadratic remainder, including sharp
bounds. See also `Firm.linear` (identifies the slope). -/
theorem Good.linear_approx (hw : w.Good) (hr : 0 ≤ r) (hf : w.Plot f)
    (hb : ∀ z, ‖z‖ < 1 → w.B (f z - f 0) r) :
    ∃ v, w.B v r ∧ ∀ z, ‖z‖ < 1 → w.B (f z - f 0 - z • v) (‖z‖ ^ 2 * r) := by
  obtain ⟨c, h0, cost, rem⟩ := hw.expand hr (hw.plot_sub hf (hw.plot_const _)) hb
  refine ⟨_, cost 1, fun z hz => ?_⟩
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, h0, sub_self, smul_zero,
    zero_add, pow_one] using rem z hz 2

omit [Module 𝓡 X] [Module 𝓡 Y] in
theorem lim_prod {u : ℕ → X × Y} {x} (h : (w.prod v).Lim u x) :
    w.Lim (fun n => (u n).1) x.1 ∧ v.Lim (fun n => (u n).2) x.2 :=
  ⟨fun _ he => (h _ he).mono fun _ hn => hn.1, fun _ he => (h _ he).mono fun _ hn => hn.2⟩

variable {w' : AnalyticGauge X}

omit [AddCommGroup X] [Module 𝓡 X] in
theorem eq_of_iff (h : ∀ x r, w.B x r ↔ w'.B x r) (e : ∀ f, w.Plot f ↔ w'.Plot f) :
    w = w' :=
  AnalyticGauge.ext (funext₂ fun x r => propext (h x r)) (funext fun f => propext (e f))

theorem repack (hw : w.Good) (h : ∀ x r, w'.B x r ↔ w.B x r)
    (e : ∀ f, w'.Plot f ↔ w.Plot f) : w'.Good :=
  (eq_of_iff h e).symm ▸ hw

/-! ## Products -/

theorem Good.prod (hw : w.Good) (hv : v.Good) : (w.prod v).Good where
  zero := ⟨hw.zero, hv.zero⟩
  mono h hr := ⟨hw.mono h.1 hr, hv.mono h.2 hr⟩
  add h h' := ⟨hw.add h.1 h'.1, hv.add h.2 h'.2⟩
  smul h a := ⟨hw.smul h.1 a, hv.smul h.2 a⟩
  radial hr h :=
    ⟨hw.radial hr fun _ hs => (h _ hs).1, hv.radial hr fun _ hs => (h _ hs).2⟩
  complete {_} hd {u} h := by
    obtain ⟨x, hx⟩ := hw.complete hd (u := fun n => (u n).1) (fun n => (h n).1)
    obtain ⟨y, hy⟩ := hv.complete hd (u := fun n => (u n).2) (fun n => (h n).2)
    exact ⟨(x, y), fun n => ⟨hx n, hy n⟩⟩
  plot_const x := ⟨hw.plot_const _, hv.plot_const _⟩
  plot_add h h' := ⟨hw.plot_add h.1 h'.1, hv.plot_add h.2 h'.2⟩
  plot_smul ha h := ⟨hw.plot_smul ha h.1, hv.plot_smul ha h.2⟩
  plot_lim h hl :=
    ⟨hw.plot_lim (fun n => (h n).1) (fun z hz => (lim_prod (hl z hz)).1),
     hv.plot_lim (fun n => (h n).2) (fun z hz => (lim_prod (hl z hz)).2)⟩
  expand hr h hb := by
    obtain ⟨c, hc, hc1, hc2⟩ := hw.expand hr h.1 (fun z hz => (hb z hz).1)
    obtain ⟨d, hd, hd1, hd2⟩ := hv.expand hr h.2 (fun z hz => (hb z hz).2)
    refine ⟨fun n => (c n, d n), Prod.ext hc hd, fun n => ⟨hc1 n, hd1 n⟩, fun z hz n => ⟨?_,?_⟩⟩
    · rw [Prod.fst_sub, Prod.fst_sum]
      exact hc2 z hz n
    · rw [Prod.snd_sub, Prod.snd_sum]
      exact hd2 z hz n

theorem good_pi {w : ∀ i, AnalyticGauge (Z i)} (hw : ∀ i, (w i).Good) : (pi w).Good where
  zero i := (hw i).zero
  mono h hr i := (hw i).mono (h i) hr
  add h h' i := (hw i).add (h i) (h' i)
  smul h a i := (hw i).smul (h i) a
  radial hr h i := (hw i).radial hr fun _ hs => h _ hs i
  complete {_} hd {u} h := by
    choose x hx using fun i =>
      (hw i).complete hd (u := fun n => u n i) (fun n => h n i)
    exact ⟨x, fun n i => hx i n⟩
  plot_const x i := (hw i).plot_const _
  plot_add h h' i := (hw i).plot_add (h i) (h' i)
  plot_smul ha h i := (hw i).plot_smul ha (h i)
  plot_lim h hl i :=
    (hw i).plot_lim (fun n => h n i)
      (fun z hz _ he => (hl z hz _ he).mono fun _ hd => hd i)
  expand hr h hb := by
    choose c hc hc1 hc2 using fun i => (hw i).expand hr (h i) (fun z hz => hb z hz i)
    refine ⟨fun n i => c i n, funext hc, fun n i => hc1 i n, fun z hz n i => ?_⟩
    rw [Pi.sub_apply, Finset.sum_apply]
    exact hc2 i z hz n

/-! ## Rescaling -/

theorem Laws.radial_mul (h : Laws b) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (he : ∀ s > r, b x (C * s)) : b x (C * r) := by
  rcases eq_or_lt_of_le hC with h0|h0
  · simpa only [← h0, zero_mul] using he (r+1) (lt_add_one _)
  refine h.radial (mul_nonneg hC hr) fun t ht => ?_
  rw [← mul_div_cancel₀ t h0.ne']
  exact he _ ((lt_div_iff₀' h0).mpr ht)

theorem Laws.discount (h : Laws w.B) (hC : 0 ≤ C) : Laws (w.discount C).B where
  zero := by change w.B _ _; rw [mul_zero]; exact h.zero
  mono hx hr := h.mono hx (mul_le_mul_of_nonneg_left hr hC)
  add hx hy := h.add hx hy
  smul hx a := by change w.B _ _; rw [mul_left_comm]; exact h.smul hx a
  radial hr he := h.radial_mul hr hC he

theorem Lim.undiscount (hl : (w.discount C).Lim u x) (h : Laws w.B) : w.Lim u x := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ, 0 < δ ∧ C * δ ≤ ε := by
    rcases le_or_gt C 0 with hC | hC
    · exact ⟨1, one_pos, (mul_one _).trans_le (hC.trans hε.le)⟩
    · exact ⟨ε / C, div_pos hε hC, (mul_div_cancel₀ _ hC.ne').le⟩
  exact (hl δ hδ).mono fun _ hn => h.mono hn hδε

theorem Good.discount (hw : w.Good) (hC : 0 ≤ C) : (w.discount C).Good where
  toLaws := hw.toLaws.discount hC
  complete {_} hd {_} hu := hw.complete (hd.scale hC) hu
  plot_const := hw.plot_const
  plot_add := hw.plot_add
  plot_smul := hw.plot_smul
  plot_lim h hl := hw.plot_lim h fun z hz => (hl z hz).undiscount hw.toLaws
  expand hr h hb := by
    obtain ⟨c, hc, hc1, hc2⟩ := hw.expand (mul_nonneg hC hr) h hb
    refine ⟨c, hc, hc1, fun z hz n => ?_⟩
    change w.B _ _
    rw [mul_left_comm]
    exact hc2 z hz n

/-! ## Normed spaces -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

theorem std_B {x : E} : (std E).B x r ↔ ‖x‖ ≤ r := Iff.rfl

theorem std_lim {u : ℕ → E} {x : E} :
    (std E).Lim u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · refine (h _ (half_pos hε)).mono fun n hn => ?_
    rw [dist_eq_norm]
    exact (std_B.mp hn).trans_lt (half_lt_self hε)
  · refine (h ε hε).mono fun n hn => ?_
    rw [dist_eq_norm] at hn
    exact hn.le

variable (E) [IsUltrametricDist E]

theorem laws_std : Laws (std E).B where
  zero := norm_zero.le
  mono h hr := (std_B.mp h).trans hr
  add h h' := (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')
  smul h a := (norm_smul a _).le.trans (mul_le_mul_of_nonneg_left h (norm_nonneg a))
  radial _ h := le_of_forall_gt_imp_ge_of_dense h

theorem good_std [CompleteSpace E] : (std E).Good where
  toLaws := laws_std E
  complete {_} hd {_} hu := ⟨_, (um_limit hd.anti hd.tends hu).2⟩
  plot_const := Disc.const
  plot_add := Disc.add
  plot_smul := Disc.smul
  plot_lim h hl := Disc.of_tendsto h fun z hz => std_lim.mp (hl z hz)
  expand {f _} _ h hb :=
    have hd : BDisc f _ := ⟨fun hz => h _ hz, fun hz => hb _ hz⟩
    ⟨_, rfl, hd.norm_dcoeff_le, fun _ hz n => hd.remainder_le n hz⟩

/-! ## Pullback -/

omit [AddCommGroup X] [Module 𝓡 X] [AddCommGroup Y] [Module 𝓡 Y] in
theorem pull_B (p : X → Y) : (v.pull p).B x r ↔ v.B (p x) r := Iff.rfl

theorem Laws.pull (h : Laws v.B) (p : X →ₗ[𝓡] Y) : Laws (v.pull p).B where
  zero := by rw [pull_B, map_zero]; exact h.zero
  mono hx hr := h.mono hx hr
  add hx hy := by rw [pull_B, map_add]; exact h.add hx hy
  smul hx a := by rw [pull_B, map_smul]; exact h.smul hx a
  radial hr he := h.radial hr he

theorem Good.pull (hv : v.Good) (p : X →ₗ[𝓡] Y) (hp : Function.Surjective p) :
    (v.pull p).Good where
  toLaws := hv.toLaws.pull p
  plot_const _ := hv.plot_const _
  plot_add h h' := hv.plot_congr (hv.plot_add h h') fun _ _ => (map_add p _ _).symm
  plot_smul ha h := hv.plot_congr (hv.plot_smul ha h) fun _ _ => (map_smul p _ _).symm
  plot_lim h hl := by
    refine hv.plot_lim h fun z hz _ he => (hl z hz _ he).mono fun _ hn => ?_
    rw [← map_sub]
    exact hn
  complete {d} hd {u} hu := by
    have h (n) : v.B (p (u (n+1)) - p (u n)) (d n) := by rw [← map_sub]; exact hu n
    obtain ⟨y, hy⟩ := hv.complete hd (u := fun n => p (u n)) h
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨x, fun n => by rw [pull_B, map_sub]; exact hy n⟩
  expand {f _} hr h hb := by
    obtain ⟨c, hc, hc1, hc2⟩ := hv.expand hr h hb
    obtain ⟨d, hd, hd'⟩ : ∃ d : ℕ → X, d 0 = f 0 ∧ ∀ n, p (d n) = c n := by
      choose g hg using hp
      refine ⟨fun n => if n = 0 then f 0 else g (c n), ite_eq_left rfl, fun n => ?_⟩
      dsimp only
      split
      · subst n; exact hc.symm
      · exact hg _
    refine ⟨d, hd, fun n => ?_, fun z hz n => ?_⟩
    · rw [pull_B, hd']; exact hc1 n
    · simp only [pull_B, map_sub, map_sum, map_smul, hd']
      exact hc2 z hz n

/-! ## Function spaces -/

/-- Uniform bound on entries over `S`. -/
def rows (S : Set ι) (w : AnalyticGauge X) : AnalyticGauge (ι → X) where
  B x r := ∀ i ∈ S, w.B (x i) r
  Plot f := ∀ i ∈ S, w.Plot (fun z => f z i)

theorem Good.rows (hw : w.Good) (S : Set ι) : (rows S w).Good := by
  let p : (ι → X) →ₗ[𝓡] (S → X) :=
    { toFun := fun x i => x i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hp : Function.Surjective p := by
    classical
    intro x
    exact ⟨fun i => if h : i ∈ S then x ⟨i, h⟩ else 0, funext fun i => dite_eq_left i.property⟩
  exact repack ((good_pi fun _ => hw).pull p hp)
    (fun _ _ => Iff.symm Subtype.forall) (fun _ => Iff.symm Subtype.forall)

/-- Sup norm budget with pointwise plot testing, both over `S`. -/
def fields (S : Set ι) (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝓡 E] : AnalyticGauge (ι → E) :=
  table S fun x r => ∀ i ∈ S, ‖x i‖ ≤ r

theorem good_fields [CompleteSpace E] (S : Set ι) : (fields S E).Good :=
  (good_std E).rows S

end AnalyticGauge

variable {X Y : Type*} [AddCommGroup X] [Module 𝓡 X] [AddCommGroup Y] [Module 𝓡 Y]

namespace AnalyticGauge

/-! ## Lines -/

variable {w : AnalyticGauge X} {v : AnalyticGauge Y} {x y : X} {r s C : ℝ}

theorem Good.plot_line (g : w.Good) (x h) : w.Plot (fun z : 𝓡 => x + z • h) :=
  g.plot_add (g.plot_const _) (g.plot_smul .id (g.plot_const _))

/-- Scale from one budget to another. -/
theorem Laws.adjust (g : Laws w.B) (hs : 0 < s) (hr : 0 < r) (hx : w.B x s) :
    ∃ (t : 𝓡) (y : X), ‖t‖ = s/r ∧ w.B y r ∧ t • y = x := by
  obtain ⟨t, y, ht, hy, e⟩ := (g.discount hr.le).factor (x := x) (div_pos hs hr)
    (by change w.B x _; rwa [mul_div_cancel₀ _ hr.ne'])
  change w.B _ _ at hy
  rw [mul_one] at hy
  exact ⟨_, _, ht, hy, e⟩

/-- Probe the radius-`s` ball about `y` with a plot reaching `x`
at radius `r/s` (on the open disc if `r < s`). -/
theorem Good.probe (g : w.Good) (hr : 0 < r) (hs : 0 < s) (h : w.B (x - y) r) :
    ∃ P a, w.Plot P ∧ (∀ z, ‖z‖ < 1 → w.B (P z - y) s) ∧
      ‖a‖ = r/s ∧ P 0 = y ∧ P a = x := by
  obtain ⟨a, v, ha, hv, e⟩ := g.adjust hr hs h
  refine ⟨_, a, g.plot_line y v, fun z hz => ?_, ha, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact g.step hs.le hv hz.le
  · rw [zero_smul, add_zero]
  · rw [e, add_sub_cancel]

/-- Analytic along lines in a budget ball. -/
def OnLines (w : AnalyticGauge X) (v : AnalyticGauge Y) (r : ℝ) (f : X → Y) : Prop :=
  ∀ x h, w.B x r → w.B h r → v.Plot (fun z : 𝓡 => f (x + z • h))

/-- A budget estimate on a map analytic along lines. -/
structure Halo (w : AnalyticGauge X) (v : AnalyticGauge Y) (r C : ℝ) (f : X → Y) : Prop where
  cost : ∀ x, w.B x r → v.B (f x) C
  lines : OnLines w v r f
  pos : 0 < r
  nonneg : 0 ≤ C
  left : w.Good
  right : v.Good

namespace Halo

variable {f : X → Y} (p : Halo w v r C f)
include p

theorem step (hx : w.B x r) (hy : w.B y r) {z : 𝓡} (hz : ‖z‖ < 1) :
    v.B (f (x + z • y) - f x) (‖z‖ * C) := by
  simpa only [zero_smul, add_zero] using p.right.schwarz p.nonneg (p.lines _ _ hx hy)
    (fun _ ht => p.cost _ (p.left.add hx (p.left.step p.pos.le hy ht.le))) hz

/-- Sharp Lipschitz estimate from budget bounds and line analyticity. -/
theorem lip (hx : w.B x r) (hy : w.B y r) (hs : 0 ≤ s) (hxy : w.B (x-y) s) :
    v.B (f x - f y) (C / r * s) := by
  refine p.right.radial_mul hs (div_nonneg p.nonneg p.pos.le) fun d hd => ?_
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  rcases le_or_gt r d with h | h
  · exact p.right.mono (p.right.sub (p.cost _ hx) (p.cost _ hy))
      (le_mul_of_one_le_left p.nonneg ((one_le_div p.pos).mpr h))
  obtain ⟨a, u, ha, hu, e⟩ := p.left.adjust (hs.trans_lt hd) p.pos (p.left.mono hxy hd.le)
  have h := p.step hy hu (ha.trans_lt ((div_lt_one p.pos).mpr h))
  rwa [e, add_sub_cancel, ha] at h

theorem lim {u} (hx : w.B x r) (hu : w.Lim u x) :
    v.Lim (fun n => f (u n)) (f x) := by
  refine Lim.undiscount (C := C/r) ?_ p.right.toLaws
  intro ε hε
  filter_upwards [hu ε hε, hu r p.pos] with n hn hn'
  exact p.lip (p.left.of_sub hn' hx) hx hε.le hn

end Halo

section

variable (hw : w.Good) (hv : v.Good) {p : X} {F : X → Y}
  (hr : 0 < r) (hC : 0 ≤ C)
  (hP : ∀ ⦃u⦄, w.Plot u → (∀ z, ‖z‖ < 1 → w.B (u z - p) r) → v.Plot (fun z => F (u z)))
include hw hv hr hC hP

theorem halo (hb : ∀ x, w.B (x - p) r → v.B (F x) C) :
    Halo w v r C (fun x => F (x+p)) where
  left := hw
  right := hv
  pos := hr
  nonneg := hC
  cost x hx := hb _ (by rwa [add_sub_cancel_right])
  lines x h hx hh :=
    hP (hw.plot_add (hw.plot_line _ _) (hw.plot_const p)) fun _ hz => by
      rw [add_sub_cancel_right]
      exact hw.add hx (hw.step hr.le hh hz.le)

theorem plot_limit (hb : ∀ x, w.B (x - p) r → v.B (F x) C)
    (hx : w.B (x - p) r) {u} (hu : w.Lim u x) :
    v.Lim (fun n => F (u n)) (F x) := by
  have ht : w.Lim (fun n => u n - p) (x - p) := by
    simpa only [Lim, sub_sub_sub_cancel_right]
  simpa only [sub_add_cancel] using (halo hw hv hr hC hP hb).lim hx ht

/-- Cauchy estimate without linearization. A uniform budget bound on an
analytic map gives the sharp Lipschitz bound on that ball. -/
theorem plot_lip (hb : ∀ x, w.B (x - p) r → v.B (F x) (C * r))
    (hx : w.B (x - p) r) (hy : w.B (y - p) r)
    (hs : 0 ≤ s) (hxy : w.B (x - y) s) :
    v.B (F x - F y) (C * s) := by
  have h : w.B ((x - p) - (y - p)) s := by rwa [sub_sub_sub_cancel_right]
  simpa only [sub_add_cancel, mul_div_cancel_right₀ _ hr.ne'] using
    (halo hw hv hr (mul_nonneg hC hr.le) hP hb).lip hx hy hs h

end

end AnalyticGauge
end
end AnalyticBall

end

end OAI.Analysis.AsymptoticField
