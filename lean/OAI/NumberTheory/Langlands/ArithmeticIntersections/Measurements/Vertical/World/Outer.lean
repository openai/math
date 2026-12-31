module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Envelope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Supply

/-!
# Increments of world readings

For each fixed (standard) step and intercept target below the requested one,
use finitely many previous readings with strictly lowered thresholds, and
apply component increments. Then diagonalize into a single world extension.

No liveness needed: legitimacy of relevant offers follows directly from
component transactions. Closedness and pointwise dominance are special cases with
zero excess.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World

open _root_.MeasureTheory Bose Assembly Oscillator OC Literal Filter Topology
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
    {D : Stage p N κ} {w : World D}
    {a : Apt N} {x : Raw p Ls} {f : Price} {R : ℝ}

private lemma affine_step (a : Apt N) (x : Raw p Ls) (q : ℚ≥0) (g : Price) (n : Ω) :
    Offer.affine a (power (D.c n).frame q (x n)) (q : ℝ)⁻¹ g =
      .step (D.c n).frame (a.site g.1) (x n) g.2 q := by
  simp [Offer.affine, Offer.step, div_eq_mul_inv, mul_comm]

variable [Process] [Helpers]

/-- A cost paying for every singleton step can pay for an extension. -/
public lemma read_of_steps {y : Book N} {b : ℝ}
    (h : ∀ d, d < b → ∀ q, w.Afford (D.step y x d q) R) :
    ∃ v, w.Cost v R ∧ v.Read y x b := by
  obtain ⟨z, _, hz, ht⟩ := exists_seq_strictMono_tendsto b
  let S (k : ℕ) := D.step y x (z k) (fine k)
  have hs : ∀ᶠ g in D.diagonal, w.Afford (splice g S) R := by
    simpa only [diag_const] using diag_afford
      (show ∀ᶠ k in atTop, w.Afford (S k) R from .of_forall fun k => h _ (hz k) _)
  obtain ⟨g, hg, hg'⟩ := (hs.and tendsto_slow).exists
  let v := w.add (splice g S) hg.legal
  refine ⟨v, hg.add, fun d hd q r hr => ?_⟩
  have hl : v.Legal (D.step y x d q) := ((h d hd q).extend hg.add.le).legal
  filter_upwards [v.good, hl, hg'.eventually (fine_dvd q),
    hg'.eventually (ht.eventually (le_mem_nhds hd))] with n hv hl hdiv hle
  obtain ⟨k, rfl⟩ := hdiv
  have ha : Available (D.c n) (D.bg n) (v.k n)
      (.step (D.c n).frame y (x n) (z (g n)) (fine (g n))) :=
    Charge.of_stock hv (fun _ => Or.inr)
  refine Charge.mono ?_ hr.le
  change Available _ _ _ (.step _ _ _ _ _)
  refine ((ha.step_lower hle).pow k).weaker (Kit.legal_singleton.mp hl) ?_ ?_
  · push_cast
    exact le_of_eq (by ring)
  · exact fun _ => (power_len_mul_natCast ..).mono fun _ hi => (hi _).symm

variable [NuAPI] [IncrementAPI]

omit [Process] [Helpers] in
private lemma step_aux {q : ℚ≥0} (hq : 0 < q) {d : ℝ} (hdf : d ≤ f.2)
    (hc : ∃ g, w.Secured a x g ∧ d < g.2)
    (hr : incrementCost (w.Secured a x) f < ENNReal.ofReal R) :
    ∀ᶠ n in D.U,
      Charge (D.c n) (D.bg n) (w.k n) (D.step (a.site f.1) x d q n) R := by
  let b := (q : ℝ)⁻¹
  let F : Price := (f.1,d)
  let T (g : Price) := D.step (a.site g.1) x g.2 q
  let P g := w.Has (T g)
  have hp : ∃ g, P g ∧ F.2 < g.2 := by
    obtain ⟨g,hg,hg'⟩ := hc
    obtain ⟨e,he,he'⟩ := exists_between hg'
    exact ⟨(g.1,e), hg _ he' _, he⟩
  have hcost : incrementCost P F ≤ incrementCost (w.Secured a x) f := by
    apply lintegral_mono
    intro z
    refine le_iInf₂ fun g hg => ?_
    obtain ⟨s,_,hs,ht⟩ := exists_seq_strictMono_tendsto g.2
    have hlim : Tendsto (fun i =>
        ENNReal.ofReal (aff f z - aff (g.1,s i) z)) atTop
        (𝓝 (ENNReal.ofReal (aff f z - aff g z))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds (x := aff f z)).sub
          ((tendsto_const_nhds (x := inner ℝ g.1 z)).add ht))
    refine ge_of_tendsto' hlim fun i => ?_
    exact (excess_le (show P (g.1,s i) from hg _ (hs i) _) z).trans
      (ENNReal.ofReal_le_ofReal (sub_le_sub (show aff F z ≤ aff f z from add_le_add le_rfl hdf) le_rfl))
  obtain ⟨m,r,v,h₁,h₂,hv,hd',hi⟩ := incrementCost_strict hp (hcost.trans_lt hr) b
  let S := T r ⊔ ⨆ i, T (v i)
  have hs : w.Has S := Has.union h₁ (has_iSup h₂)
  let c := incrementPrice b r v F
  filter_upwards [hs (R-c) (sub_pos.mpr hi)] with n hn
  let u := power (D.c n).frame q (x n)
  have hgave (g : Price) (hg : T g ≤ S) :
      Available (D.c n) (D.bg n) ((w.k n).add (S n)) (.affine a u b g) := by
    unfold u b
    rw [affine_step]
    exact Charge.of_stock hn.target (fun y hy => Or.inr (hg n hy))
  have hch := IncrementAPI.increment a u (show 0 < b by unfold b; positivity)
    r v F hv hd'
    (hgave _ le_sup_left) (fun i => hgave _ ((le_iSup (fun i => T (v i)) i).trans le_sup_right))
  have hg := Charge.reflect_add hch hn
  rw [show R-c + incrementPrice _ _ _ _ = R from sub_add_cancel _ _] at hg
  unfold u b at hg
  rw [affine_step] at hg
  exact hg

private lemma step_budget (hr : incrementCost (w.Secured a x) f ≤ ENNReal.ofReal R)
    (hR : 0 ≤ R) {d : ℝ} (hd : d ≤ f.2) (hc : ∃ g, w.Secured a x g ∧ d < g.2) :
    ∀ q, w.Afford (D.step (a.site f.1) x d q) R := by
  intro q r hr'
  rcases eq_zero_or_pos q with rfl | hq
  · exact w.good.mono fun n hn => Charge.mono (Available.step_zero hn) (hR.trans hr'.le)
  · exact step_aux hq hd hc (hr.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR).mpr hr'))

/-- Exact step when intercept strictly covered. -/
public lemma increment_step_strict (hc : ∃ g, w.Secured a x g ∧ f.2 < g.2)
    (hr : incrementCost (w.Secured a x) f ≤ ENNReal.ofReal R) (hR : 0 ≤ R) :
    ∀ q, w.Afford (D.step (a.site f.1) x f.2 q) R :=
  step_budget hr hR le_rfl hc

public lemma has_step_strict (hc : ∃ g, w.Secured a x g ∧ f.2 < g.2)
    (hf : w.Secured a x f) : ∀ q, w.Has (D.step (a.site f.1) x f.2 q) :=
  increment_step_strict hc (by rw [(free_edge (subset_closure hf)).2]; exact zero_le) le_rfl

/-- Increment step at envelope cost. -/
public lemma increment_step (hc : Covered (w.Secured a x) f)
    (hr : incrementCost (w.Secured a x) f ≤ ENNReal.ofReal R) (hR : 0 ≤ R) :
    ∀ d, d < f.2 → ∀ q, w.Afford (D.step (a.site f.1) x d q) R :=
  fun d hd => step_budget hr hR hd.le (hc d hd)

public lemma increment_read (hc : Covered (w.Secured a x) f)
    (hr : incrementCost (w.Secured a x) f ≤ ENNReal.ofReal R) (hR : 0 ≤ R) :
    ∃ v, w.Cost v R ∧ v.Secured a x f :=
  read_of_steps (increment_step hc hr hR)

public lemma increment_free (hc : Covered (w.Secured a x) f)
    (hr : incrementCost (w.Secured a x) f = 0) : w.Secured a x f :=
  increment_step hc (by simp [hr]) le_rfl

/-- Specialization for `Assembly.CoreLaw.increment`. -/
public lemma increment_ray {s : Finset Price}
    (hn : ∀ h ∈ s, h.1 ≠ 0)
    (hs : ∀ h ∈ s, w.Ray a x h)
    (f : Price) {g} (hg : w.Secured a x g)
    (hz : ∃ k, w.Secured a x k ∧ f.2 ≤ k.2)
    {r : ℝ}
    (hr : ∫⁻ q in region s, ENNReal.ofReal (Assembly.eval f q - Assembly.eval g q)
      ∂(Λ Plane) < ENNReal.ofReal r) :
    ∃ v, w.Cost v r ∧ v.Secured a x f := by
  obtain ⟨k,hk,hk'⟩ := hz
  exact increment_read (.of_le hk hk') ((cost_ray_le hn hs hg).trans hr.le)
    (ENNReal.ofReal_pos.mp (zero_le.trans_lt hr)).le

public lemma isClosed_secured (w : World D) (a : Apt N) (x : Raw p Ls) :
    IsClosed {f | w.Secured a x f} := by
  refine isClosed_of_closure_subset fun f h => ?_
  obtain ⟨hc,hr⟩ := free_edge h
  exact increment_free hc hr

public lemma secured_of_dominated
    (h : ∀ z, ∃ g, w.Secured a x g ∧ aff f z ≤ aff g z) :
    w.Secured a x f := by
  obtain ⟨g,hg,hg'⟩ := h 0
  refine increment_free (.of_le hg (by simpa [aff] using hg')) ?_
  have e z : excess (w.Secured a x) f z = 0 := by
    obtain ⟨k,hk,hk'⟩ := h z
    exact nonpos_iff_eq_zero.mp ((excess_le hk z).trans_eq
      (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hk')))
  simp [incrementCost, e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World
