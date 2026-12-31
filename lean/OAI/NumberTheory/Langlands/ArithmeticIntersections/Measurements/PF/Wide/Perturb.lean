module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.Perturb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Batch.Menu
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Weights
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Statistical budgets in enlarged measuring sets

Dedicated to passing from wide markets to entropy desk links. A scaled
perturbation and a dual score/sensitivity functional fit to that scale
lead to a joint comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

variable {N L : Type}

namespace Cluster

private def static (r : Cluster N L) : r.Move := ⟨1, fun _ => r.c, fun _ => r.s⟩
private def sync (r : Cluster N L) (γ : Nat.Primes → ℝ) : r.Move :=
  ⟨γ, fun p => γ p * r.c, fun p => γ p • r.s⟩

private lemma sync_balanced (r : Cluster N L) {t E} {γ : Nat.Primes → ℝ}
    (h : ∀ p, 0 ≤ γ p) (h' : ∑ p ∈ E, γ p = E.card * t) :
    r.BalancedAt t E (r.sync γ) where
  nonneg p _ := h p
  scale := h'
  center := by simp [sync, ← Finset.sum_mul, h', mul_assoc]
  score := by simp [sync, ← Finset.sum_mul, h', mul_assoc]

private lemma pays_sync {r : Cluster N L} {d c} {E E' : Finset Nat.Primes}
    {γ : Nat.Primes → ℝ} (hE : E ⊆ E')
    (hon : ∀ p ∈ E, γ p = 1) (hoff : ∀ p, p ∉ E → γ p = 0)
    (hp : r.Pays E r.static d c) :
    r.Pays E' (r.sync γ) d c := by
  have transport (o : r.Claim) (h : o.Valid r.m r.y E 1) : o.Valid r.m r.y E' γ := {
    h with
    gauges := {
      h.gauges with
      small p hp := h.gauges.small p (.inl (by
        intro hh
        rcases hp with h' | h'
        · exact h' (hE hh)
        · simp [hon p hh] at h'))
      strict p _ hp σ i z hz := by
        have hh : p ∈ E := by
          by_contra hn
          rw [hoff p hn] at hp; exact hp.false
        rw [hon p hh]
        exact (h.gauges.strict p hh zero_lt_one σ i z hz)
    }
  }
  cases hp with
  | disk o ho => exact .disk o (transport o ho)
  | via o T ho hT => exact .via o T (transport o ho) hT
  | plain h D => exact .plain h D

end Cluster

variable [Nontrivial N] [Finite L] [VerticalSystem] {B : Samples N}

namespace Batch

variable (b : Batch N L) {M : Market B} [M.Law]

private lemma scale (hb : b.Valid) (wm : M.Widen) {t : ℝ} (ht : 0 < t)
    {x recs : ℝ → B.Pack L} (hx : M.Dil x) (hr : M.Dil recs)
    {z : b.Param} (hz : ∀ g, (z g).2 = 0) :
    B.price (b.shiftAt B (x t) t (t • z) * recs t) =
    (t : EReal) * b.price B (x 1 * recs 1) z := by
  have h := ((hb.dil_scores wm hx hz).mul hr).price ht zero_le_one
  rw [mul_one,one_smul,b.shiftAt_one] at h
  rw [h, price, support, support, mul_right_comm (x 1)]

variable [TestAPI] {b}

private lemma Pooled.weights {a : Batch N L} {F} (h : b.Pooled B a F) (ha : a.Valid)
    {x : B.Pack L} {t : ℝ} (ht : 0 < t) (l : b.Param →ₗ[ℝ] ℝ)
    (hl : ∀ z (c : ℝ),
      b.shiftAt B x t z ≤ B.shift (b.shiftAt B x t 0) c → l z ≤ c) :
    ∃ e, a.Weights e ∧ ∀ z, a.pair e (F z) = l z := by
  obtain ⟨g,hg⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.1)
  have gF z : F (g z) = z := LinearMap.congr_fun hg z
  obtain ⟨e,he⟩ := a.linear_pair (l.comp g)
  have H := h.2 t ht.le x
  refine ⟨e, a.bounded_weights ha ht x ?_, ?_⟩
  · intro z c hh
    rw [he, LinearMap.comp_apply]
    apply hl
    rwa [H, H, gF, map_zero]
  · intro z
    have k (u v) (huv : F u = F v) : l u ≤ l v := by
      rw [← sub_nonpos, ← map_sub]
      apply hl
      rw [H, H, map_zero, map_sub, huv, sub_self, EReal.coe_zero, B.shift_zero]
    rw [he, LinearMap.comp_apply]
    exact le_antisymm (k _ _ (gF _)) (k _ _ (gF _).symm)

private lemma progress (hb : b.Valid) (wm : M.Widen)
    {t Δ fee : ℝ} (ht : 0 < t)
    {x y recs : ℝ → B.Pack L} (hx : M.Dil x) (hr : M.Dil recs)
    {E E' : Finset Nat.Primes} {γ : Nat.Primes → ℝ}
    (budget : b.Menu B (x 1 * recs 1) E Δ fee)
    (he : E ⊆ E')
    (hon : ∀ p ∈ E, γ p = 1) (hoff : ∀ p, p ∉ E → γ p = 0)
    (hs : ∑ p ∈ E', γ p = E'.card * t)
    (hbg : M.Compare E' (fun _ => x t) (B.mix fun p => y (γ p)) 0)
    (l : b.Param →ₗ[ℝ] ℝ)
    (hl : ∀ z (c : ℝ),
      b.shiftAt B (x t) t z ≤ B.shift (b.shiftAt B (x t) t 0) c → l z ≤ c)
    (hl' : ∀ z, M.Regular (b.shiftAt B (x t) t z) →
      B.price (b.shiftAt B (x t) t 0 * recs t) + l z ≤
        B.price (b.shiftAt B (x t) t z * recs t) + ↑(t * Δ : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z, M.Compare E' (fun δ => b.shiftAt B (x t) t (δ • z))
      (B.mix fun p => b.grow B y (γ p)) (fee + l z + ε) := by
  obtain ⟨d,hd⟩ := b.linear_pair l
  have weight : b.Weights d := b.bounded_weights hb ht (x t)
    fun z c h => (hd z).le.trans (hl z c h)
  obtain ⟨a,ha,F,h,fees⟩ := budget hb d ⟨weight, by
    intro z hz
    have h0 := b.scale hb wm ht hx hr (z := 0) (fun _ => rfl)
    rw [smul_zero] at h0
    have h := hl' (t • z) ((hb.dil_scores wm hx hz).regular ht.le)
    have dist := EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht.le) (by simp)
    rw [h0,b.scale hb wm ht hx hr hz,← hd,pair_smul,EReal.coe_mul,EReal.coe_mul,
      ← dist,← dist] at h
    have k := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht.le))
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one,one_mul,
      ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one,one_mul] at k⟩
    _ (half_pos hε)
  obtain ⟨e,we,ey⟩ := h.weights ha ht l hl
  obtain ⟨c,hp,hc⟩ := fees e we fun z => (ey z).trans (hd z).symm
  let v : a.Moves := fun g => (a.r g).sync γ
  have pos p : 0 ≤ γ p := by
    by_cases h : p ∈ E
    · rw [hon p h]; positivity
    · rw [hoff p h]
  obtain ⟨z,cmp⟩ := ha.compare wm ht hbg (v := v)
    (fun _ => Cluster.sync_balanced _ pos hs)
    we (fun g => Cluster.pays_sync he hon hoff (hp g)) (half_pos hε)
  have heq : a.measure B (B.mix fun p => y (γ p)) v =
      B.mix fun p => b.grow B y (γ p) := by
    have E (p) : b.grow B y (γ p) = a.grow B y (γ p) := by
      rw [← shiftAt_zero, h.2 _ (pos p), map_zero, shiftAt_zero]
    simp_rw [E]
    funext p
    simp only [measure,grow,Samples.mix,Pi.mul_apply,Finset.prod_apply]
    rfl
  obtain ⟨z,rfl⟩ := h.1 z
  rw [heq,ey] at cmp
  refine ⟨z, ?_⟩
  simp_rw [h.2 _ ht.le, map_smul]
  exact cmp.mono Filter.EventuallyEq.rfl (fun _ _ => le_rfl) (by linarith)

open Market

variable (b)

/-- Sensor families on a compatible background, budgeted with specified
record enhancements, are linked for these enhancements. -/
theorem link_menu (wm : M.Widen) {E : Finset Nat.Primes}
    {x y recs : ℝ → B.Pack L} (hxy : M.Compatible E.card x y) (hb : b.Valid)
    {Δ fee : ℝ} (budget : b.Menu B (x 1 * recs 1) E Δ fee) (hr : M.Dil recs) :
    M.Link E (b.grow B x) (b.grow B y) recs Δ fee where
  left := hb.dil wm hxy.left
  right := hb.dil wm hxy.right
  certified E' he hee := by
    intro t
    have he' := he.mono hee
    have hc : 0 < (E'.card : ℝ) := by positivity
    have ht : 0 < t := div_pos (by positivity) hc
    refine ⟨b.Param, inferInstance, inferInstance, b.shiftAt B (x t) t,
      b.shiftAt_zero .., b.blend_shiftAt B _ _, fun z =>
        (hb.regular wm ht (hxy.left.regular ht.le) z).filter_mono nhdsWithin_le_nhds, ?_⟩
    intro _ l hl ε hε
    exact progress hb wm ht hxy.left hr budget hee
      (fun p hp => ite_eq_left hp) (fun p hp => ite_eq_right hp)
      ((sum_flag hee).trans (mul_div_cancel₀ _ hc.ne').symm)
      (hxy.compare E' _ he' (fun _ _ => flag_nn ..) (sum_flag hee))
      l hl.robust hl.stat ε hε

theorem link (wm : M.Widen) {E : Finset Nat.Primes}
    {x y recs : ℝ → B.Pack L} (hxy : M.Compatible E.card x y) (hb : b.Valid)
    {Δ fee : ℝ} (budget : b.Budget B (x 1 * recs 1) E Δ fee) (hr : M.Dil recs) :
    M.Link E (b.grow B x) (b.grow B y) recs Δ fee :=
  b.link_menu wm hxy hb budget.menu hr

end Batch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
