module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology

/-!
# An annealing bound

`Heat`: a degree perturbation, nonnegative tending pointwise to zero
but with possible residual Lipschitz constant δ, has call transform
eventually lying (up to arbitrarily small error) under a step of an
unbiased walk with step 2δ applied to the unperturbed call.
Thus annealing by N such steps with δ=C/N costs asymptotically
nothing.

Use a common filter of paths (`schedule`), allowing trajectories for
several systems to share every step choice. No uniformity on strikes
needed: the walk has finite branching.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Heat
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

/-- A step of annealing, with mass and moment preserved. -/
structure Step (δ : ℝ) (a : SLaw) (b : ℕ → SLaw) : Prop where
  mass (i) : (b i).mass = a.mass
  moment (i) : (b i).moment = a.moment
  lower (i t) : a.call t ≤ (b i).call t
  upper (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop,
      (b i).call t ≤ (a.call (t-2*δ) + a.call (t+2*δ))/2 + ε

private lemma midpoint (a : SLaw) (t δ : ℝ) :
    a.call (t-δ) + a.call (t+δ) ≤
      a.call t + (a.call (t-2*δ) + a.call (t+2*δ))/2 := by
  have m (s : ℝ) := a.call_convex.2 (Set.mem_univ t) (Set.mem_univ s)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at m
  have x := m (t-2*δ)
  have y := m (t+2*δ)
  rw [show 1/2*t+1/2*(t-2*δ) = t-δ by ring] at x
  rw [show 1/2*t+1/2*(t+2*δ) = t+δ by ring] at y
  linear_combination x + y

theorem step {L : Type*} [ValLat L] [OrderBot L] [LenZero L] [MetricSpace L]
    [DistRank L] [IicComplete L]
    {u : L} {D : Deg L ℝ} {E : ℕ → Deg L ℝ}
    (hd : D.FullOn u) (he : ∀ i, (E i).FullOn u)
    (reg : ∀ i x, (E i).Reg x ↔ D.Reg x)
    (top : ∀ i, (E i).deg u = D.deg u)
    (g : ℕ → L → ℝ) (diff : ∀ i x, D.Reg x → (E i).deg x - D.deg x = g i x)
    (nn : ∀ i x, D.Reg x → 0 ≤ g i x)
    {δ : ℝ} (lip : ∀ i x y, D.Reg x → D.Reg y → |g i x - g i y| ≤ δ * dist x y)
    (fresh : ∀ x, D.Reg x → Tendsto (fun i => g i x) atTop (𝓝 0)) :
    Step δ D.slope (fun i => (E i).slope) where
  mass i := by rw [(he i).mass, hd.mass]
  moment i := by rw [(he i).moment, hd.moment, top]
  lower i t := by
    rw [hd.call, (he i).call, hd.H_le_iff]
    intro x hx
    refine le_trans ?_ ((he i).score_le_H t ((reg i x).mpr hx))
    unfold Deg.score
    linear_combination (nn i x hx) - diff i x hx
  upper t ε pos := by
    let x := D.hi t
    have hx : D.Opt t x := hd.hi_opt t
    filter_upwards [(fresh x hx.1).eventually (ge_mem_nhds pos)] with i hi
    rw [(he i).call, (he i).H_le_iff]
    intro y hy
    have y' := (reg i y).mp hy
    have l := (abs_le.mp (lip i x y hx.1 y')).1
    rw [DistRank.eq, d1_eq_sub] at l
    have v := hd.score_supermod hx.1 y' t
    rw [hx.2] at v
    have m := midpoint D.slope t δ
    rw [hd.call, hd.call, hd.call t] at m
    have a := hd.score_le_H (t-δ) (hd.sup hx.1 y')
    have b := hd.score_le_H (t+δ) (hd.inf hx.1 y')
    unfold Deg.score at v a b ⊢
    change g i x ≤ ε at hi
    linear_combination v + m + a + b + l + hi + diff i y y'

def paths : ℕ → Filter (List ℕ)
  | 0 => pure []
  | k+1 => (paths k).bind fun l => atTop.map fun i => i :: l

def schedule : Filter (List ℕ) := atTop.bind paths

theorem eventually_length (k : ℕ) : ∀ᶠ l in paths k, l.length = k := by
  induction k with
  | zero => simp [paths]
  | succ k ih => simpa only [paths, eventually_bind, eventually_map,
      List.length_cons, Nat.succ.injEq, eventually_const] using ih

private lemma bind_nb {α β : Type*} (f : Filter α) (g : α → Filter β)
    [f.NeBot] (h : ∀ a, (g a).NeBot) : (f.bind g).NeBot := by
  rw [← frequently_true_iff_neBot]
  intro hn
  obtain ⟨a,ha⟩ := (eventually_bind.mp hn).exists
  have := h a
  obtain ⟨_,hb⟩ := ha.exists
  exact hb trivial

instance (k : ℕ) : (paths k).NeBot := by
  induction k with
  | zero => rw [paths]; infer_instance
  | succ k ih => rw [paths]; exact bind_nb _ _ fun _ => inferInstance

instance : schedule.NeBot := bind_nb _ _ fun _ => inferInstance

lemma schedule_length_pos : ∀ᶠ l in schedule, 0 < l.length := by
  rw [schedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (eventually_length N).mono fun _ h => h.symm ▸ hn

/-- `f N` describes a system prepared for total length N. -/
structure Process (a : SLaw) (f : ℕ → List ℕ → SLaw) (C : ℝ) : Prop where
  start : ∀ ⦃N⦄, 0 < N → f N [] = a
  step : ∀ ⦃N : ℕ⦄ ⦃l : List ℕ⦄, l.length < N → Step (C/N) (f N l) (fun i => f N (i::l))

namespace Process
variable {a : SLaw} {f : ℕ → List ℕ → SLaw} {C : ℝ}
    (p : Process a f C) {N : ℕ}
include p

private lemma invariant (hn : 0 < N) {l : List ℕ} (le : l.length ≤ N) :
    (f N l).mass = a.mass ∧ (f N l).moment = a.moment ∧ ∀ t, a.call t ≤ (f N l).call t := by
  induction l with
  | nil => rw [p.start hn]; exact ⟨rfl,rfl,fun _ => le_rfl⟩
  | cons i l ih =>
    have lt : l.length < N := le
    obtain ⟨m,n,h⟩ := ih lt.le
    have s := p.step lt
    exact ⟨(s.mass i).trans m, (s.moment i).trans n, fun t => (h t).trans (s.lower i t)⟩

private lemma quadratic (hn : 0 < N) {M t₀ b : ℝ}
    (h : ∀ t, a.call t ≤ b + M * (t-t₀)^2)
    {k : ℕ} (hk : k ≤ N) (t : ℝ) :
    ∀ᶠ l in paths k, (f N l).call t ≤
      b + M * (t-t₀)^2 + k * (4*M*(C/N)^2 + 1/(N:ℝ)^2) := by
  induction k generalizing t with
  | zero => simpa [paths, p.start hn] using h t
  | succ k ih =>
    have lt : k < N := hk
    rw [paths, eventually_bind]
    filter_upwards [ih lt.le (t - 2*(C/N)), ih lt.le (t + 2*(C/N)), eventually_length k]
      with l hl hr len
    have s := p.step (show l.length < N by omega)
    rw [eventually_map]
    filter_upwards [s.upper t (show 0 < 1/(N:ℝ)^2 by positivity)] with i hi
    push_cast
    linear_combination hi + hl/2 + hr/2

private lemma error (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ ⦃N : ℕ⦄, 0 < N → ∀ᶠ l in paths N, (f N l).call t ≤ a.call t + ε + K/N := by
  let M := a.mass^2/(4*ε)
  have h (s) : a.call s ≤ a.call t + ε + M * (s-t)^2 := by
    have g : a.mass * |s-t| ≤ ε + M * |s-t|^2 := by
      unfold M
      field_simp
      linear_combination sq_nonneg (2*ε - a.mass * |s-t|)
    rw [sq_abs] at g
    linear_combination g + (abs_le.mp (a.call_lip s t)).2
  refine ⟨4*M*C^2+1, ?_⟩
  intro N hn
  filter_upwards [p.quadratic hn h le_rfl t] with l hl
  refine hl.trans_eq ?_
  rw [sub_self]
  field_simp
  ring

theorem limit : Tendsto (fun l : List ℕ => f l.length l) schedule (𝓝 a) := by
  refine SLaw.tendsto_of_call (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_) ?_
  · exact schedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).1.symm
  · exact schedule_length_pos.mono fun _ hp => (p.invariant hp le_rfl).2.1.symm
  intro t
  rw [tendsto_order]
  constructor
  · intro x hx
    exact schedule_length_pos.mono fun _ hp =>
      hx.trans_le ((p.invariant hp le_rfl).2.2 t)
  intro x hx
  have he : 0 < (x - a.call t) / 2 := by linarith
  obtain ⟨K,hK⟩ := p.error t he
  rw [schedule, eventually_bind]
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat K).eventually (gt_mem_nhds he)] with N hn hN
  filter_upwards [hK hn, eventually_length N] with l hl len
  rw [len]
  exact hl.trans_lt (by change K/(N:ℝ) < _ at hN; linarith)

end Process
end OAI.NumberTheory.BSD.RADCOM.Heat
