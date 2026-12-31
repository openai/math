module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Marginal

/-!
# Sharp logs

Uniform PNT consequence at any fixed width, either half-open
orientation. Choose nonempty pools (arbitrarily if empty).

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.Filter Topology Set Pump

/-- Right-closed (`false`) or left-closed (`true`) window. -/
def pane (r : Width) (t : Bool) (x : ℝ) :=
  if t then Ico (x-r.w) (x+r.w) else r.span x

open scoped Classical
variable (μ : Mission)

def through (x : ℝ) : Finset Nat.Primes :=
  (μ.C.primes.through (Real.exp x)).map (Function.Embedding.subtype _)

lemma mem_through {x p} :
    p ∈ through μ x ↔ p ∈ μ.C.split ∧ logPrime p ≤ x := by
  simp only [through,Finset.mem_map, PNT.Size.mem_through]
  rw [logPrime,Real.log_le_iff_le_exp (by exact_mod_cast p.2.pos)]
  constructor
  · rintro ⟨q,h,rfl⟩
    exact ⟨q.property,h⟩
  · exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩

def below (x : ℝ) := (through μ x).filter fun p => logPrime p < x

lemma mem_below {x p} :
    p ∈ below μ x ↔ p ∈ μ.C.split ∧ logPrime p < x := by
  rw [below,Finset.mem_filter,mem_through]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩

lemma left_limit (x : ℝ) : ∀ᶠ y in 𝓝[<] x, through μ y = below μ x := by
  have n : ∀ᶠ y in 𝓝 x, ∀ p : below μ x, logPrime p ≤ y :=
    eventually_all.mpr fun p => le_mem_nhds ((mem_below μ).mp p.2).2
  filter_upwards [n.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h (l : y < x)
  ext p
  rw [mem_through,mem_below]
  exact ⟨fun g => ⟨g.1,g.2.trans_lt l⟩, fun g => ⟨g.1,h ⟨_,(mem_below μ).mpr g⟩⟩⟩

def cut (t : Bool) := if t then below μ else through μ

lemma cut_mono (t) : Monotone (cut μ t) := by
  intro x y l p
  cases t <;> simp only [cut, Bool.false_eq_true, ↓reduceIte, mem_through, mem_below]
  · exact fun h => ⟨h.1,h.2.trans l⟩
  · exact fun h => ⟨h.1,h.2.trans_le l⟩

def window (r : Width) (t : Bool) (x : ℝ) :=
  cut μ t (x+r.w) \ cut μ t (x-r.w)

lemma mem_window {p r t x} :
    p ∈ window μ r t x ↔ p ∈ μ.C.split ∧ logPrime p ∈ pane r t x := by
  cases t <;> by_cases e : p ∈ μ.C.split <;>
    simp [e,window,cut,mem_through,mem_below,pane,Width.span,and_comm]

def weight (f : Finset Nat.Primes) := ∑ p ∈ f, logPrime p

lemma weight_through (x) :
    weight (through μ x) = μ.C.primes.theta (fun _ => (1:ℝ)) (Real.exp x) := by
  rw [weight,through,Finset.sum_map,PNT.Size.theta]
  exact Finset.sum_congr rfl fun p _ => by rw [smul_eq_mul,mul_one]; rfl

lemma weight_win (r : Width) (t x) :
    weight (window μ r t x) =
      weight (cut μ t (x+r.w)) - weight (cut μ t (x-r.w)) :=
  Finset.sum_sdiff_eq_sub (cut_mono μ t (by linarith [r.pos]))

lemma sharp :
    ∃ A : ℝ, 0 < A ∧ ∀ t x, 0 < x →
      |weight (cut μ t x) - Real.exp x * portion μ| ≤
        A * Real.exp x * Real.exp (-x/4) := by
  obtain ⟨_,_,C,p,h⟩ := μ.quality.sharp
  let A := 64*C
  have r (x) (hx : 0 < x) :
      |weight (through μ x) - Real.exp x * portion μ| ≤ A * Real.exp x * Real.exp (-x/4) := by
    rw [weight_through]
    have e := h (Real.exp x) (Real.one_le_exp hx.le)
    rw [Real.log_exp, PNT.Rate.decay, smul_eq_mul,one_div] at e
    have b : 1+x ≤ 8 * Real.exp (x/8) := by linarith [Real.add_one_le_exp (x/8)]
    refine e.trans ?_
    calc
      _ ≤ C * Real.exp x * (Real.exp (-x/2) * (8*Real.exp (x/8))^2) := by gcongr
      _ = _ := by
        rw [show -x/4 = -x/2 + x/8 + x/8 by ring,Real.exp_add,Real.exp_add]
        unfold A; ring
  refine ⟨A,mul_pos (by norm_num) p,?_⟩
  rintro (_|_) x hx
  · exact r x hx
  have l : Tendsto id (𝓝[<] x) (𝓝 x) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := weight (below μ x))).sub (l.rexp.mul_const _)).abs
    ((l.rexp.const_mul _).mul ((l.neg.div_const _).rexp)) ?_
  filter_upwards [l.eventually (lt_mem_nhds hx),left_limit μ x] with y hy e
  have := r y hy
  rw [e] at this
  exact this

/-- Minimum pitch for applying PNT. -/
abbrev base := wave 0.408
abbrev beyond (k) := 5*base k

lemma base_pos : ∀ᶠ k in home.f, 1 ≤ base k :=
  wave_top (by norm_num) (eventually_ge_atTop _)

def Precise (r : Width) (s : Scale) (k) :=
  ∀ t x, beyond k ≤ x →
    Near s (weight (window μ r t x)) (Real.exp x * breadth μ r)

lemma precise (r : Width) {q} (p : 0 < q) (b : q ≤ 0.405) :
    ∀ᶠ k in home.f, Precise μ r (yard q k) k := by
  obtain ⟨A,a,h⟩ := sharp μ
  have N : home.N q (fun k => (4*A / breadth μ r) * (EE 0.408 k)⁻¹) :=
    (Run.M.const _).mn (.inv p (by linarith))
  filter_upwards [base_pos,N.fits_yard (-10000)] with k big u
  change (4*A / breadth μ r) * (EE 0.408 k)⁻¹ ≤ yard q k (-10000) at u
  intro t x l
  have m (y : ℝ) (e : |y-x| ≤ 1/25) :
      |weight (cut μ t y) - Real.exp y * portion μ| ≤
        A * (2 * Real.exp x) * (EE 0.408 k)⁻¹ := by
    unfold beyond at l
    refine (h t y (by linarith [(abs_le.mp e).1])).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (exp_near e) a.le) ?_
      (Real.exp_pos _).le (by positivity)
    rw [EE,← Real.exp_neg,Real.exp_le_exp]
    change _ ≤ -base k
    linarith [(abs_le.mp e).1]
  have mo := m (x+r.w) (by rw [add_sub_cancel_left,abs_of_pos r.pos]; exact r.small)
  have mi := m (x-r.w) (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos r.pos]; exact r.small)
  have e : Real.exp x * breadth μ r =
      Real.exp (x+r.w) * portion μ - Real.exp (x-r.w) * portion μ := by
    rw [breadth,Real.exp_add,sub_eq_add_neg x,Real.exp_add]
    ring
  rw [Near,Close,weight_win]
  apply le_trans _ (mul_le_mul_of_nonneg_right u (mul_pos (Real.exp_pos _) (breadth_pos ..)).le)
  conv_lhs => rw [e,sub_sub_sub_comm]
  refine ((abs_sub ..).trans (add_le_add mo mi)).trans_eq ?_
  field_simp [(breadth_pos μ r).ne']
  ring

lemma delta_le (s : Scale) : s (-10000) ≤ 1/2 := by
  apply (s.mono (m := -1)).trans
  rw [← s.inv]
  simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (by linarith [s.hundred])

lemma loose {s : Scale} {x y} (h : Near s x y) (p : 0 < y) :
    y/2 ≤ x ∧ x ≤ 2*y := by
  have u := abs_le.mp (h.trans (mul_le_mul_of_nonneg_right (delta_le s) p.le))
  constructor <;> linarith

variable {μ} {r : Width} {k : ℕ} {s : Scale} {x : ℝ}

lemma Precise.live (h : Precise μ r s k) (b : beyond k ≤ x) :
    (window μ r false x).Nonempty := by
  have p := mul_pos (Real.exp_pos x) (breadth_pos μ r)
  have v := (half_pos p).trans_le (loose (h false x b) p).1
  by_contra e
  simp [Finset.not_nonempty_iff_eq_empty.mp e,weight] at v

variable (μ)

def livePool (r : Width) (x) (e : (window μ r false x).Nonempty) : Pool μ where
  s := window μ r false x
  populated := e
  split _ h := ((mem_window μ).mp h).1

lemma fallback (r : Width) : Nonempty (Pool μ) :=
  let ⟨k,h⟩ := (precise μ r (by norm_num) le_rfl).exists
  ⟨livePool μ r _ (h.live le_rfl)⟩

def pool (r : Width) (x) :=
  if e : (window μ r false x).Nonempty then livePool μ r x e else (fallback μ r).some

variable {μ}

structure Pool.At (u : Pool μ) (r : Width) (x : ℝ) : Prop where
  mem {p} : p ∈ u.s ↔ p ∈ μ.C.split ∧ logPrime p ∈ r.span x
  lower : Real.exp x * breadth μ r / 2 ≤ u.total
  upper : u.total ≤ 2 * (Real.exp x * breadth μ r)

lemma Pool.At.inside {u : Pool μ} (h : u.At r x) {p} (d : p ∈ u.s) :
    logPrime p ∈ r.span x := (h.mem.mp d).2

lemma Precise.at_pool (h : Precise μ r s k) (b : beyond k ≤ x) :
    (pool μ r x).At r x := by
  rw [pool,dite_eq_left (h.live b)]
  have l := loose (h false x b) (mul_pos (Real.exp_pos _) (breadth_pos ..))
  exact ⟨mem_window μ,l.1,l.2⟩

lemma at_pool {x : ℕ → ℝ} (b : ∀ᶠ k in home.f, beyond k ≤ x k) :
    ∀ᶠ k in home.f, (pool μ r (x k)).At r (x k) :=
  ((precise μ r (by norm_num) le_rfl).and b).mono fun _ h => h.1.at_pool h.2


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
