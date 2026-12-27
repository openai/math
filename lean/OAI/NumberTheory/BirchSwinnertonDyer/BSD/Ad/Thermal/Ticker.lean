module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.SU
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Chart

/-!
# From one hot bit shear to blocks and analytic gates

The thermal-bit estimate required here is `Supply`. The crucial use
is an upper bound uniform even for many parallel blocks, by paying
separated scalars and summing analytic Taylor coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open World MatU Real Chart

abbrev Key (X : Type) := ℕ × ℕ × X

variable {S : World} {X P : Type} [Finite X] [Nonempty X] [Finite P] [Nonempty P]

/-- Hot bit estimate. -/
def HighRule (x : S.Sky X) (b c : ℝ) : Prop :=
  ∀ {a : ℝ}, 0 ≤ a → ∀ t : Key X → ℂ, (∀ y, ‖t y‖ ≤ exp (-a*S.k)) →
    x.Pays 1 (fun m i y => high (t (m,i,y))) (b * exp (-c*a))

/-- Conclusion needed from thermal bit F2. -/
def Supply : Prop := ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
  ∀ {S : World} {X : Type} [Finite X] [Nonempty X]
    {x : S.Sky X}, x.Lower 0 → HighRule x b c

def Tick (x : S.Sky X) (u : Key X → P → BitGate) (a : ℝ) : Prop :=
  x.Pays 1 (fun m i y => block (u (m,i,y))) a

namespace Tick

variable {x : S.Sky X} {u v : Key X → P → BitGate} {r s : ℝ}

theorem pay (h : Tick x u r) :
    x.Pays 1 (fun m i y => block (u (m,i,y))) r := h

theorem mono (h : Tick x u r) (le : r ≤ s) : Tick x u s := h.pay.mono le

theorem congr (h : Tick x u r) (e : ∀ y p, u y p = v y p) : Tick x v r :=
  (show u = v by funext y p; exact e ..) ▸ h

theorem one : Tick x (fun _ (_ : P) => 1) 0 := by
  unfold Tick
  simp only [block_one]
  exact .one

theorem mul (h : Tick x u r) (k : Tick x v s) :
    Tick x (fun y p => u y p * v y p) (r+s) :=
  (h.pay.mul k.pay).congr (fun _ _ _ => (block_mul ..).symm)

theorem inv (h : Tick x u r) :
    Tick x (fun y p => (u y p)⁻¹) r :=
  h.pay.inv.congr (fun _ _ _ => (block_inv _).symm)

theorem conj (h : Tick x u r) (w : P → BitGate) (k : ∀ p, (w p).Unitary) :
    Tick x (fun y p => w p * u y p * (w p)⁻¹) r :=
  (h.pay.conj (fun _ _ => block w) (fun _ _ => .block k)).congr
    (fun _ _ _ => by rw [block_mul, block_mul, block_inv])

theorem sum {I A : Type} [AddCommMonoid A] (s : Finset I) (f : A → BitGate)
    (z : f 0 = 1) (add : ∀ a b, f (a+b) = f a * f b)
    (g : I → Key X → P → A)
    (h : ∀ i ∈ s, Tick x (fun y p => f (g i y p)) r) :
    Tick x (fun y p => f (∑ i ∈ s, g i y p)) (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [z] using (Tick.one (x:=x) (P:=P))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,add,Finset.card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul]
    rw [add_comm _ r]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem factor (g : ∀ y p, Good (u y p))
    (hs : Tick x (fun y p => scalar _ (expU (tint (u y p)))) r)
    (hl : Tick x (fun y p => high (start (u y p))) s)
    (hm : Tick x (fun y p => high (mid (u y p))) s)
    (hr : Tick x (fun y p => high (last (u y p))) s) :
    Tick x u (r+3*s) := by
  rw [show 3*s = s+s+s by ring]
  apply (hs.mul ((hl.mul (hm.conj (fun _ => mirror) (fun _ => mirror_unit))).mul
    (hr.conj (fun _ => flip) (fun _ => .flip)))).congr
  intro y p
  rw [flip_inv,flip_high]
  exact (Chart.factor (g ..)).symm

end Tick

variable {x : S.Sky X} {a b c : ℝ}

namespace HighRule

theorem rankOne (h : HighRule x b c) (ha : 0 ≤ a)
    (t : Key X → ℂ) (w : P → ℂ)
    (ht : ∀ y, ‖t y‖ ≤ exp (-a*S.k)) (hw : ∀ p, ‖w p‖ ≤ 1) :
    Tick x (fun y p => high (t y * w p)) ((2*b)*exp (-c*a)) := by
  choose u v hu hv e using fun p => exists_spin_sub (R:=1)
    ((hw p).trans (by norm_num))
  have m : Tick x (fun y (_ : P) => high (t y)) (b*exp (-c*a)) :=
    ((h ha t ht).one_kron P).congr (fun _ _ _ => (block_const _).symm)
  rw [mul_assoc, two_mul]
  refine ((m.conj (fun p => spin (u p)) (fun p => (unitary_spin _).mpr (hu p))).mul
    (m.conj (fun p => spin (v p)) (fun p => (unitary_spin _).mpr (hv p))).inv).congr ?_
  intro y p
  rw [spin_high,spin_high,e p,← high_neg,← high_add]
  congr 1
  push_cast
  ring

theorem parallel (h : HighRule x b c) (ha : 0 ≤ a)
    (t : Key X → P → ℂ) (ht : ∀ y p, ‖t y p‖ ≤ exp (-a*S.k)) :
    Tick x (fun y p => high (t y p)) ((Nat.card P*(2*b))*exp (-c*a)) := by
  classical
  let := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card,mul_assoc,← Finset.card_univ]
  let e (i p : P) : ℂ := if i = p then 1 else 0
  exact (Tick.sum Finset.univ high high_zero high_add
    (fun i y p => t y i * e i p)
    (fun i _ => h.rankOne ha _ _ (fun y => ht y i)
      (by intro p; unfold e; split <;> simp))).congr (fun y p => by simp [e])

variable {R : ℝ}

private def Rate (P : Type) [Finite P] [Nonempty P] (x : S.Sky X) (c R : ℝ)
    (z : Key X → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (f : P → ℂ → ℂ), (∀ p, Strip R 1 (f p)) →
    ∀ {d : ℝ}, 0 ≤ d → ∀ (t : Key X → ℂ), (∀ y, ‖t y‖ ≤ exp (-d*S.k)) →
      Tick x (fun y p => high (t y * f p (z y))) (M * exp (-c*d))

private theorem rate_exists (h : HighRule x b c) (hb : 0 < b)
    (z : Key X → ℂ) (hz : ∀ y, ‖z y‖ < R) :
    ∃ M, Rate P x c R z M := by
  refine ⟨Nat.card P*(2*b), by positivity, fun f hf _ hd t ht =>
    h.parallel hd _ (fun y p => ?_)⟩
  rw [norm_mul]
  exact (mul_le_mul (ht y) ((hf p).norm _ (hz y)) (by positivity) (by positivity)).trans_eq
    (mul_one _)

private theorem rate_step (h : HighRule x b c) (hb : 0 < b) (pR : 0 < R)
    (z : Key X → ℂ) {e : ℝ} (he : 0 ≤ e)
    (hz : ∀ y, ‖(↑(2/R : ℝ) : ℂ) * z y‖ ≤ exp (-e*S.k))
    {M} (hm : Rate P x c R z M) :
    Rate P x c R z (2*b + M * exp (-c*e)) := by
  have := hm.1
  refine ⟨by positivity,fun f hf d hd t ht => ?_⟩
  choose g hg dec using fun p => (hf p).step pR
  have l := h.rankOne hd t (fun p => f p 0) ht
    (fun p => (hf p).norm 0 (by simpa))
  have r := hm.2 g hg (add_nonneg hd he)
    (fun y => t y * (↑(2/R : ℝ) * z y))
    (fun y => by
      rw [norm_mul,neg_add,add_mul,exp_add]
      exact mul_le_mul (ht y) (hz y) (norm_nonneg _) (exp_pos _).le)
  rw [add_mul,mul_assoc M,← exp_add,
    add_comm (-c*e), ← mul_add]
  exact (l.mul r).congr (fun y p => by rw [dec p (z y),← high_add,mul_add,mul_assoc])

/-- Uniform coefficient in the analytic estimate. -/
def cap (b c : ℝ) := (2*b+1) / (1-exp (-c*(1/8)))

theorem cap_pos (hb : 0 < b) (hc : 0 < c) : 0 < cap b c :=
  div_pos (by positivity) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))

private theorem reduce {q : ℝ} (hq : q < 1) {s : Set ℝ} (hs : s.Nonempty)
    (nn : ∀ M ∈ s, 0 ≤ M)
    (step : ∀ M ∈ s, 2*b+M*q ∈ s) :
    ∃ M ∈ s, M ≤ (2*b+1)/(1-q) := by
  obtain ⟨M,hM,l⟩ := exists_lt_of_csInf_lt hs (lt_add_one (sInf s))
  have k := csInf_le (show BddBelow s from ⟨0,fun M h => nn M h⟩) (step M hM)
  exact ⟨M,hM,(le_div_iff₀ (sub_pos.mpr hq)).mpr (by linarith)⟩

theorem rooted (h : HighRule x b c) (hb : 0 < b) (hc : 0 < c) (pR : 0 < R)
    (z : Key X → ℂ) (hz : ∀ y, ‖z y‖ < R) (ha : 1/8 ≤ a)
    (small : ∀ y, (2/R)*‖z y‖ ≤ exp (-a*S.k))
    (f : P → ℂ → ℂ) (hf : ∀ p, Rooted R (f p)) :
    Tick x (fun y p => high (f p (z y))) (cap b c * exp (-c*a)) := by
  let t y := (↑(2/R : ℝ) : ℂ) * z y
  have ht (y) : ‖t y‖ ≤ exp (-a*S.k) := by
    rw [show t y = _ from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact small y
  obtain ⟨M,hM,m⟩ := reduce (q:=exp (-c*(1/8))) (s:={M | Rate P x c R z M})
    (exp_lt_one_iff.mpr (by linarith)) (h.rate_exists hb z hz)
    (fun _ k => k.1)
    (fun M => h.rate_step hb pR z (e:=1/8) (by norm_num)
      (fun y => (ht y).trans (exp_le_exp.mpr (by gcongr))))
  choose g hg dec using fun p => (hf p).toStrip.step pR
  refine ((hM.2 g hg (by linarith : 0 ≤ a) t ht).mono
    (mul_le_mul_of_nonneg_right m (exp_pos _).le)).congr ?_
  intro y p
  rw [dec,(hf p).zero,zero_add]

theorem local_factor (h : HighRule x b c) (hc : 0 < c)
    (P : Type) [Finite P] [Nonempty P] (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Key X → P → BitGate, (∀ y p, dist (u y p) 1 ≤ δ) →
      ∀ {r}, Tick x (fun y p => scalar _ (expU (tint (u y p)))) r →
      Tick x u (r+ε) := by
  let m := (Nat.card P : ℝ)*(2*b)
  have l : Filter.Tendsto (fun a : ℝ => m * exp (-c*a)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul m
  obtain ⟨a,ha,k⟩ := ((Filter.eventually_ge_atTop 0).and
    (l.eventually (gt_mem_nhds (by positivity : 0 < ε/3)))).exists
  obtain ⟨δ,hd,t⟩ := tiny (exp_pos (-a*S.k))
  refine ⟨δ,hd,fun u hu r e => ?_⟩
  have v y p := t _ (hu y p)
  refine (Tick.factor (fun y p => (v y p).good) e
    (h.parallel ha _ (fun y p => (v y p).start_le))
    (h.parallel ha _ (fun y p => (v y p).mid_le))
    (h.parallel ha _ (fun y p => (v y p).last_le))).mono ?_
  change m * exp (-c*a) < ε/3 at k
  linarith

theorem local_sl (h : HighRule x b c) (hc : 0 < c)
    (P : Type) [Finite P] [Nonempty P] (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Key X → P → BitGate, (∀ y p, dist (u y p) 1 ≤ δ) →
      (∀ y p, (u y p).det = 1) → Tick x u ε := by
  obtain ⟨δ,hd,k⟩ := h.local_factor hc P ε he
  refine ⟨δ,hd,fun u hu su => ?_⟩
  rw [← zero_add ε]
  exact k u hu (Tick.one.congr (fun y p => by simp [tint,su]))

theorem local_spin (h : HighRule x b c) (hc : 0 < c)
    (P : Type) [Finite P] [Nonempty P] (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Key X → P → ℂ, (∀ y p, ‖u y p‖ ≤ δ) →
      Tick x (fun y p => spin (expU (u y p))) ε := by
  obtain ⟨r,hr,k⟩ := h.local_sl hc P ε he
  have c : Continuous (fun z => spin (expU z)) := by fun_prop
  obtain ⟨δ,hd,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((c.continuousAt (x:=0)).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr))
  exact ⟨δ,hd,fun u hu => k _ (fun y p => by
    simpa using m (show u y p ∈ Metric.closedBall 0 δ by simpa using hu y p))
    (by simp)⟩

end HighRule
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
