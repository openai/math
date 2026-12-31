module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Simple
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BenchDistantMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Measure
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.Search.WindowFacts
import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.FrobLaw

/-! # Scalar survey validity -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open Pave Survey Search Filter Mixed Real
open scoped NNReal
variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {F : GField} {m : o.Axes} {W : o.Width}

private def bin {w : ℝ} {d : Block} (hd : d.Good w) (c : F.G) : Bin F :=
  ⟨d.x,d.x+d.ℓ,c,d.h,by linarith [hd.ℓ_pos],by simpa using hd.short,hd.h_pos⟩

private lemma cost_mass {d : Block} (hd : d.Good (W.w * F.d)) (c : F.G) :
    (bin hd c).profile.mass ≤ W.w := by
  apply le_of_mul_le_mul_left _ (show 0 < (F.d : ℝ) by exact_mod_cast F.d_pos)
  rw [Bin.mass,Bin.μ,mul_comm _ W.w,mul_comm _ (Bin.ℓ _)]
  simpa [bin,Bin.ℓ] using hd.fits

private lemma cost₁ (h : M.Slots) (hm : 0 < m.ρ) (hw : 0 < W.w)
    {d : Block} (hd : d.Good (W.w * F.d)) (c : F.G) :
    let x := M.slot F m W (d.profile c)
    M.h x ≤ ↑(rk x * (exp (d.x+d.ℓ) * (W.w + |M.C F| *d.h/d.ℓ^2))) := by
  let b := bin hd c
  have el : b.ℓ = d.ℓ := by simp [b,bin,Bin.ℓ]
  intro x
  have hr : rk x = m.ρ * b.μ := by
    change rk (M.slot F m W b.profile) = _
    rw [h.slot_rank b.step, min_eq_right (cost_mass hd c),← b.mass,← mul_assoc]
    rfl
  have he : b.ν ≤ d.ℓ * exp (d.x+d.ℓ) := by
    change exp (d.x+d.ℓ) - exp d.x ≤ _
    have e : exp (-d.ℓ) * exp (d.x+d.ℓ) = exp d.x := by rw [← exp_add]; ring_nf
    nlinarith [Real.add_one_le_exp (-d.ℓ), exp_pos (d.x+d.ℓ)]
  refine (h.slot_cost b (cost_mass hd c)).trans (EReal.coe_le_coe ?_)
  rw [hr,Bin.μ,el,← mul_assoc _ (exp _),Bin.fee,el]
  have := hd.h_pos
  refine mul_le_mul_of_nonneg ?_ ?_ (mul_pos hm b.ω_pos).le (by positivity)
  · rw [Bin.ω,mul_assoc,mul_assoc]
    gcongr
  · gcongr
    · exact le_abs_self _
    · exact le_rfl

private lemma cost (h : M.Slots) (hm : 0 < m.ρ) (hw : 0 < W.w)
    {d : Block} (hd : d.Good (W.w * F.d)) (c : F.G) :
    M.Priced ((M.reed F m W).ramp (d.profile c))
      (exp (d.x+d.ℓ) * (W.w + |M.C F| *d.h/d.ℓ^2)) := by
  let r := h.valid (F := F) hm hw
  have hh := hd.h_pos
  intro t
  rcases le_or_gt t 0 with hn | hp
  · have e : ((M.reed F m W).ramp (d.profile c)).ge t = ⊤ :=
      top_unique (by simpa [hn] using (r.ramp_range (f := d.profile c)).1 t)
    rw [e, Engine.h, show M.d _ ⊤ = 0 from (M.flat 0).d_top _,neg_zero, EReal.coe_nonneg]
    exact mul_nonneg (rk_nonneg _) (by positivity)
  rw [r.ge_ramp (Block.profile_step _) hp]
  rcases le_or_gt 1 t with ht | ht
  · rw [toNNReal_of_nonpos (by linarith), zero_smul]
    have e : M.slot F m W 0 = ⊥ :=
      (eq_of_le_of_rk_ge bot_le (by rw [h.slot_rank .zero]; simp [hw.le])).symm
    change M.h (M.slot _ _ _ _) ≤ ↑(rk (M.slot _ _ _ _) * _)
    rw [e,Engine.h,M.d_bot]
    simp
  let v : Block := { d with h := (1-t)*d.h }
  have low : v.h ≤ d.h := mul_le_of_le_one_left hh.le (by linarith)
  have hv : v.Good (W.w * F.d) :=
    ⟨hd.ℓ_pos,mul_pos (by linarith) hh,hd.short,
      (mul_le_mul_of_nonneg_left low hd.ℓ_pos.le).trans hd.fits⟩
  have e : (1-t).toNNReal • d.profile c = v.profile c := by
    ext
    simp only [Profile.smul_apply,Block.profile,Profile.colored,Profile.coe_bar,
      max_eq_left hh.le,max_eq_left hv.h_pos.le,Real.coe_toNNReal _ (sub_nonneg.mpr ht.le)]
    simp +contextual [v, Set.indicator]
  rw [e]
  refine (cost₁ h hm hw hv c).trans (EReal.coe_le_coe ?_)
  apply mul_le_mul_of_nonneg_left _ (rk_nonneg _)
  change exp (d.x + d.ℓ) * (_ + _ / d.ℓ ^ 2) ≤ _
  gcongr

private lemma budget_est {n : ℕ} {p : Cfg 0 n} (s : Size p) (hw : 0 < W.w)
    (large : 1 + 2 * (|M.C F| * F.d) ≤ tolerance n * Z n)
    (X : ℝ) (k) :
    let d := Bench.window p (W.w * F.d) X k
    exp (d.x+d.ℓ) * (W.w + |M.C F| * d.h / d.ℓ^2) ≤
      W.w * exp X * (1 + tolerance n) := by
  have zp := Zp (n := n)
  have z1 := Z1 (n := n)
  have dh : p.δ ≤ 1/2 := by
    linarith [s.delta, (div_le_one zp).mpr z1]
  have e : exp p.δ ≤ 1 + 1 / Z n := calc
    _ ≤ 1 / (1 - p.δ) := exp_bound_div_one_sub_of_interval p.δ_pos.le (by linarith)
    _ ≤ _ := by rw [div_le_iff₀ (by linarith)]; nlinarith [p.δ_pos,s.delta]
  have e2 : exp p.δ ≤ 2 := by linarith [(div_le_one zp).mpr z1]
  have ld : 1 / Z n ^ 2 ≤ p.δ :=
    div_le_div_of_nonneg_right (Size.one ..) (sq_nonneg _)
  have r : p.y0 / p.δ^2 ≤ 1 / Z n := calc
    _ ≤ (1 / Z n ^ 5) / (1 / Z n ^ 2)^2 := by gcongr; exact s.age_le
    _ = _ := by field_simp
  dsimp [Bench.window,Bench.footprint,Bench.left]
  rw [show X + _ + _ = X + p.δ * offset 0 n k by ring, exp_add]
  have hy := p.y0_pos (s.eq.symm ▸ one_pos)
  have os := mul_le_of_le_one_right p.δ_pos.le (offset_lt_one k).le
  calc
    _ ≤ exp X * exp p.δ * _ := by gcongr
    _ = W.w * exp X * (exp p.δ + exp p.δ * (|M.C F| * F.d) * (p.y0 / p.δ^2)) := by ring
    _ ≤ W.w * exp X * (1 + 1 / Z n + 2 * (|M.C F| * F.d) * (1 / Z n)) := by gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_assoc, add_le_add_iff_left, ← one_add_mul, mul_one_div,div_le_iff₀ zp]
      exact large

private lemma budget (h : M.Slots) (hm : 0 < m.ρ) (hw : 0 < W.w) :
    ∀ᶠ i in (fuel 0).W.f, (M.simple F m W i.2).Budget ((fuel 0).cfg i) := by
  have hp : 0 < W.w * (F.d : ℝ) := mul_pos hw (by exact_mod_cast F.d_pos)
  filter_upwards [sizes 0,tiny 0 hp,(indices 0).eventually (tolerance_large.eventually
      (eventually_ge_atTop (1+2*(|M.C F| * F.d))))] with i s t hl X r _ k
  let d := Bench.window ((fuel 0).cfg i) (W.w * F.d) X k
  have hd : d.Good (W.w * F.d) := t.marker _
  change M.Priced ((M.simple F m W _).simplex _ d ..) _
  rw [simple_eq (h.valid hm hw) _ hd]
  exact (cost h hm hw hd _).mono (budget_est s hw hl X k)

private lemma cofinite_bound {a ε : ℝ} (ha : 0 < a) (he : 0 < ε)
    (hr : (ramPrimes F).Finite) (b : ℝ) :
    ∀ᶠ v : FinPlace F in cofinite, v.ramIdx ℚ = 1 ∧
      b ≤ v.toPlace.weight * (a * logPrime v.p * ε) := by
  have hp : Tendsto (fun v : FinPlace F => v.p) cofinite cofinite :=
    Tendsto.cofinite_of_finite_preimage_singleton
      (fun p => Set.finite_coe_iff.mp (inferInstanceAs (Finite (AbovePrime F p))))
  have hn : Tendsto (fun v : FinPlace F => v.p.val) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite.comp hp
  have hl : Tendsto (fun v : FinPlace F => logPrime v.p) cofinite atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have dp : 0 < (F.d : ℝ) := by exact_mod_cast F.d_pos
  filter_upwards [hp.eventually hr.eventually_cofinite_notMem,
    (((hl.const_mul_atTop ha).atTop_mul_const he).const_mul_atTop (one_div_pos.mpr dp)).eventually
      (eventually_ge_atTop b)] with v hv hb
  have hw : 1 / (F.d:ℝ) ≤ v.toPlace.weight :=
    div_le_div_of_nonneg_right (by exact_mod_cast absDegree_pos _) dp.le
  exact ⟨(notMem_ramPrimes F _).mp hv _ rfl, hb.trans (mul_le_mul_of_nonneg_right hw
    (mul_pos (mul_pos ha (logPrime_pos v.p)) he).le)⟩

variable {k : ℕ}

private lemma pitch (h : M.Slots) (distant : M.DistantMass) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hr : (ramPrimes (T.K k)).Finite) (n) :
    (M.simple (T.K k) m W n).Pitch k le_rfl := by
  intro c d hd s r _ ε he
  let b := bin hd c
  have ha := mul_pos hd.h_pos (exp_pos d.x)
  filter_upwards [cofinite_bound ha he hr (m.ρ * b.ω * b.fee (M.C (T.K k)) W.w)] with v hv he
  refine ⟨s,fun _ hm => hm,?_⟩
  let d' := { d with x := d.x + logPrime v.p }
  have hd' : d'.Good (W.w * (T.K k).d) := ⟨hd.ℓ_pos,hd.h_pos,hd.short,hd.fits⟩
  rw [simple_eq (h.valid hm hw) _ hd,simple_eq (h.valid hm hw) _ hd']
  have m1 : Price.Matched v 1 c 1 :=
    (Price.matched_unram hv.1).mpr (by simpa [GField.res_refl] using he.symm)
  intro Q
  obtain ⟨eq,le⟩ := distant k m W v Q b (bin hd' 1) 1 _ hm (cost_mass hd c) one_pos
    (by rw [Int.cast_one,one_mul]; rfl)
    (by simp [bin,d',b,Bin.ℓ]) rfl (mul_pos ha (logPrime_pos v.p)) (by
      change _ ≤ _ * Price.coeff v 1 c 1
      rw [m1.coeff_pos_shift one_pos,hv.1,Nat.cast_one,div_one]
      exact le_rfl)
  have f := le_of_mul_le_mul_left (le.trans hv.2) v.toPlace.weight_pos
  exact ⟨eq.ge.trans f,f⟩

public lemma simple_valid (h : M.Slots) (distant : M.DistantMass) (hm : 0 < m.ρ) (hw : 0 < W.w)
    (hr : (ramPrimes (T.K k)).Finite) :
    (M.simple (T.K k) m W).Valid where
  plot := Eventually.of_forall fun _ => {
    bench := simple_bench (h.valid hm hw)
    rect _ _ _ := simple_rect _ _
    priced c _ hd _ _ _ := by rw [simple_eq (h.valid hm hw) _ hd]; exact ⟨_,cost h hm hw hd c⟩
    pitch := ⟨_,_,pitch h distant hm hw hr _⟩
  }
  budget := budget h hm hw
  extra _ _ _ _ := Eventually.of_forall (fun _ _ i => i.elim0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
