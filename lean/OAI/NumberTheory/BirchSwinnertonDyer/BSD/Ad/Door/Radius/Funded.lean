module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Charters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius.Through

/-!
# Gauss radii at finite places

`Funded a f`: with slopes given by a bill a,
there exists an intercept bill for Gauss bounds
at all finite places, all conjugates tested.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
open Laurent Filter Topology Plate Real

abbrev FinPaid (a b : Bill) (f : ℂ → ℂ) :=
  ∀ (v : FPlace ℚ) (g : GalAbs ℚ),
    Fits (cash (.finite v) g) (a (.finite v)) (exp (b (.finite v))) f

def Funded (a : Bill) (f : ℂ → ℂ) : Prop :=
  ∃ b : Bill, FinPaid a b f

abbrev Tight (a : Bill) (f : ℂ → ℂ) :=
  ∀ (v : FPlace ℚ) (g : GalAbs ℚ), Fits (cash (.finite v) g) (a (.finite v)) 1 f

namespace Funded

variable {a b c : Bill} {f g : ℂ → ℂ}

lemma of_tight (hf : Tight a f) : Funded a f :=
  ⟨0, fun v g => by simpa using hf v g⟩

lemma bounded (hf : Funded a f) (v : FPlace ℚ) (g : GalAbs ℚ) :
    Bounded (cash (.finite v) g) (a (.finite v)) f :=
  let ⟨_,h⟩ := hf; (h v g).bounded

lemma congr (hf : Funded a f) (he : f =ᶠ[𝓝[≠] 0] g) : Funded a g :=
  let ⟨_,h⟩ := hf; ⟨_, fun v g => (h v g).congr he⟩

lemma mero (hf : Funded a f) : MeromorphicAt f 0 :=
  (hf.bounded (ratPlace ⟨2,Nat.prime_two⟩) 1).mero

lemma mono (hf : Funded a f) (hac : a ≤ c) : Funded c f := by
  obtain ⟨l,hl⟩ := meromorphicAt_iff.mp hf.mero
  obtain ⟨b,hb⟩ := hf
  refine ⟨(l:ℝ) • (a-c) + b, fun v g => ?_⟩
  rw [Finsupp.add_apply, exp_add, Finsupp.smul_apply, smul_eq_mul, mul_comm (l:ℝ)]
  exact (hb v g).mono hl (hac _)

lemma zero : Funded a 0 := of_tight fun _ _ => fits_zero zero_le_one

lemma one : Funded a 1 := of_tight fun _ _ => fits_one

lemma const {x : ℂ} (hx : x ∈ alg) : Funded a (fun _ => x) :=
  let ⟨b,_,hb⟩ := cash_cover hx; ⟨b, fun _ g => (fits_const x).weaken (hb _ g)⟩

lemma neg (hf : Funded a f) : Funded a (-f) :=
  let ⟨_,h⟩ := hf; ⟨_, fun v g => (h v g).neg⟩

lemma add (hf : Funded a f) (hg : Funded a g) : Funded a (f+g) := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := hg
  refine ⟨b ⊔ c, fun v g => ?_⟩
  apply Fits.add (cash_nonarch v g)
  · exact (hb v g).weaken (exp_le_exp.mpr (le_sup_left (α := Bill) _))
  · exact (hc v g).weaken (exp_le_exp.mpr (le_sup_right (α := Bill) _))

lemma sub (hf : Funded a f) (hg : Funded a g) : Funded a (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul (hf : Funded a f) (hg : Funded a g) : Funded a (f*g) := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := hg
  refine ⟨b+c, fun v g => ?_⟩
  rw [Finsupp.add_apply, exp_add]
  exact (hb v g).mul (cash_nonarch v g) (hc v g)

def subring (a : Bill) : Subring (ℂ → ℂ) where
  carrier := {f | Funded a f}
  zero_mem' := zero
  one_mem' := one
  add_mem' := add
  neg_mem' := neg
  mul_mem' := mul

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, Funded a (f i)) : Funded a (∑ i ∈ s, f i) :=
  (subring a).sum_mem h

lemma pow (hf : Funded a f) (n : ℕ) : Funded a (f^n) :=
  (subring a).pow_mem hf n

lemma shift (hf : Funded a f) (m : ℤ) : Funded a (shift m f) := by
  obtain ⟨b,hb⟩ := hf
  refine ⟨-((m:ℝ) • a) + b, fun v g => ?_⟩
  rw [Finsupp.add_apply, exp_add, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    mul_comm (m:ℝ)]
  exact (hb v g).shift m

lemma id : Funded a (fun z => z) := by
  rw [show (fun z => z) = Radius.shift 1 1 by ext; simp [Radius.shift]]
  exact one.shift _

lemma eventually_tight (hf : Funded a f) (hs : Starts 1 f) :
    ∀ᶠ b in atTop, Tight b f := by
  obtain ⟨c,hc⟩ := hf
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (a+c)] with b hab hb v g
  refine ((hc v g).mono hs (hab _)).weaken ?_
  rw [Int.cast_one, mul_one, ← exp_add, exp_le_one_iff, sub_add_eq_add_sub, sub_nonpos]
  exact hb _

lemma eventually_inv (hf : Funded a f) (ha : AnalyticAt ℂ f 0)
    (hx : f 0 ∈ alg) (hne : f 0 ≠ 0) :
    ∀ᶠ b in atTop, Funded b f⁻¹ := by
  let c := (f 0)⁻¹
  let k : ℂ → ℂ := fun _ => c
  have hk (a : Bill) : Funded a k := const (alg.inv_mem hx)
  have ht : AnalyticAt ℂ (k*f) 0 := analyticAt_const.mul ha
  have h0 : (k*f) 0 = 1 := inv_mul_cancel₀ hne
  filter_upwards [(((hk _).mul hf).sub one).eventually_tight
    (starts_one_sub (starts_holo ht) ((coeff_zero ht).trans h0))] with b hb
  have hi : Funded b (k*f)⁻¹ := by
    apply of_tight
    intro v g
    have h := (hb v g).add (cash_nonarch v g) fits_one
    rw [sub_add_cancel] at h
    exact h.inv_unit (cash_nonarch v g) ht h0
  refine ((hk b).mul hi).congr (EventuallyEq.of_eq ?_)
  ext z
  change c * (c * f z)⁻¹ = _
  rw [mul_inv, mul_inv_cancel_left₀ (inv_ne_zero hne)]
  rfl

end Funded

/-- Paid at all places. -/
abbrev Paid (a b : Bill) (f : ℂ → ℂ) :=
  ∀ v g, Fits (cash v g) (a v) (exp (b v)) f

variable {f : ℂ → ℂ} {a b c : Bill}

lemma Paid.mono (h : Paid a b f) (hbc : b ≤ c) : Paid a c f :=
  fun v g => (h v g).weaken (exp_le_exp.mpr (hbc v))

private lemma uniform (hh : ∀ᶠ σ in hush, ∀ n, σ (coeff n f) = coeff n f)
    (v : Place ℚ) (s : ℝ) (h : ∀ g, Bounded (cash v g) s f) :
    ∃ B : ℝ, ∀ g, Fits (cash v g) s (exp B) f := by
  choose C hC using h
  let x (g : GalAbs ℚ) (n : ℤ) := signet g (coeff n f)
  have hx : (Set.range x).Finite := finite_signet hh
  obtain ⟨B,hB⟩ := (hx.image (fun y => C (Function.invFun x y))).bddAbove
  refine ⟨B, fun g => ⟨(hC g).mero, fun n => ?_⟩⟩
  let g' := Function.invFun x (x g)
  have h' : x g' = x g := Function.invFun_eq (Set.mem_range_self g)
  rw [cash_eq, ← show signet g' (coeff n f) = signet g (coeff n f) from congrFun h' n, ← cash_eq]
  refine ((hC g').weaken (le_trans ?_ (show B ≤ exp B by linarith [add_one_le_exp B]))).le n
  exact hB ⟨x g, Set.mem_range_self _, rfl⟩

/-- Tighten slopes place by place. We need some coarse estimate at finite
places for finite support of the intercept, and joint algebraicity
for uniformity over conjugates. -/
lemma paid_of_bounded (hc : Funded c f)
    (hh : ∀ᶠ σ in hush, ∀ n, σ (coeff n f) = coeff n f)
    (h : ∀ v g, Bounded (cash v g) (a v) f) :
    ∃ b : Bill, 0 ≤ b ∧ Paid a b f := by
  classical
  obtain ⟨d,hd⟩ := hc
  choose B hB using fun v => uniform hh v (a v) (h v)
  let s := a.support ∪ c.support ∪ d.support ∪ {Place.infinite ratInf}
  let b : Bill := Finsupp.onFinset s (fun v => if v ∈ s then max 0 (B v) else 0)
    (fun v => by contrapose!; intro hv; simp [hv])
  refine ⟨b, fun v => ?_, fun v g => ?_⟩
  · change (0:ℝ) ≤ if v ∈ s then _ else _
    split <;> simp
  by_cases hv : v ∈ s
  · refine (hB v g).weaken (exp_le_exp.mpr ?_)
    simp [b,hv]
  have he : b v = 0 := _root_.ite_eq_right hv
  simp only [s, Finset.mem_union, Finset.mem_singleton, Finsupp.mem_support_iff,
    not_or, not_ne_iff] at hv
  rw [he,hv.1.1.1]
  rcases v with v|v
  · simpa only [hv.1.1.2,hv.1.2] using hd v g
  · exact (hv.2 (by rw [Subsingleton.elim v ratInf])).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Radius
