module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BitBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cheb
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial BSD.Bound

namespace BSD.P3.Vol.Bit.Vane

def mark (m : ℕ) : ℝ := 4 * ((m:ℝ)+1)^3
def extra (m : ℕ) : ℝ := (25 * mark m)⁻¹

lemma mark_pos (m) : 0 < mark m := by unfold mark; positivity
lemma extra_pos (m) : 0 < extra m := by
  have := mark_pos m; unfold extra; positivity

section Markov
variable {a b x y M : ℝ} {p : ℝ[X]} {m : ℕ}

lemma oscillation (hab : a < b) (hd : p.natDegree ≤ m)
    (hp : ∀ t ∈ Set.Icc a b, |p.eval t| ≤ M) (hM : 0 < M)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |p.eval y - p.eval x| ≤ M * (mark m / (b-a)) * |y-x| := by
  have ht : IsTest a b (M⁻¹ • p) := by
    intro t ht
    rw [eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM),
      inv_mul_le_iff₀ hM, mul_one]
    exact hp t ht
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs (y-x)]
  refine (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le (f := fun t => p.eval t)
    (fun t _ => (p.hasDerivAt _).differentiableAt) ?_ hx hy
  intro t ht'
  have hb := ht.derivative hab t ht'
  rw [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM),
    inv_mul_le_iff₀ hM] at hb
  rw [(p.hasDerivAt _).deriv, Real.norm_eq_abs]
  refine hb.trans ?_
  unfold mark
  have := sub_pos.mpr hab
  gcongr
  exact (natDegree_smul_le ..).trans hd

lemma widen (hab : a < b) (hd : p.natDegree ≤ m)
    (hp : IsTest a b p)
    (hx : x ∈ Set.Icc (a-(b-a)*extra m) (b+(b-a)*extra m)) :
    |p.eval x| ≤ 2 := by
  have hcont : Continuous fun z => p.eval z :=
    continuous_iff_continuousAt.mpr fun _ => (p.hasDerivAt _).continuousAt
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hx⟩ hcont.abs.continuousOn
  refine (hm hx).trans ?_
  by_contra! hm'
  change 2 < |p.eval z| at hm'
  have he := extra_pos m
  have hd' := sub_pos.mpr hab
  have he' : 0 < (b-a)*extra m := by positivity
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ Set.Icc a b, |z-w| ≤ (b-a)*extra m := by
    obtain ⟨_,_⟩ := hz
    rcases le_total z a with h | h
    · exact ⟨a, ⟨le_rfl,hab.le⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rcases le_total z b with h' | h'
    · exact ⟨z, ⟨h,h'⟩, by simpa using he'.le⟩
    · exact ⟨b, ⟨hab.le,le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hM : 0 < |p.eval z| := by linarith
  have h : |p.eval z - p.eval w| ≤ |p.eval z|/25 := by
    refine (oscillation ?_ hd (fun _ h => hm h) hM ?_ hz).trans ?_
    · linarith
    · constructor <;> linarith [hw.1,hw.2]
    have := mark_pos m
    calc
      _ ≤ |p.eval z| * (mark m / (b-a)) * ((b-a)*extra m) := by
        gcongr <;> linarith
      _ = _ := by unfold extra; field_simp
  linarith [abs_sub_abs_le_abs_sub (p.eval z) (p.eval w), hp w hw]
end Markov

def span (m a : ℕ) : ℝ := mesh a + extra m

lemma span_pos (m a) : 0 < span m a := add_pos (mesh_pos a) (extra_pos m)

def Test (m a : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ m ∧ ∀ t ∈ Set.Icc 0 (span m a), |p.eval t| ≤ 2

def node (m a : ℕ) : Fin (m+1) → ℝ := chebNode 0 (span m a) m
def card (m a : ℕ) : Fin (m+1) → ℝ[X] := chebDual 0 (span m a) m

variable {a b c m : ℕ} {p : ℝ[X]} {x : ℝ}

lemma nest (m : ℕ) (h : a ≤ b) :
    Set.Icc 0 (span m b) ⊆ Set.Icc 0 (span m a) :=
  Set.Icc_subset_Icc_right (by unfold span mesh; gcongr; norm_num)

lemma Test.mono (hp : Test m a p) (h : a ≤ b) : Test m b p :=
  ⟨hp.1, fun _ ht => hp.2 _ (nest m h ht)⟩

lemma test_zero (hd : p.natDegree ≤ m) (hp : IsTest 0 1 p) : Test m 0 p := by
  refine ⟨hd, fun t ht => widen zero_lt_one hd hp ?_⟩
  rw [span, mesh_zero] at ht
  simpa using And.intro (show -extra m ≤ t by linarith [ht.1, extra_pos m]) ht.2

lemma test_card (m a j) : Test m a (card m a j) :=
  ⟨chebDual_natDegree .., chebDual_bound _⟩

lemma node_mem (m a j) : node m a j ∈ Set.Icc 0 (span m a) :=
  chebNode_mem (span_pos ..).le _

def level (m : ℕ) : ℝ := 50 * mark m ^ 2

lemma Test.delta (hp : Test m a p) (hx : x ∈ Set.Icc 0 (span m (a+1))) :
    |p.eval (x + mesh (a+1)) - p.eval x| ≤ level m * mesh (a+1) := by
  refine (oscillation (span_pos m a) hp.1 hp.2 (by norm_num)
    (nest m a.le_succ hx) ?_).trans ?_
  · rcases hx with ⟨_,h⟩
    rw [span, mesh_succ] at h ⊢
    constructor <;> linarith [mesh_pos a]
  rw [sub_zero, add_sub_cancel_left, abs_of_pos (mesh_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (mesh_pos _).le
  have := mark_pos m
  have := extra_pos m
  calc
    _ ≤ 2 * (mark m / extra m) := by
      gcongr
      exact le_add_of_nonneg_left (mesh_pos _).le
    _ = _ := by rw [extra, div_inv_eq_mul, level]; ring

private lemma interp (hd : p.natDegree ≤ m) (c : ℕ) (v y : ℝ) :
    (∑ j, (p.eval (node m c j + v) - p.eval (node m c j)) * (card m c j).eval y)
      = p.eval (y + v) - p.eval y := by
  have hd' : (p.comp (X + C v) - p).natDegree ≤ m := by
    refine (natDegree_sub_le ..).trans (max_le ?_ hd)
    simpa using (natDegree_comp_le (p := p) (q := X + C v)).trans (by simpa using hd)
  have h := congrArg (eval y) (cheb_interpolate (span_pos m c) hd')
  simpa only [eval_finsetSum, eval_smul, smul_eq_mul, eval_sub, eval_comp, eval_add, eval_X,
    eval_C, node, card] using h

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [Linear ℝ 𝒞]
  {A : 𝒞} (B : Bit A)

def play (a b : ℕ) (p : ℝ[X]) (x : ℝ) : End A :=
  aeval (x • 1 + (B.pref b - B.pref a)) p

def cable (a b : ℕ) (last : Bool) (p : ℝ[X]) (x : ℝ) : End A :=
  play B a b p x - play B a (if last then b-1 else a) p x

omit [Linear ℝ 𝒞] in
private lemma ext (n : ℕ) {u v : End A}
    (h : ∀ s : Fin n → Bool, u * B.cell s = v * B.cell s) : u = v := by
  rw [← mul_one u, ← mul_one v, ← B.sum_cell n, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => h _

lemma cable_step (a) (last) (p) (x) :
    cable B a (a+1) last p x =
      (p.eval (x + mesh (a+1)) - p.eval x) • B.bit a := by
  refine ext B (a+1) fun s => ?_
  let j : Fin (a+1) := ⟨a,a.lt_succ_self⟩
  have h := B.bit_mul_cell s j
  change B.bit a * _ = _ at h
  rw [cable, Nat.add_sub_cancel, ite_self, play, play, pref_succ,
    add_sub_cancel_left, term, sub_self, add_zero, sub_mul,
    aeval_mul (t := x + if s j then mesh (a+1) else 0), aeval_mul (t := x),
    smul_mul_assoc, h]
  · split
    · rw [sub_smul]
    · rw [add_zero, sub_self, smul_zero]
  · rw [smul_mul_assoc, one_mul]
  · rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h, add_smul]
    split
    · rfl
    · rw [zero_smul, smul_zero]

private lemma pref_scalar {n : ℕ} (s : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    ∃ v : ℝ, B.pref k * B.cell s = v • B.cell s := by
  induction k with
  | zero => exact ⟨0, by rw [pref_zero, zero_mul, zero_smul]⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (by omega)
    have h := B.bit_mul_cell s ⟨k,hk⟩
    change B.bit k * _ = _ at h
    refine ⟨v + if s ⟨k,hk⟩ then mesh (k+1) else 0, ?_⟩
    rw [pref_succ, add_mul, hv, term, smul_mul_assoc, h, add_smul]
    split
    · rfl
    · rw [zero_smul, smul_zero]

private lemma cable_scalar {e : End A} {u v : ℝ}
    (hu : B.pref a * e = u • e) (hv : B.pref b * e = v • e)
    (p : ℝ[X]) (x : ℝ) :
    cable B a b false p x * e = (p.eval (x + (v-u)) - p.eval x) • e := by
  rw [cable, _root_.ite_eq_right Bool.false_ne_true, play, play, sub_self, add_zero,
    sub_mul, aeval_mul (t := x + (v-u)), aeval_mul (t := x), sub_smul]
  · rw [smul_mul_assoc, one_mul]
  · rw [add_mul, sub_mul, smul_mul_assoc, one_mul, hv, hu, add_smul, sub_smul]

private lemma split_full (ha : a ≤ c) (hb : c ≤ b) (hd : p.natDegree ≤ m) (x : ℝ) :
    cable B a b false p x =
      cable B a c false p x + cable B c b false p x +
        ∑ j, cable B c b false (card m c j) x * cable B a c false p (node m c j) := by
  refine ext B b fun s => ?_
  obtain ⟨u,hu⟩ := pref_scalar B s (ha.trans hb)
  obtain ⟨v,hv⟩ := pref_scalar B s hb
  obtain ⟨w,hw⟩ := pref_scalar B s le_rfl
  rw [cable_scalar B hu hw, add_mul, add_mul, cable_scalar B hu hv,
    cable_scalar B hv hw, Finset.sum_mul]
  simp_rw [mul_assoc, cable_scalar B hu hv, mul_smul_comm, cable_scalar B hv hw, smul_smul]
  rw [← add_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, interp hd, interp hd, show x + (w-v) + (v-u) = x+(w-u) by ring]
  ring

private lemma cable_last (a b) (p) (x) :
    cable B a b true p x = cable B a b false p x - cable B a (b-1) false p x := by
  simp [cable]

/-- Merge two blocks of translation matrices, testing each on a
polynomial followed by evaluation. The three terms record whether
there is a digit charge on just the left, just the right or both.
If paying by the last digit, suppress the left-only term. -/
lemma cable_split (ha : a ≤ c) (hb : c < b) (last : Bool)
    (hd : p.natDegree ≤ m) (x : ℝ) :
    cable B a b last p x =
      (if last then 0 else cable B a c false p x) + cable B c b last p x +
        ∑ j, cable B c b last (card m c j) x * cable B a c false p (node m c j) := by
  cases last
  · exact split_full B ha hb.le hd x
  rw [_root_.ite_eq_left rfl]
  simp_rw [cable_last, sub_mul, Finset.sum_sub_distrib]
  rw [split_full B ha hb.le hd, split_full B ha (by omega : c ≤ b-1) hd]
  abel

lemma cable_increment (n : ℕ) (p) :
    cable B 0 (n+1) true p 0 =
      aeval (B.pref (n+1)) p - aeval (B.pref n) p := by
  simp [cable, play]

end BSD.P3.Vol.Bit.Vane

end OAI.NumberTheory.BirchSwinnertonDyer
