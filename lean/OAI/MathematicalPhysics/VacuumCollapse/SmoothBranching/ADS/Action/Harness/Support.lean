module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Exact and support algebra of harness operators

For the ADS xlocal spatial quantization and its use with apertures.
The exact narrow bandwidth furnished by the quantization toolbox is
in coefficient labels. Here we track that bandwidth and convert to
joint spectral support, using that left and right degrees differ
by at most four.

* `Narrow`, `SliceNarrow` consequences, including `.rowFin`, `.colFin`.
* `Tight` for the perturbations during construction (tracks losses
  as a slack parameter); implies `Narrow` given sense preservation.
* Basic examples (`waveOp`) and cone identities.

Also the exact operator algebra for the two normalization procedures:

* `balance`: symmetrize for reality and the two geometric reflections.
* `clamp`: enforce TT and sense blocks, and selfadjointness.

These lemmas don't depend on estimates of the operators. They use
finite row/column support on one side where needed for associativity
and real conjugation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open RM

section

variable {X Y : COp WaveIx WaveIx} {S : SOp WaveIx WaveIx}

/-! ## Consequences of narrowness -/

private theorem d_entry : (0.0000001 : ℝ) = 1 / 10^7 := by norm_num

private theorem d_link : (0.00001 : ℝ) = 1 / 10^5 := by norm_num

private theorem d_widen : (0.0001 : ℝ) = 1 / 10^4 := by norm_num

private theorem ratio {x y : ℝ} (hy : 0 < y) (h : |x-y| ≤ (2 / 10^7) * y) :
    x ≤ 2 * y ∧ y ≤ 2 * x := by
  constructor <;> rarith [hy, abs_le.mp h]

private theorem ratio_entry {x y : ℝ} (hy : 0 < y) (h : |x-y| ≤ 0.0000001 * y) :
    x ≤ 2 * y ∧ y ≤ 2 * x := by
  rw [d_entry] at h
  apply ratio hy
  rarith [hy, h]

theorem SliceNarrow.slam_ratio (hs : SliceNarrow S) {q p} (h : S.get q p ≠ 0) :
    slam q.1 ≤ 2 * slam p.1 ∧ slam p.1 ≤ 2 * slam q.1 :=
  ratio_entry (slam_pos _) (hs h).2

private theorem flip_dag {I J : Type} {T : MatOp I J} {i j} (h : T†.col j i ≠ 0) :
    T.get j i ≠ 0 := by
  rw [MatOp.col_apply, MatOp.dag_get] at h
  exact fun hh => h (by rw [hh, map_zero])

theorem SliceNarrow.colFin [BaseAPI] (hs : SliceNarrow S) : S.ColFin :=
  fun p => (finite_spat_le (2 * slam p.1)).subset fun _ h => (hs.slam_ratio h).1

theorem SliceNarrow.rowFin [BaseAPI] (hs : SliceNarrow S) : S.RowFin :=
  fun q => (finite_spat_le (2 * slam q.1)).subset fun _ h => (hs.slam_ratio (flip_dag h)).2

variable [Period]

theorem lam_distance (q p : CIdx) :
    |lam q - lam p| ≤ |tau q.1 - tau p.1| + |slam q.2 - slam p.2| := by
  have rep (u : CIdx) : lam u = ‖Complex.mk (tau u.1) (slam u.2)‖ := by
    simp only [lam, lamAt, Complex.norm_eq_sqrt_sq_add_sq]
  rw [rep, rep]
  exact (abs_norm_sub_norm_le ..).trans (Complex.norm_le_abs_re_add_abs_im _)

theorem Narrow.slam_ratio (hx : Narrow X) {q p} (h : X.get q p ≠ 0) :
    slam q.1.2 ≤ 2 * slam p.1.2 ∧ slam p.1.2 ≤ 2 * slam q.1.2 :=
  ratio_entry (slam_pos _) (hx.entry h).2.1

theorem Narrow.lam_change (hx : Narrow X) {q p} (h : X.get q p ≠ 0) :
    |lam q.1 - lam p.1| ≤ (2 / 10^7) * lam p.1 := by
  have e := (hx.entry h).2
  rw [d_entry] at e
  rarith [lam_distance q.1 p.1, e, slam_le_lam p.1]

theorem Narrow.lam_ratio (hx : Narrow X) {q p} (h : X.get q p ≠ 0) :
    lam q.1 ≤ 2 * lam p.1 ∧ lam p.1 ≤ 2 * lam q.1 :=
  ratio (lam_pos _) (hx.lam_change h)

theorem Narrow.colFin [BaseAPI] (hx : Narrow X) : X.ColFin :=
  fun p => (finite_full_le (2 * lam p.1)).subset fun _ h => (hx.lam_ratio h).1

theorem Narrow.rowFin [BaseAPI] (hx : Narrow X) : X.RowFin :=
  fun q => (finite_full_le (2 * lam q.1)).subset fun _ h => (hx.lam_ratio (flip_dag h)).2

/-! ## The cone widening rule -/

theorem Linked.widen {k l : ℤ} {n m : ℕ} (h : Linked k n l m) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : a + 0.0001 ≤ b) {s : Sense}
    (hi : coneOK a s l m) : coneOK b s k n := by
  rcases h with ⟨hn, _, hd, ht⟩
  rw [d_link] at hd ht
  rw [d_widen] at hb
  have hu : |s.val * (tau k - tau l)| ≤ (1 / 10^5) * m := by
    rw [abs_mul, Sense.abs_val, one_mul]
    exact ht
  have hdn := abs_le.mp hd
  have nn : 0 < (n : ℝ) := by exact_mod_cast hn
  have nm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have he : a * m + (2 / 10^5) * m ≤ b * n := by
    rarith [hdn.1, hdn.1 * ha, ha' * nm, hb * nn, nn]
  unfold coneOK at hi ⊢
  apply abs_le.mpr
  constructor <;> rarith [he, hdn, abs_le.mp hu, abs_le.mp hi]

/-- Spectral separation field of narrowness. -/
def HasSep (Z : COp WaveIx WaveIx) : Prop :=
  ∀ f g : Sense → ℤ → ℕ → ℂ,
    (∀ s k n l m, Linked k n l m → f s k n = 0 ∨ g s l m = 0) →
    csp f ⊚ Z ⊚ csp g = 0

theorem HasSep.absorb [JointAPI] (hx : HasSep X) (f g : Sense → ℤ → ℕ → ℂ)
    (h : ∀ s k n l m, Linked k n l m → f s k n = 1 ∨ g s l m = 0) :
    csp f ⊚ X ⊚ csp g = X ⊚ csp g := by
  have hf : csp f - 1 = csp fun s k n => f s k n - 1 := by joint_norm
  rw [← sub_eq_zero]
  conv_lhs => rhs; rw [← MatOp.one_mul (X ⊚ csp g)]
  rw [← MatOp.sub_mul, hf]
  exact hx _ _ fun s k n l m hL => (h s k n l m hL).imp_left (fun e => sub_eq_zero.mpr e)

theorem HasSep.widen [JointAPI] (hx : HasSep X) (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : a + 0.0001 ≤ b) :
    coneCut b ⊚ X ⊚ coneCut a = X ⊚ coneCut a := by
  unfold coneCut spectralCut
  apply hx.absorb
  intro s k n l m hL
  by_cases hc : coneOK a s l m
  · exact .inl (ite_eq_left (hL.widen ha ha' hb hc))
  · exact .inr (ite_eq_right hc)

theorem Narrow.hasSep (hx : Narrow X) : HasSep X := hx.separate

/-! ### Examples -/

theorem Linked.refl (k : ℤ) {n : ℕ} (hn : 0 < n) : Linked k n k n := by
  refine ⟨hn, hn, ?_, ?_⟩ <;> rw [sub_self, abs_zero] <;> positivity

omit [Period] in
private theorem same_slam {p q : S3.Freq} (h : S3.deg p = S3.deg q) : slam p = slam q := by
  unfold slam
  rw [h]

theorem narrow_cjoint [JointAPI] (f : Sense → ℤ → ℕ → ℕ → ℂ) : Narrow (cjoint f) := by
  have hs : HasSep (cjoint f) := by
    intro u v huv
    joint_norm
    apply cjoint_congr
    intro s k m m' _
    rcases huv s _ _ _ _ (.refl k (one_le_waveFreq m m')) with h|h
    · rw [h, zero_mul]
    · rw [h, mul_zero, mul_zero]
  refine ⟨?_, hs, hs.widen⟩
  intro q p h
  rcases cjoint_support f h with ⟨ht, he, hd, _⟩
  rw [ht, same_slam hd]
  have hd' := mul_nonneg (show (0 : ℝ) ≤ 0.0000001 by positivity) (slam_pos p.1.2).le
  simp only [he, sub_self, abs_zero, hd', true_and]

theorem narrow_csp [JointAPI] (f : Sense → ℤ → ℕ → ℂ) : Narrow (csp f) := by
  rw [csp_eq]
  exact narrow_cjoint _

theorem narrow_waveOp [JointAPI] : Narrow waveOp := narrow_csp _

theorem Narrow.add (hx : Narrow X) (hy : Narrow Y) : Narrow (X + Y) where
  entry {q p} h := by
    by_cases hx' : X.get q p = 0
    · rw [MatOp.add_get, hx', zero_add] at h
      exact hy.entry h
    · exact hx.entry hx'
  separate u v huv := by
    rw [MatOp.add_mul, MatOp.mul_add, hx.separate u v huv, hy.separate u v huv, add_zero]
  widen a b ha ha' hb := by
    rw [MatOp.add_mul, MatOp.mul_add, hx.widen a b ha ha' hb, hy.widen a b ha ha' hb]

omit [Period] in
theorem exists_mul_get {I J K : Type} {T : MatOp J K} {U : MatOp I J} {k i}
    (h : (T ⊚ U).get k i ≠ 0) : ∃ j, T.get k j ≠ 0 ∧ U.get j i ≠ 0 := by
  contrapose! h
  rw [MatOp.mul_get]
  apply T.produces
  refine hasSum_zero.congr_fun fun j => ?_
  rw [MatOp.col_apply]
  by_cases hj : T.get k j = 0
  · rw [hj, zero_mul]
  · rw [h j hj, mul_zero]

/-! ### Tight coefficient support

During the construction we track symmetric bounds on frequency changes
with a small additive slack. The slack only grows under reflections,
due to the left/right swap. Tight does not yet track signs.
-/

/-- Numeric inequalities governing a nonzero entry. -/
def TightSide (s y x l k : ℝ) : Prop :=
  10^13 - s ≤ x ∧
  |y - x| ≤ s + x / 10^8 ∧
  |l - k| ≤ s + x / 10^8

def TightBoth (s y x l k : ℝ) : Prop :=
  TightSide s y x l k ∧ TightSide s x y k l

/-- Perturbation support bounds, allowing slack `s`. -/
def Tight (s : ℝ) (Z : COp WaveIx WaveIx) : Prop :=
  ∀ ⦃q p⦄, Z.get q p ≠ 0 →
    TightBoth s (slam q.1.2) (slam p.1.2) (tau q.1.1) (tau p.1.1)

variable {s t : ℝ}

section
omit [Period]
variable {x y k l : ℝ}

private theorem tight_start (hx : 10^14 ≤ x) (hy : |y - x| ≤ (1 / 10^9) * x)
    (hd : |l - k| ≤ (1 / 10^9) * x) : TightBoth 0 y x l k := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rarith [hx]
  · rarith [hx, hy]
  · rarith [hx, hd]
  · rarith [hx, abs_le.mp hy]
  · rw [abs_sub_comm]
    rarith [hx, hy, abs_le.mp hy]
  · rw [abs_sub_comm]
    rarith [hx, hd, abs_le.mp hy]

private theorem TightSide.weaken (h : TightSide s y x l k) (hst : s ≤ t) :
    TightSide t y x l k := by
  rcases h with ⟨hx, hy, hd⟩
  exact ⟨by rarith [hx, hst], by rarith [hy, hst], by rarith [hd, hst]⟩

private theorem TightSide.rev_time (h : TightSide s y x (-l) (-k)) : TightSide s y x l k := by
  unfold TightSide at h
  rwa [show -l - -k = -(l - k) by rarith, abs_neg] at h

private theorem TightSide.move (h : TightSide s y x l k) (hst : s + 10 ≤ t)
    {x' y' : ℝ} (hy' : |y' - y| ≤ 4) (hx' : |x' - x| ≤ 4) :
    TightSide t y' x' l k := by
  rcases h with ⟨hx, hy, hd⟩
  refine ⟨?_, abs_le.mpr ?_, ?_⟩
  · rarith [hx, hst, abs_le.mp hx']
  · constructor <;> rarith [abs_le.mp hy, hst, abs_le.mp hx', abs_le.mp hy']
  · rarith [hd, hst, abs_le.mp hx']

private theorem TightSide.to_small (h : TightSide s y x l k) (hs : s ≤ 100) :
    |y - x| ≤ 0.0000001 * x ∧ |l - k| ≤ 0.0000001 * x := by
  rw [d_entry]
  rcases h with ⟨hx, hy, hd⟩
  exact ⟨by rarith [hx, hy, hs], by rarith [hx, hd, hs]⟩

end

namespace Tight

/-- It suffices to have tighter initial bounds just in terms of input frequency. -/
theorem start (h : ∀ ⦃q p⦄, X.get q p ≠ 0 → 10^14 ≤ slam p.1.2 ∧
    |slam q.1.2 - slam p.1.2| ≤ (1 / 10^9) * slam p.1.2 ∧
    |tau q.1.1 - tau p.1.1| ≤ (1 / 10^9) * slam p.1.2) : Tight 0 X := by
  intro q p hne
  rcases h hne with ⟨hx, hy, hd⟩
  exact tight_start hx hy hd

theorem weaken (hx : Tight s X) (hst : s ≤ t) : Tight t X :=
  fun _ _ h => ⟨(hx h).1.weaken hst, (hx h).2.weaken hst⟩

theorem high (hx : Tight s X) (hs : s ≤ 100) {q p} (h : X.get q p ≠ 0) :
    10^12 ≤ slam p.1.2 := by
  rarith [(hx h).1.1, hs]

theorem zero (s : ℝ) : Tight s 0 :=
  fun _ _ h => (h rfl).elim

theorem add (hx : Tight s X) (hy : Tight s Y) : Tight s (X + Y) := by
  intro q p h
  by_cases hx' : X.get q p = 0
  · rw [MatOp.add_get, hx', zero_add] at h
    exact hy h
  · exact hx hx'

theorem sum {ι : Type*} (d : Finset ι) (Z : ι → COp WaveIx WaveIx) (h : ∀ i ∈ d, Tight s (Z i)) :
    Tight s (∑ i ∈ d, Z i) :=
  Finset.sum_induction _ (Tight s) (fun _ _ => add) (zero s) h

theorem smul {R : Type*} [SMulZeroClass R ℂ] (hx : Tight s X) (a : R) : Tight s (a • X) := by
  intro q p h
  apply hx
  intro e
  exact h (by rw [MatOp.smul_get, e, smul_zero])

theorem dag (hx : Tight s X) : Tight s X† := by
  intro q p h
  rcases hx (flip_dag h) with ⟨h₁, h₂⟩
  exact ⟨h₂, h₁⟩

theorem cbar (hx : Tight s X) : Tight s (cbarMat X) := by
  intro q p h
  rw [cbarMat, Signed.bars_get] at h
  have hx' : X.get (cbarSigned.idx q) (cbarSigned.idx p) ≠ 0 :=
    fun he => h (by rw [he, map_zero, mul_zero])
  have h' := hx hx'
  change TightBoth s (slam (sbarIdx q.1.2)) (slam (sbarIdx p.1.2)) (tau (-q.1.1)) (tau (-p.1.1))
    at h'
  rw [tau_neg, tau_neg, same_slam (deg_sbarIdx _), same_slam (deg_sbarIdx _)] at h'
  exact ⟨h'.1.rev_time, h'.2.rev_time⟩

omit [Period] in
private theorem refl_dist {p q : S3.Freq} (h : degreeOK (S3.deg p) (S3.deg q)) :
    |slam q - slam p| ≤ 4 := by
  have hqp : (S3.deg q : ℝ) ≤ S3.deg p + 4 := by exact_mod_cast h.1
  have hpq : (S3.deg p : ℝ) ≤ S3.deg q + 4 := by exact_mod_cast h.2.1
  unfold slam
  exact abs_le.mpr ⟨by rarith [hpq], by rarith [hqp]⟩

variable [JointAPI]

theorem reflect (hx : Tight s X) (r : Reflection) (hst : s + 10 ≤ t) :
    Tight t (reflectWave r ⊚ X ⊚ reflectWave r) := by
  intro q p h
  rcases exists_mul_get h with ⟨q', hq, h'⟩
  rcases exists_mul_get h' with ⟨p', hx', hp⟩

  rcases reflectWave_support _ hq with ⟨tq, _, dq⟩
  rcases reflectWave_support _ hp with ⟨tp, _, dp⟩
  rw [tq, ← tp]
  have hq' := refl_dist dq
  have hp' := refl_dist (degreeOK_symm dp)
  exact ⟨(hx hx').1.move hst hq' hp', (hx hx').2.move hst hp' hq'⟩

theorem cjoint_mul (hx : Tight s X) (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    Tight s (cjoint f ⊚ X) := by
  intro q p h
  rcases exists_mul_get h with ⟨q', hq, hx'⟩
  rcases cjoint_support f hq with ⟨tq, _, dq, _⟩
  rw [tq, same_slam dq]
  exact hx hx'

theorem mul_cjoint (hx : Tight s X) (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    Tight s (X ⊚ cjoint f) := by
  intro q p h
  rcases exists_mul_get h with ⟨p', hx', hp⟩
  rcases cjoint_support f hp with ⟨tp, _, dp, _⟩
  rw [← tp, ← same_slam dp]
  exact hx hx'

theorem wide (hx : Tight s X) : Tight s (wideCut ⊚ X ⊚ wideCut) := by
  unfold wideCut coneBump
  rw [csp_eq]
  exact (hx.mul_cjoint _).cjoint_mul _

end Tight

/-! ## Passage to joint spectral support -/

section
omit [Period]

theorem senseCut_diag [JointAPI] (a : Sense) :
    senseCut a = MatOp.diag fun p => if p.2.1 = a then 1 else 0 := by
  rw [senseCut, spectralCut, csp_eq,
    ← cjoint_right (fun b _ _ => if b = a then 1 else 0)]
  apply cjoint_congr
  intros
  split <;> rfl

theorem sense_support [JointAPI] (he : ∀ a, X ⊚ senseCut a = senseCut a ⊚ X)
    {q p} (h : X.get q p ≠ 0) : q.2.1 = p.2.1 := by
  by_contra hne
  have hc : (X ⊚ senseCut p.2.1).get q p = (senseCut p.2.1 ⊚ X).get q p := by rw [he]
  rw [senseCut_diag, MatOp.mul_diag_get, MatOp.diag_mul_get,
    ite_eq_left rfl, ite_eq_right hne, mul_one, zero_mul] at hc
  exact h hc

/-- Wave frequencies are within two of `slam`. -/
theorem bridge_deg {m k : ℕ} (hd : degreeOK m k) :
    |(waveFreq m k : ℝ) - (m + 1)| ≤ 2 := by
  have h₁ : (m : ℝ) ≤ waveFreq m k + 1 := by exact_mod_cast (degreeOK_waveFreq hd).2.2
  have h₂ : (waveFreq m k : ℝ) ≤ m + 3 := by exact_mod_cast (degreeOK_waveFreq hd).2.1
  exact abs_le.mpr ⟨by rarith [h₁], by rarith [h₂]⟩

theorem csp_support_in [JointAPI] (f : Sense → ℤ → ℕ → ℂ)
    {q p} (h : (csp f).get q p ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ |n - slam p.1.2| ≤ 2 ∧ f p.2.1 p.1.1 n ≠ 0 := by
  rw [csp_eq] at h
  rcases cjoint_support _ h with ⟨_, _, _, k, hd, hf⟩
  exact ⟨_, one_le_waveFreq _ k, bridge_deg hd, hf⟩

theorem csp_support_out [JointAPI] (f : Sense → ℤ → ℕ → ℂ)
    {q p} (h : (csp f).get q p ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ |n - slam q.1.2| ≤ 2 ∧ f q.2.1 q.1.1 n ≠ 0 := by
  rw [csp_eq] at h
  rcases cjoint_support _ h with ⟨ht, he, hd', k, hd, hf⟩
  rw [ht, he, same_slam hd']
  exact ⟨_, one_le_waveFreq _ k, bridge_deg hd, hf⟩

end

private theorem TightSide.link {x y : ℝ} {l k : ℤ}
    (h : TightSide s y x (tau l) (tau k)) (hs : s ≤ 100) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hy : |n - y| ≤ 2) (hx : |m - x| ≤ 2) :
    Linked l n k m := by
  rcases h with ⟨hu, hd, ht⟩
  rw [Linked, d_link]

  refine ⟨hn, hm, abs_le.mpr ?_, ?_⟩
  · constructor <;> rarith [abs_le.mp hy, abs_le.mp hx, abs_le.mp hd, hs, hu]
  · rarith [abs_le.mp hx, ht, hs, hu]

theorem Tight.narrow [JointAPI] (hx : Tight s X) (hs : s ≤ 100)
    (he : ∀ a, X ⊚ senseCut a = senseCut a ⊚ X) : Narrow X := by
  have sep : HasSep X := by
    intro f g hfg
    apply MatOp.ext
    intro v u
    rw [MatOp.zero_get]
    by_contra h
    rcases exists_mul_get h with ⟨q, hq, h'⟩
    rcases exists_mul_get h' with ⟨p, hx', hp⟩
    rcases csp_support_in _ hq with ⟨n, hn, hy, hf⟩
    rcases csp_support_out _ hp with ⟨m, hm, hz, hg⟩
    rw [sense_support he hx'] at hf
    have hL := (hx hx').1.link hs hn hm hy hz
    exact (hfg _ _ _ _ _ hL).elim hf hg
  exact ⟨fun h => ⟨sense_support he h, (hx h).1.to_small hs⟩, sep, sep.widen⟩

/-! ## Sandwiches -/

variable [JointAPI]

omit [Period] in
private theorem commute_joint (f : Sense → ℤ → ℕ → ℂ) (u : Sense → ℤ → ℕ → ℕ → ℂ) :
    csp f ⊚ cjoint u = cjoint u ⊚ csp f := by
  joint_norm
  exact cjoint_congr (fun _ _ _ _ _ => mul_comm ..)

theorem Narrow.cjoint_mul (hx : Narrow X) (u : Sense → ℤ → ℕ → ℕ → ℂ) :
    Narrow (cjoint u ⊚ X) := by
  have hs : HasSep (cjoint u ⊚ X) := by
    intro f g hfg
    have h := rowFin_cjoint u
    have hf : (csp f).RowFin := by rw [csp_eq]; exact rowFin_cjoint _
    rw [h.mul_assoc, ← hf.mul_assoc, commute_joint, h.mul_assoc, hx.separate f g hfg,
      MatOp.mul_zero]
  refine ⟨?_, hs, hs.widen⟩
  intro q p h
  rcases exists_mul_get h with ⟨q', hq, hx'⟩
  rcases cjoint_support _ hq with ⟨tq, eq', dq, _⟩
  rw [tq, eq', same_slam dq]
  exact hx.entry hx'

theorem Narrow.mul_cjoint (hx : Narrow X) (u : Sense → ℤ → ℕ → ℕ → ℂ) :
    Narrow (X ⊚ cjoint u) := by
  have hs : HasSep (X ⊚ cjoint u) := by
    intro f g hfg
    have h := colFin_cjoint u
    have hg : (csp g).ColFin := by rw [csp_eq]; exact colFin_cjoint _
    rw [hg.mul_assoc, ← commute_joint, ← h.mul_assoc, ← h.mul_assoc, hx.separate f g hfg,
      MatOp.zero_mul]

  refine ⟨?_, hs, hs.widen⟩
  intro q p h
  rcases exists_mul_get h with ⟨p', hx', hp⟩
  rcases cjoint_support _ hp with ⟨tp, ep, dp, _⟩
  rw [← tp, ← ep, ← same_slam dp]
  exact hx.entry hx'

theorem Narrow.wide (hx : Narrow X) : Narrow (wideCut ⊚ X ⊚ wideCut) := by
  unfold wideCut coneBump
  rw [csp_eq]
  exact (hx.mul_cjoint _).cjoint_mul _

/-- Sandwich by a wider cone cutoff: agreement on a narrower cone. -/
theorem Narrow.sandwich_eq (hx : Narrow X) {a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : a + 0.0001 ≤ b)
    (Z : COp WaveIx WaveIx) (hz : Z.RowFin)
    (hza : Z ⊚ coneCut a = coneCut a) (hzb : Z ⊚ coneCut b = coneCut b) :
    (Z ⊚ X ⊚ Z) ⊚ coneCut a = X ⊚ coneCut a := by
  have hc : (coneCut a).ColFin := by joint_norm; exact colFin_cjoint _
  have hw := hx.widen _ _ ha ha' hb
  rw [hc.mul_assoc, hc.mul_assoc, hza, ← hw, ← hz.mul_assoc, hzb]

end

/-! ## Averaging for exact covariance -/

open scoped ComplexConjugate

local notation "WOp" => COp WaveIx WaveIx

variable {X Y : WOp}

/-- Midpoint. -/
def avg {E : Type*} [Add E] [SMul ℂ E] (x y : E) : E := (2 : ℂ)⁻¹ • (x + y)

theorem avg_self {E : Type*} [AddCommGroup E] [Module ℂ E] (x : E) : avg x x = x := by
  rw [avg, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem avg_comm {E : Type*} [AddCommGroup E] [SMul ℂ E] (x y : E) : avg x y = avg y x := by
  unfold avg
  rw [add_comm]

theorem dag_avg (X Y : WOp) : (avg X Y)† = avg X† Y† := by
  simp only [avg, MatOp.dag_smul, MatOp.dag_add, map_inv₀, map_ofNat]

theorem mul_avg (X Y Z : WOp) : X ⊚ avg Y Z = avg (X ⊚ Y) (X ⊚ Z) := by
  unfold avg
  rw [MatOp.mul_smul, MatOp.mul_add]

theorem avg_mul (X Y Z : WOp) : avg X Y ⊚ Z = avg (X ⊚ Z) (Y ⊚ Z) := by
  unfold avg
  rw [MatOp.smul_mul, MatOp.add_mul]

theorem avg_sub (X Y X' Y' : WOp) :
    avg X Y - avg X' Y' = avg (X - X') (Y - Y') := by
  unfold avg
  rw [← smul_sub, add_sub_add_comm]

/-- Real and geometric flips. -/
inductive Flip where
  | real
  | geo (r : Reflection)

/-- Conjugation by a flip. -/
def turn : Flip → WOp → WOp
  | .real, X => cbarMat X
  | .geo r, X => reflectWave r ⊚ X ⊚ reflectWave r

theorem turn_geo (r : Reflection) (X : WOp) :
    turn (.geo r) X = reflectWave r ⊚ X ⊚ reflectWave r := rfl

theorem turn_sub (f : Flip) (X Y : WOp) : turn f (X - Y) = turn f X - turn f Y := by
  cases f with
  | real => simp only [turn, map_sub]
  | geo r => simp only [turn, MatOp.sub_mul, MatOp.mul_sub]

theorem turn_avg (f : Flip) (X Y : WOp) : turn f (avg X Y) = avg (turn f X) (turn f Y) := by
  cases f with
  | real => simp only [turn, avg, map_smulₛₗ, map_inv₀, map_ofNat, map_add]
  | geo r => simp only [turn, avg_mul, mul_avg]

section
variable [JointAPI]

theorem dag_turn (f : Flip) (X : WOp) : (turn f X)† = turn f X† := by
  cases f with
  | real => exact dag_cbarMat X
  | geo r =>
    simp only [turn, MatOp.dag_mul, dag_reflectWave, (rowFin_reflectWave r).mul_assoc]

private theorem slide (r : Reflection) (X : WOp) :
    reflectWave r ⊚ turn (.geo r) X = X ⊚ reflectWave r := by
  rw [turn, ← (rowFin_reflectWave r).mul_assoc, reflectWave_sq, MatOp.one_mul]

theorem geo_fix (r : Reflection) (X : WOp) :
    turn (.geo r) X = X ↔ X ⊚ reflectWave r = reflectWave r ⊚ X := by
  constructor
  · intro h
    rw [← slide, h]
  · intro h
    rw [turn, h, ← (rowFin_reflectWave r).mul_assoc, reflectWave_sq, MatOp.one_mul]

theorem turn_turn (f : Flip) (X : WOp) : turn f (turn f X) = X := by
  cases f with
  | real => exact cbarMat_cbarMat _
  | geo r =>
    rw [turn, ← (rowFin_reflectWave r).mul_assoc, slide, (colFin_reflectWave r).mul_assoc,
      reflectWave_sq, MatOp.mul_one]

private theorem reflect_comm (r s : Reflection) :
    reflectWave r ⊚ reflectWave s = reflectWave s ⊚ reflectWave r := by
  have h : reflectWave .wall ⊚ reflectWave .inversion =
      reflectWave .inversion ⊚ reflectWave .wall := by
    rw [reflectWave_cross, ← dag_oppositeOp, ← reflectWave_cross,
      MatOp.dag_mul, dag_reflectWave, dag_reflectWave]
  cases r <;> cases s <;> first | rfl | exact h | exact h.symm

variable [BaseAPI]

omit [JointAPI] in
private theorem cbar_mul (h : X.CompOK Y) : cbarMat (X ⊚ Y) = cbarMat X ⊚ cbarMat Y := by
  simp only [cbarMat]
  exact Signed.bars_mul _ _ _ h

theorem turn_mul_of_rowFin (h : X.RowFin) (f : Flip) (Y : WOp) :
    turn f (X ⊚ Y) = turn f X ⊚ turn f Y := by
  cases f with
  | real => exact cbar_mul (.of_rowFin h)
  | geo r =>
    rw [turn, turn_geo r X, (rowFin_reflectWave r).mul_assoc, h.mul_assoc, h.mul_assoc,
      slide]

theorem turn_mul_of_colFin (h : Y.ColFin) (f : Flip) (X : WOp) :
    turn f (X ⊚ Y) = turn f X ⊚ turn f Y := by
  apply MatOp.dag_injective
  rw [dag_turn, MatOp.dag_mul, MatOp.dag_mul, dag_turn, dag_turn, turn_mul_of_rowFin h.dag]

omit [BaseAPI] in
theorem turn_reflect (f : Flip) (s : Reflection) : turn f (reflectWave s) = reflectWave s := by
  cases f with
  | real => exact cbarMat_reflectWave s
  | geo r => exact (geo_fix r _).mpr (reflect_comm _ _)

private theorem turn_geo_comm (f : Flip) (r : Reflection) (X : WOp) :
    turn f (turn (.geo r) X) = turn (.geo r) (turn f X) := by
  rw [turn_geo r X, turn_mul_of_rowFin (rowFin_reflectWave _),
    turn_mul_of_colFin (colFin_reflectWave _), turn_reflect, turn_geo]

theorem turn_comm (f g : Flip) (X : WOp) : turn f (turn g X) = turn g (turn f X) := by
  cases g with
  | geo r => exact turn_geo_comm f r X
  | real =>
    cases f with
    | real => rfl
    | geo r => exact (turn_geo_comm .real r X).symm

end

/-- One step of symmetrization. -/
def step (f : Flip) (X : WOp) : WOp := avg X (turn f X)

/-- Symmetrize for reality, wall and inversion. -/
def balance (X : WOp) : WOp :=
  step (.geo .inversion) (step (.geo .wall) (step .real X))

/-- Fixed by all flips. -/
def Balanced (X : WOp) : Prop := ∀ f : Flip, turn f X = X

theorem Balanced.of [JointAPI] (hb : cbarMat X = X)
    (hr : ∀ r, X ⊚ reflectWave r = reflectWave r ⊚ X) : Balanced X
  | .real => hb
  | .geo r => (geo_fix ..).mpr (hr r)

theorem Balanced.bar (hx : Balanced X) : cbarMat X = X := hx .real

theorem Balanced.reflect [JointAPI] (hx : Balanced X) (r : Reflection) :
    X ⊚ reflectWave r = reflectWave r ⊚ X :=
  (geo_fix ..).mp (hx (.geo r))

theorem Balanced.sub (hx : Balanced X) (hy : Balanced Y) : Balanced (X - Y) := by
  intro f
  rw [turn_sub, hx, hy]

private theorem Balanced.on_step (hx : Balanced X) (f : Flip) : step f X = X := by
  rw [step, hx, avg_self]

theorem Balanced.on_balance (hx : Balanced X) : balance X = X := by
  rw [balance, hx.on_step, hx.on_step, hx.on_step]

private theorem step_sub (f : Flip) (X Y : WOp) :
    step f (X - Y) = step f X - step f Y := by
  unfold step
  rw [turn_sub, avg_sub]

theorem balance_sub (X Y : WOp) : balance (X - Y) = balance X - balance Y := by
  simp only [balance, step_sub]

theorem Balanced.add (hx : Balanced X) (hy : Balanced Y) : Balanced (X + Y) := by
  intro f
  have h := turn_sub f (X + Y) Y
  rw [add_sub_cancel_right, hx, hy] at h
  exact (sub_eq_iff_eq_add.mp h.symm)

theorem balance_add (X Y : WOp) : balance (X + Y) = balance X + balance Y := by
  rw [← sub_eq_iff_eq_add, ← balance_sub, add_sub_cancel_right]

section
variable [JointAPI]

private theorem step_fix (f : Flip) (X : WOp) : turn f (step f X) = step f X := by
  rw [step, turn_avg, turn_turn, avg_comm]

variable [BaseAPI]

private theorem step_preserve {f : Flip} (hx : turn f X = X) (g : Flip) :
    turn f (step g X) = step g X := by
  rw [step, turn_avg, turn_comm, hx]

theorem balanced_balance (X : WOp) : Balanced (balance X) := by
  unfold balance
  intro f
  cases f with
  | real => exact step_preserve (step_preserve (step_fix ..) _) _
  | geo r =>
    cases r with
    | inversion => exact step_fix ..
    | wall => exact step_preserve (step_fix ..) _

private theorem step_mul_left (hx : Balanced X) (hr : X.RowFin) (f : Flip) (Y : WOp) :
    step f (X ⊚ Y) = X ⊚ step f Y := by
  unfold step
  rw [turn_mul_of_rowFin hr, hx, mul_avg]

private theorem step_mul_right (hy : Balanced Y) (hc : Y.ColFin) (f : Flip) (X : WOp) :
    step f (X ⊚ Y) = step f X ⊚ Y := by
  unfold step
  rw [turn_mul_of_colFin hc, hy, avg_mul]

theorem balance_mul_left (hx : Balanced X) (hr : X.RowFin) (Y : WOp) :
    balance (X ⊚ Y) = X ⊚ balance Y := by
  simp only [balance, step_mul_left hx hr]

theorem balance_mul_right (hy : Balanced Y) (hc : Y.ColFin) (X : WOp) :
    balance (X ⊚ Y) = balance X ⊚ Y := by
  simp only [balance, step_mul_right hy hc]

end

/-- External properties preserved by symmetrization. -/
theorem balance_induct (P : Ultra.Hy WOp → Prop) {Z : Ultra.Hy WOp}
    (hav : ∀ {U V : Ultra.Hy WOp}, P U → P V → P (avg U V))
    (ht : ∀ {U : Ultra.Hy WOp}, P U → ∀ f, P (turn f U)) (hz : P Z) :
    P (balance Z) := by
  have hs {U : Ultra.Hy WOp} (hu : P U) (f : Flip) : P (step f U) := hav hu (ht hu f)
  exact hs (hs (hs hz _) _) _

theorem Tight.avg [Period] {s : ℝ} (hx : Tight s X) (hy : Tight s Y) :
    Tight s (avg X Y) := (hx.add hy).smul _

theorem Tight.balance [Period] [JointAPI] (hx : Tight 0 X) : Tight 20 (balance X) := by
  have h₁ : Tight 0 (step .real X) := hx.avg hx.cbar
  have h₂ : Tight 10 (step (.geo .wall) (step .real X)) :=
    (h₁.weaken (by rarith)).avg (h₁.reflect _ (by rarith))
  exact (h₂.weaken (by rarith)).avg (h₂.reflect _ (by rarith))

/-! ## Exact block constraints -/

/-- Hermitian and respecting the TT and sense blocks.
In `ttOnly` mode we keep only the TT blocks. -/
structure Strapped (ttOnly : Bool) (X : WOp) : Prop where
  dag : X† = X
  tt : X ⊚ projectTT = projectTT ⊚ X
  image (h : ttOnly = true) : X ⊚ projectTT = X
  sense (s : Sense) : X ⊚ senseCut s = senseCut s ⊚ X

variable {ttOnly : Bool}

theorem Strapped.add (hx : Strapped ttOnly X) (hy : Strapped ttOnly Y) : Strapped ttOnly (X + Y) where
  dag := by rw [MatOp.dag_add, hx.dag, hy.dag]
  tt := by rw [MatOp.add_mul, MatOp.mul_add, hx.tt, hy.tt]
  image h := by rw [MatOp.add_mul, hx.image h, hy.image h]
  sense s := by rw [MatOp.add_mul, MatOp.mul_add, hx.sense s, hy.sense s]

theorem Strapped.avg (hx : Strapped ttOnly X) (hy : Strapped ttOnly Y) :
    Strapped ttOnly (avg X Y) where
  dag := by rw [dag_avg, hx.dag, hy.dag]
  tt := by rw [avg_mul, mul_avg, hx.tt, hy.tt]
  image h := by rw [avg_mul, hx.image h, hy.image h]
  sense s := by rw [avg_mul, mul_avg, hx.sense s, hy.sense s]

variable [JointAPI]

theorem geo_cjoint (r : Reflection) (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    turn (.geo r) (cjoint f) = cjoint fun s k i j => f s k j i := by
  rw [turn_geo, ← (rowFin_reflectWave _).mul_assoc, reflectWave_mul_cjoint,
    (colFin_reflectWave _).mul_assoc, reflectWave_sq, MatOp.mul_one]

theorem geo_csp (r : Reflection) (f : Sense → ℤ → ℕ → ℂ) : turn (.geo r) (csp f) = csp f := by
  rw [csp_eq, geo_cjoint]
  exact cjoint_congr (fun _ _ _ _ _ => by rw [waveFreq_comm])

theorem balanced_csp (f : Sense → ℤ → ℕ → ℂ)
    (hf : ∀ s k n, conj (f (-s) (-k) n) = f s k n) : Balanced (csp f) := by
  intro d
  cases d with
  | real =>
    rw [turn]
    joint_norm
    exact cjoint_congr (fun _ _ _ _ _ => hf ..)
  | geo r => exact geo_csp r f

theorem balanced_waveOp : Balanced waveOp :=
  balanced_csp _ fun _ _ _ => by rw [map_natCast]

theorem strapped_waveOp : Strapped false waveOp where
  dag := by joint_norm; exact cjoint_congr (fun _ _ _ _ _ => by rw [map_natCast])
  tt := by joint_norm; exact cjoint_congr (fun _ _ _ _ _ => mul_comm ..)
  image h := by cases h
  sense _ := by joint_norm; exact cjoint_congr (fun _ _ _ _ _ => mul_comm ..)

theorem balanced_coneBump [Period] (a b : ℝ) : Balanced (coneBump a b) := by
  refine balanced_csp _ fun s k _ => ?_
  rw [Complex.conj_ofReal, tau_neg]
  simp only [coneSwitch, Sense.val_neg, neg_mul_neg]

theorem balanced_wideCut [Period] : Balanced wideCut := balanced_coneBump _ _

theorem dag_wideCut [Period] : wideCut† = wideCut := by
  unfold wideCut coneBump
  joint_norm
  exact cjoint_congr (fun _ _ _ _ _ => Complex.conj_ofReal _)

theorem balanced_tt : Balanced projectTT := by
  intro f
  cases f with
  | real =>
    rw [turn]
    joint_norm
    refine cjoint_congr (fun _ _ _ _ _ => ?_)
    split <;> [exact map_one _; exact map_zero _]
  | geo r =>
    rw [projectTT_eq, geo_cjoint]
    refine cjoint_congr (fun _ _ _ _ _ => ?_)
    split <;> rename_i h
    · exact (ite_eq_left h.symm).symm
    · exact (ite_eq_right (fun hh => h hh.symm)).symm

private theorem turn_to_sense (f : Flip) (s : Sense) :
    ∃ t, turn f (senseCut t) = senseCut s := by
  cases f with
  | real =>
    refine ⟨-s, ?_⟩
    rw [turn]
    joint_norm
    apply cjoint_congr
    intro u _ _ _ _
    by_cases h : u = s
    · rw [ite_eq_left h, ite_eq_left (congrArg Neg.neg h), map_one]
    · have hn : -u ≠ -s := by
        intro he
        apply h
        simpa only [Sense.neg_neg] using congrArg Neg.neg he
      rw [ite_eq_right h, ite_eq_right hn, map_zero]
  | geo r => exact ⟨s, geo_csp _ _⟩

private theorem turn_commutes [BaseAPI] (f : Flip) (h : X ⊚ Y = Y ⊚ X)
    (hr : Y.RowFin) (hc : Y.ColFin) : turn f X ⊚ turn f Y = turn f Y ⊚ turn f X := by
  rw [← turn_mul_of_colFin hc, h, turn_mul_of_rowFin hr]

theorem Strapped.turn [BaseAPI] (hx : Strapped ttOnly X) (f : Flip) :
    Strapped ttOnly (turn f X) := by
  have hc : projectTT.ColFin := by joint_norm; exact colFin_cjoint _
  constructor
  · rw [dag_turn, hx.dag]
  · rw [← balanced_tt f]
    exact turn_commutes f hx.tt (by joint_norm; exact rowFin_cjoint _) hc
  · intro h
    rw [← balanced_tt f, ← turn_mul_of_colFin hc, hx.image h]
  · intro s
    obtain ⟨t, ht⟩ := turn_to_sense f s
    rw [← ht]
    refine turn_commutes f (hx.sense _) ?_ ?_
    · joint_norm; exact rowFin_cjoint _
    · joint_norm; exact colFin_cjoint _

theorem Strapped.balance [BaseAPI] (hx : Strapped ttOnly X) : Strapped ttOnly (balance X) := by
  have b {Z : WOp} (hz : Strapped ttOnly Z) (f : Flip) : Strapped ttOnly (step f Z) :=
    hz.avg (hz.turn _)
  exact b (b (b hx _) _) _

/-! ## Imposing the exact block constraints -/

/-- Projection to a sense and to TT (`true`) or its complement (`false`). -/
def band (i : Sense × Bool) : WOp :=
  senseCut i.1 ⊚ (if i.2 then projectTT else 1 - projectTT)

def active (ttOnly : Bool) : Finset (Sense × Bool) :=
  Finset.univ.filter (fun i => ttOnly = true → i.2 = true)

/-- Compress to blocks. -/
def pinch (ttOnly : Bool) (X : WOp) : WOp :=
  ∑ i ∈ active ttOnly, band i ⊚ X ⊚ band i

/-- Compression and hermitization. -/
def clamp (ttOnly : Bool) (X : WOp) : WOp :=
  avg (pinch ttOnly X) (pinch ttOnly X)†

/-! ### Band algebra -/

private def bandWeight (i : Sense × Bool) (s : Sense) (_ : ℤ) (m n : ℕ) : ℂ :=
  (if s = i.1 then 1 else 0) *
  (if m + 4 = n ∨ n + 4 = m then (if i.2 then 1 else 0) else (if i.2 then 0 else 1))

private theorem band_eq (i : Sense × Bool) : band i = cjoint (bandWeight i) := by
  unfold band
  split <;> rename_i h
  · joint_norm
    refine cjoint_congr (fun s _ _ _ _ => ?_)
    simp only [bandWeight, ite_eq_left h]
    by_cases hs : s = i.1
    · rw [ite_eq_left hs, ite_eq_left hs]
    · rw [ite_eq_right hs, ite_eq_right hs]
  · joint_norm
    refine cjoint_congr (fun s _ _ _ _ => ?_)
    simp only [bandWeight, ite_eq_right h]
    split <;> split <;> simp

theorem band_rowFin (i : Sense × Bool) : (band i).RowFin := by
  rw [band_eq]; exact rowFin_cjoint _

theorem band_colFin (i : Sense × Bool) : (band i).ColFin := by
  rw [band_eq]; exact colFin_cjoint _

theorem dag_band (i : Sense × Bool) : (band i)† = band i := by
  rw [band_eq, dag_cjoint]
  apply cjoint_congr
  intros
  simp only [bandWeight, map_mul, apply_ite (conj : ℂ → ℂ), map_one, map_zero]

theorem band_cjoint (i : Sense × Bool) (f : Sense → ℤ → ℕ → ℕ → ℂ) :
    band i ⊚ cjoint f = cjoint f ⊚ band i := by
  rw [band_eq, cjoint_mul, cjoint_mul]
  exact cjoint_congr (fun _ _ _ _ _ => mul_comm ..)

theorem band_tt (i : Sense × Bool) :
    band i ⊚ projectTT = if i.2 then band i else 0 := by
  rw [band_eq, projectTT_eq, cjoint_mul]
  split <;> rename_i h
  · refine cjoint_congr (fun s k m n _ => ?_)
    split
    · rw [mul_one]
    · rename_i hm
      simp only [bandWeight, ite_eq_right hm, ite_eq_left h, mul_zero]
  · rw [← cjoint_zero]
    refine cjoint_congr (fun s k m n _ => ?_)
    split
    · rename_i hm
      simp only [bandWeight, ite_eq_left hm, ite_eq_right h, mul_zero, mul_one]
    · rw [mul_zero]

theorem band_sense (i : Sense × Bool) (a : Sense) :
    band i ⊚ senseCut a = if i.1 = a then band i else 0 := by
  rw [band_eq, senseCut, spectralCut, csp_eq, cjoint_mul]
  split <;> rename_i h
  · subst a
    refine cjoint_congr (fun s _ _ _ _ => ?_)
    split
    · rw [mul_one]
    · rename_i he
      simp only [bandWeight, ite_eq_right he, zero_mul]

  · rw [← cjoint_zero]
    refine cjoint_congr (fun s _ _ _ _ => ?_)
    split
    · rename_i e
      subst s
      simp only [bandWeight, ite_eq_right (Ne.symm h), zero_mul]
    · rw [mul_zero]

theorem dag_pinch (ttOnly : Bool) (X : WOp) : (pinch ttOnly X)† = pinch ttOnly X† := by
  simp only [pinch, MatOp.dag_sum, MatOp.dag_mul, dag_band, (band_rowFin _).mul_assoc]

theorem clamp_eq (ttOnly : Bool) (X : WOp) :
    clamp ttOnly X = pinch ttOnly (avg X X†) := by
  rw [clamp, dag_pinch]
  simp only [pinch, avg_mul, mul_avg]
  simp only [avg, ← Finset.sum_add_distrib, Finset.smul_sum]

private theorem pinch_cjoint (ttOnly : Bool) (X : WOp) (f : Sense → ℤ → ℕ → ℕ → ℂ)
    (h : ∀ i, band i ⊚ cjoint f = band i ∨ band i ⊚ cjoint f = 0) :
    pinch ttOnly X ⊚ cjoint f = cjoint f ⊚ pinch ttOnly X := by
  rw [pinch, MatOp.sum_mul, MatOp.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(colFin_cjoint f).mul_assoc, (colFin_cjoint f).mul_assoc, ← (rowFin_cjoint f).mul_assoc,
    ← band_cjoint]
  rcases h i with he | he
  · rw [he]
  · rw [he, MatOp.mul_zero, MatOp.mul_zero, MatOp.zero_mul]

theorem strapped_clamp (ttOnly : Bool) (X : WOp) : Strapped ttOnly (clamp ttOnly X) where
  dag := by rw [clamp, dag_avg, MatOp.dag_dag, avg_comm]
  tt := by
    have h i : band i ⊚ projectTT = band i ∨ band i ⊚ projectTT = 0 := by
      rw [band_tt]
      split
      · exact .inl rfl
      · exact .inr rfl
    rw [clamp_eq, projectTT_eq]
    exact pinch_cjoint _ _ _ (by rw [← projectTT_eq]; exact h)
  image h := by
    have hc : projectTT.ColFin := by joint_norm; exact colFin_cjoint _
    rw [clamp_eq, pinch, MatOp.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [active, Finset.mem_filter] at hi
    rw [hc.mul_assoc, hc.mul_assoc, band_tt, ite_eq_left (hi.2 h)]
  sense s := by
    have h i : band i ⊚ senseCut s = band i ∨ band i ⊚ senseCut s = 0 := by
      rw [band_sense]
      split
      · exact .inl rfl
      · exact .inr rfl
    rw [clamp_eq]
    simp only [senseCut, spectralCut, csp_eq] at h ⊢
    exact pinch_cjoint _ _ _ h

theorem Tight.pinch [Period] {s : ℝ} (hx : Tight s X) (ttOnly : Bool) :
    Tight s (pinch ttOnly X) := by
  refine Tight.sum _ _ (fun _ _ => ?_)
  rw [band_eq]
  exact (hx.mul_cjoint _).cjoint_mul _

theorem Tight.clamp [Period] {s : ℝ} (hx : Tight s X) (ttOnly : Bool) :
    Tight s (clamp ttOnly X) :=
  (hx.pinch _).avg (hx.pinch _).dag

/-! ## Wide sandwiches after symmetrizing -/

section
variable [Period]

/-- The sandwich used in conic calculus. -/
def foil (X : WOp) : WOp := wideCut ⊚ X ⊚ wideCut

theorem wideCut_rowFin : wideCut.RowFin := by
  unfold wideCut coneBump
  rw [csp_eq]
  exact rowFin_cjoint _

theorem wideCut_colFin : wideCut.ColFin := by
  unfold wideCut coneBump
  rw [csp_eq]
  exact colFin_cjoint _

theorem dag_foil (X : WOp) : (foil X)† = foil X† := by
  simp only [foil, MatOp.dag_mul, dag_wideCut, wideCut_rowFin.mul_assoc]

theorem foil_balance [BaseAPI] (X : WOp) : foil (balance X) = balance (foil X) := by
  unfold foil
  rw [balance_mul_left balanced_wideCut wideCut_rowFin,
    balance_mul_right balanced_wideCut wideCut_colFin]

/-- Blockwise wide cutoff. -/
def mask (i : Sense × Bool) : WOp :=
  band i ⊚ wideCut

theorem mask_eq (i : Sense × Bool) : mask i = wideCut ⊚ band i := by
  unfold mask wideCut coneBump
  rw [csp_eq, band_cjoint]

theorem dag_mask (i : Sense × Bool) : (mask i)† = mask i := by
  calc
    _ = (band i ⊚ wideCut)† := rfl
    _ = wideCut ⊚ band i := by rw [MatOp.dag_mul, dag_wideCut, dag_band]
    _ = _ := (mask_eq i).symm

theorem foil_pinch (ttOnly : Bool) (X : WOp) :
    foil (pinch ttOnly X) = ∑ i ∈ active ttOnly, mask i ⊚ X ⊚ mask i := by
  rw [foil, pinch, MatOp.sum_mul, MatOp.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [wideCut_colFin.mul_assoc, wideCut_colFin.mul_assoc, ← wideCut_rowFin.mul_assoc,
    ← mask_eq]
  rfl

theorem foil_clamp (ttOnly : Bool) (X : WOp) :
    foil (clamp ttOnly X) = avg (foil (pinch ttOnly X)) (foil (pinch ttOnly X))† := by
  rw [clamp, dag_foil]
  unfold foil
  rw [avg_mul, mul_avg]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness
