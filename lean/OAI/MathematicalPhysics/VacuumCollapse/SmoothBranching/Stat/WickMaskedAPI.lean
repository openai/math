module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.TariffBasic

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight

/-!
# Masked tariffs (V.D5.1–2)

Approximate open bounds for families with an adaptive parameter `p : P`, a tensor
index `i : I` (typically noise slots), and an extra spatial slot. See `Open` for the
exact bounds. The approximate ones interact well via the `Tariff` calculus, and in
many cases we'll obtain exact bounds back.

* `NearOpen`: Open cost up to arbitrarily accurate errors. Closed under the tariff
  operations. When `b ≤ subpow`, a criterion for the cost at the `masked` tariff.
* `masked`: API for the tariff; also `Tariff.Cost` methods.

The use of *approximate* open bounds here is to account for negligible errors
(`Dust`) being free in the tariff formalism. With infinite-dimensional spatial
slot oriented as an input, even when `I` is trivial, such errors can obstruct
exact open bounds.

In these estimates a parameter always means a choice over the whole index set of
the ultrapower. In particular the assertions pointwise in `p` are vacuous if there
isn't such a choice. Where necessary we use `Testable` to ensure these assertions
are meaningful.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped FilterAll

open Micro Ultra

variable {P Q I J K C X Y Z : Hy Type}
variable {b b' : Budget} {A B D ε : Hy ℝ}
variable {m : Family (Mask I)} {n : Family (Mask J)} {r : Family (Mask K)}
variable {x y z : Bool}
variable {f g : Family (P × I → Arr X)}

variable [Freq]

/-! ## A criterion for the cost -/

/-- Open bounds with arbitrary prescribed accuracy. Using `OBall` for the error
estimates simplifies the calculus. This gives us a criterion for bounds at the
`masked` tariff, and also extends them to zero costs. -/
def NearOpen (b : Budget) (m : Family (Mask I)) (x : Bool)
    (f : Family (P × I → Arr X)) (A : Hy ℝ) : Prop :=
  ∀ ε : Hy ℝ, Tame ε → ∃ g : Family (P × I → Arr X),
    Open b (m.prod (mask x)) (fun p i => g (p,i.1) i.2) A ∧
    ∀ k : Family (P × I), OBall b 1 (f k - g k) (A * ε)

namespace NearOpen

theorem of_open (h : Open b (m.prod (mask x)) (fun p i => f (p,i.1) i.2) A) :
    NearOpen b m x f A := fun _ _ =>
  ⟨f, h, fun _ => by simp only [sub_self]; exact .zero⟩

theorem trans (h : NearOpen b m x f A) (h' : A ≲[b] B) : NearOpen b m x f B := fun ε he =>
  let ⟨g, hg, h⟩ := h ε he
  ⟨g, hg.trans h', fun k => (h k).trans (h'.mul .rfl)⟩

theorem congr (h : NearOpen b m x f A) (h' : Ev (f = g)) : NearOpen b m x g A := fun ε he =>
  let ⟨u, hu, h⟩ := h ε he
  ⟨u, hu, fun k => (h k).congr (h'.mono fun he => congrArg (· - _) (congrFun he k))⟩

variable [MaskTheory]

theorem zero : NearOpen (P := P) (X := X) b m x 0 A :=
  .of_open .zero

theorem free (h : ∀ k : Family (P × I), Dust (f k)) : NearOpen b m x f 1 := by
  intro ε he
  refine ⟨0, .zero, fun k => ?_⟩
  simpa only [Pi.zero_apply, sub_zero, one_mul] using (h k).pay he

theorem ball (h : NearOpen b m x f A) (k : Family (P × I)) :
    OBall b 1 (f k) A := by
  obtain ⟨g, hg, h⟩ := h 1 Tame.one
  simp only [mul_one] at h
  simpa only [sub_add_cancel] using (h k).add (show OBall b 1 (g k) A from
    ((hg.fix k.1).slice k.2).ball)

theorem map (h : NearOpen b m x f A)
    {T : Family (P → Op X Y)} (hT : OpenOp b (!x) T B) :
    NearOpen b m x (fun k => T k.1 (f k)) (B * A) := by
  intro ε he
  obtain ⟨g, hg, h⟩ := h ε he
  refine ⟨(fun k => T k.1 (g k)), hg.map hT, fun k => ?_⟩
  simpa only [map_sub, mul_assoc] using (hT.fix k.1).ap (h k)

private theorem of_nonempty (h : Family (P × I) → NearOpen b m x f A) :
    NearOpen b m x f A := by
  rcases isEmpty_or_nonempty (Family (P × I)) with _ | ⟨⟨k⟩⟩
  · exact fun _ _ => ⟨0, .zero, fun k => isEmptyElim (@k)⟩
  · exact h k

theorem param_smul (h : NearOpen b m x f A) (w : Family (P → ℂ))
    (hw : ∀ p : Family P, ‖w p‖ ≲[b] B) :
    NearOpen b m x (fun k => w k.1 • f k) (B * A) := by
  refine of_nonempty fun k => ?_
  have : ∀ [UIdx], Nonempty P := fun {_} => ⟨k.1⟩
  intro ε he
  obtain ⟨g, hg, h⟩ := h ε he
  refine ⟨(fun k => w k.1 • g k), hg.param_smul w hw, fun k => ?_⟩
  simpa only [smul_sub, mul_assoc] using (h k).smul (hw k.1)

theorem smul (h : NearOpen b m x f A) {a : Hy ℂ} (ha : ‖a‖ ≲[b] B) :
    NearOpen b m x (a • f) (B * A) :=
  h.param_smul (fun _ => a) fun _ => ha

theorem rsmul (h : NearOpen b m x f A) {a : Hy ℝ} (ha : a ≲[b] B) :
    NearOpen b m x (a • f) (B * A) := by
  have h' : ‖(a : ℂ)‖ ≲[b] B := by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact ha.abs
  exact h.smul h'

/-! ### Simultaneous choices of approximations

When costs hold for a whole batch of tensors, we want to use Open approximations
simultaneously on the batch; for instance, in a hyperfinite sum. We'll need these
choices to be internal.

Fix the accuracy first. We can do it by internal minimization of a factor needed
to achieve **both** the cost and the accuracy. -/

section
variable {α : Type}
omit [Freq] [MaskTheory] in
private theorem minimize [Nonempty α] (R : α → ℝ → Prop)
    (hm : ∀ u c d, R u c → c ≤ d → R u d) :
    ∃ u, ∀ v c, 0 ≤ c → R v c → R u (c+1) := by
  let s : Set ℝ := {c | 0 ≤ c ∧ ∃ v, R v c}
  by_cases hs : s.Nonempty
  · obtain ⟨d, ⟨-, u, hu⟩, hd⟩ := exists_lt_of_csInf_lt hs (lt_add_one _)
    have hb : BddBelow s := ⟨0, fun _ ha => ha.1⟩
    exact ⟨u, fun v c hn hc => hm _ _ _ hu
      (hd.le.trans (add_le_add_left (csInf_le hb (show c ∈ s from ⟨hn,v,hc⟩)) _))⟩
  · exact ⟨Classical.ofNonempty, fun v c hn hc => (hs ⟨c,hn,v,hc⟩).elim⟩
end

private def Within {P I X : Type} (m : Mask I) (x : Bool) (f : P × I → Arr X)
    (A ε : ℝ) (g : P × I → Arr X) (c : ℝ) : Prop :=
  Fac (m.prod (mask x)) (fun p i => g (p,i.1) i.2) (c * |A|) ∧
  ∀ k, Ball 1 (f k - g k) (c * |A * ε|)

omit [Freq] in
private theorem Within.mono {P I X : Type} {m : Mask I} {f g : P × I → Arr X}
    {A ε c d : ℝ} (h : Within m x f A ε g c) (hle : c ≤ d) :
    Within m x f A ε g d :=
  ⟨(MaskTheory.facGauge_valid _).mono h.1
     (mul_le_mul_of_nonneg_right hle (abs_nonneg _)),
   fun k => (h.2 k).mono (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

private theorem within [Testable (P × I)] (h : NearOpen b m x f A) (he : Tame ε) :
    ∃ (g : Family (P × I → Arr X)) (c : Hy ℝ), c ≲[b] 1 ∧ Ev (0 ≤ c) ∧
      Ev (Within m x f A ε g c) := by
  obtain ⟨g, hg, h⟩ := h ε he
  obtain ⟨c, hc, hc', hg⟩ := hg.out
  obtain ⟨d, hd, -, h⟩ := uniform_gauge (wg_evValid 1) (fun _ => True)
    (fun k => f k - g k) (fun _ => A * ε) fun k _ => h k
  refine ⟨g, max c d, hc.max hd, hc'.mono fun hc => hc.le.trans (le_max_left ..), ?_⟩
  filter_upwards [hg, h] with _ hg h
  exact ⟨(MaskTheory.facGauge_valid _).mono hg
      (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _)),
    fun k => Ball.mono (h k trivial)
      (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))⟩

/-- Simultaneous choice of accurate approximations. -/
theorem batch (f : Family (J → P × I → Arr X)) (a : Family (J → ℝ)) (he : Tame ε) :
    ∃ g : Family (J → P × I → Arr X), ∀ j : Family J,
      NearOpen b m x (f j) (a j) →
        Open b (m.prod (mask x)) (fun p i => g j (p,i.1) i.2) (a j) ∧
        ∀ k : Family (P × I), OBall b 1 (f j k - g j k) (a j * ε) := by
  rcases isEmpty_or_nonempty (Family (P × I)) with _ | ⟨⟨k⟩⟩
  · exact ⟨0, fun _ _ => ⟨.zero, fun k => isEmptyElim (@k)⟩⟩
  have : ∀ [UIdx], Nonempty (P × I) := fun {_} => ⟨k⟩
  have ex : Ev (∃ g : J → P × I → Arr X, ∀ j v c, 0 ≤ c →
      Within m x (f j) (a j) ε v c →
      Within m x (f j) (a j) ε (g j) (c+1)) := .of_forall <|
    Classical.axiomOfChoice fun j => minimize (Within m x (f j) (a j) ε)
      (fun _ _ _ => Within.mono)
  obtain ⟨g, hg⟩ := ev_exists'.mp ex
  refine ⟨g, ?_⟩
  intro j hj
  obtain ⟨v, c, hc, hn, hv⟩ := hj.within he
  have h : Ev (Within m x (f j) (a j) ε (g j) (c+1)) :=
    filter_all _i => (¡hg) j v c ¡hn ¡hv
  exact ⟨⟨_, h.mono fun h => h.1, (hc.add .rfl).mul_left (.abs .rfl)⟩,
    fun k => ⟨_, h.mono fun h => h.2 k, (hc.add .rfl).mul_left (.abs .rfl)⟩⟩

omit [Freq] [MaskTheory] in
private theorem cs {J : Type} (s : Finset J) (a : J → ℝ) (w : J → ℂ) (ε : ℝ) :
    ∑ j ∈ s, |‖w j‖ * (a j * ε)| ≤
      Real.sqrt (∑ j ∈ s, ‖w j‖^2) * Real.sqrt (∑ j ∈ s, a j ^ 2) * |ε| := by
  simp only [abs_mul, abs_norm, ← mul_assoc, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa only [sq_abs] using Real.sum_mul_le_sqrt_mul_sqrt s (fun j => ‖w j‖) (fun j => |a j|)

/-- ℓ² summation with adaptive scalars. -/
theorem l2_sum [Testable J] {f : Family (J → P × I → Arr X)}
    (s : Family (Finset J)) (a : Family (J → ℝ)) (w : Family (P → J → ℂ))
    (h : ∀ j : Family J, Ev (j ∈ s) → NearOpen b m x (f j) (a j))
    (hw : ∀ p : Family P, Real.sqrt (∑ j ∈ s, ‖w p j‖^2) ≲[b] A) :
    NearOpen b m x (fun k => ∑ j ∈ s, w k.1 j • f j k)
      (A * Real.sqrt (∑ j ∈ s, a j ^ 2)) := by
  refine of_nonempty fun k => ?_
  have : ∀ [UIdx], Nonempty P := fun {_} => ⟨k.1⟩
  intro ε he
  obtain ⟨g, hg⟩ := batch (b := b) (m := m) (x := x) f a he
  refine ⟨(fun k => ∑ j ∈ s, w k.1 j • g j k), ?_, ?_⟩
  · apply (Open.l2_sum (f := fun j p i => g j (p,i.1) i.2) s a w
      (fun j hj => (hg j (h j hj)).1) hw).congr
    exact .of_forall (funext fun p => funext fun i => by simp only [Finset.sum_apply,
      Pi.smul_apply])
  · intro k
    simp only [← Finset.sum_sub_distrib, ← smul_sub]
    apply (RBall.hsum (w := fun j => ‖w k.1 j‖ * (a j * ε))
      fun j hj => ((hg j (h j hj)).2 k).smul (.refl _)).trans
    exact (b.of_bound (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (.of_forall (cs s a (w k.1) ε)))).trans (((hw k.1).mul .rfl).mul (.abs .rfl))

/-- A two-weight convexity rule. The second weight may be adaptive. -/
theorem convex₂ [Testable J] {f : Family (J → P × I → Arr X)}
    (s : Family (Finset J)) (w : Family (J → ℂ)) (v : Family (P → J → ℂ))
    (hw : (∑ j ∈ s, ‖w j‖^2) ≲[b] 1)
    (hv : ∀ p : Family P, (∑ j ∈ s, ‖v p j‖^2) ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → NearOpen b m x (f j) A) :
    NearOpen b m x (fun k => ∑ j ∈ s, (w j * v k.1 j) • f j k) A := by
  apply ((l2_sum (f := fun j => w j • f j) (A := 1) s (fun j => ‖w j‖ * A) v
    (fun j hj => (h j hj).smul .rfl)
    (fun p => by fgrow [hv p])).trans ?_).congr
  · exact .of_forall (funext fun k => Finset.sum_congr rfl fun j _ => by
      rw [Pi.smul_apply, smul_smul, mul_comm])
  · simp only [one_mul, mul_pow, ← Finset.sum_mul]
    fgrow [hw]

theorem convex [Testable J] (f : Family (J → P × I → Arr X))
    (s : Family (Finset J)) (w : Family (J → ℝ))
    (hn : Ev (∀ j ∈ s, 0 ≤ w j)) (hw : Ev (∑ j ∈ s, w j ≤ 1))
    (h : ∀ j : Family J, Ev (j ∈ s) → NearOpen b m x (f j) A) :
    NearOpen b m x (∑ j ∈ s, w j • f j) A := by
  let v : Family (J → ℂ) := fun j => (Real.sqrt (w j) : ℂ)
  have hv : (∑ j ∈ s, ‖v j‖^2) ≲[b] 1 := by
    apply b.of_bound (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_)
    filter_upwards [hn, hw] with _ hn hw
    simp only [v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (Finset.sum_congr rfl (fun j hj => Real.sq_sqrt (hn j hj))).le.trans hw
  apply (convex₂ s v (fun _ => v) hv (fun _ => hv) h).congr
  filter_upwards [hn] with _ hn
  funext k
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [v, ← Complex.ofReal_mul, Real.mul_self_sqrt (hn j hj)]
  rfl

private def tariff (b : Budget) (m : Family (Mask I)) (x : Bool) : Tariff b (P × I) where
  Accept f := NearOpen b m x f 1
  free h := free h
  congr h := congr h
  map h hT := by simpa only [mul_one] using h.map (.const hT)
  convex f := convex f

end NearOpen

/-! ### Acceptance -/

theorem ApproxOpen.nearOpen (h : ApproxOpen b m x f) : NearOpen b m x f 1 := by
  intro ε he
  obtain ⟨g, hg, h⟩ := h ε he
  refine ⟨(fun k i => g k.1 (k.2,i)), hg, fun k => ?_⟩
  simp only [one_mul]
  exact ⟨|ε|, h.mono fun h => h k.1 k.2, .abs .rfl⟩

theorem NearOpen.approxOpen [Testable (P × I)] (h : NearOpen b m x f 1)
    (hb : b ≤ subpow) : ApproxOpen b m x f := by
  intro ε he
  obtain ⟨g, hg, h⟩ := h _ (he.div Freq.tame)
  have h' : Ev (∀ k, Ball 1 (f k - g k) |ε|) := by
    apply Testable.ev_all
    intro k
    obtain ⟨r, h, hr⟩ := (h k).mono hb
    change r ≲ₛ _ at hr
    have hle : r ≺ ε := by fgrow [hr, he.nz, Freq.large]
    filter_upwards [h, hle.lt] with _ h hle
    exact Ball.mono h ((le_abs_self _).trans hle.le)
  exact ⟨_, hg, h'.mono fun h p i => h (p,i)⟩

theorem masked.induct (h : (masked b m x).Accept f)
    (t : Tariff b (P × I))
    (ht : ∀ {Y : Hy Type} (g : Family (P × I → Arr Y)), ApproxOpen b m x g → t.Accept g) :
    t.Accept f := by
  unfold masked at h
  exact h t ht

theorem ApproxOpen.accept (h : ApproxOpen b m x f) : (masked b m x).Accept f := by
  unfold masked
  exact fun _ ht => ht f h

theorem NearOpen.accept (h : NearOpen b m x f 1) (hb : b ≤ subpow) :
    (masked b m x).Accept f := by
  rcases isEmpty_or_nonempty (Family (P × I)) with _ | ⟨⟨k⟩⟩
  · exact (masked b m x).free (fun k => isEmptyElim (@k))
  have : ∀ [UIdx], Nonempty (P × I) := fun {_} => ⟨k⟩
  exact (h.approxOpen hb).accept

variable [MaskTheory]

theorem Tariff.Accept.nearOpen (h : (masked b m x).Accept f) : NearOpen b m x f 1 :=
  masked.induct h (NearOpen.tariff b m x) fun _ h => h.nearOpen

/-- The acceptance predicate is indeed just `ApproxOpen`. -/
theorem masked.accept_iff [Testable (P × I)] (hb : b ≤ subpow) :
    (masked b m x).Accept f ↔ ApproxOpen b m x f :=
  ⟨fun h => h.nearOpen.approxOpen hb, ApproxOpen.accept⟩

/-! ### Cost -/

theorem Tariff.Cost.nearOpen (h : (masked b m x).Cost f A) :
    NearOpen b m x f A := by
  have h' := h.2.nearOpen.rsmul (Budget.Bound.refl A)
  simp only [mul_one] at h'
  exact h'.congr (h.nz.mono fun h => smul_inv_smul₀ h _)

theorem NearOpen.cost (h : NearOpen b m x f A) (hb : b ≤ subpow) (hA : Ev (A ≠ 0)) :
    (masked b m x).Cost f A :=
  ⟨hA, ((h.rsmul .rfl).trans (by fgrow [hA])).accept hb⟩

namespace masked

theorem cost_iff (hb : b ≤ subpow) :
    (masked b m x).Cost f A ↔ Ev (A ≠ 0) ∧ NearOpen b m x f A :=
  ⟨fun h => ⟨h.nz, h.nearOpen⟩, fun ⟨hA, h⟩ => h.cost hb hA⟩

omit [MaskTheory] in
theorem accept_of_open (h : Open b (m.prod (mask x)) (fun p i => f (p,i.1) i.2) 1) :
    (masked b m x).Accept f :=
  ApproxOpen.accept fun _ _ => ⟨_, h, .of_forall fun _ _ => by
    simp only [sub_self]
    exact Ball.zero.mono (abs_nonneg _)⟩

/-- To prove the cost bound it suffices to have the Open cost. -/
theorem cost_of_open (hA : Ev (A ≠ 0))
    (h : Open b (m.prod (mask x)) (fun p i => f (p,i.1) i.2) A) :
    (masked b m x).Cost f A :=
  ⟨hA, accept_of_open ((h.rsmul .rfl).trans (by fgrow [hA]))⟩

end masked

theorem Open.masked_cost {f : Family (P → Arr (I × X))}
    (h : Open b (m.prod (mask x)) f A) (hA : Ev (A ≠ 0)) :
    (masked b m x).Cost (fun k i => f k.1 (k.2,i)) A :=
  masked.cost_of_open hA h

/-- Each spatial slice is bounded. -/
theorem Tariff.Cost.masked_ball (h : (masked b m x).Cost f A) (k : Family (P × I)) :
    OBall b 1 (f k) A :=
  h.nearOpen.ball k

/-! ## Structural operations -/

/-- Closed under conjugation. -/
theorem masked.isReal : (masked (P := P) b m x).IsReal := by
  intro X f h
  refine induct h (masked b m x).twist ?_
  intro Y g hg
  apply ApproxOpen.accept (f := star g)
  intro ε he
  obtain ⟨u, hu, h⟩ := hg ε he
  refine ⟨star u, hu.conj, ?_⟩
  filter_upwards [h] with _ h
  intro p i
  change Ball _ (star (g (p,i)) - star (fun z => u p (i,z))) _
  rw [← star_sub]
  exact (h p i).of_le fun _ => le_of_eq (norm_star _)

namespace Tariff.Cost

/-- Reindex the parameter. -/
theorem masked_restrict (h : (masked b m x).Cost f A) (u : Family (Q → P)) :
    (masked b m x).Cost (fun k => f (u k.1,k.2)) A := by
  refine ⟨h.nz, masked.induct h.2 ((masked b m x).pull fun k => (u k.1,k.2)) ?_⟩
  intro Y g hg
  apply ApproxOpen.accept (f := fun k => g (u k.1,k.2))
  intro ε he
  obtain ⟨_, hg, h⟩ := hg ε he
  exact ⟨_, hg.restrict u, h.mono fun h q => h (u q)⟩

/-- Pull back along an injective map preserving the masks. -/
theorem masked_pull (h : (masked b m x).Cost f A) (u : Family (J → I))
    (hinj : Ev (Function.Injective u))
    (hmix : Ev (∀ j k, u (n.mix j k) = m.mix (u j) (u k))) :
    (masked b n x).Cost (fun k => f (k.1,u k.2)) A := by
  refine ⟨h.nz, masked.induct h.2 ((masked b n x).pull fun k => (k.1,u k.2)) ?_⟩
  intro Y g hg
  apply ApproxOpen.accept (f := fun k => g (k.1,u k.2))
  intro ε he
  obtain ⟨_, hg, h⟩ := hg ε he
  refine ⟨_, hg.pull (fun i => (u i.1, i.2)) ?_ ?_, h.mono fun h p i => h p (u i)⟩
  · exact hinj.mono fun h _ _ e =>
      let h' := congrArg Prod.snd e
      Prod.ext (h (congrArg Prod.fst e)) h'
  · exact hmix.mono fun h _ _ => Prod.ext (h ..) rfl

theorem masked_reindex (h : (masked b m x).Cost f A) (e : Family (J ≃ I)) :
    (masked b (m.pull e) x).Cost (fun k => f (k.1,e k.2)) A :=
  h.masked_pull _ (.of_forall fun h => e.injective h)
    (.of_forall fun _ _ => e.apply_symm_apply _)

/-- Weaken an all-input bound. -/
theorem masked_forget (h : (masked b (mask false) false).Cost f A) :
    (masked b m x).Cost f A := by
  refine ⟨h.nz, masked.induct h.2 (masked b m x) ?_⟩
  intro Y g hg
  apply ApproxOpen.accept
  intro ε he
  obtain ⟨_, hg, h⟩ := hg ε he
  exact ⟨_, hg.forget, h⟩

omit [MaskTheory] in
/-- Enlarge the budget. -/
theorem masked_mono (h : (masked b m x).Cost f A) (hb : b ≤ b') :
    (masked b' m x).Cost f A := by
  refine ⟨h.nz, masked.induct h.2 ((masked b' m x).narrow hb) ?_⟩
  intro Y g hg
  show (masked b' m x).Accept g
  apply ApproxOpen.accept
  intro ε he
  obtain ⟨_, hg, h⟩ := hg ε he
  exact ⟨_, hg.mono hb, h⟩

end Tariff.Cost

/-! ## Adaptive operations -/

namespace Tariff.Cost

/-- Apply an operator family with open cost in the appropriate orientation. -/
theorem map_open (h : (masked b m x).Cost f A) (hb : b ≤ subpow)
    {T : Family (P → Op X Y)} (hT : OpenOp b (!x) T B) (hB : Ev (B ≠ 0)) :
    (masked b m x).Cost (fun k => T k.1 (f k)) (B * A) :=
  (h.nearOpen.map hT).cost hb (filter_all _i => mul_ne_zero ¡hB ¡(h.nz))

theorem map_open₁ (h : (masked b m x).Cost f A) (hb : b ≤ subpow)
    {T : Family (P → Op X Y)} (hT : OpenOp b (!x) T 1) :
    (masked b m x).Cost (fun k => T k.1 (f k)) A := by
  simpa only [one_mul] using h.map_open hb hT (.of_forall one_ne_zero)

/-- Multiply by an adaptive scalar. -/
theorem param_smul (h : (masked b m x).Cost f A) (hb : b ≤ subpow)
    (w : Family (P → ℂ)) (hw : ∀ p : Family P, ‖w p‖ ≲[b] B) (hB : Ev (B ≠ 0)) :
    (masked b m x).Cost (fun k => w k.1 • f k) (B * A) :=
  (h.nearOpen.param_smul _ hw).cost hb (filter_all _i => mul_ne_zero ¡hB ¡(h.nz))

theorem param_smul₁ (h : (masked b m x).Cost f A) (hb : b ≤ subpow)
    (w : Family (P → ℂ)) (hw : ∀ p : Family P, ‖w p‖ ≲[b] 1) :
    (masked b m x).Cost (fun k => w k.1 • f k) A := by
  simpa only [one_mul] using h.param_smul hb w hw (.of_forall one_ne_zero)

theorem param_rsmul (h : (masked b m x).Cost f A) (hb : b ≤ subpow)
    (w : Family (P → ℝ)) (hw : ∀ p : Family P, w p ≲[b] B) (hB : Ev (B ≠ 0)) :
    (masked b m x).Cost (fun k => w k.1 • f k) (B * A) :=
  h.param_smul hb (fun p => w p) (fun p => by
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (hw p).abs) hB

theorem param_rsmul₁ (h : (masked b m x).Cost f A) (hb : b ≤ subpow)
    (w : Family (P → ℝ)) (hw : ∀ p : Family P, w p ≲[b] 1) :
    (masked b m x).Cost (fun k => w k.1 • f k) A := by
  simpa only [one_mul] using h.param_rsmul hb w hw (.of_forall one_ne_zero)

end Tariff.Cost

namespace masked

variable [Testable J] {f : Family (J → P × I → Arr X)}

/-- ℓ² summation. -/
theorem cost_l2_sum (hb : b ≤ subpow)
    (s : Family (Finset J)) (a : Family (J → ℝ)) (w : Family (P → J → ℂ))
    (h : ∀ j : Family J, Ev (j ∈ s) → (masked b m x).Cost (f j) (a j))
    (hw : ∀ p : Family P, Real.sqrt (∑ j ∈ s, ‖w p j‖^2) ≲[b] A)
    (hle : A * Real.sqrt (∑ j ∈ s, a j ^ 2) ≲[b] B) (hB : Ev (B ≠ 0)) :
    (masked b m x).Cost (fun k => ∑ j ∈ s, w k.1 j • f j k) B :=
  ((NearOpen.l2_sum s a w (fun j hj => (h j hj).nearOpen) hw).trans hle).cost hb hB

/-- Two-weight convexity, with one adaptive weight. -/
theorem cost_convex₂ (hb : b ≤ subpow)
    (s : Family (Finset J)) (w : Family (J → ℂ)) (v : Family (P → J → ℂ))
    (hw : (∑ j ∈ s, ‖w j‖^2) ≲[b] 1)
    (hv : ∀ p : Family P, (∑ j ∈ s, ‖v p j‖^2) ≲[b] 1)
    (hA : Ev (A ≠ 0))
    (h : ∀ j : Family J, Ev (j ∈ s) → (masked b m x).Cost (f j) A) :
    (masked b m x).Cost (fun k => ∑ j ∈ s, (w j * v k.1 j) • f j k) A :=
  (NearOpen.convex₂ s w v hw hv (fun j hj => (h j hj).nearOpen)).cost hb hA

theorem convex₂ (hb : b ≤ subpow)
    (s : Family (Finset J)) (w : Family (J → ℂ)) (v : Family (P → J → ℂ))
    (hw : (∑ j ∈ s, ‖w j‖^2) ≲[b] 1)
    (hv : ∀ p : Family P, (∑ j ∈ s, ‖v p j‖^2) ≲[b] 1)
    (h : ∀ j : Family J, Ev (j ∈ s) → (masked b m x).Accept (f j)) :
    (masked b m x).Accept (fun k => ∑ j ∈ s, (w j * v k.1 j) • f j k) :=
  (NearOpen.convex₂ s w v hw hv (fun j hj => (h j hj).nearOpen)).accept hb

theorem cost_convex₂_real (hb : b ≤ subpow)
    (s : Family (Finset J)) (w : Family (J → ℝ)) (v : Family (P → J → ℝ))
    (hw : (∑ j ∈ s, w j ^ 2) ≲[b] 1)
    (hv : ∀ p : Family P, (∑ j ∈ s, v p j ^ 2) ≲[b] 1)
    (hA : Ev (A ≠ 0))
    (h : ∀ j : Family J, Ev (j ∈ s) → (masked b m x).Cost (f j) A) :
    (masked b m x).Cost (fun k => ∑ j ∈ s, (w j * v k.1 j) • f j k) A := by
  have h' := cost_convex₂ hb s (fun j => w j) (fun p j => v p j)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hw)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hv) hA h
  simp only [← Complex.ofReal_mul] at h'
  exact h'

end masked

/-! ## Wiring

Along with the exact wiring estimates we simply propagate the errors
using fixed-parameter ℓ² bounds. The cable price (its cardinality)
only matters to the accuracy needed at inputs. -/

omit [MaskTheory] in
private theorem shrink (h : A ≲[poly] 1) (he : Tame ε) :
    ∃ δ : Hy ℝ, Tame δ ∧ A * δ ≲[b] ε :=
  ⟨ε / (1 + |A|), he.div (by fgrow [h]), by fgrow []⟩

omit [Freq] in
theorem VertexOBd.diff {T : Family (Vertex X Y Z)}
    {u u' : Family (Arr X)} {v v' : Family (Arr Y)}
    (h : VertexOBd b x y z T D)
    (hu : OBall b 1 u' A) (hv : OBall b 1 v B)
    (hdu : OBall b 1 (u - u') (A * ε))
    (hdv : OBall b 1 (v - v') (B * ε)) :
    OBall b 1 (fire T u v - fire T u' v') (D * A * B * ε) := by
  refine RBall.congr (RBall.add ((h.apply hdu hv).trans ?_) ((h.apply hu hdv).trans ?_)) ?_
  · exact .of_ev_eq (.of_forall (by intro; ac_rfl))
  · exact .of_ev_eq (.of_forall (mul_assoc ..).symm)
  · apply Ev.of_forall
    intro
    rw [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel]

section
variable [∀ [UIdx], Fintype C] [Testable C] {w : Family (Wire I J K C)}
variable {g : Family (P × J → Arr Y)}

@[elab_without_expected_type]
theorem NearOpen.wire' {T : Family (P → Vertex X Y Z)}
    (hf : NearOpen b m x f A) (hg : NearOpen b n y g B)
    (h : Open b (mask3 z (!x) (!y)) (fun p => vecOp (T p)) D)
    (hm : Ev (∀ p, Maps 1 1 (T p)))
    (hw : Ev (w.Oriented m n r x y)) (hc : ↑(Fintype.card C) ≲[poly] 1) :
    NearOpen b r z (fun k =>
      w.run (fun i j => fire (T k.1) (f (k.1,i)) (g (k.1,j))) k.2) (D * A * B) := by
  intro ε he
  obtain ⟨δ, hd, hle⟩ := shrink (b := b) hc he
  obtain ⟨u, hu, hfu⟩ := hf δ hd
  obtain ⟨v, hv, hgv⟩ := hg δ hd
  refine ⟨(fun k => w.run (fun i j => fire (T k.1) (u (k.1,i)) (v (k.1,j))) k.2),
    hu.wire' hv h hm hw, ?_⟩
  intro k
  simp only [Wire.run, ← Finset.sum_sub_distrib]
  refine (RBall.hsum_const (r := D * A * B * δ) ?_).trans ?_
  · have hT : VertexOBd b (!x) (!y) z (T k.1) D :=
      ⟨h.fix k.1, hm.mono fun h => h k.1⟩
    intro c _
    exact hT.diff (((hu.fix k.1).slice _).ball) (hg.ball _) (hfu _) (hgv _)
  · simp only [Finset.card_univ]
    exact (Budget.Bound.of_ev_eq (.of_forall (mul_left_comm ..))).trans (.mul .rfl hle)

@[elab_without_expected_type]
theorem NearOpen.wire {T : Family (Vertex X Y Z)}
    (hf : NearOpen b m x f A) (hg : NearOpen b n y g B)
    (h : VertexOBd b (!x) (!y) z T D)
    (hw : Ev (w.Oriented m n r x y)) (hc : ↑(Fintype.card C) ≲[poly] 1) :
    NearOpen b r z (fun k =>
      w.run (fun i j => fire T (f (k.1,i)) (g (k.1,j))) k.2) (D * A * B) :=
  hf.wire' (T := fun _ => T) hg h.1.const (h.2.mono fun h _ => h) hw hc

/-- Wiring estimate for the masked tariffs. -/
@[elab_without_expected_type]
theorem Tariff.Cost.wire {T : Family (Vertex X Y Z)}
    (hf : (masked b m x).Cost f A) (hg : (masked b n y).Cost g B)
    (hb : b ≤ subpow)
    (h : VertexOBd b (!x) (!y) z T D) (hD : Ev (D ≠ 0))
    (hw : Ev (w.Oriented m n r x y)) (hc : ↑(Fintype.card C) ≲[poly] 1) :
    (masked b r z).Cost (fun k =>
      w.run (fun i j => fire T (f (k.1,i)) (g (k.1,j))) k.2) (D * A * B) :=
  (hf.nearOpen.wire hg.nearOpen h hw hc).cost hb
    (filter_all _i => mul_ne_zero (mul_ne_zero ¡hD ¡(hf.nz)) ¡(hg.nz))
end

/-! ## Exact estimates from approximate ones

Here `I` is finite of polynomial cardinality. For spatial-output bounds one
can then simply correct even a polynomially small error, obtaining *exact*
Open cost. This is also possible with a polynomial-dimensional spatial
restriction; and even without such restrictions we can recover exact costs
at any one parameter at a time.
-/

theorem NearOpen.restrict (h : NearOpen b m x f A) (u : Family (Q → P)) :
    NearOpen b m x (fun k => f (u k.1,k.2)) A := fun ε he =>
  let ⟨g, hg, h⟩ := h ε he
  ⟨(fun k => g (u k.1,k.2)), hg.restrict u, fun k => h (u k.1,k.2)⟩

omit [Freq] in
theorem Open.spatial_proj {f : Family (P → Arr (I × X))}
    (h : Open b (m.prod (mask x)) f A) (s : Family (Set X)) :
    Open b (m.prod (mask x)) (fun p k => projOp s (fun i => f p (k.1,i)) k.2) A := by
  simpa only [one_mul] using h.map_const (.of_ball (.of_forall (bd_projOp 1 s)))

section
variable [∀ [UIdx], Fintype I]

omit [Freq] in
theorem Open.crude_spatial_all [Testable (P × I)]
    (h : ∀ k : Family (P × I), OBall b 1 (f k) A) :
    Open b (m.prod (mask true)) (fun p i => f (p,i.1) i.2) (Fintype.card I * A) := by
  simp only [← Finset.card_univ]
  exact Open.crude_spatial Finset.univ
    (.of_forall fun _ i hi => absurd (Finset.mem_univ i) hi)
    (fun p i => h (p,i))

namespace NearOpen

/-- One can approximate with the errors themselves bounded in open cost,
as long as that error cost uses spatial output. -/
theorem peel [Testable (P × I)] (h : NearOpen b m x f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) (he : Tame ε) :
    ∃ g : Family (P → Arr (I × X)),
      Open b (m.prod (mask x)) g A ∧
      ∀ l : Family (Mask I),
        Open b (l.prod (mask true)) ((fun p i => f (p,i.1) i.2) - g) (A * ε) := by
  obtain ⟨δ, hd, hle⟩ := shrink (b := b) hi he
  obtain ⟨g, hg, h⟩ := h δ hd
  exact ⟨_, hg, fun _ => (Open.crude_spatial_all (f := f - g) h).trans
    ((Budget.Bound.of_ev_eq (.of_forall (mul_left_comm ..))).trans (.mul .rfl hle))⟩

/-- Exact bounds with spatial output. -/
theorem exact_out [Testable (P × I)] (h : NearOpen b m true f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) :
    Open b (m.prod (mask true)) (fun p i => f (p,i.1) i.2) A := by
  obtain ⟨g, hg, h⟩ := h.peel hi Tame.one
  simp only [mul_one] at h
  simpa only [sub_add_cancel] using (h m).add hg

/-- Exact bounds at a fixed parameter. -/
theorem fix [Testable I] (h : NearOpen b m x f A) (hi : ↑(Fintype.card I) ≲[poly] 1)
    (p : Family P) :
    MaskOBd b (m.prod (mask x)) (fun i => f (p,i.1) i.2) A := by
  obtain ⟨g, hg, h⟩ := (h.restrict fun _ : Unit => p).peel hi Tame.one
  simp only [mul_one] at h
  have h' : MaskOBd b (m.prod (mask x)) ((fun i => f (p,i.1) i.2) - g ()) A :=
    .of_ball (((h (mask true)).fix ()).ball (x := true))
  simpa only [sub_add_cancel] using h'.add (hg.fix ())

/-- Exact bounds after a polynomial-dimensional spatial projection. -/
theorem exact_proj [Testable (P × I)] (h : NearOpen b m x f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1)
    (s : Family (Finset X)) (hs : ↑s.card ≲[poly] 1) :
    Open b (m.prod (mask x)) (fun p i => projOp s (f (p,i.1)) i.2) A := by
  have hs' : Real.sqrt s.card ≲[poly] 1 := by fgrow [hs]
  obtain ⟨δ, hd, hle⟩ := shrink (b := b) hs' Tame.one
  obtain ⟨g, hg, h⟩ := h.peel hi hd
  have h' := ((h m).spatial_proj ↑s).move (y := x) s
    (.of_forall fun _ _ _ hi => projOp_notMem _ hi)
  refine ((h'.trans ?_).add (hg.spatial_proj ↑s)).congr ?_
  · fgrow [hle]
  · apply Ev.of_forall
    intro
    funext p i
    let v := fun k => g p (i.1,k)
    change projOp s (f (p,i.1) - v) i.2 + projOp s v i.2 = _
    rw [map_sub, Pi.sub_apply, sub_add_cancel]

theorem exact_finite [Testable (P × I)] (h : NearOpen b m x f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1)
    (s : Family (Finset X)) (hs : ↑s.card ≲[poly] 1)
    (hf : Ev (∀ k j, j ∉ s → f k j = 0)) :
    Open b (m.prod (mask x)) (fun p i => f (p,i.1) i.2) A :=
  (h.exact_proj hi s hs).congr (hf.mono fun hf => funext fun p => funext fun i =>
    congrFun (projOp_eq _ (hf (p,i.1))) i.2)

theorem exact_small [Testable (P × I)] [∀ [UIdx], Fintype X]
    (h : NearOpen b m x f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) (hs : ↑(Fintype.card X) ≲[poly] 1) :
    Open b (m.prod (mask x)) (fun p i => f (p,i.1) i.2) A :=
  h.exact_finite hi Finset.univ (by simpa only [Finset.card_univ] using hs)
    (.of_forall fun _ i hi => absurd (Finset.mem_univ i) hi)

end NearOpen

namespace Tariff.Cost

theorem masked_fix [Testable I] (h : (masked b m x).Cost f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) (p : Family P) :
    MaskOBd b (m.prod (mask x)) (fun i => f (p,i.1) i.2) A :=
  h.nearOpen.fix hi p

theorem open_out [Testable (P × I)] (h : (masked b m true).Cost f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) :
    Open b (m.prod (mask true)) (fun p i => f (p,i.1) i.2) A :=
  h.nearOpen.exact_out hi

theorem open_finite [Testable (P × I)] (h : (masked b m x).Cost f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1)
    (s : Family (Finset X)) (hs : ↑s.card ≲[poly] 1)
    (hf : Ev (∀ k j, j ∉ s → f k j = 0)) :
    Open b (m.prod (mask x)) (fun p i => f (p,i.1) i.2) A :=
  h.nearOpen.exact_finite hi s hs hf

end Tariff.Cost

/-! ## White and Hilbert-Schmidt bounds -/

namespace Tariff.Cost

variable [Testable I] {y : Bool}

/-- A bound with the tensor index oriented as an input (as in the white
estimates) or output can be tested in any direction. -/
theorem masked_test (h : (masked b (mask y) x).Cost f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) (p : Family P)
    {v : Family (Arr I)} (hv : OBall b 1 v B) :
    OBall b 1 (∑ i, v i • f (p,i)) (A * B) :=
  ((h.masked_fix hi p).test_sum hv).ball

theorem masked_test_real (h : (masked b (mask y) x).Cost f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) (p : Family P)
    (v : Family (I → ℝ)) (hv : OBall b 1 (fun i => v i) B) :
    OBall b 1 (∑ i, v i • f (p,i)) (A * B) :=
  h.masked_test hi p hv

/-- Hilbert-Schmidt bound from either the all-output or all-input orientation. -/
theorem masked_hs (h : (masked b (mask x) x).Cost f A)
    (hi : ↑(Fintype.card I) ≲[poly] 1) (p : Family P) :
    OBall b 1 (fun i : I × X => f (p,i.1) i.2) A := by
  cases x
  · exact (h.masked_fix hi p).ball (x := false)
  · exact (h.masked_fix hi p).ball (x := true)

end Tariff.Cost

namespace masked

omit [MaskTheory] [∀ [UIdx], Fintype I] in
private theorem cost_of_nonempty (hA : Ev (A ≠ 0))
    (h : Family (P × I) → (masked b m x).Cost f A) :
    (masked b m x).Cost f A := by
  rcases isEmpty_or_nonempty (Family (P × I)) with _ | ⟨⟨k⟩⟩
  · exact ⟨hA, (masked b m x).free (fun k => isEmptyElim (@k))⟩
  · exact h k

omit [∀ [UIdx], Fintype I] in
/-- Paying by the Hilbert-Schmidt bound. -/
theorem cost_of_hs (hA : Ev (A ≠ 0))
    (h : ∀ p : Family P, OBall b 1 (fun i : I × X => f (p,i.1) i.2) A) :
    (masked b (mask true) true).Cost f A := by
  refine cost_of_nonempty hA fun k => ?_
  have : ∀ [UIdx], Nonempty P := fun {_} => ⟨k.1⟩
  exact cost_of_open hA (Open.of_output h)

theorem cost_hs_iff [Testable I] (hi : ↑(Fintype.card I) ≲[poly] 1) :
    (masked b (mask true) true).Cost f A ↔
      Ev (A ≠ 0) ∧ ∀ p : Family P, OBall b 1 (fun i : I × X => f (p,i.1) i.2) A :=
  ⟨fun h => ⟨h.nz, h.masked_hs hi⟩, fun ⟨hA, h⟩ => cost_of_hs hA h⟩

end masked
end

/-! ## Paying for a spatial reorientation -/

omit [Freq] [MaskTheory] in
private theorem proj_cost {X : Type} (s : Finset X) :
    Bd 1 1 (projOp (s : Set X)) (Real.sqrt s.card) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h : projOp ((∅ : Finset X) : Set X) = 0 :=
      LinearMap.ext fun _ => funext fun _ => projOp_notMem _ (Finset.notMem_empty _)
    rw [h, Finset.card_empty, Nat.cast_zero, Real.sqrt_zero]
    exact .zero
  · apply (bd_projOp _ _).mono
    rw [Real.one_le_sqrt]
    exact_mod_cast (Finset.card_pos.mpr hs)

omit [Freq] in
theorem Open.move_proj {f : Family (P → Arr (I × X))}
    (h : Open b (m.prod (mask x)) f A) (s : Family (Finset X)) :
    Open b (m.prod (mask y)) (fun p k => projOp s (fun i => f p (k.1,i)) k.2)
      (A * Real.sqrt s.card) :=
  (h.spatial_proj ↑s).move s (.of_forall fun _ _ _ hi => projOp_notMem _ hi)

theorem NearOpen.move_proj (h : NearOpen b m x f A) (s : Family (Finset X)) :
    NearOpen b m y (fun k => projOp s (f k)) (A * Real.sqrt s.card) := by
  intro ε he
  obtain ⟨g, hg, h⟩ := h ε he
  refine ⟨(fun k => projOp s (g k)), hg.move_proj s, fun k => ?_⟩
  simp only [← map_sub]
  exact ((RBd.of_ball (.of_forall (proj_cost s))).ap (h k)).trans
    (.of_ev_eq (.of_forall ((mul_left_comm ..).trans (mul_assoc ..).symm)))

/-- Reorient the spatial slot at a square-root dimension cost, with
negligible tail outside the projection. -/
theorem Tariff.Cost.masked_move_tail (h : (masked b m x).Cost f A)
    (hb : b ≤ subpow) (s : Family (Finset X))
    (hle : A * Real.sqrt s.card ≲[b] B) (hB : Tame B)
    (ht : ∀ k : Family (P × I), Dust (f k - projOp s (f k))) :
    (masked b m y).Cost f B :=
  (((h.nearOpen.move_proj s).trans hle).cost hb hB.nz).of_dust hB ht

/-! ## Crude bounds from entrywise estimates -/

namespace masked

variable [∀ [UIdx], Fintype I]

/-- In any spatial-output mask, pay by number of entries of `I`. -/
theorem cost_of_ball (h : ∀ k : Family (P × I), OBall b 1 (f k) A)
    (hle : Fintype.card I * A ≲[b] B) (hB : Ev (B ≠ 0)) :
    (masked b m true).Cost f B := by
  refine cost_of_nonempty hB fun k => ?_
  have : ∀ [UIdx], Nonempty (P × I) := fun {_} => ⟨k⟩
  exact cost_of_open hB ((Open.crude_spatial_all h).trans hle)

/-- For a family supported on a spatial box, obtain any orientation from
entrywise estimates. -/
theorem cost_of_box (s : Family (Finset X))
    (h : ∀ k : Family (P × I), OBall b 1 (f k) A)
    (hs : Ev (∀ k j, j ∉ s → f k j = 0))
    (hle : Fintype.card I * A * Real.sqrt s.card ≲[b] B) (hB : Ev (B ≠ 0)) :
    (masked b m x).Cost f B := by
  refine cost_of_nonempty hB fun k => ?_
  have : ∀ [UIdx], Nonempty (P × I) := fun {_} => ⟨k⟩
  exact cost_of_open hB (((Open.crude_spatial_all h).move s
    (hs.mono fun h p i => h (p,i))).trans hle)

/-- As in `cost_of_box`, allowing a negligible tail. -/
theorem cost_of_dusttail (s : Family (Finset X))
    (h : ∀ k : Family (P × I), OBall b 1 (f k) A)
    (ht : ∀ k : Family (P × I), Dust (f k - projOp s (f k)))
    (hle : Fintype.card I * A * Real.sqrt s.card ≲[b] B) (hB : Tame B) :
    (masked b m x).Cost f B := by
  refine cost_of_nonempty hB.nz fun k => ?_
  have : ∀ [UIdx], Nonempty (P × I) := fun {_} => ⟨k⟩
  have hp : (masked b m x).Cost (fun k => projOp s (f k)) B :=
    cost_of_open hB.nz (((Open.crude_spatial_all h).move_proj s).trans hle)
  exact hp.of_dust hB ht

end masked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
