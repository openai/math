module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportStrong
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rem
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.RuleAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

-- internal

/-!
# Strong symbols: algebra and composition

We can regard `TStrong` as extra depth of phase derivatives with better
symbol estimates on the result (`tStrong_iff`). Lift bilinear operations
to this filtration by Leibniz. This gives e.g. composition; even the
enhanced remainder estimate lifts (`compRemM`). Similarly rebase.
Specialize to static rules. Representatives give strong symbols
(`Rep.strong`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

open scoped Accelerate FastAdditive Wave.FastMat

public section
noncomputable section

open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

namespace Plan

variable {P : Plan d} {T : Clock} {q q' r r' : ℕ∞} {m n : ℝ} {D D' s t : ℋ ℝ}
  {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section

variable {a b : ℋ (ℝ → Symb d E)}

-- begin internal

private lemma S.relabel {a : ℋ (Symb d E)} (ha : P.S m s a)
    (hm : m = n) (hs : ∀ [Cur], s = t) : P.S n t a := by
  cases hm; cases funext (@hs); exact ha

-- end internal

lemma tStrong_iff :
    P.TStrong T D q r m s a ↔
      ∀ w : List (Letter d), w.length ≤ r →
        P.TS T q (m - vcount w) (s * D ^ w.length) (fun t => pds w (a t)) := /-impl-/ by
  constructor
  · intro h w hw
    refine { h.ts.pds w with symbol := ?_ }
    intro j hj t ht
    refine (S.relabel (h.strong j hj t ht w hw) (sub_add_eq_add_sub ..).symm ?_).congr ?_
    · exact mul_right_comm ..
    evt [h.ts.dts_pds j hj w le_top, ht] with he ht
    exact (he ht).symm
  intro h
  have ha : P.TS T q m s a := by simpa [vcount] using h [] (by simp)
  refine ⟨ha, fun j hj t ht w hw => ?_⟩
  refine (S.relabel ((h w hw).symbol j hj t ht) (sub_add_eq_add_sub ..) ?_).congr ?_
  · exact mul_right_comm ..
  evt [ha.dts_pds j hj w le_top, ht] with he ht
  exact he ht

namespace TStrong

lemma eval (ha : P.TStrong T D q r m s a) (t : ℋ ℝ) (ht : Ev (t ∈ T.dom)) :
    P.Strong D r m s (a t) := /-impl-/ fun w hw => (tStrong_iff.mp ha w hw).eval t ht

lemma lower (ha : P.TStrong T D q r m s a) (hr : r' ≤ r) :
    P.TStrong T D q r' m s a := /-impl-/
  tStrong_iff.mpr fun w hw => tStrong_iff.mp ha w (hw.trans hr)

lemma lower_time (ha : P.TStrong T D q r m s a) (hq : q' ≤ q) :
    P.TStrong T D q' r m s a := /-impl-/
  tStrong_iff.mpr fun w hw => (tStrong_iff.mp ha w hw).lower hq

lemma of_lower (ha : ∀ i : ℕ, i ≤ r → P.TStrong T D q i m s a) :
    P.TStrong T D q r m s a := /-impl-/
  tStrong_iff.mpr fun w hw => tStrong_iff.mp (ha _ hw) w le_rfl

lemma mono (ha : P.TStrong T D q r m s a) (hm : m ≤ n) (hs : P.g.Dom s t) :
    P.TStrong T D q r n t a := /-impl-/
  tStrong_iff.mpr fun w hw => (tStrong_iff.mp ha w hw).mono
    (sub_le_sub hm le_rfl) (hs.mul .refl)

lemma order (ha : P.TStrong T D q r m s a) (hm : m ≤ n) :
    P.TStrong T D q r n s a := /-impl-/ ha.mono hm .refl

lemma amp (ha : P.TStrong T D q r m s a) (hs : P.g.Dom s t) :
    P.TStrong T D q r m t a := /-impl-/ ha.mono le_rfl hs

lemma relabel (ha : P.TStrong T D q r m s a) (hm : m = n) (hs : ∀ [Cur], s = t) :
    P.TStrong T D q r n t a := /-impl-/ by cases hm; cases funext (@hs); exact ha

lemma cost (ha : P.TStrong T D q r m s a) (h : P.g.Dom D D') :
    P.TStrong T D' q r m s a := /-impl-/
  tStrong_iff.mpr fun w hw => (tStrong_iff.mp ha w hw).amp (.mul .refl (h.pow _))

lemma clock (ha : P.TStrong T D q r m s a) {U : Clock}
    (hd : Ev (U.dom ⊆ T.dom))
    (h : ∀ ξ : ℋ (X d), P.g.Dom (T.scale * P.L ξ ^ T.cost) (U.scale * P.L ξ ^ U.cost)) :
    P.TStrong U D q r m s a := /-impl-/
  tStrong_iff.mpr fun w hw => (tStrong_iff.mp ha w hw).clock hd h

lemma shift (ha : P.TStrong T D q r m s a) (hm : m ≤ n) :
    P.TStrong T D q r n (s * P.R ^ (m-n)) a := /-impl-/ by
  refine tStrong_iff.mpr fun w hw => ?_
  simpa only [sub_sub_sub_cancel_right, mul_right_comm] using
    (tStrong_iff.mp ha w hw).shift (sub_le_sub hm le_rfl)

lemma congr (ha : P.TStrong T D q r m s a) (h : Ev (Set.EqOn a b T.dom)) :
    P.TStrong T D q r m s b := /-impl-/
  tStrong_iff.mpr fun w hw => (tStrong_iff.mp ha w hw).congr
    (h.mono fun he _ ht => congrArg (pds w) (he ht))

lemma dts (ha : P.TStrong T D q r m s a) (j : ℕ) (h : q' + j ≤ q) :
    P.TStrong T D q' r (m + j*T.cost) (s*T.scale^j) (dts j a) := /-impl-/ by
  refine tStrong_iff.mpr fun w hw => ?_
  have ht := ((tStrong_iff.mp ha w hw).dts j h).congr
    (ha.ts.dts_pds j (le_trans le_add_self h) w le_top)
  simpa only [sub_add_eq_add_sub, mul_right_comm] using ht

lemma dt (ha : P.TStrong T D q r m s a) (h : q' + 1 ≤ q) :
    P.TStrong T D q' r (m + T.cost) (s*T.scale) (dt a) := /-impl-/ by
  simpa only [Nat.cast_one, one_mul, pow_one, PDO.dts] using ha.dts 1 h

lemma pds (ha : P.TStrong T D q r m s a) (w : List (Letter d)) (h : r' + w.length ≤ r) :
    P.TStrong T D q r' (m - vcount w) (s*D^w.length) (fun t => pds w (a t)) := /-impl-/ by
  refine tStrong_iff.mpr fun v hv => ?_
  have ht := tStrong_iff.mp ha (v++w) (by
    rw [List.length_append, Nat.cast_add]
    exact (add_le_add_left hv _).trans h)
  simpa only [vcount, List.countP_append, Nat.cast_add, pds_append, List.length_append,
    add_comm, sub_sub, mul_assoc, ← pow_add] using ht

lemma pd (ha : P.TStrong T D q r m s a) (i : Letter d) (h : r' + 1 ≤ r) :
    P.TStrong T D q r' (m - vcount [i]) (s*D) (fun t => pd i (a t)) := /-impl-/ by
  simpa [pds_cons] using ha.pds [i] h

lemma dx (ha : P.TStrong T D q r m s a) (i : Fin d) (h : r' + 1 ≤ r) :
    P.TStrong T D q r' m (s*D) (fun t => dx i (a t)) := /-impl-/ by
  simpa [vcount, PDO.dx] using ha.pd (.inl i) h

lemma dv (ha : P.TStrong T D q r m s a) (i : Fin d) (h : r' + 1 ≤ r) :
    P.TStrong T D q r' (m-1) (s*D) (fun t => dv i (a t)) := /-impl-/ by
  simpa [vcount, PDO.dv] using ha.pd (.inr i) h

lemma base (ha : P.TS T q m s a) : P.TStrong T D q 0 m s a := /-impl-/ by
  refine tStrong_iff.mpr fun w hw => ?_
  have : w = [] := by simpa using hw
  simpa [this, vcount] using ha

lemma succ (ha : P.TS T q m s a)
    (h : ∀ i : Letter d,
      P.TStrong T D q r (m - vcount [i]) (s*D) (fun t => StableAttractors.pd i (a t))) :
    P.TStrong T D q (r+1) m s a := /-impl-/ by
  refine tStrong_iff.mpr fun w hw => ?_
  induction w using List.reverseRecOn with
  | nil => simpa [vcount]
  | append_singleton w i =>
    have hw' : w.length ≤ r := by simpa using hw
    simpa only [vcount, List.countP_append, Nat.cast_add, pds_append, List.length_append,
      pds_cons, pds_nil, List.length_singleton, sub_add_eq_sub_sub, sub_right_comm,
      pow_succ', mul_assoc] using tStrong_iff.mp (h i) w hw'

end TStrong

/-! ## Algebra -/

lemma TStrong.zero : P.TStrong T D q r m s (0 : ℋ (ℝ → Symb d E)) := /-impl-/
  tStrong_iff.mpr fun w _ =>
    TS.zero.congr (Ev.all (fun _ => funext fun _ => (pds_zero w).symm))

lemma TStrong.const' {v : ℋ E} (h : P.g.Dom v s) :
    P.TStrong T D q r 0 s (fun _ _ => v) := /-impl-/ by
  refine tStrong_iff.mpr fun w _ => ?_
  by_cases hw : w = []
  · simpa [hw, vcount] using (TS.const' (T := T) (q := q) (k := ⊤) h)
  exact TS.zero.congr (Ev.all (fun _ => funext fun _ => (pds_const_of_ne_nil w hw _).symm))

lemma TStrong.const (v : E) : P.TStrong T D q r 0 1 (fun _ _ => v) := /-impl-/
  .const' (Gauge.Dom.const _)

lemma TStrong.one [One E] : P.TStrong T D q r 0 1 (1 : ℋ (ℝ → Symb d E)) := /-impl-/ .const 1

lemma TStrong.neg (ha : P.TStrong T D q r m s a) :
    P.TStrong T D q r m s (-a) := /-impl-/
  tStrong_iff.mpr fun w hw => (tStrong_iff.mp ha w hw).neg.congr
    (Ev.all (fun _ => funext fun _ => (pds_neg w _ _).symm))

-- begin internal

private lemma eqOn_all {α : Type} {f g : ℋ (ℝ → α)}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ T.dom) → Ev (f t = g t)) :
    Ev (Set.EqOn f g T.dom) :=
  Ev.forall_iff.mpr (fun t => Ev.imp_iff.mpr (h t))

-- end internal

lemma TStrong.add (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r m s b) :
    P.TStrong T D q r m s (a+b) := /-impl-/ by
  refine tStrong_iff.mpr fun w hw =>
    ((tStrong_iff.mp ha w hw).add (tStrong_iff.mp hb w hw)).congr (eqOn_all fun t ht => ?_)
  evt [(ha.ts.eval t ht).cAt w.length le_top, (hb.ts.eval t ht).cAt w.length le_top] with ha hb
  exact funext fun z => (pds_add w (ha z) (hb z)).symm

lemma TStrong.sub (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r m s b) :
    P.TStrong T D q r m s (a-b) := /-impl-/ by simpa only [sub_eq_add_neg] using ha.add hb.neg

lemma TStrong.sum {ι : Type} {u : Finset ι} {a : ℋ (ι → ℝ → Symb d E)}
    (ha : ∀ i ∈ u, P.TStrong T D q r m s (a i)) :
    P.TStrong T D q r m s (∑ i ∈ u, a i) := /-impl-/ by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => TStrong.add) TStrong.zero ha

end

-- begin internal

/-- Lift a bilinear symbol estimate to the strong filtration,
given a Leibniz rule. The allowance k lets us use strong derivatives
in gaining order even when no strong derivatives of the output are requested. -/
private lemma leibniz
    (op : Symb d E → Symb d F → Symb d G)
    (k : ℕ∞) (gain : ℝ) (fee : ℋ ℝ)
    (base : ∀ {m n : ℝ} {s t : ℋ ℝ} {a : ℋ (ℝ → Symb d E)} {b : ℋ (ℝ → Symb d F)},
      P.TStrong T D q k m s a → P.TStrong T D q k n t b →
      P.TS T q (m+n-gain) (s*t*fee) (fun x => op (a x) (b x)))
    (leib : ∀ {m n : ℝ} {s t : ℋ ℝ} {a : ℋ (Symb d E)} {b : ℋ (Symb d F)},
      P.S m s a → P.S n t b → ∀ i,
      Ev (pd i (op a b) = op (pd i a) b + op a (pd i b)))
    {a : ℋ (ℝ → Symb d E)} {b : ℋ (ℝ → Symb d F)}
    (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r n t b) (hr : r' + k ≤ r) :
    P.TStrong T D q r' (m+n-gain) (s*t*fee) (fun x => op (a x) (b x)) := by
  have lo : k ≤ r := le_add_self.trans hr
  refine TStrong.of_lower fun j hj => ?_
  replace hr := (add_le_add_left hj k).trans hr
  clear hj
  induction j generalizing r m n s t a b with
  | zero => exact .base (base (ha.lower lo) (hb.lower lo))
  | succ j ih =>
    rw [Nat.cast_succ, add_right_comm] at hr
    have lo' : (j:ℕ∞)+k ≤ r := le_self_add.trans hr
    rw [Nat.cast_succ]
    refine .succ (base (ha.lower lo) (hb.lower lo)) (fun i => ?_)
    refine TStrong.congr (.add (a := fun t => op (pd i (a t)) (b t))
      (b := fun t => op (a t) (pd i (b t))) ?_ ?_) (eqOn_all fun t ht =>
      Ev.mono (leib (ha.ts.eval t ht) (hb.ts.eval t ht) i) (fun h => h.symm))
    · refine (ih (ha.pd i hr) (hb.lower lo') le_add_self le_rfl).relabel ?_ ?_
      · rw [sub_add_eq_add_sub, sub_right_comm]
      intro; ac_rfl
    · refine (ih (ha.lower lo') (hb.pd i hr) le_add_self le_rfl).relabel ?_ ?_
      · rw [← add_sub_assoc, sub_right_comm]
      intro; ac_rfl

private lemma unary
    (op : Symb d E → Symb d G)
    (k : ℕ∞) (gain : ℝ) (fee : ℋ ℝ)
    (base : ∀ {m : ℝ} {s : ℋ ℝ} {a : ℋ (ℝ → Symb d E)},
      P.TStrong T D q k m s a →
      P.TS T q (m-gain) (s*fee) (fun x => op (a x)))
    (rule : ∀ {m : ℝ} {s : ℋ ℝ} {a : ℋ (Symb d E)},
      P.S m s a → ∀ i, Ev (pd i (op a) = op (pd i a)))
    {a : ℋ (ℝ → Symb d E)}
    (ha : P.TStrong T D q r m s a) (hr : r' + k ≤ r) :
    P.TStrong T D q r' (m-gain) (s*fee) (fun x => op (a x)) := by
  refine TStrong.of_lower fun j hj => ?_
  replace hr := (add_le_add_left hj k).trans hr
  clear hj
  induction j generalizing r m s a with
  | zero => exact .base (base (ha.lower (le_add_self.trans hr)))
  | succ j ih =>
    rw [Nat.cast_succ] at hr ⊢
    refine .succ (base (ha.lower (le_add_self.trans hr))) (fun i => ?_)
    rw [add_right_comm] at hr
    refine ((ih (ha.pd i hr) le_rfl).relabel (sub_right_comm ..) ?_).congr ?_
    · exact mul_right_comm ..
    exact eqOn_all fun t ht => (rule (ha.ts.eval t ht) i).mono fun h => h.symm

-- end internal

namespace TStrong

section
variable {a : ℋ (ℝ → Symb d E)} {b : ℋ (ℝ → Symb d F)}

lemma map (ha : P.TStrong T D q r m s a) (L : E →L[ℝ] F) :
    P.TStrong T D q r m s (fun t z => L (a t z)) := /-impl-/ by
  refine tStrong_iff.mpr fun w hw =>
    ((tStrong_iff.mp ha w hw).map L).congr (eqOn_all fun t ht => ?_)
  evt [(ha.ts.eval t ht).cAt w.length le_top] with ha
  exact funext fun z => (pds_clm L w (ha z)).symm

lemma bilin (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r n t b)
    (L : E →L[ℝ] F →L[ℝ] G) :
    P.TStrong T D q r (m+n) (s*t) (fun t z => L (a t z) (b t z)) := /-impl-/ by
  refine (leibniz (fun a b z => L (a z) (b z)) 0 0 1 ?_ ?_ ha hb (by simp)).relabel
    (sub_zero _) (mul_one _)
  · intro m n s t a b ha hb
    simpa only [sub_zero, mul_one] using ha.ts.bilin hb.ts L
  · intro m n s t a b ha hb i
    evt [ha.diff le_top, hb.diff le_top] with ha hb
    funext z
    rw [pd_eval i (A := fun z => L (a z)) (L.differentiableAt.comp z (ha z)) (hb z),
      pd_clm i L (ha z)]
    rfl

variable {𝕜 : Type} [RCLike 𝕜]

lemma smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {c : ℋ (ℝ → Symb d 𝕜)}
    (hc : P.TStrong T D q r n t c) (ha : P.TStrong T D q r m s a) :
    P.TStrong T D q r (n+m) (t*s) (fun t z => c t z • a t z) := /-impl-/
  hc.bilin ha (ContinuousLinearMap.lsmul ℝ 𝕜)

lemma const_smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : P.TStrong T D q r m s a) (c : 𝕜) : P.TStrong T D q r m s (c • a) := /-impl-/
  ha.map (.lsmul ℝ 𝕜 c)

variable {a b : ℋ (ℝ → Symb d 𝕜)}

lemma mul (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r n t b) :
    P.TStrong T D q r (m+n) (s*t) (a*b) := /-impl-/ ha.smul hb

end

section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a : ℋ (ℝ → Symb d (Matrix ι κ ℂ))}
  {b : ℋ (ℝ → Symb d (Matrix κ ν ℂ))}

lemma entry (ha : P.TStrong T D q r m s a) (i : ι) (j : κ) :
    P.TStrong T D q r m s (fun t => entry (a t) i j) := /-impl-/
  ha.map (RuleAux.getM i j)

lemma of_entry (ha : ∀ i j, P.TStrong T D q r m s (fun t => PDO.entry (a t) i j)) :
    P.TStrong T D q r m s a := /-impl-/ by
  have hs : P.TStrong T D q r m s (∑ i, ∑ j, fun t z => RuleAux.putM i j (a t z i j)) :=
    sum fun i _ => sum fun j _ => (ha i j).map (RuleAux.putM i j)
  refine hs.congr (Ev.all ?_)
  intro _ t _
  funext z
  simp only [Finset.sum_apply]
  exact RuleAux.sum_putM (a t z)

lemma conjTranspose (ha : P.TStrong T D q r m s a) :
    P.TStrong T D q r m s (fun t z => (a t z).conjTranspose) := /-impl-/
  of_entry fun i j => (ha.entry j i).map Complex.conjCLE.toContinuousLinearMap

lemma mat_mul (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r n t b) :
    P.TStrong T D q r (m+n) (s*t) (fun t z => a t z * b t z) := /-impl-/
  ha.bilin hb RuleAux.mulM

/-! ## Composition and change of quantization -/

-- begin internal

set_option backward.isDefEq.respectTransparency.types false in
private lemma vcount_swap (w : List (Letter d)) :
    vcount w + vcount (w.map Sum.swap) = w.length := by
  unfold vcount
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases i <;> simp [← ih, add_assoc, add_left_comm, add_comm]

-- end internal

/-- Full gain n on an n-term composition remainder for n strong
derivatives. Any further depth survives. -/
lemma compRemM (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r n t b)
    (τ : ℝ) (N : ℕ) (h : r' + N ≤ r) :
    P.TStrong T D q r' (m+n-N) (s*t * D^(2*N))
      (fun x => compRemM τ N (a x) (b x)) := /-impl-/ by
  refine leibniz (PDO.compRemM τ N) N N (D^(2*N)) ?_
    (fun ha hb i => ha.pd_compRemM hb τ N i) ha hb h
  intro m n s t a b ha hb
  refine ha.ts.compRemM_of hb.ts τ N fun w hw => ?_
  refine ⟨_, _, _, _, tStrong_iff.mp ha w (by simp [hw]),
    tStrong_iff.mp hb _ (by simp [hw]), ?_, ?_⟩
  · rw [← hw, ← vcount_swap w, Nat.cast_add]
    exact le_of_eq (by abel)
  · apply Gauge.Dom.refl.congr_right
    refine Ev.all ?_
    intro _
    rw [List.length_map, hw, two_mul, pow_add]
    ac_rfl

lemma compM (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r n t b)
    (τ : ℝ) :
    P.TStrong T D q r (m+n) (s*t) (fun x => compM τ (a x) (b x)) := /-impl-/ by
  simpa using ha.compRemM hb τ 0 (r' := r) (by simp)

lemma compSub (ha : P.TStrong T D q r m s a) (hb : P.TStrong T D q r n t b)
    (τ : ℝ) (h : r'+1 ≤ r) :
    P.TStrong T D q r' (m+n-1) (s*t * D^2)
      (fun x z => PDO.compM τ (a x) (b x) z - a x z * b x z) := /-impl-/ by
  simpa [PDO.compRemM, compTerm] using! ha.compRemM hb τ 1 h

lemma rebaseRemM (ha : P.TStrong T D q r m s a)
    (τ : ℝ) (N : ℕ) (h : r' + 2*N ≤ r) :
    P.TStrong T D q r' (m-N) (s * D^(2*N)) (fun x => rebaseRemM τ N (a x)) := /-impl-/ by
  refine unary (PDO.rebaseRemM τ N) (2*N) N (D^(2*N)) ?_
    (fun ha i => ha.pd_rebaseRemM τ N i) ha h
  intro m s a ha
  refine ha.ts.rebaseRemM_of τ N fun w hw => ?_
  have len : (w ++ w.map Sum.swap).length = 2*N := by simp [two_mul, hw]
  have count : vcount (w ++ w.map Sum.swap) = N :=
    List.countP_append.trans ((vcount_swap _).trans hw)
  simpa only [count, len] using tStrong_iff.mp ha (w ++ w.map Sum.swap) (by rw [len]; simp)

lemma rebaseM (ha : P.TStrong T D q r m s a) (τ : ℝ) :
    P.TStrong T D q r m s (fun x => rebaseM τ (a x)) := /-impl-/ by
  simpa using ha.rebaseRemM τ 0 (r' := r) (by simp)

end

end TStrong

/-! ## Static rules -/

namespace Strong

variable {a : ℋ (Symb d E)}

lemma sy (ha : P.Strong D r m s a) : P.S m s a := /-impl-/ by
  simpa [vcount] using ha [] (by simp)

lemma tStrong (ha : P.Strong D r m s a) :
    P.TStrong T D q r m s (fun _ => a) := /-impl-/
  tStrong_iff.mpr fun w hw => (ha w hw).ts

-- begin internal

private lemma testT (ha : P.Strong D r m s a) :
    P.TStrong Wave.HF.fullClock D ⊤ r m s (fun _ => a) := ha.tStrong

private lemma eval (ha : P.TStrong Wave.HF.fullClock D ⊤ r m s (fun _ => a)) :
    P.Strong D r m s a := ha.eval 0 (Ev.all (Set.mem_univ _))

-- end internal

section
variable {b : ℋ (Symb d E)}

lemma lower (ha : P.Strong D r m s a) (hr : r' ≤ r) :
    P.Strong D r' m s a := /-impl-/
  eval (ha.testT.lower hr)

lemma mono (ha : P.Strong D r m s a) (hm : m ≤ n) (hs : P.g.Dom s t) :
    P.Strong D r n t a := /-impl-/
  eval (ha.testT.mono hm hs)

lemma order (ha : P.Strong D r m s a) (hm : m ≤ n) :
    P.Strong D r n s a := /-impl-/
  eval (ha.testT.order hm)

lemma amp (ha : P.Strong D r m s a) (hs : P.g.Dom s t) :
    P.Strong D r m t a := /-impl-/
  eval (ha.testT.amp hs)

lemma relabel (ha : P.Strong D r m s a) (hm : m = n) (hs : ∀ [Cur], s = t) :
    P.Strong D r n t a := /-impl-/
  eval (ha.testT.relabel hm hs)

lemma cost (ha : P.Strong D r m s a) (h : P.g.Dom D D') :
    P.Strong D' r m s a := /-impl-/
  eval (ha.testT.cost h)

lemma shift (ha : P.Strong D r m s a) (hm : m ≤ n) :
    P.Strong D r n (s * P.R ^ (m-n)) a := /-impl-/
  eval (ha.testT.shift hm)

lemma pds (ha : P.Strong D r m s a) (w : List (Letter d)) (h : r' + w.length ≤ r) :
    P.Strong D r' (m - vcount w) (s*D^w.length) (pds w a) := /-impl-/
  eval (ha.testT.pds w h)

lemma pd (ha : P.Strong D r m s a) (i : Letter d) (h : r' + 1 ≤ r) :
    P.Strong D r' (m - vcount [i]) (s*D) (pd i a) := /-impl-/
  eval (ha.testT.pd i h)

lemma dx (ha : P.Strong D r m s a) (i : Fin d) (h : r' + 1 ≤ r) :
    P.Strong D r' m (s*D) (dx i a) := /-impl-/
  eval (ha.testT.dx i h)

lemma dv (ha : P.Strong D r m s a) (i : Fin d) (h : r' + 1 ≤ r) :
    P.Strong D r' (m-1) (s*D) (dv i a) := /-impl-/
  eval (ha.testT.dv i h)

lemma neg (ha : P.Strong D r m s a) :
    P.Strong D r m s (-a) := /-impl-/
  eval (ha.testT.neg)

lemma add (ha : P.Strong D r m s a) (hb : P.Strong D r m s b) :
    P.Strong D r m s (a+b) := /-impl-/
  eval (ha.testT.add hb.testT)

lemma sub (ha : P.Strong D r m s a) (hb : P.Strong D r m s b) :
    P.Strong D r m s (a-b) := /-impl-/
  eval (ha.testT.sub hb.testT)

end

section
variable {b : ℋ (Symb d F)} {𝕜 : Type} [RCLike 𝕜]

lemma map (ha : P.Strong D r m s a) (L : E →L[ℝ] F) :
    P.Strong D r m s (fun z => L (a z)) := /-impl-/
  eval (ha.testT.map L)

lemma bilin (ha : P.Strong D r m s a) (hb : P.Strong D r n t b)
    (L : E →L[ℝ] F →L[ℝ] G) :
    P.Strong D r (m+n) (s*t) (fun z => L (a z) (b z)) := /-impl-/
  eval (ha.testT.bilin hb.testT L)

lemma smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {c : ℋ (Symb d 𝕜)}
    (hc : P.Strong D r n t c) (ha : P.Strong D r m s a) :
    P.Strong D r (n+m) (t*s) (fun z => c z • a z) := /-impl-/
  eval (hc.testT.smul ha.testT)

lemma const_smul [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (ha : P.Strong D r m s a) (c : 𝕜) : P.Strong D r m s (c • a) := /-impl-/
  eval (ha.testT.const_smul c)

variable {a b : ℋ (Symb d 𝕜)}

lemma mul (ha : P.Strong D r m s a) (hb : P.Strong D r n t b) :
    P.Strong D r (m+n) (s*t) (a*b) := /-impl-/
  eval (ha.testT.mul hb.testT)

end

section
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {a : ℋ (Symb d (Matrix ι κ ℂ))}
  {b : ℋ (Symb d (Matrix κ ν ℂ))}

lemma entry (ha : P.Strong D r m s a) (i : ι) (j : κ) :
    P.Strong D r m s (entry a i j) := /-impl-/
  eval (ha.testT.entry i j)

lemma conjTranspose (ha : P.Strong D r m s a) :
    P.Strong D r m s (fun z => (a z).conjTranspose) := /-impl-/
  eval (ha.testT.conjTranspose)

lemma mat_mul (ha : P.Strong D r m s a) (hb : P.Strong D r n t b) :
    P.Strong D r (m+n) (s*t) (fun z => a z * b z) := /-impl-/
  eval (ha.testT.mat_mul hb.testT)

lemma compRemM (ha : P.Strong D r m s a) (hb : P.Strong D r n t b)
    (τ : ℝ) (N : ℕ) (h : r' + N ≤ r) :
    P.Strong D r' (m+n-N) (s*t * D^(2*N))
      (compRemM τ N a b) := /-impl-/
  eval (ha.testT.compRemM hb.testT τ N h)

lemma compM (ha : P.Strong D r m s a) (hb : P.Strong D r n t b)
    (τ : ℝ) :
    P.Strong D r (m+n) (s*t) (compM τ a b) := /-impl-/
  eval (ha.testT.compM hb.testT τ)

lemma compSub (ha : P.Strong D r m s a) (hb : P.Strong D r n t b)
    (τ : ℝ) (h : r'+1 ≤ r) :
    P.Strong D r' (m+n-1) (s*t * D^2)
      (fun z => PDO.compM τ a b z - a z * b z) := /-impl-/
  eval (ha.testT.compSub hb.testT τ h)

lemma rebaseRemM (ha : P.Strong D r m s a)
    (τ : ℝ) (N : ℕ) (h : r' + 2*N ≤ r) :
    P.Strong D r' (m-N) (s * D^(2*N)) (rebaseRemM τ N a) := /-impl-/
  eval (ha.testT.rebaseRemM τ N h)

lemma rebaseM (ha : P.Strong D r m s a) (τ : ℝ) :
    P.Strong D r m s (rebaseM τ a) := /-impl-/
  eval (ha.testT.rebaseM τ)

end

lemma congr {b : ℋ (Symb d E)} (ha : P.Strong D r m s a) (h : Ev (a = b)) :
    P.Strong D r m s b := /-impl-/
  eval (ha.testT.congr (h.mono fun he _ _ => he))

lemma zero : P.Strong D r m s (0 : ℋ (Symb d E)) := /-impl-/ eval .zero

lemma const (v : E) : P.Strong D r 0 1 (fun _ => v) := /-impl-/ eval (.const v)

lemma one [One E] : P.Strong D r 0 1 (1 : ℋ (Symb d E)) := /-impl-/ eval .one

end Strong

/-! ## Compatibility with sharp rates -/

open Wave.HF

set_option backward.isDefEq.respectTransparency.types false in
lemma deg_sharp (w : List (Letter d)) : sharp.deg w = -(vcount w : ℝ) := /-impl-/ by
  induction w with
  | nil => simp [vcount, Rates.deg]
  | cons i w ih =>
    rw [show sharp.deg (i::w) = sharp.cost i + sharp.deg w from rfl, ih]
    cases i <;> simp [vcount, sharp, Rates.cost, Rates.iso]

lemma strong_of_sharp {a : ℋ (Symb d E)} (ha : (P.atRates sharp).S m s a) :
    P.Strong 1 ⊤ m s a := /-impl-/ by
  intro w _
  have h : P.S (m + sharp.deg w) s (pds w a) :=
    (ha.pds w).atRates (r := P.toRates) (by
      rintro (i|i)
      · exact P.delta_nn i
      · exact neg_le_neg (P.rho_le i))
  simpa only [one_pow, mul_one, deg_sharp, sub_eq_add_neg] using h

lemma strong_weight (P : Plan d) (m : ℝ) :
    P.Strong 1 ⊤ m 1 (fun z => P.L z.2 ^ m) := /-impl-/
  strong_of_sharp ((P.atRates sharp).s_weight m)

lemma strong_coord (P : Plan d) (i : Fin d) :
    P.Strong 1 ⊤ 1 1 (fun z => z.2 i) := /-impl-/
  strong_of_sharp ((P.atRates sharp).s_coord i)

end Plan

namespace Bridge

variable {T : Clock} {q : ℕ∞} {r : ℕ} {m : ℝ} {s : ℋ ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Rep.strong {a b : ℋ (Symb d E)} (h : Wave.HF.bridge.Rep r m s a b) :
    Wave.HF.plan.Strong 1 r m s b := /-impl-/ by
  intro w hw
  have h' : Wave.HF.plan.S (m + Wave.HF.sharp.deg w) s (StableAttractors.pds w b) :=
    h.lift w (by exact_mod_cast hw)
  simpa only [Plan.deg_sharp, one_pow, mul_one, sub_eq_add_neg] using h'

lemma TRep.strong {a b : ℋ (ℝ → Symb d E)} (h : Wave.HF.bridge.TRep T q r m s a b) :
    Wave.HF.plan.TStrong T 1 q r m s b := /-impl-/
  ⟨h.smooth, fun j hj t ht => (h.rep j hj t ht).strong⟩

/-- A representative of zero gains .1 in order per phase depth spent,
still with strong estimates. Use e.g. on a difference of representatives. -/
lemma TRep.strong_zero {b : ℋ (ℝ → Symb d E)}
    (h : Wave.HF.bridge.TRep T q r m s 0 b)
    (l k : ℕ) (hl : k + l ≤ r) :
    Wave.HF.plan.TStrong T 1 q k (m - 0.1*l) s b := /-impl-/ by
  refine Plan.tStrong_iff.mpr fun w hw => ?_
  have hlen : w.length ≤ k := by exact_mod_cast hw
  have h' := h.pds w (r' := l) (by omega)
  have z : StableAttractors.pds w (0 : Symb d E) = 0 := funext fun _ => pds_zero _
  have h'' := h'.unique (TRep.zero.congr (Ev.all (fun _ => z.symm)) (Ev.all (fun _ => rfl)))
  rw [sub_right_comm]
  simpa only [Wave.HF.bridge, Plan.deg_sharp, sub_eq_add_neg, sub_zero,
    neg_zero, add_zero, one_pow, mul_one] using h''

end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
