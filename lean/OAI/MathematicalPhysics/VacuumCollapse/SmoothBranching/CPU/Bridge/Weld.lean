module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.JoinAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Welding column solutions and finishing the comparison field

We make one contribution (`soloist`) to a page of the comparison
field. This is a packet made from a joined word (`weld`).
Here we check its equation, individually per writing stack.
Cf. Cl2,Cl3.

* In **destination stack** coordinates use the corrections from
  the join (`sale` for an emission, `-grab` for switching on a
  receiving column), with coefficients on the right. In particular
  the receiving message carries `1 + X`, where X is the direct
  change of tape from the low anchor. The total slot thus has
  indirect and direct terms. We are going to use actual products,
  not discard higher order terms in the formulas.
* Check the indicial equation:
  `Tested` with `Stamp` (cost and depth).
  If we're still around the writing interval (`Rolling.issue`),
  use the join equation including its defect, comparing
  operators and solutions between the writing and anchor stations.
  Concretely, in the writing frame the receiving slot still has
  very small indicial operator (`foreign`) from its homogeneity
  in the anchor frame. It follows that switching it on under a ramp
  and adding in the corrections, the weld has the wanted launches
  plus a term with defect profile. But this term too is small by
  servo matching (`imbalance`). Here it matters that
  both X and the variation of the receiving table are small.
  We use no coherence of join tables across plates!
  After the corrections turn off completely, the equation is
  simpler, relying directly on homogeneity.
* Move the message to each **page** origin with assignment. Then
  the wave operator test is good (`Studio.paid_trip`):
  the stationary Ray substitution at the anchor, including
  linearization, calls the indicial equation, and what we get
  from its RHS is close to the corresponding signal at the actual
  launch. Away from the band of testing we're allowed additional
  (scalar) entry/exit factors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge

set_option autoImplicit false

noncomputable section
open scoped RealArith Ultra.Grow Ultra.UPar

section

open Ultra Param Low Weyl SmoothBranching.Frame Ultra.Frame Cal
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {M N : Type} [Fintype M] [Fintype N]

section
variable [Scale]

structure Stamp (t a : Hy ℝ) (P : Hy (ℝ → Word M)) : Prop where
  short (u : Hy ℝ) : Mic 0 t u → Std brief.1 (P u).depth
  jet (u : Hy ℝ) : Mic 0 t u → Jet 2 0 a P u

variable {t a d : Hy ℝ} {P Q : Hy (ℝ → Word M)} (h : Stamp t a P)

namespace Stamp

include h

lemma tag {u : Hy ℝ} (m : Mic 0 t u) : Tag brief a (P u) :=
  ⟨h.short u m,(h.jet u m).val⟩

lemma roll {u : Hy ℝ} (m : Mic 0 t u) : Stamp u a P :=
  ⟨fun _ n => h.short _ (m.trans n),fun _ n => h.jet _ (m.trans n)⟩

lemma cd : Ev (ContDiffAt ℝ 2 P t) := (h.jet _ (.refl _)).cd

lemma top : Ev ((P t).depth ≤ giant 1274) :=
  ((h.short _ (.refl _)).lt_giant (by decide)).mono le_of_lt

variable [Fact Scale.Ok]

lemma shallow : Shallow P t :=
  ⟨giant 1274, by upar,Mic.eventually fun _ m => (h.roll m).top⟩

lemma deriv_short (k : Hy ℕ) : Std brief.1 (iteratedDeriv k P t).depth := by
  let n : Hy ℕ := (iteratedDeriv k P t).depth
  by_contra e
  have low : Ev (∀ᶠ u in 𝓝 t, (P u).depth < n) :=
    Mic.eventually fun _ m => by
      by_contra g
      exact e ((h.short _ m).of_le ((ev_not.mpr g).mono le_of_not_gt))
  obtain ⟨i,h⟩ := low.exists
  have g := WOp.depth_iteratedDeriv (h.mono fun _ e => Nat.le_pred_of_lt e) k
  exact Nat.not_le_of_lt (Nat.pred_lt (Nat.zero_lt_of_lt h.self_of_nhds).ne') g

lemma add (g : Stamp t a Q) : Stamp t a (fun u => P u + Q u) where
  short _ m := ((h.tag m).add (g.tag m)).short
  jet _ m := (h.jet _ m).add (g.jet _ m)

lemma sub (g : Stamp t a Q) : Stamp t a (fun u => P u - Q u) where
  short _ m := ((h.tag m).sub (g.tag m)).short
  jet _ m := (h.jet _ m).sub (g.jet _ m)

lemma mono (e : Ev (d ≤ a)) : Stamp t d P :=
  ⟨h.short,fun _ m => (h.jet _ m).mono_cost e⟩

lemma mul {Z : Hy (WOp M N)} (g : Tag brief d Z) : Stamp t (a+d) (fun u => P u * Z) where
  short _ m := ((h.tag m).mul g).short
  jet _ m := (h.jet _ m).word_mul (.const g.cost) (.const _) (h.roll m).shallow
    (.const g.shallow _)

lemma smul {r : Hy (ℝ → ℝ)} (g : ∀ u : Hy ℝ, Mic 0 t u → Jet 2 0 0 r u) :
    Stamp t a (fun u => r u • P u) where
  short _ m := (h.short _ m).of_le (.of_forall (WOp.depth_smul ..))
  jet _ m := by simpa only [zero_add] using (g _ m).smul (h.jet _ m) (.const _)

omit h in
lemma sum {I : Type} [Nonempty I] {s : Hy (Finset I)} (hs : ↑s.card ≲[CPU.sub] 1)
    {f : Hy (I → ℝ → Word M)} (g : ∀ i : Hy I, Ev (i ∈ s) → Stamp t a (f i)) :
    Stamp t a (fun u => ∑ i ∈ s, f i u) where
  short _ m := (Tag.sum hs fun _ hi => (g _ hi).tag m).short
  jet _ m := by
    simpa only [add_zero] using Jet.sum (fun _ hi => (g _ hi).jet _ m) (b := 0) (by simpa)

end Stamp
end

section
variable [Playback] [UIdx]

omit [Playback] [UIdx] in
private lemma at_most (j : Fin 3) : ((j : ℕ) : WithTop ℕ∞) ≤ 2 := by
  exact_mod_cast Nat.le_of_lt_succ j.isLt

variable (s : Plate) (T : ℝ) (w : Symbols) {t : ℝ} {P Q : ℝ → Word M}

lemma weld_add (p : ContDiffAt ℝ 2 P t) (q : ContDiffAt ℝ 2 Q t) :
    induce s T w (fun u => P u + Q u) t = induce s T w P t + induce s T w Q t := by
  simp only [induce, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_fun_add (p.of_le (at_most j)) (q.of_le (at_most j)), WOp.mul_add]

lemma weld_sub (p : ContDiffAt ℝ 2 P t) (q : ContDiffAt ℝ 2 Q t) :
    induce s T w (fun u => P u - Q u) t = induce s T w P t - induce s T w Q t := by
  simp only [induce, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_fun_sub (p.of_le (at_most j)) (q.of_le (at_most j)), WOp.mul_sub]

lemma weld_mul {d : ℕ} (p : ContDiffAt ℝ 2 P t) (h : ∀ᶠ u in 𝓝 t, (P u).depth ≤ d) (Z : WOp M N) :
    induce s T w (fun u => P u * Z) t = induce s T w P t * Z := by
  simp only [induce,WOp.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [WOp.iteratedDeriv_mul_const (p.of_le (at_most j)) h, WOp.mul_assoc]

lemma weld_congr (e : P =ᶠ[𝓝 t] Q) : induce s T w P t = induce s T w Q t := by
  simp only [induce,e.iteratedDeriv_eq]

lemma weld_sum {I : Type} (S : Finset I) (f : I → ℝ → Word M)
    (p : ∀ i ∈ S, ContDiffAt ℝ 2 (f i) t) :
    induce s T w (fun u => ∑ i ∈ S, f i u) t = ∑ i ∈ S, induce s T w (f i) t := by
  simp only [induce]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_fun_sum (fun i hi => (p i hi).of_le (at_most j)), WOp.mul_sum]

lemma weld_carry [Device] {P : ℝ → Shell} {d : ℕ} (p : ContDiffAt ℝ 2 P t)
    (h : ∀ᶠ u in 𝓝 t, (P u).depth ≤ d) (i pg : ℤ) :
    induce s (cal.time pg) w (fun u => carry s i pg (P u)) t =
      carry s i pg (induce s (origin i) w P t) := by
  simp only [induce,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [WOp.iteratedDeriv_linearMap (p.of_le (at_most j)) h]
  simp only [carry_apply,Rates.moveIn_mul', ← WOp.add_scale, shift,
    ← add_smul, sub_add_sub_cancel, WOp.mul_assoc]

end

/-- The column almost solves the indicial equation up to a small
price explicitly carried with the column. -/
structure Tested [Scale] [Playback]
    (s : Hy Plate) (T : Hy ℝ) (w : Hy Symbols) (t a : Hy ℝ)
    (P : Hy (ℝ → Word M)) (X : Hy (Word M)) : Prop where
  stamp : Stamp t a P
  fee : Tag brief (1.92*A + a) (induce s T w P t - X)

namespace Tested

variable [Scale] [Playback] [Fact Scale.Ok]
  {s : Hy Plate} {T t a d : Hy ℝ} {w : Hy Symbols}
  {P Q : Hy (ℝ → Word M)} {X Y : Hy (Word M)} (h : Tested s T w t a P X)

include h

lemma add (g : Tested s T w t a Q Y) : Tested s T w t a (fun u => P u + Q u) (X+Y) :=
  ⟨h.stamp.add g.stamp,(h.fee.add g.fee).congr (by
    filter_upwards [h.stamp.cd,g.stamp.cd] with _ p q
    rw [weld_add _ _ _ p q]
    abel)⟩

lemma mul {Z : Hy (WOp M N)} (g : Tag brief d Z) :
    Tested s T w t (a+d) (fun u => P u * Z) (X*Z) := by
  obtain ⟨_,_,hg⟩ := h.stamp.shallow
  refine ⟨h.stamp.mul g,((h.fee.mul g).mono (by upar)).congr ?_⟩
  filter_upwards [h.stamp.cd,hg] with _ p sh
  rw [weld_mul _ _ _ p sh,WOp.sub_mul]

lemma mono (e : Ev (d ≤ a)) : Tested s T w t d P X :=
  ⟨h.stamp.mono e,h.fee.mono (by upar [e])⟩

omit [Fact Scale.Ok] in
lemma pay (g : Tag brief (1.92*A + a) (X-Y)) : Tested s T w t a P Y :=
  ⟨h.stamp,by simpa using h.fee.add g⟩

lemma congr (e : ∀ u : Hy ℝ, Mic 0 t u → Ev (Q u = P u)) (f : Ev (Y = X)) :
    Tested s T w t a Q Y :=
  ⟨⟨fun _ m => (h.stamp.short _ m).congr ((e _ m).mono (fun h => congrArg _ h.symm)),
     fun _ m => (h.stamp.jet _ m).congr (Mic.eventuallyEq (fun _ n => e _ (m.trans n)))⟩,
   h.fee.congr (((Mic.eventuallyEq e).and f).mono fun ⟨e,g⟩ => by rw [weld_congr _ _ _ e,g])⟩

omit h in
lemma sum {I : Type} [Nonempty I] {r : Hy (Finset I)} (hs : ↑r.card ≲[sub] 1)
    {f : Hy (I → ℝ → Word M)} {X : Hy (I → Word M)}
    (g : ∀ i : Hy I, Ev (i ∈ r) → Tested s T w t a (f i) (X i)) :
    Tested s T w t a (fun u => ∑ i ∈ r, f i u) (∑ i ∈ r, X i) := by
  refine ⟨Stamp.sum hs fun i hi => (g i hi).stamp,
    (Tag.sum (f := fun i => induce s T w (f i) t - X i) hs fun i hi => (g i hi).fee).congr ?_⟩
  have cd : Ev (∀ i ∈ r, ContDiffAt ℝ 2 (f i) t) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (g i hi).stamp.cd
  filter_upwards [cd] with _ c
  rw [weld_sum _ _ _ _ _ c,Finset.sum_sub_distrib]

end Tested

section
variable [Scale] [Playback] [Fact Scale.Ok]
  {s z : Hy Plate} {T t a : Hy ℝ} {w w' : Hy Symbols}
  {P Q : Hy (ℝ → Word M)}

structure Coupled (s z : Hy Plate) (T : Hy ℝ) (w w' : Hy Symbols) (t : Hy ℝ) : Prop where
  short (j : Hy (Fin 3)) : Std brief.1 (w j t).depth
  close (j : Hy (Fin 3)) :
    WordClose ((w j t).scale (shift s (T-t))) ((w' j t).scale (shift z (T-t)))

variable (c : Coupled s z T w w' t)

omit [Playback] [Fact Scale.Ok] in
private lemma two_iters (j : Hy (Fin 3)) (p : Jet 2 0 a P t) :
    ‖iteratedDeriv j.val P t‖ ≲[sub] hh ^ a := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,mul_zero,sub_zero] using
    (p.iter (j := j.val) (.of_forall (by intro; omega)))

include c

lemma Coupled.order (p : Stamp t a P) : Std brief.1 (induce s T w P t).depth := by
  simp only [induce]
  let f : Hy (Fin 3 → Word M) := fun j =>
    (w j t).scale (shift s (T-t)) * iteratedDeriv j.val P t
  obtain ⟨j,e⟩ := ev_exists.mp (show Ev (∃ j ∈ Finset.univ,
    ∀ k ∈ Finset.univ, (f k).depth ≤ (f j).depth) from .of_forall
      (Finset.univ.exists_max_image _ Finset.univ_nonempty))
  have lj : Std brief.1 (f j).depth :=
    std_word_mul (by simpa using c.short j) (p.deriv_short _)
  exact lj.of_le (e.mono fun e => WOp.depth_sum_le e.2)

lemma Coupled.transfer (sa : Std YY a) (p : Stamp t a P) (q : Stamp t a Q)
    (g : ∀ r : Hy ℝ, Std YY r → Jet 2 0 r (P-Q) t) :
    ‖induce s T w P t - induce z T w' Q t‖ ≺[powb] 1 := by
  simp only [induce,← Finset.sum_sub_distrib]
  refine scaleOk.negl_iff.mpr fun r sr => .norm_sum_of_card (.const _) fun j _ => ?_
  refine scaleOk.negl_iff.mp ((c.close j).mul ?_).near r sr
  refine ⟨(p.deriv_short _).mono brief.2,(q.deriv_short _).mono brief.2,
    moderate scaleOk (two_iters j (p.jet _ (.refl _))) sa,
    scaleOk.negl_iff.mpr fun d sd => ?_⟩
  refine .trans (.of_ev_eq ?_) (two_iters j (g d sd))
  filter_upwards [p.cd,q.cd] with _ a b
  exact (congrArg norm (iteratedDeriv_fun_sub (a.of_le (at_most j)) (b.of_le (at_most j)))).symm

omit c [Scale] [Fact Scale.Ok] [Playback] in
lemma chain_cost {E : Type} [NormedAddCommGroup E] {X Y Z : Hy E}
    {u : Budget} {v : Hy ℝ} (h : ‖X-Y‖ ≲[u] v) (g : ‖Y-Z‖ ≲[u] v) :
    ‖X-Z‖ ≲[u] v :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..)))
    (h.add g)

lemma Coupled.test (p : Stamp t (-20) P) (q : Stamp t (-20) Q)
    (g : ∀ r : Hy ℝ, Std YY r → Jet 2 0 r (P-Q) t)
    (X : Hy (Word M)) (short : Std brief.1 X.depth)
    (ok : ‖induce z T w' Q t - X‖ ≲[sub] hh ^ (1.96 * (A : ℝ))) :
    Tested s T w t (-20) P X := by
  have cost := scaleOk.negl_iff.mp (c.transfer (.const _) p q g) (1.96*A) (by upar)
  refine ⟨p,std_word_sub (c.order p) short,?_⟩
  exact (chain_cost cost ok).trans (scaleOk.rpow_le
    (show Ev (1.92*(A : ℝ) + -20 ≤ 1.96*A) by upar))

end

lemma stop_gap [Scale] [Device] [DatesOk] {i : Hy ℤ}
    (hi : AliveStack i) : Huge YY (stop i - start i) := by
  intro n hn
  have one : Ev (1 ≤ 100000*(A : ℝ)) := by upar
  filter_upwards [hi.ok.hugeL n hn,(DatesOk.dates hi).long,one,hi.ok.L_pos] with _ p l e h
  exact p.trans_le ((le_mul_of_one_le_left h.le e).trans l)

lemma write_order [Scale] [Device] [DatesOk] {i : Hy ℤ}
    (hi : AliveStack i) : Ev (start i ≤ stop i) :=
  (stop_gap hi).pos.mono fun h => (sub_pos.mp h).le

lemma Patch.stamp [Device] [Playback] [Motor] [Scale]
    {i : Hy ℤ} {m : Hy Fld} {P Q : Hy (ℝ → Word M)} (h : Patch i m P Q) (t : Hy ℝ) :
    Stamp t (-20) P :=
  ⟨fun u _ => (show Std brief.1 colDepth by upar).of_le (h.depth.mono fun g => g u),
   fun u _ => h.jet u⟩

lemma sub_cost {E : Type} [NormedAddCommGroup E] {X Y : Hy E} {c : Hy ℝ} {u : Budget}
    (x : ‖X‖ ≲[u] c) (y : ‖Y‖ ≲[u] c) : ‖X-Y‖ ≲[u] c :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..))) (x.add y)

omit [Fintype M] [Fintype N] in
lemma short_add {X Y : Hy (WOp M N)} (hx : Std brief.1 X.depth) (hy : Std brief.1 Y.depth) :
    Std brief.1 (X+Y).depth :=
  (hx.map₂ hy max).of_le (.of_forall (WOp.depth_add_le
    (le_max_left ..) (le_max_right ..)))

omit [Fintype M] [Fintype N] in
lemma short_sum {I : Type} [Nonempty I] {F : Hy (Finset I)} {f : Hy (I → WOp M N)}
    (h : ∀ i : Hy I, Ev (i ∈ F) → Std brief.1 (f i).depth) :
    Std brief.1 (∑ i ∈ F, f i).depth := by
  by_cases e : Ev (F = ∅)
  · exact (Std.const (0 : ℕ)).congr (e.mono fun e => by simp [e])
  obtain ⟨i,g⟩ := ev_exists.mp (show Ev (∃ i ∈ F, ∀ j ∈ F, (f j).depth ≤ (f i).depth)
    from (ev_not.mpr e).mono fun e => F.exists_max_image _ (Finset.nonempty_iff_ne_empty.mpr e))
  exact (h i (g.mono And.left)).of_le (g.mono fun e => WOp.depth_sum_le e.2)

variable [Device] [Playback] [Motor] [Tables] [Pulse] [Low.Program]

def netting : Hy (Plate → ℤ → Coupons → Low.Pair → ℝ → Shell) :=
  fun s i g v u => g.ramp u • head s (origin i) v u - g.grab v u

/-- Joined word, in destination origin (still in the future at the time
of writing). Last argument is time. -/
def weld : Hy (Plate → ℤ → Coupons → Low.Pair → EndW → ℝ → Shell) :=
  fun s i g v X u =>
    netting s i g v u * (1 + X) +
      ∑ l ∈ active, g.sale l v.1 u * row i l

section
omit [Tables] [Pulse]
variable [UIdx] {i : ℤ} {g : Coupons} (clip : clipped i g)
  (s : Plate) (v : Low.Pair) (X : EndW) {u : ℝ}

include clip

lemma weld_before (e : u < start i - 2) : weld s i g v X u = 0 := by
  obtain ⟨m,n⟩ := clip.2.2 u fun h => e.not_ge h.1
  simp [weld,netting,clip.1 u e.le,m,n]

lemma weld_after (e : stop i < u) (h : start i ≤ stop i) :
    weld s i g v X u = head s (origin i) v u * (1 + X) := by
  obtain ⟨m,n⟩ := clip.2.2 u fun g => e.not_ge g.2
  simp [weld,netting,clip.2.1 u (h.trans e.le),m,n]

end

variable [Scale]

/-- Far enough into the writing and not yet too close to reception.
Fix a point to check the weld. We may be in the writing interval
or on the pure flight leg. -/
structure Rolling (s : Hy Plate) (i : Hy ℤ) (g : Hy Coupons)
    (v : Hy Low.Pair) (X : Hy EndW) (t q : Hy ℝ) : Prop where
  alive : AliveStack i
  pair : Paired s (cal.labelStack i)
  band : Band s (origin i) t q
  std : Std YY q
  started : Ev (start i - 3 ≤ t)
  token : Tag brief (A - 80) X
  clip : Ev (clipped i g)
  coupons : CouponsOk i g
  nominal : ‖(∑ l ∈ active, send0 i l * row i l) - recv0 i‖ ≲[sub] hh ^ (100*(A : ℝ))
  matching : ‖(∑ l ∈ active, send1 i l v.1 * row i l) - (recv1 i v + recv0 i * X)‖
    ≲[sub] hh ^ (100*(A : ℝ))
  homogeneous :
    ‖induce s (origin i) (symbols s v.1) (head s (origin i) v) t‖ ≲[sub] hh ^ (1.97*(A : ℝ))
  read (u : Hy ℝ) : NearTime (start i) u → PairRead u (A - 100) v
  on (u : Hy ℝ) : NearTime (start i) u → Ev ((v.2 u).On (high s (-1)))

namespace Rolling

variable {s : Hy Plate} {i : Hy ℤ} {g : Hy Coupons}
    {v : Hy Low.Pair} {X : Hy EndW} {t q : Hy ℝ}
    (r : Rolling s i g v X t q) [Fact Scale.Ok] [DatesOk]

include r

omit [Fact Scale.Ok] in
lemma here : ReadsHere i (A - 100) v :=
  fun _ h => r.read _ ((DatesOk.dates r.alive).short _ h)

omit [Fact Scale.Ok] in
lemma reads {l : Hy Lane} (hl : Ev (l ∈ active)) : Reads i l (A - 100) v.1 :=
  fun _ h => (r.read _ ((DatesOk.dates r.alive).wide hl _ h)).1

lemma weaker {l : Hy Lane} (hl : Ev (l ∈ active)) : Reads i l 0 v.1 :=
  fun _ h _ hx e => (r.reads hl _ h _ hx e).mono_cost (by upar)

section
variable [Meter] [TablesOk]

lemma recv_tag : Tag brief (A - 102) (recv1 i v) := by
  let a : Hy ℝ := A - 100
  have h : ReadsHere i 0 ((hh ^ (-a)) • v) := by
    intro u hu
    obtain ⟨f,j,d⟩ := r.here u hu
    exact ⟨fun x hx e => ((f x hx e).const_smul_cost (.refl (hh ^ (-a)))).mono_cost
      (by upar), (j.const_smul_cost (.refl (hh ^ (-a)))).mono_cost (by upar),
      d.mono (fun d => (WOp.depth_smul ..).trans d)⟩
  have recp := TablesOk.recv r.alive
  have tag : Tag brief (-2) (recv1 i ((hh ^ (-a)) • v)) :=
    ⟨(show Std brief.1 colDepth by upar).of_le (recp.depth1 h),recp.cost h⟩
  refine ((tag.smul (.refl (hh ^ a))).mono (by upar)).congr ?_
  filter_upwards [scaleOk.pos] with _ p
  rw [map_smul,smul_smul,← Real.rpow_add p,add_neg_cancel,Real.rpow_zero,one_smul]

lemma recv_short : Std brief.1 (recv0 i + recv1 i v).depth :=
  short_add ((show Std brief.1 colDepth by upar).of_le (TablesOk.recv r.alive).depth0)
    r.recv_tag.short

lemma send_short {l : Hy Lane} (hl : Ev (l ∈ active)) :
    Std brief.1 (send0 i l + send1 i l v.1).depth := by
  obtain ⟨_,_,_,_,_,e⟩ := TablesOk.send r.alive
  have sc : Std brief.1 colDepth := by upar
  exact short_add (sc.of_le (e l hl).depth0) (sc.of_le ((e l hl).depth1 (r.weaker hl)))

lemma imbalance [ProgramOk] :
    Tag brief (1.96*A) ((recv0 i + recv1 i v) * (1+X) -
      ∑ l ∈ active, (send0 i l + send1 i l v.1) * row i l) := by
  let c : Hy ℝ := 1.96*A
  refine ⟨std_word_sub
    (std_word_mul r.recv_short (short_add (.const _) r.token.short))
    (short_sum fun l hl => std_word_mul (r.send_short hl) (tag_row ⟨r.alive,hl⟩).short),
    ?_⟩
  have h₁ := r.nominal.trans (scaleOk.rpow_le (show Ev (c ≤ _) by upar))
  have h₂ := r.matching.trans (scaleOk.rpow_le (show Ev (c ≤ _) by upar))
  have h₃ := (r.recv_tag.mul r.token).cost.trans (scaleOk.rpow_le (show Ev (c ≤ _) by upar))
  refine .trans (.of_ev_eq ?_) (sub_cost (sub_cost h₃ h₁) h₂)
  simp only [WOp.mul_add,WOp.add_mul,WOp.mul_one,Finset.sum_add_distrib]
  exact .of_forall (congrArg norm (by abel))

end

section
variable [FlightOk]

omit [Fact Scale.Ok] in
lemma near : NearTime (start i) t :=
  (DatesOk.dates r.alive).origin_near.trans (r.band.near r.std).symm

omit [Fact Scale.Ok] [DatesOk] in
lemma on' (u : Hy ℝ) (h : NearTime (start i) u) :
    Ev ((v.2 u).On (high (cal.labelStack i) (-1.1))) := by
  refine ev_forall.mpr fun m => ev_imp.mpr fun e => ?_
  have depth := (show Std YY ellDepth by upar).of_le
    ((e.and (r.read u h).2.2).mono fun ⟨n,d⟩ => (WOp.le_depth n).trans d)
  have negl := r.pair.flight.gain m depth
  have h₀ : Ev (m.gain (rates s).weight - m.gain (rates (cal.labelStack i)).weight ≤ 0.1) := by
    ugrow [negl]
  filter_upwards [h₀,r.on u h,e] with _ g a b
  have := a m b
  unfold high at *
  exact (show ∀ x y : ℝ, x-y ≤ 0.1 → -1 ≤ x → -1.1 ≤ y by intros; linarith) _ _ g this

/-- Grab clause applies. -/
lemma enabled :
    Ev (∀ u ∈ Set.Icc (start i - 4) (stop i + 2),
      (v.2 u).On (high (cal.labelStack i) (-1.1))) := by
  refine ev_forall.mpr fun u => ev_imp.mpr fun h =>
    r.on' u ((DatesOk.dates r.alive).short u ?_)
  have sq : Ev (1 ≤ Real.sqrt L) := by
    exact scaleOk.hugeL.one_lt.mono fun p => Real.one_le_sqrt.mpr p.le
  filter_upwards [sq,h] with _ a b
  exact ⟨le_trans (by rarith [a]) b.1,b.2.trans (by rarith [a])⟩

variable [DeviceOK]

lemma slope : SlopeInput v.1 (A - 100) t :=
  ⟨by upar, r.near.alive (DatesOk.dates r.alive).start_alive,
   fun u l => (r.read u (r.near.trans (.of_lim scaleOk l))).1⟩

variable [RedRead] [MotorOK] [RatesOk]

lemma sync : Coupled s (cal.labelStack i) (origin i)
    (symbols s v.1) (symbols (cal.labelStack i) v.1) t := by
  have tag {z : Hy Plate} (hz : AlivePlate z) (j : Hy (Fin 3)) :
      Tag brief 0 (symbols z v.1 j t) := by
    have h := MotorOK.calibrated hz
    have m := MotorOK.varies hz r.slope
    have d : Std brief.1 ellDepth := by upar
    exact Tag.add ⟨d.of_le (h.base_depth.mono fun e => e j t),(h.base_jet j t).val⟩
      ⟨d.of_le (m.depth.mono fun e => e j),(m.jet j).val.trans (scaleOk.rpow_le (by upar))⟩
  have l := r.pair.left
  have h := MotorOK.agrees l r.pair.right r.pair.adj
  refine ⟨fun j => (tag l j).short, fun j => WordClose.scale scaleOk
    ⟨(tag l j).shallow,(tag r.pair.right j).shallow,moderate scaleOk (tag l j).cost (.const _),?_⟩
    (r.band.near r.std) (RatesOk.bound l) (RatesOk.close l r.pair.right r.pair.adj)⟩
  simp only [symbols,Pi.add_apply,add_sub_add_comm]
  vgrow [h.base t j,h.slope r.slope j]

omit [DeviceOK] [RatesOk] in
lemma stock {z : Hy Plate} (hz : AlivePlate z) :
    Stamp t 0 (fun u => Motor.center z u + v.2 u) ∧
    ∀ u : Hy ℝ, Mic 0 t u → Jet 3 0 0 (fun w => Motor.center z w + v.2 w) u := by
  have key {u : Hy ℝ} (m : Mic 0 t u) := r.read u (r.near.trans (.of_mic scaleOk m))
  have cal := MotorOK.calibrated hz
  suffices e : ∀ u : Hy ℝ, Mic 0 t u → Jet 3 0 0 (fun w => Motor.center z w + v.2 w) u from
    ⟨⟨fun u m => short_add (cal.tag u).short
      ((show Std brief.1 ellDepth by upar).of_le (key m).2.2),
      fun u m => (e u m).of_le (by upar)⟩,e⟩
  exact fun u m => ((cal.center_jet u).of_le (by upar)).add
    (((key m).2.1.of_le (by upar)).mono_cost (by upar))

omit [DeviceOK] in
lemma lens {z : Hy Plate} (bq : Band z (origin i) t q)
    (support : ∀ u : Hy ℝ, NearTime (start i) u → Ev ((v.2 u).On (high z (-1.1)))) :
    Stamp t (-20) (head z (origin i) v) ∧
    ∀ u : Hy ℝ, Mic 0 t u → Jet 3 0 (-20) (head z (origin i) v) u := by
  obtain ⟨p,j⟩ := r.stock bq.alive
  suffices e : ∀ u : Hy ℝ, Mic 0 t u → Jet 3 0 (-20) (head z (origin i) v) u from
    ⟨⟨fun u m => by simpa only [head,cam,Rates.depth_moveIn] using p.short u m,
      fun u m => (e u m).of_le (by upar)⟩,e⟩
  intro u m
  refine ((j _ m).word_moveIn (τ := fun w => origin i - w) ((p.roll m).shallow)
    (.const _) ((RatesOk.bound bq.alive).mono level_le_sub) ?_
    (ScalePrice.gain scaleOk (RatesOk.valid bq.alive) (bq.roll m.lim).amp bq.nn
      (c := -1.1) ?_)).mono_cost (by upar [bq.le])
  · simpa only [sub_sub_sub_cancel_left,neg_sub] using
      (Jet.id_sub (x := u) (k := 3) (p := 0)).neg
  · exact Mic.eventually fun w n =>
      ((high_mono ((MotorOK.calibrated bq.alive).on w) (b := -1.1) (by upar)).and
      (support w (r.near.trans (.of_mic scaleOk (m.trans n))))).mono fun h => h.1.add h.2

omit [DeviceOK] in
lemma align :
    Stamp t (-20) (head s (origin i) v) ∧
    Stamp t (-20) (head (cal.labelStack i) (origin i) v) ∧
    ∀ a : Hy ℝ, Std YY a →
      Jet 2 0 a (head s (origin i) v - head (cal.labelStack i) (origin i) v) t := by
  obtain ⟨l,j⟩ := r.lens r.band fun u h => high_mono (r.on u h) (by upar)
  obtain ⟨p,k⟩ := r.lens (r.pair.band r.band r.std) r.on'
  refine ⟨l,p,fun a sa => jet_negl (.const _) (.const 0) (.const (-20))
    (fun _ m => (j _ m).sub (k _ m)) ?_ sa⟩
  intro u m
  have tag := (r.stock r.pair.left).1.tag m
  have cw : WordClose (Motor.center s u + v.2 u)
      (Motor.center (cal.labelStack i) u + v.2 u) :=
    ⟨tag.shallow, ((r.stock r.pair.right).1.tag m).shallow,
     moderate scaleOk tag.cost (.const _), by
      simpa using (MotorOK.agrees r.pair.left r.pair.right r.pair.adj).center u⟩
  exact (cw.moveIn scaleOk ((r.band.roll m.lim).near r.std) (RatesOk.bound r.pair.left)
    (RatesOk.close r.pair.left r.pair.right r.pair.adj)).near

lemma foreign :
    ‖joinOp i v.1 (head (cal.labelStack i) (origin i) v) t‖ ≲[sub] hh ^ (1.97*(A : ℝ)) := by
  obtain ⟨l,p,h⟩ := r.align
  have d := scaleOk.negl_iff.mp (r.sync.transfer (.const _) l p h) (1.97*A) (by upar)
  unfold joinOp
  simpa using sub_cost r.homogeneous d

end

omit [DatesOk] in
lemma token_plus : Tag brief 0 (1+X) := (Tag.fixed _).add (r.token.mono (by upar))

omit [Fact Scale.Ok] [DatesOk] in
lemma bill : Tag brief (-2) (g.defect t) :=
  ⟨(Std.const 0).congr (r.coupons.depth.mono fun h => (h t).symm),(r.coupons.defect t).val⟩

variable [FlightOk] [DeviceOK] [RatesOk] [Meter] [TablesOk] [RedRead] [MotorOK]

section
variable (inside : Ev (t ∈ Set.Icc (start i - 3) (stop i + 1)))
include inside

lemma receive : Tested s (origin i) (symbols s v.1) t (-20)
    (netting s i g v)
    (g.defect t * (recv0 i + recv1 i v)) := by
  let z : Hy Plate := cal.labelStack i
  obtain ⟨l,p,e⟩ := r.align
  have cv := r.coupons.grab v r.here r.enabled
  have sh := cv.stamp t
  have ramp := r.coupons.ramp
  refine r.sync.test (Q := netting z i g v)
    ((l.smul (fun _ _ => ramp _)).sub sh)
    ((p.smul (fun _ _ => ramp _)).sub sh) ?_ _
    (std_word_mul r.bill.short r.recv_short) ?_
  · intro a sa
    refine (((ramp t).smul (e a sa) (.const _)).mono_cost (by upar)).congr
      (.of_forall (.of_forall (fun _ => ?_)))
    simp [netting,z,smul_sub]
  · have paid :
        ‖g.ramp t • (joinOp i v.1 (head z (origin i) v) t)‖ ≲[sub] hh ^ (1.96*(A : ℝ)) := by
      simp only [norm_smul]
      have d := (ramp t).val
      simp only [Real.rpow_zero] at d
      refine (d.mul r.foreign).trans ?_
      simp only [one_mul]
      exact scaleOk.rpow_le (by upar)
    refine .trans (.of_ev_eq ?_) (sub_cost paid (cv.error t inside))
    filter_upwards [(p.smul (fun _ _ => ramp _)).cd,sh.cd] with _ p sh
    unfold joinComm joinOp netting z
    rw [weld_sub _ _ _ p sh]
    have eq (a b c d : Shell) : a - b - d = c - (b - (a - c - d)) := by abel
    exact congrArg norm (eq ..)

lemma sell [PulseOk] {l : Hy Lane} (hl : Ev (l ∈ active)) :
    Tested s (origin i) (symbols s v.1) t (-20)
      (g.sale l v.1) (rawShot i l v.1 t - g.defect t * (send0 i l + send1 i l v.1)) := by
  have job : Job i l := ⟨r.alive,hl⟩
  have cv := r.coupons.sale _ _ job (r.reads hl)
  have sh := cv.stamp t
  refine r.sync.test sh sh (fun _ _ => by simp only [sub_self]; exact Jet.zero) _
    (std_word_sub ?_ (std_word_mul r.bill.short (r.send_short hl))) (cv.error t inside)
  exact (show Std brief.1 pulseDepth by upar).of_le ((raw job (r.weaker hl)).depth t)

lemma issue [PulseOk] [ProgramOk] :
    Tested s (origin i) (symbols s v.1) t (-30) (weld s i g v X) (heat i v.1 t) := by
  let A : Hy (Lane → Shell) := fun l =>
    (rawShot i l v.1 t - g.defect t * (send0 i l + send1 i l v.1)) * row i l
  have rows := Tested.sum (f := fun l u => g.sale l v.1 u * row i l) (X := A) active_card
    (fun _ hl => (r.sell inside hl).mul (tag_row ⟨r.alive,hl⟩))
  refine ((((r.receive inside).mul r.token_plus).mono (d := -30) (by upar)).add
    (rows.mono (by upar))).pay ?_
  refine ((r.bill.mul r.imbalance).mono (by upar)).congr ?_
  simp only [A,WOp.sub_mul,WOp.mul_assoc,Finset.sum_sub_distrib,heat,push,
    WOp.mul_sub,WOp.mul_sum]
  exact .of_forall (by intro; abel)

end

variable [PulseOk]

lemma finish [ProgramOk] :
    Tested s (origin i) (symbols s v.1) t (-30) (weld s i g v X) (heat i v.1 t) := by
  by_cases h : Ev (t ≤ stop i + 1)
  · exact r.issue (r.started.and h)
  have e := (ev_not.mpr h).mono lt_of_not_ge
  have blank : Ev (∀ l ∈ active, rawShot i l v.1 t = 0) :=
    ev_forall.mpr fun l => ev_imp.mpr fun hl => by
      by_contra nz
      have job : Job i l := ⟨r.alive,hl⟩
      have early := mark_start job (((raw job (r.weaker hl)).pin (ev_not.mpr nz)).mono
        (q := 0) (by upar))
      have late : Ev (stop i - start i < t - start i) :=
        e.mono fun e => sub_lt_sub_right ((lt_add_one _).trans e) _
      unfold Lim at early
      obtain ⟨C,hC,_,g⟩ := Budget.bound_level_iff.mp early
      simp only [abs_one,mul_one] at g
      obtain ⟨_,before,h,b⟩ := (late.and (g.and (stop_gap r.alive C hC))).exists
      exact b.not_ge ((before.le.trans (le_abs_self _)).trans h)
  have test : Tested s (origin i) (symbols s v.1) t (-20) (head s (origin i) v) 0 := by
    refine ⟨r.align.1,?_⟩
    simp only [sub_zero]
    exact ⟨r.sync.order r.align.1,r.homogeneous.trans (scaleOk.rpow_le (by upar))⟩
  refine ((test.mul r.token_plus).mono (by upar)).congr (fun u m => ?_) ?_
  · have e₁ : Ev (|u-t| < 1) := by
      have n := m.tiny
      simp only [Real.norm_eq_abs] at n
      ugrow [n]
    filter_upwards [r.clip,e,e₁,write_order r.alive] with _ clip after m gap
    exact weld_after clip _ _ _ (by rarith [after,(abs_lt.mp m).1]) gap
  · filter_upwards [blank] with _ blank
    rw [WOp.zero_mul,heat]
    exact Finset.sum_eq_zero fun l h => by rw [push,blank l h,WOp.zero_mul]

end Rolling
end

section

open Ultra Param Low Weyl SmoothBranching.Frame Ultra.Frame Cal
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable [Scale] [Device] [Playback]

lemma Stamp.carry [RatesOk] [FlightOk] [DatesOk]
    {i p : Hy ℤ} (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))
    {s : Hy Plate} (hs : AlivePlate s)
    {t a : Hy ℝ} {P : Hy (ℝ → Shell)} (h : Stamp t a P) :
    Stamp t (a-1) (fun u => carry s i p (P u)) := by
  have := hi.ok.fact
  let T : Hy ℝ := cal.time p - origin i
  suffices moved : Stamp t (a + -(q0/100)) (fun u => (rates s).moveIn T (P u)) from
    (moved.mul (tag_assign hs (DatesOk.dates hi).dest_alive p)).mono (by upar)
  refine ⟨fun u m => by simpa using h.short u m, fun u m => ?_⟩
  refine (h.jet u m).word_moveIn (τ := fun _ => T) (h.roll m).shallow (.const _)
    ((RatesOk.bound hs).mono level_le_sub) (by simp only [sub_self]; exact Jet.zero)
    (little hs (small_shift hi hp) (Mic.eventually (p := 0) fun v n => ?_))
  exact ((h.short v (m.trans n)).lt_giant (by decide)).mono le_of_lt

variable [RedRead]

lemma Stamp.stripe [RatesOk] [RedOK] [FilmOk] {q T : Hy ℝ} {s : Hy Plate} {P : Hy (ℝ → Shell)}
    {x : Hy (V 4)} (h : Stamp (x 0) (-31) P) (bq : Band s T (x 0) q) (hx : InCh x) :
    Jet 2 0 (q*S - 100) (packet s T P (film s)) x ∧
    Stripe (packet s T P (film s)) x q (q*S - 100) := by
  have := bq.ok.fact
  obtain ⟨_,d,sh⟩ := h.shallow
  have fine := (FilmOk.good bq.alive).fine
  have j := bq.packet_jet (space_lim hx) (by upar)
    ((h.jet _ (.refl _)).mono_p bq.nn) d sh fine
  have tag := h.tag (.refl _)
  have low (i : Hy ℕ) (hi : Ev (i ≤ 2)) : Ev (↑i * q ≤ 2) := by
    filter_upwards [hi,bq.le] with _ i2 q
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) q).trans (by exact_mod_cast i2)
  exact ⟨j.mono_each (ev_forall.mpr fun i => ev_imp.mpr fun hi => by upar [low i hi]),
    j.cd.mono (fun h => h.continuousAt),
    (bq.packet_sp (space_lim hx) tag.shallow tag.cost fine).mono_cost (by upar)⟩

open WJ

omit [Device] [Playback] [RedRead] in
lemma pay₂ [Fact Scale.Ok] {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {x : Hy E} {y : Hy F} {a b : Hy ℝ}
    (p : ‖x‖ ≲[sub] hh ^ a) (q : ‖y‖ ≲[sub] hh ^ b) :
    ‖L x y‖ ≲[sub] hh ^ (a+b) := by
  have c : ‖L‖ ≲[sub] 1 := .const _
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm₂ ..)))
    (by ugrow [c,p,q,scaleOk.pos])

variable [Drum]

omit [Playback] [RedRead] in
lemma tune_switch [Fact Scale.Ok] {q : Hy ℝ} {f n : Hy Fld} {w : Hy Operator} {x : Hy (V 4)}
    (jet : Jet 2 0 (q*S - 100) f x)
    (near : ‖lc n x - w x‖ ≲[sub] hh ^ (2*nCost)) :
    ‖lWave n f x - (w x).resid (j2 f x)‖ ≲[sub] hh ^ (q*S + 1.80*A) := by
  let L := LC.residL EAlg.SymIx ℝ
  change ‖L (lc n x) (j2 f x) - L (w x) (j2 f x)‖ ≲[sub] _
  simp only [← sub_apply,← map_sub]
  have p := (jet.j2_zero (k := 0)).val
  exact (pay₂ L near p).trans (scaleOk.rpow_le (by upar))

variable [Motor] [Low.Program]

/-- The message, also including a possible turnstile (for suppressing
very low prices or switching far outside a band). -/
def ticketWord :
    Hy (Plate → ℤ → ℤ → Coupons → Low.Pair → EndW → (ℝ → ℝ) → ℝ → Shell) :=
  fun s i p g v X χ u => χ u • carry s i p (weld s i g v X u)

def soloist :
    Hy (Plate → ℤ → ℤ → Coupons → Low.Pair → EndW → (ℝ → ℝ) → Fld) :=
  fun s i p g v X χ => packet s (cal.time p) (ticketWord s i p g v X χ) (film s)

variable [Pulse] [Tables]

namespace Studio

open scoped FastInstances FastInstances.Elementwise

variable {c : Hy ℝ} {s : Hy Plate} {bk : Hy Book} {token : Hy (ℤ → EndW)}
    {v : Hy Low.Pair} {u n : Hy Fld} {wave : Hy Operator}
    (st : Studio c s bk token v u n wave)

include st

omit [Pulse] in
lemma readable : DiskJet kReader 0 0 n := by
  have := st.alive.ok.fact
  exact (st.valid.2.of_le (by upar)).mono_cost (by upar)

variable [DatesOk]
    {p i : Hy ℤ} {g : Hy Coupons} {x : Hy (V 4)} {q : Hy ℝ}
    (hi : AliveStack i) (ni : NearTime c (start i))

include hi ni

omit [Pulse] in
lemma edit {l : Hy Lane} (hl : Job i l) : Reads i l (2*A) (n-v.1) := by
  intro t ht x hx e
  have := hx.ok.fact
  have nt := ni.trans ((DatesOk.dates hi).wide hl.2 _ ht)
  exact (st.error x hx (nt.trans (.of_mic hx.ok (.of_eq (p := 0) (e.mono Eq.symm))))).mono_cost
    (by upar)

variable [DeviceOK] [RatesOk] [FlightOk] [FilmOk] [RedOK]
  [Meter] [TablesOk] [MotorOK] [PulseOk] [ProgramOk] [PayloadOk] [Pitch]

lemma paid_trip
    (hp : Ev (p ∈ pages (dest i))) (clip : Ev (clipped i g)) (coupon : CouponsOk i g)
    (hx : InCh x) (hc : NearTime c (x 0)) (started : Ev (start i - 3 ≤ x 0))
    (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q) (lo : Ev (b ≤ q))
    (stack : ∃ r : Hy ℝ, Band s (origin i) (x 0) r ∧ Std YY r ∧ Ev (b ≤ r))
    (χ : Hy (ℝ → ℝ)) (cheap : ∀ t : Hy ℝ, Jet 2 0 0 χ t)
    (open_ : Ev (3*b ≤ q) → ∀ t : Hy ℝ, Mic 0 (x 0) t → Ev (χ t = 1)) :
    let X : Hy EndW := token (dest i)
    Resonant n (soloist s i p g v X χ) (blast i p n) x q ∧
    ‖soloist s i p g v X χ x‖ ≲[sub] hh ^ (q*S-100) := by
  have := hx.ok.fact
  intro X
  obtain ⟨r,br,sr,lr⟩ := stack
  have pair : Paired s (cal.labelStack i) := ⟨st.hs,hi.plate,st.close _ ni⟩

  have roll : Rolling s i g v X (x 0) r :=
    ⟨hi,pair,br,sr,started,st.token_tag _,clip,coupon,st.nominal _ hi,st.matchEq _ hi ni,
      st.ray.homogeneous hc br sr lr,fun t h => st.read t (ni.trans h),
      fun t h => st.ray.support (ni.trans h)⟩
  have tested := roll.finish
  let P : Hy (ℝ → Shell) := ticketWord s i p g v X χ
  have stamp : Stamp (x 0) (-31) P :=
    (((tested.stamp.carry hi hp st.hs).smul (fun _ _ => cheap _)).mono (by upar))
  obtain ⟨jay,stripe⟩ := stamp.stripe bq hx
  refine ⟨⟨jay.mono_cost (by upar [lo]),stripe.mono_cost (by upar [lo]),
    (blast_stripe st.readable hi hp pair hx bq sq).mono_cost (by upar [lo]),?_⟩,stripe.val⟩
  intro ge
  refine chain_cost (tune_switch jay (st.forecast _ hx hc)) ?_
  refine chain_cost ((st.ray.pde (P := P) hx hc bq sq lo
    (fun t m => ⟨(stamp.roll m).top,(stamp.jet t m).mono_cost (by upar)⟩)).trans
      (scaleOk.rpow_le (by upar))) ?_
  refine chain_cost ?_ ((blast_heat st.readable hi hp pair hx bq sq (fun _ => st.edit hi ni)).trans
    (scaleOk.rpow_le (by upar)))
  let W : Hy (ℝ → Shell) := weld s i g v X
  have same : Ev (P =ᶠ[𝓝 (x 0)] fun t => carry s i p (W t)) :=
    Mic.eventuallyEq fun t m => (open_ ge t m).mono fun g => by
      unfold P ticketWord
      rw [g,one_smul]
  obtain ⟨_,_,sh⟩ := tested.stamp.shallow
  refine .trans (.of_ev_eq ?_) ((bq.flashes hx hi hp tested.fee).trans
    (scaleOk.rpow_le (by upar)))
  filter_upwards [same,tested.stamp.cd,sh] with _ e d b
  rw [signal_eq,weld_congr _ _ _ e,weld_carry _ _ d b,map_sub,flash_apply,flash_apply]

end Studio
end

/-!
## Comparison field

Final assembly of Cl4. Fix a local window and take an anchor from
the low servo solution. For every writer assigned to a page we have
a solo packet made with the join. We turn it off when its pitch
drops too close to the low range.

* A writer is either silent locally or in a travel band,
  so our earlier individual-packet equation and estimates apply.
* Just as each launched signal is counted once, in the capture band
  all the writers contributing to a page are post-launch and their
  assignments sum to one. This means our solution is tied in this
  band to the low solution, with direct tape update.

Thus summing these packets in the rehearsal gives exactly the input
needed by the comparison field reduction in `Patch`.
-/

section

open Ultra Param Low Weyl SmoothBranching.Frame Ultra.Frame Cal
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Playback] [Scale]

def fade : Hy (Plate → ℝ → ℝ → ℝ) :=
  fun s T t => Real.smoothTransition ((T-t)*(rates s).κ + 2*b*Real.log hh)

variable {s : Hy Plate} {T t q : Hy ℝ}

lemma fade_lower (ok : Scale.Ok) (nz : Ev (fade s T t ≠ 0)) :
    hh ^ (-(2*b)) ≲[sub] lam s (T-t) := by
  refine .of_le (ok.pos.mono fun _ => by positivity) ?_
  filter_upwards [ok.pos,nz] with _ p n
  rw [Real.rpow_def_of_pos p, lam, Real.exp_le_exp]
  exact le_of_not_gt fun h => n (Real.smoothTransition.zero_of_nonpos (by rarith [h]))

variable [Device]

lemma fade_jet [RatesOk] (hs : AlivePlate s) (T t : Hy ℝ) : Jet 2 0 0 (fade s T) t := by
  have := hs.ok.fact
  let f : Hy (ℝ → ℝ) := fun u => (T-u)*(rates s).κ + 2*b*Real.log hh
  refine Jet.comp_centered (f := f) (g := Real.smoothTransition) (q := 0) ?_ ?_ (.const _)
  · apply Jet.zero_iff.mpr
    simpa using (Feas.jet_transition (.const 2) (f t)).mono_budget level_le_sub
  · have k : Jet 2 0 0 (fun _ => -(rates s).κ) t :=
      Jet.const (by simpa using ((lim_κ hs).mono level_le_sub).abs)
    refine ((Jet.id_sub.mul k (.const _)).mono_cost (by upar)).congr ?_
    exact .of_forall (.of_forall (by intro; unfold f; ring))

lemma floor_ge (bq : Band s T t q) (sq : Std YY q) {p : Hy ℝ} (sp : Std YY p)
    (h : hh ^ (-p) ≲[sub] lam s (T-t)) : Ev (p ≤ q) :=
  ((bq.ok.rpow_le_rpow (sp.map Neg.neg) (sq.map Neg.neg)).mp
    (h.trans bq.amp.1)).mono neg_le_neg_iff.mp

lemma floor_le (bq : Band s T t q) (sq : Std YY q) {p : Hy ℝ} (sp : Std YY p)
    (h : lam s (T-t) ≲[sub] hh ^ (-p)) : Ev (q ≤ p) :=
  ((bq.ok.rpow_le_rpow (sq.map Neg.neg) (sp.map Neg.neg)).mp
    (bq.amp.2.trans h)).mono neg_le_neg_iff.mp

lemma fade_on (bq : Band s T t q) (sq : Std YY q) (ge : Ev (3*b ≤ q)) :
    Ev (fade s T t = 1) := by
  by_contra h
  have cap : lam s (T-t) ≲[sub] Real.exp 1 * hh ^ (-(2*b)) := by
    refine .of_le (.of_forall (Real.exp_pos _).le) ?_
    filter_upwards [bq.ok.pos, ev_not.mpr h] with _ p n
    rw [Real.rpow_def_of_pos p, ← Real.exp_add, lam, Real.exp_le_exp]
    exact le_of_not_gt fun l => n (Real.smoothTransition.one_of_one_le (by rarith [l]))
  have low : Ev (q ≤ 2*b) := floor_le bq sq (by upar) (by ugrow [cap])
  exact ev_const.mp (by upar [low,ge])

lemma lam_bound [RatesOk] (hs : AlivePlate s) {u : Hy ℝ} (e : Ev (t ≤ u)) :
    lam s (T-u) ≲[sub] lam s (T-t) :=
  .of_le (.of_forall (Real.exp_pos _).le) (by
    filter_upwards [RatesOk.valid hs,e] with _ v e
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (sub_le_sub_left e _) v.κ_pos.le))

/-- Emission or echo active on the punctured window of a writer? -/
def OnLeg (s : Hy Plate) (i p : Hy ℤ) (t : Hy ℝ) : Prop :=
  Ev (start i - 2.5 ≤ t) ∧
    ∃ q : Hy ℝ, Std YY q ∧ Band s (cal.time p) t q ∧
      Ev (2*b ≤ q ∧ q ≤ 1 - 0.97*δ)

section

variable [FlightOk] {i p : Hy ℤ} (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))

include hi hp

lemma stack_cost [DatesOk] (bq : Band s (cal.time p) t q) (sq : Std YY q)
    (price : Ev (2*b ≤ q ∧ q ≤ 1 - 0.97*δ)) :
    ∃ r : Hy ℝ, Band s (origin i) t r ∧ Std YY r ∧ Ev (b ≤ r) := by
  have d : Ev (|origin i - cal.time p| ≤ 3*stackSpan) :=
    (small_shift hi hp).mono fun h => by rwa [abs_sub_comm]
  obtain ⟨g,sg,pg,ag⟩ := (FlightOk.at_plate bq.alive).short d
  change Ev (_ ∧ _) at pg
  refine ⟨g+q,⟨bq.alive,?_,?_⟩,sg.map₂ sq _,by upar [price,pg]⟩
  · change Ev (_ ∧ _)
    upar [price,pg]
  · have l : Ev (Real.exp ((origin i - cal.time p) * (rates s).κ) *
        lam s (cal.time p - t) = lam s (origin i - t)) :=
      .of_forall (by intro; simp [lam,← Real.exp_add,← add_mul])
    simp only [neg_add]
    have r : Ev (hh ^ (-g + -q) = hh ^ (-g) * hh ^ (-q)) :=
      bq.ok.pos.mono fun e => Real.rpow_add e ..
    ugrow [l,r,bq.amp,ag]

lemma launch_pitch (hs : AlivePlate s) {u : Hy ℝ} (ht : Ev (t ∈ shortBand i))
    (within : Lim (u - t)) :
    ∃ q : Hy ℝ, Std YY q ∧ Band s (cal.time p) u q ∧
      Ev (1 - 1.03*δ ≤ q ∧ q ≤ 1 - 0.97*δ) := by
  obtain ⟨q,sq,price,g⟩ := (FlightOk.at_plate hs).page hi p hp t ht
  change Ev (_ ∧ _) at price
  exact ⟨q,sq,Band.roll ⟨hs,show Ev (_ ∧ _) by upar [price],g⟩ within,price⟩

lemma finished [DatesOk] [RatesOk] (bq : Band s (cal.time p) t q)
    (sq : Std YY q) (cold : Ev (q ≤ 4*b)) :
    Ev (stop i < t) := by
  have at_stop : Ev (stop i ∈ shortBand i) :=
    (write_order hi).mono fun h => ⟨(sub_le_self _ (by positivity)).trans h,
      le_add_of_nonneg_right (by positivity)⟩
  obtain ⟨r,sr,br,price⟩ := launch_pitch hi hp bq.alive (u := stop i) at_stop (by
    simp only [sub_self]; exact .zero)
  by_contra h
  have early := (ev_not.mpr h).mono le_of_not_gt
  have := floor_ge bq sq sr (br.amp.2.trans (lam_bound bq.alive early))
  exact h (by upar [price,this,cold])

omit hi hp [FlightOk] [Device] [Playback] in
lemma wiggle {u : Hy ℝ} (m : Mic 0 t u) : Ev (u ≤ t + 0.5) := by
  have small : Ev (|‖u-t‖| < |(0.5:ℝ)|) := by ugrow [m.tiny]
  simp only [Real.norm_eq_abs, abs_abs, abs_of_pos (show (0:ℝ) < 0.5 by norm_num)] at small
  upar [small.mono fun h => (abs_lt.mp h).2]

lemma launch_active (hs : AlivePlate s) {u : Hy ℝ} (m : Mic 0 t u)
    (started : Ev (start i ≤ u)) (around : Lim (u - start i)) :
    OnLeg s i p t := by
  obtain ⟨q,sq,bq,price⟩ := launch_pitch hi hp hs (start_short i) around
  exact ⟨by upar [started,wiggle m], q,sq,bq.roll m.symm.lim,by upar [price]⟩

lemma message_active [RatesOk] (hs : AlivePlate s) {u : Hy ℝ} (m : Mic 0 t u)
    (started : Ev (start i - 2 ≤ u)) (nz : Ev (fade s (cal.time p) u ≠ 0)) :
    OnLeg s i p t := by
  have low := fade_lower hs.ok nz
  obtain ⟨r,sr,br,price⟩ := launch_pitch hi hp hs (u := start i - 2) (start_short i)
    (by simp only [show ∀ a : ℝ, a - 2 - a = -2 by intro; ring]; exact .const _)
  have one : 1 ≲[sub] lam s (cal.time p - u) := by
    simpa using (hs.ok.rpow_le (a := 0) (by upar)).trans low
  obtain ⟨q,sq,bq,z⟩ := band_of_window hs sr br.le one
    ((lam_bound hs started).trans br.amp.1)
  have lo := floor_ge bq sq (by upar) low
  exact ⟨by upar [started,wiggle m], q,sq,bq.roll m.symm.lim,by upar [lo,price,z]⟩

end

omit [Playback] [Scale] in
lemma looking [UIdx] {k p : ℤ} (hk : k ∈ hosts p) :
    p ∈ pages (dest (src k)) := by simpa using hosts_mem.mp hk

variable [Motor]

/-- Part of an updated page assigned to a given destination. -/
def fraction : Hy (Plate → (ℤ → EndW) → ℤ → ℤ → EndW) :=
  fun s token k p =>
    (1 + (rates s).move (cal.time p - edge k) (token k)) * assign s k p

section
omit [Scale]
variable [UIdx] (s : Plate) (token : ℤ → EndW) (p : ℤ)

omit [Motor] in
lemma permyriad : ∑ k ∈ hosts p, fraction s token k p = 1 + Direct s token p := by
  have sub : hosts p ⊆ trio p := Finset.filter_subset ..
  rw [Finset.sum_subset sub]
  · simp only [fraction, WOp.add_mul, WOp.one_mul, Finset.sum_add_distrib, sum_assign, Direct]
  · intro k _ h
    rw [hosts_mem] at h
    rw [fraction,assign_zero _ h, WOp.mul_zero]

lemma fraction_received (i : ℤ) (v : Low.Pair) (t : ℝ) :
    carry s i p (head s (origin i) v t * (1 + token (dest i))) =
      head s (cal.time p) v t * fraction s token (dest i) p := by
  rw [carry_apply,Rates.moveIn_mul,map_add,Rates.move_one, WOp.mul_assoc,fraction]
  unfold head cam
  rw [← Rates.moveIn_add, sub_add_sub_cancel]
  rfl

end

variable [RedRead] [Low.Program]

/-- Rehearsal by a given writer, for a given page. -/
def sing :
    Hy (Plate → (ℤ → EndW) → Low.Pair → ℤ → Coupons → ℤ → Fld) :=
  fun s token v i g p =>
    soloist s i p g v (token (dest i)) (fade s (cal.time p))

variable [FlightOk] [RatesOk]
  {i p : Hy ℤ} {x : Hy (V 4)} {v : Hy Low.Pair}
  {g : Hy Coupons} {token : Hy (ℤ → EndW)}

lemma capture [DatesOk] (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))
    (clip : Ev (clipped i g))
    (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q) (range : Ev (3*b ≤ q ∧ q ≤ 4*b)) :
    Ev (sing s token v i g p x = lamp s (cal.time p) (film s) x
      (head s (cal.time p) v (x 0) * fraction s token (dest i) p)) := by
  have after := finished hi hp bq sq (range.mono And.right)
  filter_upwards [clip,fade_on bq sq (range.mono And.left),after,write_order hi] with _ h f e j
  rw [sing,soloist,packet_eq,ticketWord,f,one_smul,weld_after h _ _ _ e j,fraction_received]

lemma hushed (hs : AlivePlate s) (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))
    (clip : Ev (clipped i g)) (no : ¬ OnLeg s i p (x 0))
    {y : Hy (V 4)} (m : Mic 0 x y) :
    Ev (sing s token v i g p y = 0) := by
  by_contra h
  refine no (message_active hi hp hs m.time ?_ ?_)
  · filter_upwards [clip,ev_not.mpr h] with _ c h
    exact le_of_not_gt fun e => h (by
      rw [sing,soloist,packet_eq,ticketWord,weld_before c _ _ _ e,map_zero,smul_zero,map_zero])
  · exact (ev_not.mpr h).mono fun h z => h (by
      rw [sing,soloist,packet_eq,ticketWord,z,zero_smul,map_zero])

variable [Pulse] [Drum]

/-- Individual-writer bill, including rough value tests needed for the ray. -/
structure SingleBill (s : Hy Plate) (p : Hy ℤ) (x : Hy (V 4)) (n f g : Hy Fld) : Prop where
  echo : Echo n f g x
  quiet : lam s (cal.time p - x 0) ≺[sub] 1 → Ev (f x = 0)
  high : Ev (hh ^ (-(4*b)) ≤ lam s (cal.time p - x 0)) → ‖f x‖ ≲[sub] hh ^ seam
  page {q : Hy ℝ} : Band s (cal.time p) (x 0) q → Std YY q → Stripe f x q 0

variable [DeviceOK] [DrumOK] [CbLow] [FocusTheory] [Handler]

section
omit [FlightOk] [RatesOk] [Pulse] [Motor] [RedRead] [Low.Program]
variable {n f z : Hy Fld} (hn : ValidN n) (hx : InCh x)
include hn hx

lemma muted_bill (off : ∀ y : Hy (V 4), Mic 0 x y → Ev (f y = 0))
    (quiet : ∀ y : Hy (V 4), Mic 0 x y → Ev (z y = 0)) :
    SingleBill s p x n f z := by
  have := hx.ok.fact
  refine ⟨?_,fun _ => off x (.refl _),fun _ => ?_,fun _ _ => Stripe.hush (Mic.eventuallyEq off)⟩
  · exact Echo.of_resonant hn hx (.const 0) (by upar) fun y m =>
      .silent (Mic.eventuallyEq fun t e => off t (m.trans e))
        (Mic.eventuallyEq fun t e => quiet t (m.trans e))
  · exact .trans (.of_ev_eq ((off x (.refl _)).mono fun h => by rw [h,norm_zero])) .zero

lemma singing_bill (bq : Band s (cal.time p) (x 0) q) (sq : Std YY q) (lt : Ev (q < 1))
    (h : ∀ y : Hy (V 4), Mic 0 x y →
      Resonant n f z y q ∧ ‖f y‖ ≲[sub] hh ^ (q*S-100)) :
    SingleBill s p x n f z where
  echo := Echo.of_resonant hn hx sq (bq.nn.and lt) fun y m => (h y m).1
  quiet tiny := False.elim (tiny (by
    simpa using (bq.ok.rpow_le (a := 0) (by upar [bq.nn])).trans bq.amp.2))
  high hot := by
    have qge : Ev (4*b ≤ q) := floor_ge bq sq (by upar)
      (.of_le (bq.ok.pos.mono fun _ => by positivity) hot)
    exact (h x (.refl _)).2.trans (bq.ok.rpow_le (by unfold seam; upar [qge]))
  page br sr := by
    have := hx.ok.fact
    have eq := exponent_unique bq.ok sq sr bq.amp br.amp
    have old := (h x (.refl _)).1.page
    exact ⟨old.cont,old.space.mono (by upar [eq]) (by upar)⟩

end

def choir : Hy (Plate → (ℤ → EndW) → Low.Pair → (ℤ → Coupons) → ℤ → Fld) :=
  fun s token v g p x => ∑ k ∈ hosts p, sing s token v (src k) (g (src k)) p x

variable [Tables] [DatesOk] [FilmOk] [RedOK] [Meter] [TablesOk] [MotorOK]
  [PulseOk] [ProgramOk] [PayloadOk] [Pitch]

namespace Studio

variable {c : Hy ℝ} {bk : Hy Book} {u n : Hy Fld} {wave : Hy Operator}
  (st : Studio c s bk token v u n wave)

include st

lemma per_writer (hi : AliveStack i) (hp : Ev (p ∈ pages (dest i)))
    (clip : Ev (clipped i g)) (coupon : CouponsOk i g)
    (hx : InCh x) (hc : NearTime c (x 0)) :
    SingleBill s p x n (sing s token v i g p) (blast i p n) := by
  by_cases active : OnLeg s i p (x 0)
  · obtain ⟨started,q,sq,bq,price⟩ := active
    refine singing_bill st.valid hx bq sq (by upar [price]) fun y m => ?_
    have near := hc.trans ((bq.near sq).trans (host_start hi hp).symm)
    have by' := bq.roll m.time.lim
    exact st.paid_trip hi near hp clip coupon (hx.mic m) (hc.trans (.of_mic hx.ok m.time))
      (by upar [started,wiggle m.symm.time]) by' sq (by upar [price]) (stack_cost hi hp by' sq price)
      _ (fade_jet st.hs _) (fun ge _ e => fade_on (by'.roll e.lim) sq ge)
  · refine muted_bill st.valid hx (fun _ m => hushed st.hs hi hp clip active m) ?_
    intro y m
    by_contra nz
    obtain ⟨_,around,started⟩ := blast_pin hi st.readable (ev_not.mpr nz)
    exact active (launch_active hi hp st.hs m.time started around)

lemma rehearse [Joined] : ∃ f : Hy (ℤ → Fld), Rehearsal c s bk v n f := by
  obtain ⟨g,clip,coupon⟩ := Joined.existsCoupons
  refine ⟨choir s token v g,fun p alive x hx hc => ?_⟩
  have := hx.ok.fact
  let f : Hy (ℤ → Fld) := fun k => sing s token v (src k) (g (src k)) p
  have per (k : Hy ℤ) (hk : Ev (k ∈ hosts p)) :=
    st.per_writer (host_alive alive hk) (hk.mono looking)
      (clip.mono fun c => c _) (coupon _ (host_alive alive hk)) hx hc
  have echo := Echo.sum hx.ok (hosts_card p) f (fun k => blast (src k) p n)
    (fun k hk => (per k hk).echo)
  refine ⟨echo, (echo.jets x (.refl _)).cd.mono ContDiffAt.continuousAt, ?_,?_,
    fun br sr _ => Stripe.sum (hosts_card p) (fun k hk => (per k hk).page br sr),?_⟩
  · intro tiny
    have mute : Ev (∀ k ∈ hosts p, f k x = 0) :=
      ev_forall.mpr fun k => ev_imp.mpr fun hk => (per k hk).quiet tiny
    exact mute.mono fun h => Finset.sum_eq_zero h
  · intro hot
    unfold choir
    exact .norm_sum_of_card (hosts_card p) fun k hk => (per k hk).high hot
  · intro q bq sq price
    have combined : Ev (∀ k ∈ hosts p, f k x = lamp s (cal.time p) (film s) x
        (head s (cal.time p) v (x 0) * fraction s token k p)) := by
      refine ev_forall.mpr fun k => ev_imp.mpr fun hk => ?_
      simpa using capture (v := v) (token := token) (host_alive alive hk)
        (hk.mono looking) (clip.mono fun c => c _) bq sq price
    filter_upwards [combined,st.direct] with _ pk d
    change ∑ k ∈ hosts p, f k x = _
    rw [Finset.sum_congr rfl pk, ← map_sum, ← WOp.mul_sum, permyriad, d, WOp.mul_add, WOp.mul_one]

end Studio

open Stab

omit [Scale] in
public theorem replayed [Joined] [Servo] [Cal.Program] [Annual] [Bench] [Stock] [Scope]
    [DrumClean] [DrumForecast] [Soft] [Toast] [AnchorOk] [Ray] [Sent] :
    Replayed where
  replay force alive := conduct alive force (fun st => st.rehearse)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Bridge.replayed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge
