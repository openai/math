module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Album
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.InkExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecTransport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Wick contractions in the execution calculus

Componentwise access to arrays on a growing (work-dependent) dimension.
The contraction depth need only be standard at the precision level.

* Computing mixed partials on such an array, using local induction.
* Summing over strings of pairs of indices.
* Thus execution of Wick terms.
Here we also finish the execution proof for the long bridge formulas:

* `wound`, `mosaic`: products at nearby points, needed for derivative
  sampling. `Ware`: long matrix products.
* `Day.View`: raw prediction; also plate (Wick recipe).
* `Day.Input`: at a mark and for requested jets.
* `Album`: in the calendar situation (also obtaining some of the
  numerical parameters). Thus InkExec and PigmentExec.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.LocalTactic Ultra.UPar
open Ultra Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Normed
  FastInstances.Elementwise
sb_fix_matrix

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
open SmoothBranching.Extensions
variable {ι : Hy Type} [∀ [UIdx], Fintype ι]

/-- Jet bounds with moving domain. -/
structure ArrayAt (b : Budget) (k : Hy ℕ) (f : Family ((ι → ℝ) → F))
    (y : Family (ι → ℝ)) : Prop where
  cd : Ev (ContDiffAt ℝ k f y)
  bound : jnorm k f y ≲[b] 1

variable {b : Budget} {k d : Hy ℕ} {f : Family ((ι → ℝ) → F)}
variable {y : Family (ι → ℝ)}

lemma ArrayAt.from_zero (h : ArrayJet b k 1 (fun t => f (y+t))) : ArrayAt b k f y where
  cd := h.cd.mono fun j => by
    simpa using (show ContDiffAt ℝ k (fun x => f (y+x)) (-y+y) by simpa).fun_comp y
      (contDiffAt_const.add contDiffAt_id)
  bound := by simpa only [jnorm_comp_add_left, add_zero] using h.bound

variable [∀ [UIdx], DecidableEq ι]

lemma ArrayAt.pds (h : ArrayAt b k f y) (l : Family (List ι)) (e : Ev (d+l.length ≤ k)) :
    ArrayAt b d (pds l f) y where
  cd := filter_all _ => (¡h.cd).pds l (by exact_mod_cast (¡e))
  bound := (Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
    (filter_all _ => (jnorm_pds ((¡h.cd).of_le (by exact_mod_cast (¡e)))).trans
      (jnorm_mono ¡e))).trans h.bound

lemma ArrayAt.line {i : Family ι} {t : Hy ℝ}
    (h : ArrayAt b k f (y + Pi.single i t)) :
    JetAt b k 1 (fun s => f (y + Pi.single i s)) t := by
  apply JetAt.of_bound h.bound
  filter_upwards [h.cd] with _ j
  let L := ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i
  have g : ContDiffAt ℝ k (fun x => f (y+x)) (L t) := j.comp _ (contDiffAt_const.add contDiffAt_id)
  refine ⟨g.comp _ L.contDiff.contDiffAt, (jnorm_comp_clm L g).trans ?_⟩
  have e : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by simp [L, Pi.norm_single]
  rw [max_eq_left e, one_pow, one_mul, jnorm_comp_add_left]; exact le_rfl

end

namespace Shuttle

variable {ι : Var Type} [∀ [p : UIdx] [Query p], Fintype ι]
variable {P : Plan} {w : Work} {J : Slice (Listing ι)}

def Tiny (P : Plan) (w : Work) (x : Slice (ι → ℝ)) : Prop :=
  ∀ [Point], Active w → ‖x‖ ≺[Budget.level P.stage] 1

def Known (P : Model) (w : Work) (J : Slice (Listing ι)) (l : Slice (List ι)) : Prop :=
  ∀ (j : Hy ℕ) (i : Slice ι), Here w (l[j]? = some i) → Runs P w (J.rank i)

variable [∀ [p : UIdx] [Query p], DecidableEq ι]

omit [∀ [p : UIdx] [Query p], Fintype ι] in
lemma shift {i : Slice ι} {y : Slice (ι → ℝ)}
    (c : VecAccess P w J y) (r : Runs P w (J.rank i)) {t : Var ℝ} (e : Comp P w t) :
    VecAccess P w J (y + Pi.single i t) := by
  intro _ s j q
  refine (c s j q).add (Comp.branch (Flag.of_rank_eq q (r.mono s)) ?_ ?_)
  · exact (e.mono ((Ref.cut _).trans s)).congr ((here_cut _).map fun h => by simp [h])
  · exact Comp.zero.congr ((here_cut _).map fun h => by simp [Pi.single_eq_of_ne h])

lemma tiny_shift {ι : Hy Type} [∀ [UIdx], Fintype ι] [∀ [UIdx], DecidableEq ι]
    {i : Family ι} {y : Family (ι → ℝ)}
    (s : ‖y‖ ≺[Budget.level P.stage] 1) {t : Hy ℝ} (e : t ≺[Budget.level P.stage] 1) :
    ‖y + Pi.single i t‖ ≺[Budget.level P.stage] 1 := by
  have a : |t| ≺[Budget.level P.stage] 1 := by ugrow [e]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro; simpa [Pi.norm_single] using norm_add_le y (Pi.single i t)))).trans_strict (s.add a)

variable [Coords F] [CoordSpace F]

lemma pd_exec {i : Slice ι} (r : Runs P w (J.rank i)) (g : Slice ((ι → ℝ) → F))
    (jet : ∀ [Point], Active w → ∀ y : Family (ι → ℝ), ‖y‖ ≺[Budget.level P.stage] 1 →
      ArrayAt P.poly 2 g y)
    (sample : ∀ y : Slice (ι → ℝ), VecAccess P w J y → Tiny P w y → Comp P w (g y))
    (y : Slice (ι → ℝ)) (c : VecAccess P w J y) (s : Tiny P w y) :
    Comp P w (pd i g y) := by
  have d : Here w (DifferentiableAt ℝ g (y + Pi.single i 0)) := by
    simp only [Pi.single_zero, add_zero]
    exact .of fun a => (jet a y (s a)).cd.mono fun j => j.differentiableAt (by decide)
  refine (Comp.deriv (x:=0) (fun t => g (y + Pi.single i t)) ?_ ?_).congr (d.map fun d => ?_)
  · intro _ a t e
    simp only [zero_add]
    exact (jet a _ (tiny_shift (P:=P) (s a) e)).line
  · intro t e h
    simp only [zero_add]
    exact sample _ (shift c r e) (fun a => tiny_shift (P:=P) (s a) (h a))
  · simpa [Function.comp_def, pd] using (d.hasFDerivAt.comp_hasDerivAt _
      (((ContinuousLinearMap.single ℝ
      (fun _ => ℝ) i).hasDerivAt).const_add y)).deriv

variable [∀ [p : UIdx] [Query p], Nonempty ι]

lemma pds_exec (g : Slice ((ι → ℝ) → F)) (d : Hy ℕ)
    (jet : ∀ [Point], Active w → ∀ y : Family (ι → ℝ), ‖y‖ ≺[Budget.level P.stage] 1 →
      ArrayAt P.poly d g y)
    (sample : ∀ y : Slice (ι → ℝ), VecAccess P w J y → Tiny P w y → Comp P w (g y)) :
    ∀ k : Hy ℕ, Std P.k k → Ev (k < d) →
      ∀ l : Slice (List ι), Known P w J l → Here w (l.length = k) →
      ∀ y : Slice (ι → ℝ), VecAccess P w J y → Tiny P w y → Comp P w (pds l g y) := by
  refine Local.induction (P:=fun k => Ev (k < d) →
      ∀ l : Slice (List ι), Known P w J l → Here w (l.length = k) →
      ∀ y : Slice (ι → ℝ), VecAccess P w J y → Tiny P w y → Comp P w (pds l g y)) ?_ ?_ ?_
  · unfold Known VecAccess Tiny
    show_local
    all_goals exact P.early.le
  · intro _ l _ e y c s
    exact (sample y c s).congr (e.map fun e => by rw [List.length_eq_zero_iff.mp e, pds_nil])
  intro k _ ih t l a e y c s
  let i : Slice ι := l.headD (Classical.ofNonempty)
  have g' : Here w (l = i :: l.tail) := e.map fun e => by
    unfold i
    dsimp only at *
    generalize l = z at *
    cases z
    · simp at e
    · rfl
  have r := a 0 i (g'.map fun h => by dsimp only; rw [h]; rfl)
  have b : Here w (l.tail.length = k) := e.map fun e => by simp [e]
  have al : Known P w J l.tail := fun j u h => a (j+1) u (by simpa using h)
  refine (pd_exec r _ (fun h y e => (jet h y e).pds _ ?_)
    (ih (t.mono fun h => lt_trans (Nat.lt_succ_self k) h) _ al b) y c s).congr
      (g'.map fun h => (congrArg (fun v => pds v g y) h).symm)
  filter_upwards [t, b.ev h]; omega

end Shuttle

namespace Shuttle
open SP

def string {ι : Type} (J : Listing ι) (n : ℕ) : Listing (Fin n → ι) :=
  ⟨J.n ^ n, (Equiv.arrowCongr (.refl _) J.enum).trans finFunctionFinEquiv⟩

def digit {ι : Type} [Nonempty ι] {n : ℕ} (v : Fin n → ι) (k : ℕ) : ι :=
  if h : k < n then v ⟨k, h⟩ else Classical.ofNonempty

lemma digit_rank {ι : Type} [Nonempty ι] {n : ℕ}
    (J : Listing ι) (v : Fin n → ι) (k : ℕ) (h : k < n) :
    J.rank (digit v k) = ((string J n).rank v / J.n ^ min k n) % J.n := by
  rw [digit, dite_eq_left h, min_eq_left h.le]
  exact congrArg (fun f => (f ⟨k, h⟩ : Fin J.n).val)
    (finFunctionFinEquiv.symm_apply_apply (fun i => J.enum (v i))).symm

variable {ι : Var Type} {P : Plan} {w : Work} {J : Slice (Listing ι)} {n : Hy ℕ}

lemma size (c : Comp P w (E:=ℝ) J.n) (s : Std P.k n) : Comp P w (E:=ℝ) (string J n).n := by
  simpa [string] using c.pow_std s

variable [∀ [p : UIdx] [Query p], Nonempty ι]

lemma read (c : Comp P w (E:=ℝ) J.n) (s : Std P.k n) {v : Slice (Fin n → ι)}
    (r : Runs P w ((string J n).rank v)) (k : Hy ℕ) (e : Here w (k < n)) :
    Runs P w (J.rank (digit v k)) := by
  have cnt := size c (s.of_le (.of_forall (min_le_right k n)))
  exact ((r.div cnt.safe.run).mod c.safe.run).congr (e.map fun e => (digit_rank _ _ _ e).symm)

variable {v : Slice (Fin n → ι × ι)}

lemma known (c : Comp P w (E:=ℝ) J.n) (s : Std P.k n)
    (r : Runs P w ((string (J.prod J) n).rank v)) : Known P w J (slots v) := by
  have g := read (J:=J.prod J) (c.nat_mul c) s r
  intro k i h
  rcases ev_or.mp (.of_forall (lt_or_ge k n)) with l|l
  · refine ((g k (.of fun _ => l)).fst_rank c.safe.run).congr ?_
    exact here_all congrArg J.rank (by simpa [slots, List.getElem?_append, digit, ¡l] using (¿h))
  · have e : Here w (k-n < n) := here_all by
      obtain ⟨t, _⟩ := List.getElem?_eq_some_iff.mp (¿h)
      rw [length_slots] at t
      have q := (¡l)
      omega
    refine ((g _ e).snd_rank c.safe.run).congr ?_
    exact here_all congrArg J.rank
      (by simpa [slots, List.getElem?_append, digit, (¡l).not_gt, ¿e] using (¿h))

lemma range_prod (s : Std P.k n) (f : Var (ℕ → ℂ))
    (h : ∀ i : Hy ℕ, Ev (i < n) → Comp P w (f i)) :
    Comp P w (∏ i ∈ Finset.range n, f i) := by
  refine Local.induction (P:=fun k => Ev (k ≤ n) → Comp P w (∏ i ∈ Finset.range k, f i))
    ?_ ?_ ?_ n s (.of_forall le_rfl)
  · show_local
  · intro; simpa using Comp.one_complex
  · intro k _ ih e
    simpa only [Finset.prod_range_succ] using
      (ih (e.mono Nat.le_of_succ_le)).mul_complex (h k e)

variable {M : Slice (Matrix ι ι ℝ)} {K : Var ℝ}

lemma coeff (c : Comp P w (E:=ℝ) J.n) (s : Std P.k n)
    (r : Runs P w ((string (J.prod J) n).rank v))
    (m : MatAccess P w J M) (t : Comp P w (Complex.I / (2*(K:ℂ)))) :
    Comp P w (SP.coeff M K v) := by
  let f : Var (ℕ → ℂ) := fun i => Complex.I / (2*K) * M (digit v i).1 (digit v i).2
  have a := range_prod s f (fun i e =>
    have g := read (J:=J.prod J) (c.nat_mul c) s r i (.of fun _ => e)
    t.mul_complex (m .rfl _ _ (g.fst_rank c.safe.run) (g.snd_rank c.safe.run)).ofReal)
  refine Comp.div_complex (a.congr (here_all by
    dsimp only
    rw [← Fin.prod_univ_eq_prod_range]
    simp [f, digit])) ?_ ?_
  · simpa using (Comp.nat_std (P:=P) (W:=w) ((s.map Nat.factorial).mono P.early.le)).ofReal
  · intro _ _
    simp only [Complex.norm_natCast]
    exact .of_le (.of_forall zero_le_one) (.of_forall (by intro; exact_mod_cast n.factorial_pos))

variable [∀ [p : UIdx] [Query p], Fintype ι] [∀ [p : UIdx] [Query p], DecidableEq ι]

lemma wick (c : Comp P w (E:=ℝ) J.n) (s : Std P.k n)
    (m : MatAccess P w J M) (t : Comp P w K) (sep : ∀ [Point], Active w → 1 ≲[P.poly] K)
    (g : Slice ((ι → ℝ) → Proc)) (d : Hy ℕ) (e : Ev (2*n < d))
    (jet : ∀ [Point], Active w → ∀ y : Family (ι → ℝ), ‖y‖ ≺[Budget.level P.stage] 1 →
      ArrayAt P.poly d g y)
    (sample : ∀ ⦃u⦄, u ⊒[P] w → ∀ y : Slice (ι → ℝ), VecAccess P u J y →
      Tiny P u y → Comp P u (g y)) :
    Comp P w (wick M K n g) := by
  have a := Comp.I.div_complex (Comp.ofNat_complex (n:=2) |>.mul_complex t.ofReal)
    (fun b => by norm_num; ugrow [sep b])
  refine VecAccess.sum ?_ (size (J:=J.prod J) (c.nat_mul c) s)
  intro u h v r
  exact dye (coeff (c.mono h) s r (m.mono h) (a.mono h))
    (pds_exec g d (fun b => jet (b.up h)) (sample h) _ (s.map (2*·)) e _
      (known (c.mono h) s r) (.of_all (length_slots _)) _ (fun _ _ _ _ => Comp.zero)
      (fun _ => by simp; ugrow []))

omit [∀ [p : UIdx] [Query p], Nonempty ι] [∀ [p : UIdx] [Query p], Fintype ι] in
lemma unit : MatAccess P w J (E:=ℂ) 1 := by
  intro _ _ i j ri rj
  exact Comp.branch (Flag.of_rank_eq ri rj)
    (Comp.one_complex.congr ((here_cut _).map fun h => by
        dsimp only at *
        rw [h, Matrix.one_apply_eq]))
    (Comp.zero.congr ((here_cut _).map fun h => by simp [h]))

omit [∀ [p : UIdx] [Query p], Nonempty ι] [∀ [p : UIdx] [Query p], Fintype ι] in
lemma segment (m : MatAccess P w J M) {x : Var ℝ} (t : Comp P w x) :
    MatAccess P w J (res M x) := by
  intro _ h i j a b
  have r := (t.mono h).ofReal
  exact ((Comp.one_complex.sub r).mul_complex (unit .rfl i j a b)).add
    ((Comp.I.neg.mul_complex r).mul_complex (m h i j a b).ofReal)

lemma logFre (m : MatAccess P w J M) (c : Comp P w (E:=ℝ) J.n)
    (size : Here w (J.n ≤ P.base ^ 5))
    (safe : ∀ [Point], Active w → Safe P.poly M) :
    Comp P w (logFre M) := by
  refine (Comp.zero.intervalIntegral_jet Comp.one (slope M) ?_ ?_).neg.div_complex
    Comp.ofNat_complex (fun _ => by norm_num; ugrow [])
  · intro _ a x e
    simp only [Set.uIcc_of_le zero_le_one] at e
    exact Safe.slope_jet (A:=fun _ => M) (.const _) (safe a)
      (fun i j => .const ((safe a).val i j))
      (.id (.of_le (.of_forall (norm_nonneg _))
        (e.mono fun e => by rw [Real.norm_of_nonneg e.1]; exact e.2))) (e.mono (·.2))
  · intro v h x t e
    simp only [Set.uIcc_of_le zero_le_one] at e
    have d := c.mono h
    have b := m.mono h
    have g [Point] (a : Active v) := safe (a.up h)
    have t' := e.map (·.2)
    have u := (segment b t).inv d (size.mono h)
      (.of fun a => ((g a).res_det (t'.ev a)).mono fun ne =>
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne))
      (fun a => ((g a).res_inv (t'.ev a)).norm)
    have deriv : MatAccess P v J (res M 1 - 1) := fun _ r i j p q =>
      (segment b Comp.one r i j p q).sub (unit .rfl i j p q)
    exact (u.mul deriv d).trace d

end Shuttle
open Micro Param

section
variable [Scale] {n : Hy ℕ} {y : Family (Y n)}

lemma focus_cost (c : ‖y‖ ≲[sub] 1) (i : Hy ℕ) : Cost 0 (focusP i y) := by
  apply Cost.of_one
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (focusP_le ..))).trans c

namespace Roll.Lens

variable [Fact Scale.Ok] {D : Family (Roll n)} {z : Hy W} (h : Lens False D z)
variable (b : Reel.Balanced D.reel z) (c : ‖y‖ ≲[sub] 1)
include h b c

lemma wound : Held n (fun i => D.reel.tile z i (focusP i y)) :=
  b.held.transfer b.length
    (scaleOk.strict_rpow (.const _) (.of_forall (by intro; norm_num [fee, b0])))
    (fun i e => (h.tile_diff e (focus_cost c i)).bound)

lemma mosaic {k : Hy ℕ} (s : Std fine.lv k) :
    ArrayAt sub k (D.reel.mosaic z) y := by
  apply ArrayAt.from_zero
  refine ArrayJet.by_restriction (fun X _ _ L l => ?_)
  have t := sub_powers (s.mono fine.hi)
  have map (i : Hy ℕ) : JetAt sub k 1 (fun x => focusP i (y+L x)) 0 := by
    let R : Hy (X →L[ℝ] Patch) := (focusP i).comp L
    simp only [map_add]
    refine (JetAt.const (focus_cost c i).bound_one).add (JetAt.of_clm (L:=R)
      (.of_le (.of_forall (norm_nonneg _)) ?_) (by simp; ugrow []))
    exact l.mono fun l => R.opNorm_le_bound zero_le_one (fun x =>
      (focusP_le ..).trans ((L.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right l (norm_nonneg _))))
  refine Threaded.threaded t b.length (Threaded.of_anchor t b.length _ (h.wound b c)
    (fun i e => (map i).comp_left ?_ t) (X:=0) (by ugrow []) ?_) (fun i e => (map i).comp_left ?_ t)
  · simpa using (h.tile .sharp (e.mono Nat.lt_succ_iff.mp) (focus_cost c i)).atOne s
  · intro _ _; simp; ugrow []
  · simpa using (h.tilt .sharp (e.mono Nat.lt_succ_iff.mp) (focus_cost c i)).atOne s

end Roll.Lens
end

section
variable [Session]

structure Ware (p : Precision) (w : Work) (n : Var ℕ) (f : Var (ℕ → Proc)) : Prop where
  count : Count p w n
  held [Point] : Active w → Held n f
  peek : ∀ ⦃u⦄, u ⊒[model] w → ∀ i : Var ℕ, Bit p u n i → Comp (plan p) u (f i)

namespace Ware
variable {p : Precision} {w : Work} {n : Var ℕ} {f : Var (ℕ → Proc)} (h : Ware p w n f)
include h

lemma part {v : Work} (s : v ⊒[model] w) {l r : Var ℕ} (a : Count p v l) (b : Count p v r)
    (e : Here v (l ≤ r ∧ r ≤ n+1)) : Comp (plan p) v (strand l r f) := by
  refine ((b.nat_sub a).mat_product (fun i j => strand (l+i) (l+j) f)
    (fun j => f (l+j)) (.of_all fun i _ => strand_self ..)
    (.of_all fun j _ i e => strand_succ _ (Nat.add_le_add_left e l)) ?_ ?_).congr
      (e.map fun e => by rw [Nat.add_sub_of_le e.1, Nat.add_zero])
  · intro _ t i j a b
    exact (h.held (t.up s) _ _ (by filter_upwards [a, b, e.ev t]; omega)).mono p.sub_le
  · exact fun _ t i c d => h.peek (t.trans s) _ ⟨(a.mono t).nat_add c,
      (d.and (e.mono t)).map fun d => by omega⟩

lemma all : Comp (plan p) w (strand 0 (n+1) f) :=
  h.part .rfl (Comp.nat 0) (h.count.nat_add (Comp.nat 1)) (.of_all ⟨Nat.zero_le _, le_rfl⟩)

lemma weave {g : Var (ℕ → Proc)}
    (peek : ∀ ⦃u⦄, u ⊒[model] w → ∀ i : Var ℕ, Bit p u n i → Comp (plan p) u (g i)) :
    Comp (plan p) w (thread 0 (n+1) f g) := by
  simp only [thread, ← Finset.range_eq_Ico]
  have t := h.count.nat_add (Comp.nat 1)
  exact h.all.add (t.sum_range' _ (fun _ s i c d =>
    ((h.part s (c.nat_add (Comp.nat 1)) (t.mono s) (d.map fun e => ⟨e, le_rfl⟩)).mat_mul
      (peek s i ⟨c, d.map Nat.lt_succ_iff.mp⟩)).mat_mul
      (h.part s (Comp.nat 0) c (d.map fun e => ⟨Nat.zero_le _, e.le⟩))))

end Ware
end

section
variable {b c : Budget} {ι : Hy Type} [∀ [UIdx], Fintype ι] [∀ [UIdx], DecidableEq ι]

lemma Safe.mono {H : Family (Matrix ι ι ℝ)} (h : Safe b H) (e : b ≤ c) : Safe c H :=
  ⟨h.card.mono e, h.good, fun _ _ => (h.val ..).mono e, fun _ _ => (h.inv ..).mono e⟩

end
open Cal Stab Ch

lemma Roll.tinted_rub {n : ℕ} (D : Roll n) (a : Cast) (z : W) (j : ℕ) :
    (D.tinted a).reel.rub z j = D.reel.sheen z •
      SP.wick (D.reel.H z)⁻¹ D.reel.gain j ((D.tinted a).reel.mosaic z) := rfl

namespace Day

section
variable {n : ℕ}

lemma roll_rub [UIdx] [Built] [Bench] [Scope] [Stock] [Master] (D : Day) (m : Fld) (z : W) (j : ℕ) :
    (D.roll n m).reel.rub z j = (D.white n).reel.sheen z •
      SP.wick ((D.white n).reel.H z)⁻¹ (D.white n).reel.gain j ((D.roll n m).reel.mosaic z) := by
  rw [D.roll_eq _ m, Roll.tinted_rub]

end
variable [Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Gait] [Master] [Session]
variable {p : Precision} {w v : Work} {e : Var ℤ} {D : Var Day} {n : Var ℕ} {z : Var W}
variable {i : Var ℕ} {y : Slice (Y n)}
variable [NegAPI] [Tempo] [BuiltOK]

attribute [local instance] fact

namespace View
variable (h : View p w e D n z)
include h

lemma safe [Point] (a : Active w) : Safe (plan p).poly ((D.white n).reel.H z) :=
  (h.scene a).white.lens.safe.mono p.sub_le

lemma gain : Comp (plan p) w (D.white n).reel.gain :=
  h.K.mul (h.R.pow _)

lemma gain_sep [Point] (a : Active w) : 1 ≲[(plan p).poly] (D.white n).reel.gain := by
  have g := (h.scene a).white.lens
  have ne : Ev ((D.white n).reel.gain ≠ 0) :=
    g.K_pos.mono fun e => (mul_pos e (pow_pos (Real.rpow_pos_of_pos e _) _)).ne'
  ugrow [g.gain, p.sub_le, ne]

variable [MasterSym] [CartoonExec]

lemma invH : MatAccess (plan p) w (list n) ((D.white n).reel.H z)⁻¹ :=
  h.H.inv h.size.dim h.size.2 (.of fun a => (h.safe a).good.mono fun g =>
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr g.2))
    (fun a => (h.safe a).inv.norm)

lemma aura : Comp (plan p) w ((D.white n).reel.aura z) := by
  have r := Shuttle.logFre h.H h.size.dim h.size.2 h.safe
  have c := (h.size.1.nat_add (Comp.nat 1)).sum_range' ((D.white n).light z)
    (fun _ s i a b => Tap.light ⟨h.mono s, a, b.map Nat.lt_succ_iff.mp⟩)
  exact (r.add (h.ask.add c).ofReal).exp_complex (fun a =>
    (h.scene a).aura.1.mono (level_le_sub.trans p.sub_le))

lemma sheen : Comp (plan p) w ((D.white n).reel.sheen z) :=
  h.aura.mul_complex (tint h.fringe)

variable [AngleAPI]

lemma primary : Comp (plan p) w (D.primary n z) :=
  dye h.aura (Ware.all (f:=D.seeds n z)
    ⟨h.size.1, fun a => (h.scene a).held, fun _ s _ b => Tap.seed ⟨h.mono s, b⟩⟩)

variable {m : Var Fld}

lemma mosaic (r : ReadExec p w (cal.time e) m) (c : Access p w y)
    (s : ∀ [Point], Active w → ‖y‖ ≲[sub] 1) :
    Comp (plan p) w ((D.roll n m).reel.mosaic z y) := by
  have read {v} (t : v ⊒[model] w) (i : Var ℕ) (b : Bit p v n i) :=
    Tap.tile ⟨h.mono t, b⟩ (r.mono t) ((c.mono t).crop (h.size.1.mono t) b)
      (fun a => focus_cost (s (a.up t)) _)
  unfold Reel.mosaic
  refine Ware.weave
    (f := fun i => (D.roll n m).reel.tile z i (focusP i y))
    (g := fun i => (D.roll n m).reel.tilt z i (focusP i y))
    ⟨h.size.1, ?_, fun _ t i b => (read t i b).1⟩ (fun _ t i b => (read t i b).2)
  intro _ a
  have j := h.scene a
  exact (j.stocked (r.unit a)).lens.wound (j.balance (r.unit a)) (s a)

lemma plate (r : ReadExec p w (cal.time e) m) : Comp (plan p) w (D.plate n m z) := by
  have depth : Std ReaderLvl inkDepth := by upar
  refine Comp.sum_range_std (depth.mono (p.min.trans (plan p).early.le)) ?_
  intro j l
  have sj := depth.of_le (l.mono Nat.le_of_lt)
  have d : Std fine.lv (2*j+1) := (sj.map (fun j => 2*j+1)).mono (by decide)
  refine (dye h.sheen (Shuttle.wick h.size.dim (sj.mono p.min) h.invH h.gain h.gain_sep
    ((D.roll n m).reel.mosaic z) (2*j+1) (.of_forall (Nat.lt_succ_self _)) ?_ ?_)).congr
      (.of_all (roll_rub ..).symm)
  · intro _ a y s
    have c := h.scene a
    have t := (c.stocked (r.unit a)).lens.mosaic (c.balance (r.unit a))
      ((push_tiny p s).bound.mono level_le_sub) d
    exact ⟨t.cd, t.bound.mono p.sub_le⟩
  · exact fun _ t _ c s => (h.mono t).mosaic (r.mono t) c
      (fun a => (push_tiny p (s a)).bound.mono level_le_sub)

end View
variable [AngleAPI] [MasterSym] [CartoonExec]

lemma Input.raw (h : Input p w e D n) {x : Var Aim} (c : Comp (plan p) w x)
    (s : ∀ [Point], Active w → ‖x‖ ≺[Budget.level YY] 1) :
    Comp (plan p) w (D.raw n x) := by
  refine View.primary ⟨h, Comp.pi_fixed ?_, fun a => repackNear (s a)⟩
  intro i
  cases i
  · exact Comp.one
  · exact (sp_comp c.snd).app 0
  · exact c.fst.app _
  · exact (tx_comp (c.snd.app 0) (sp_comp (sp_comp c.snd))).app _

lemma Input.jet (h : Input p w e D n) {m : Var Fld} (r : ReadExec p w (cal.time e) m)
    (s : Hy (Multiset Arg)) (l : Ev (s.card ≤ inkDepth)) :
    Comp (plan p) w ((D.plate n m).coeff s) := by
  have c : Comp (plan p) w mark := Comp.pi_fixed (fun i => by cases i <;> first
    | exact Comp.one
    | exact Comp.zero)
  have depth := (show Std ReaderLvl inkDepth by upar).mono p.min
  refine Comp.pds_std _ ?_ ?_ (fun y cy e => View.plate
    ⟨h, c.add (Comp.zero.add cy), fun a => by simpa using push_tiny p (e a)⟩ r)
  · refine ((depth.of_le l).map (fun n => Set.range (List.ofFn (α:=Arg) (n:=n)))).of_mem_finite
      (.of_forall (Set.finite_range _)) (.of_forall ?_)
    intro
    rw [← Multiset.length_toList]
    exact ⟨_, List.ofFn_get _⟩
  intro _ a y e
  apply JetAt.comp_add_left
  have j := ((h.success a).light.mark (z:=mark+(0+y))
    (by simpa using push_tiny p e)).plate (r.unit a)
  simpa using (Jet.zero_iff.mp (j.of_le (show Ev (s.card+1 ≤ giant 1410) by upar [l]))).mono_budget
    p.sub_le

end Day

namespace Album
open Geo Deck

lemma charge_comp [Session] [Built] [BuiltOK] (p : Precision) (w : Work) (x : Hy Code.Node) :
    Comp (plan p) w (charge x) := by
  have sep [Point] {f : Hy ℝ} (h : Ev (1 ≤ f)) : 1 ≲[(plan p).poly] f :=
    .of_le (.of_forall zero_le_one) h
  have nat (n : Hy ℕ) (h : Std TicketLvl n) : Comp (plan p) w (E:=ℝ) n := Comp.nat_std h
  have i : Comp (plan p) w ι := (nat D (by upar)).inv (fun _ => sep (by upar))
  have f : Comp (plan p) w σE :=
    (Comp.one.sub (Comp.ofNat.mul i)).div (Comp.ofNat.mul (nat mE (by upar)))
      (fun _ => sep (by upar))
  have s : Comp (plan p) w Splan := (nat S (by upar)).sub Comp.decimal
  have l : Comp (plan p) w volts.a := Comp.decimal.mul s
  have r : Comp (plan p) w volts.aW :=
    (((Comp.one.sub f).mul s).sub Comp.ofNat).div Comp.ofNat (fun _ => by ugrow [])
  have g : Comp (plan p) w volts.aG :=
    ((Comp.ofNat.mul l).add Comp.ofNat).sub (Comp.ofNat.mul i)
  have n := nat layout.ampLen ((BuiltOK.std_layout.map _).mono YY_le_TicketLvl)
  have z : Ev (1 ≤ (layout.ampLen:ℝ)) := BuiltOK.valid.mono fun h => by exact_mod_cast h.amp_pos
  refine Comp.add ?_ (Comp.ofNat.mul i)
  rcases ev_or.mp (.of_forall (layout.gain_cases volts x)) with e|e
  · exact Comp.zero.congr (.of_ev (e.mono Eq.symm))
  rcases ev_or.mp e with e|e
  · exact ((g.sub l).div n (fun _ => sep z)).congr (.of_ev (e.mono Eq.symm))
  · exact ((g.sub r).div n (fun _ => sep z)).congr (.of_ev (e.mono Eq.symm))

section
variable [Session] {p : Precision} {w : Work} {o j : Var ℝ} {g f : Var Face}

lemma rebase (h : Face.Exec p w j g) (a : Here w (f = g)) (c : Comp (plan p) w (j-o)) :
    Face.Exec p w o f := by
  refine ⟨?_, h.normal.congr (a.map fun e => by rw [e]), ?_, ?_, ?_, ?_⟩
  · refine (h.center.add (tx_comp c Comp.zero)).congr (a.map fun e => ?_)
    simpa only [←tx_sub, sub_self, e] using sub_add_sub_cancel g.center (tx j 0) (tx o 0)
  · exact fun _ s _ c d => (h.phase s c d).congr ((a.mono s).map fun e => by dsimp only; rw [e])
  · exact fun _ s _ c d => (h.side s c d).congr ((a.mono s).map fun e => by dsimp only; rw [e])
  · exact fun _ s _ c d => (h.chart s c d).congr ((a.mono s).map fun e => by dsimp only; rw [e])
  · exact fun _ s _ c d => (h.shift s c d).congr ((a.mono s).map fun e => by dsimp only; rw [e])

end

private lemma sizeFits [Session] [Point] {n : Hy ℕ} (c : ↑n ≲[Budget.level YY] L) :
    Ev ((list n).n ≤ model.base ^ 5) := by
  have b : 1 ≺[sub] model.base := by
    intro d
    have g := sub_powers (.const 256) d
    apply session_ok.strict
    ugrow [g, hh_session, level_le_sub, session_ok.strict, model.huge_base.pos]
  have d : Ev (↑(6*n+4) ≤ (model.base:ℝ)^5) := by
    push_cast
    ugrow [b, c, level_le_sub, session_ok.L_sub, model.huge_base.pos]
  exact d.mono fun e => by
    rw [← card_ix] at e
    have f := Fintype.card_congr (list n).enum
    rw [f, Fintype.card_fin] at e
    exact_mod_cast e

variable [Built] [Rain] [Ruler] [Device] [Cal.Program] [Bench] [Stock] [Scope] [Colors]
  [Gait] [Master] [DeviceOK] [ColorsOK] [RulerOK] [RulerColors] [CartoonAPI]
  [BowAPI] [BuiltOK] [RulerPacked] [ColorsExec] [PeriodExec]

lemma input [Session] {p : Precision} {w : Work} {t : Var Trial} {s : Hy Span}
    (a : HasActive w) (ht : Trial.Feasible p w t)
    (slot : ∀ [Point], Active w → InkSlot t s) (i : Var ℤ) :
    Day.Input p w i (photo t s i) (depth t s) := by
  have d [Point] (u : Active w) := page (slot u) i
  have j [Point] (u : Active w) := (d u).success (n:=depth t s) (.of_forall rfl)
  have r := ht.wave s.island
  refine ⟨j, .of_all rfl, ⟨depth_comp ht s slot, .of (fun u =>
    sizeFits (depth_short (slot u)))⟩, ht, ?_, ?_, ?_, r,
    r.inv (fun u => ((j u).mod_wave p).2), fun u => (d u).K, ?_, Few.fixed _⟩
  · refine rebase (ColorsExec.socket ht.req (x:=s.src) ?_ i)
      (.of fun u => (d u).src) (by simp [Comp.zero])
    exact a.ev (.of fun u => (d u).src_ok)
  · refine rebase (ColorsExec.socket ht.req (x:=s.dst)
      (a.ev (.of fun u => (d u).dst_ok)) (i+jump t s)) (.of fun u => (d u).dst) ?_
    exact ((ht.N s.island).mul PeriodExec.period).congr (.of fun u =>
      (schedule (slot u) i).mono fun e => by
        unfold Calendar.time
        rw [← e, add_mul]; ring)
  · exact fun _ v k c e =>
      (beat_comp (ht.mono v) s i k c).congr (e.map fun e => by simp [photo, ticks, e])
  · exact (((charge_comp p w (s.node circuit)).sub Comp.one).mul
      (r.log (fun u => ((j u).mod_wave p).2))).sub
        ((Comp.ofNat.mul Comp.real_pi).log (fun _ => .of_le (.of_forall zero_le_one)
          (.of_forall (by intro; linarith only [Real.two_le_pi]))))

attribute [local instance] ink pigment
variable [NegAPI] [Tempo] [MasterSym] [AngleAPI] [CartoonExec]

lemma ink_exec : InkExec where
  jet := by
    intro _ p w t h ht slot i _ r s e
    by_cases a : HasActive w
    · exact (input a ht slot i).jet r s e
    exact Comp.zero.congr (.of fun u => (a ⟨_, u⟩).elim)

lemma pigment_exec : PigmentExec where
  raw := by
    intro _ p w t h ht slot _ c e
    by_cases a : HasActive w
    · exact (input a ht slot 0).raw c e
    exact Comp.zero.congr (.of fun u => (a ⟨_, u⟩).elim)

end Album

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Pass.Album.ink_exec SmoothBranching.CPU.Pass.Album.pigment_exec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
