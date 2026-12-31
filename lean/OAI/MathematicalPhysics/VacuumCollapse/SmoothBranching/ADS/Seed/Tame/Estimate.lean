module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame.APITame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Symbol
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepCalc

/-!
# High-order slope bound by energy

An a priori estimate on a box. Think of
a symmetric system A ∂u = f, with tame dependence of A,f
on u. Given crude bounds on u through low orders, we want
an estimate at arbitrary high order n of size T^(n-40).
The data and forcing parameters have even better estimates,
with e.g. -50 instead of -40.

Commuting through n+3 derivatives, one can bound the
commutator pointwise by T^(n-40) plus the total jet (through n+3).
This just uses induction (orders < n) and a weight submultiplication.
Then the box energy estimate closes the induction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section

open Ultra _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Matrices (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin 4 → V 4 → Pairing E

def Through (u : Hy (V 4 → E)) (x : Hy (V 4)) (k : ℕ) (M : Hy ℝ) :=
  ∀ l : Seq, l.length ≤ k → Small (pds l u x) M

/-- Local hypotheses. The tame response condition `rate` will be checked
by composition. -/
structure Point (u : Hy (V 4 → E)) (A : Hy (Matrices E))
    (T : Hy ℝ) (x : Hy (V 4)) : Prop where
  one : Ev (1 ≤ T)
  smooth : Smooth u x
  base : Through u x 40 1
  sym : Ev (∀ i v z, A i x v z = A i x z v)
  pos : Coercive (A 0 x)
  rate {n k : ℕ} {M : Hy ℝ} : 40 < n → k ≤ n+3 → T^(n-40) ≲ M →
    Rated (price T n M) k u x →
    (∀ i, Rated (price T n M) k (A i) x) ∧
    ∃ f : Hy (V 4 → E →L[ℝ] ℝ), Rated (price T n M) k f x ∧
      Ev (∀ᶠ y in 𝓝 x, ∑ i, A i y (pd i u y) = f y)

def SideData (u : Hy (V 4 → E)) (T : Hy ℝ) (x : Hy (V 4)) :=
  ∀ l : Seq, 0 ∉ l → Small (pds l u x) (T ^ (l.length-50))

def target (T : Hy ℝ) (n : ℕ) : Hy ℝ := T ^ (n-40)

structure Step (u : Hy (V 4 → E)) (A : Hy (Matrices E))
    (T : Hy ℝ) (x : Hy (V 4)) (n : ℕ) : Prop extends Point u A T x where
  big : 40 < n
  low : ∀ l : Seq, l.length < n → Small (pds l u x) (target T l.length)

variable {u : Hy (V 4 → E)} {A : Hy (Matrices E)}
  {T : Hy ℝ} {x : Hy (V 4)} {n : ℕ}

namespace Step
variable (h : Step u A T x n) {M : Hy ℝ} {k : ℕ}
include h

lemma rated (b : Through u x k M) :
    Rated (price T n M) k u x := by
  refine ⟨h.smooth, fun l hl => ?_⟩
  by_cases c : l.length < n
  · simpa only [target,price,ite_eq_left c] using h.low l c
  · simpa only [price,ite_eq_right c] using b l hl

lemma coeff (i : Fin 4) :
    Smooth (A i) x ∧ Small (A i x) 1 ∧ ∀ j, Small (pd j (A i) x) 1 := by
  have m : target T n ≲ target T n := .rfl
  have b : Through u x 1 (target T n) := fun l hl =>
    (h.low l (hl.trans_lt (lt_trans (by decide) h.big))).mono
      (pow_mono h.one (Nat.sub_le_sub_right (hl.trans ((show 1 ≤ 40 by decide).trans h.big.le)) _))
  have a := (h.rate h.big (by omega) m (h.rated b)).1 i
  refine ⟨a.smooth, ?_, fun j => ?_⟩
  · simpa [price, (lt_trans (by decide : 0 < 40) h.big)] using a.at_word [] (by decide)
  · simpa [price,pds_cons,pds_nil,(lt_trans (by decide : 1 < 40) h.big)] using a.at_word [j] (by simp)

lemma principal (m : target T n ≲ M) (hk : k ≤ n+3) (b : Through u x k M)
    (l : Seq) (hl : l.length ≤ k) :
    Small (∑ i, A i x (pd i (pds l u) x)) M := by
  obtain ⟨a,f,d,e⟩ := h.rate h.big hk m (h.rated b)
  exact (principal_estimate (price_rule h.one m h.big hk) (h.rated b) a d e l hl).mono
    (price_cap h.one m _)
lemma side (d : SideData u T x) (hk : k ≤ n+3) :
    Through u x k (target T n) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l hl
    induction c : l.count 0 using Nat.strong_induction_on generalizing l with
    | h j rec =>
      by_cases z : 0 ∈ l
      · let s := l.erase 0
        have p : l.Perm (0 :: s) := List.perm_cons_erase z
        have b : s.length < k := by rw [p.length_eq] at hl; exact hl
        have other (i : Fin 3) : Small (pd i.succ (pds s u) x) (target T n) := by
          refine rec ((i.succ :: s).count 0) ?_ (i.succ :: s) b rfl
          rw [← c, p.count_eq]
          simp [Fin.succ_ne_zero]
        have P := h.principal .rfl (b.le.trans hk) (ih _ b (b.le.trans hk)) s le_rfl
        refine h.pos.undo ((P.sub (Small.sum (s := Finset.univ) fun (i : Fin 3) _  =>
          ((h.coeff i.succ).2.1).app_one (other i))).congr ?_)
        filter_upwards [h.smooth.ev] with _ r
        rw [Fin.sum_univ_succ, pds_perm p (finite r), add_sub_cancel_right,pds_cons]
      · exact (d l z).mono (pow_mono h.one (by omega))

end Step

/-! ## Currents -/

def flux (A : Matrices E) (v : V 4 → E) (i : Fin 4) (x : V 4) := A i x (v x) (v x)

def words (k : ℕ) : Finset Seq :=
  Finset.univ.biUnion fun n : Fin (k+1) =>
    (Finset.univ : Finset (Fin n.val → Fin 4)).image List.ofFn

lemma word_mem {l : Seq} {k : ℕ} : l ∈ words k ↔ l.length ≤ k := by
  simp only [words, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  constructor
  · rintro ⟨i,f,rfl⟩; rw [List.length_ofFn]; omega
  · intro h
    exact ⟨⟨_,Nat.lt_succ_of_le h⟩,l.get,List.ofFn_get _⟩

def current (A : Matrices E) (u : V 4 → E) (B : ℝ) (k : ℕ) (i : Fin 4) (x : V 4) :=
  B^2 + ∑ l ∈ words k, flux A (pds l u) i x

section Internal

variable {u : V 4 → E} {A : Matrices E} {x : V 4}
variable (du : ContDiffAt ℝ ∞ u x) (da : ∀ i, ContDiffAt ℝ ∞ (A i) x)
include du da

lemma cd_flux (l : Seq) (i) : ContDiffAt ℝ ∞ (flux A (pds l u) i) x :=
  let d := du.pds l (m := ∞) (WithTop.coe_le_coe.mpr le_top)
  ((da i).clm_apply d).clm_apply d

lemma cd_current (B : ℝ) (k : ℕ) (i) : ContDiffAt ℝ ∞ (current A u B k i) x :=
  contDiffAt_const.add (.sum fun _ _ => cd_flux du da _ _)

lemma pd_flux (i j) (l : Seq) (sym : ∀ v z, A i x v z = A i x z v) :
    pd j (flux A (pds l u) i) x =
      pd j (A i) x (pds l u x) (pds l u x) + 2 * A i x (pd j (pds l u) x) (pds l u x) := by
  have d := (du.pds l (m := ∞) (WithTop.coe_le_coe.mpr le_top)).differentiableAt (by decide)
  have a := (da i).differentiableAt (by decide)
  unfold flux
  rw [pd_clm_apply (a.clm_apply d) d, pd_clm_apply a d, add_apply,
    sym (pds l u x), two_mul, add_assoc]

lemma dp_current (B : ℝ) (k : ℕ) (sym : ∀ i v z, A i x v z = A i x z v)
    {α : Type} (s : Finset α) (i j : α → Fin 4) :
    ∑ a ∈ s, pd (j a) (current A u B k (i a)) x =
    ∑ l ∈ words k,
      ((∑ a ∈ s, pd (j a) (A (i a)) x (pds l u x) (pds l u x)) +
        2 * (∑ a ∈ s, A (i a) x (pd (j a) (pds l u) x)) (pds l u x)) := by
  unfold current
  simp_rw [pd_const_add,
    pd_fun_sum (fun l _ => (cd_flux du da l _).differentiableAt (by decide)),
    pd_flux du da _ _ _ (sym _)]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_apply]

end Internal

lemma Small.sq_app {A : Hy (Pairing E)} {v : Hy E} {M : Hy ℝ} (a : Small A 1)
    (b : Small v M) : A v v ≲ M^2 := by
  simp only [sq]; exact Small.real.mp ((a.app_one b).app b)

namespace Step

variable (h : Step u A T x n) {M : Hy ℝ} {k : ℕ}
include h

lemma da : Ev (∀ i, ContDiffAt ℝ ∞ (A i) x) :=
  eventually_all.mpr fun i => (h.coeff i).1.ev

lemma dp {α : Type} (s : Finset α) (i j : α → Fin 4)
    (b : Through u x k M)
    (p : ∀ l : Seq, l.length ≤ k → Small (∑ a ∈ s, A (i a) x (pd (j a) (pds l u) x)) M) :
    ∑ a ∈ s, pd (j a) (current A u (target T n) k (i a)) x ≲ M^2 := by
  have e := (h.smooth.ev.and (h.da.and h.sym)).mono (fun d =>
    dp_current d.1 d.2.1 (target T n) k d.2.2 s i j)
  refine (Bound.of_ev_eq e).trans (Bound.sum fun l hl => ?_)
  have c := word_mem.mp hl
  refine Bound.add (Bound.sum fun _ _ => Small.sq_app ((h.coeff _).2.2 _) (b l c))
    (Bound.const_mul _ ?_)
  simp only [sq]
  exact Small.real.mp ((p l c).app (b l c))

lemma side_current (d : SideData u T x) (hk : k ≤ n+3) (i) :
    current A u (target T n) k i x ≲ (target T n)^2 :=
  Bound.add .rfl (Bound.sum fun l hl =>
    Small.sq_app (h.coeff i).2.1 (h.side d hk l (word_mem.mp hl)))

def val (_h : Step u A T x n) (k : ℕ) : Hy ℝ := current A u (target T n) k 0 x

lemma lower (k : ℕ) :
    Ev ((target T n)^2 ≤ h.val k ∧
      ∀ l ∈ words k, A 0 x (pds l u x) (pds l u x) ≤ h.val k) := by
  have f : Ev (∀ l ∈ words k, 0 ≤ flux A (pds l u) 0 x) :=
    (eventually_all_finite (words k).finite_toSet).mpr (fun _ _ => h.pos.nonneg _)
  filter_upwards [f] with _ g
  exact ⟨le_add_of_nonneg_right (Finset.sum_nonneg g),
    fun l hl => (Finset.single_le_sum g hl).trans (le_add_of_nonneg_left (sq_nonneg _))⟩

lemma nonneg (k : ℕ) : Ev (0 ≤ h.val k) :=
  (h.lower k).mono (fun e => (sq_nonneg _).trans e.1)

lemma control (d : h.val k ≲ M^2) : Through u x k M := by
  intro l hl
  have g := (h.lower k).mono fun e => e.2 l (word_mem.mpr hl)
  exact unsquare ((h.pos.sq _).trans ((Bound.of_le (h.pos.nonneg _) g).trans d))

lemma dp_val (k : ℕ) :
    (∀ i j, pd j (current A u (target T n) k i) x ≲ h.val (k+1)) ∧
    (k ≤ n+3 → Box.div (current A u (target T n) k) x ≲ h.val k) := by
  have aux (k) : ∃ M : Hy ℝ, Through u x k M ∧ target T n ≲ M ∧ M^2 ≲ h.val k := by
    let M : Hy ℝ := Real.sqrt (h.val k)
    have e : Ev (M^2 = h.val k) := (h.nonneg k).mono (fun g => Real.sq_sqrt g)
    have d := Bound.of_ev_eq (e.mono fun h => h.symm)
    exact ⟨M,h.control d,
      unsquare ((Bound.of_le (.of_forall (by intro; exact sq_nonneg _)) (h.lower k).left).trans d),
      Bound.of_ev_eq e⟩
  constructor
  · rintro i j
    obtain ⟨M,b,_,r⟩ := aux (k+1)
    have e := h.dp ({i}) id (fun _ => j) (k := k) (fun l hl => b l (Nat.le_succ_of_le hl))
    simp only [id_eq,Finset.sum_singleton] at e
    exact (e (fun l hl => (h.coeff i).2.1.app_one (b (j::l) (Nat.succ_le_succ hl)))).trans r
  · intro hk
    obtain ⟨M,b,m,r⟩ := aux k
    exact (h.dp Finset.univ id id b (h.principal m hk b)).trans r

end Step
theorem estimate {a b : Hy (V 4)}
    (le : Ev (a ≤ b)) (sub : Ev (Icc a b ⊆ Box.unit 4))
    (pt : ∀ x : Hy (V 4), Ev (x ∈ Icc a b) → Point u A T x)
    (side : ∀ x : Hy (V 4), Ev (x ∈ Icc a b) → Ev (Box.Side a b x) → SideData u T x)
    (n : ℕ) :
    ∀ x : Hy (V 4), Ev (x ∈ Icc a b) → Through u x n (target T n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    rcases le_or_gt n 40 with low | high
    · intro l hl
      simpa only [target,Nat.sub_eq_zero_of_le low,pow_zero] using
        (pt x hx).base l (hl.trans low)
    have step (y : Hy (V 4)) (hy : Ev (y ∈ Icc a b)) : Step u A T y n :=
      ⟨pt y hy, high, fun l hl => ih _ hl y hy l le_rfl⟩
    apply (step x hx).control
    refine Box.hyper (n := 3) (e := fun j => current A u (target T n) (n+j) 0)
      (g := current A u (target T n) (n+3)) le sub (.of_forall (by intro; exact sq_nonneg _))
      (.of_forall (by intro; rfl)) ?_ x hx
    intro y hy
    have h := step y hy
    have cd k i : Ev (ContDiffAt ℝ 1 (current A u (target T n) k i) y) := by
      filter_upwards [h.smooth.ev,h.da] with _ c d using
        (cd_current c d _ _ _).of_le (by decide)
    refine ⟨fun _ _ => (cd _ _).and (h.nonneg _),
      fun j _ i => (h.dp_val (n+j)).1 0 i, cd _, (h.dp_val _).2 le_rfl, fun s =>
        ⟨fun j hj => h.side_current (side y hy s) (Nat.add_le_add_left hj n) 0,
          h.side_current (side y hy s) le_rfl⟩⟩

/-! ## SteadyAt interface -/

variable {d : ℕ} {v : Hy (V d → E)} {y : Hy (V d)} {k : ℕ}

lemma jet_small {B : Hy ℝ} (h : JetAt .base k B v y) (l : List (Fin d)) (b : l.length ≤ k) :
    Small (pds l v y) B := by
  have c : Ev (0 + l.length ≤ k) := ev_const.mpr (by simpa)
  exact Budget.bound_base.mp ((h.of_le c).pds l).val

lemma steady_small (h : SteadyAt k T v y) (l : List (Fin d)) :
    Small (pds l v y) (T^(l.length-k)) :=
  jet_small (h (l.length-k)) l (by omega)

lemma of_steady (h : SteadyAt 50 T u x) (s : Smooth u x)
    (t : Ev (1 ≤ T)) {M : Hy ℝ} (b : k ≤ n+3) (m : target T n ≲ M) :
    Rated (price T n M) k u x :=
  ⟨s, fun l hl => (steady_small h l).mono (price_input t m (hl.trans b))⟩

lemma through_jet {B : Hy ℝ} (h : Through u x k B) (s : Smooth u x) :
    JetAt .base k B u x := by
  refine JetAt.of_pds (s.ev.mono (fun d => finite d)) (fun l b => ?_) (.const k)
  have st : ∃ w ∈ words k, Ev (l = w) := by
    by_contra! bad
    have h : Ev (∀ w ∈ words k, l ≠ w) :=
      (eventually_all_finite (words k).finite_toSet).mpr (fun w hw => ev_not.mpr (bad w hw))
    obtain ⟨_,c,e⟩ := (b.and h).exists_point
    exact e _ (word_mem.mpr c) rfl
  obtain ⟨w,c,e⟩ := st
  exact Budget.bound_base.mpr (Small.congr (h w (word_mem.mp c)) (e.mono (by intro _ e; rw [e])))

lemma shadow [FiniteDimensional ℝ E] {q : Hy E} (h : ‖q‖ ≲ 1) : ∃ z, Near (𝓝 z) q := by
  obtain ⟨C,c⟩ := bound_one_iff.mp h
  have e : Ev (q ∈ Metric.closedBall 0 C) :=
    c.mono (by intro; simp [Metric.mem_closedBall])
  obtain ⟨z,_,z'⟩ := near_of_isCompact (isCompact_closedBall 0 C) e
  exact ⟨z,z'⟩
lemma spatial {u : V 4 → E} {y : V 3} (d : ContDiffAt ℝ ∞ u (tx 0 y)) (l : List (Fin 3)) :
    pds l (fun z => u (tx 0 z)) y = pds (l.map Fin.succ) u (tx 0 y) := by
  induction l using List.reverseRecOn generalizing u with
  | nil => rfl
  | append_singleton l i ih =>
    simp only [List.map_append, List.map_cons, List.map_nil,pds_append,pds_cons,pds_nil]
    rw [← ih (d.pd i.succ (by decide))]
    apply Filter.EventuallyEq.pds_eq
    filter_upwards [(continuousAt_const.tx continuousAt_id).eventually
      ((d.of_le (by decide : 1 ≤ (∞ : ℕ∞ω))).eventually (by decide))] with _ e using
        pd_tx_right (e.differentiableAt one_ne_zero) i

lemma SideData.initial (d : Smooth u x) (e : Ev (x 0 = 0))
    (h : SteadyAt 50 T (fun z => u (tx 0 z)) (sp x)) :
    SideData u T x := by
  intro l c
  obtain ⟨s,rfl⟩ : ∃ s : List (Fin 3), s.map Fin.succ = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons i l ih =>
      simp only [List.mem_cons, not_or] at c
      obtain ⟨s,rfl⟩ := ih c.2
      cases i using Fin.cases
      · exact (c.1 rfl).elim
      · exact ⟨_::s,rfl⟩
  rw [List.length_map]
  refine (steady_small h s).congr ?_
  filter_upwards [d.ev,e] with _ d e
  have b : tx 0 (sp x) = x := by nth_rw 1 [←e]; exact tx_sp x
  rw [spatial (by rwa [b]), b]
lemma steady_parts (h : SteadyAt 51 T u x) : SteadyAt 50 T (CEFE.parts u) x := by
  intro j
  exact JetAt.pi (fun i => h.pd i j)

lemma smooth_parts (s : Smooth u x) : Smooth (CEFE.parts u) x := by
  filter_upwards [s.ev] with _ d using contDiffAt_pi.mpr fun i => d.pd i (by decide)

end

section
open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open Ultra _root_.Filter _root_.Set CEFE Sweep
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances
  FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

/-! ## Applying to the reduced PEC system -/

abbrev Pack := State × TAlg × Frm TAlg

def pack (a : V 4 → TAlg) (u : V 4 → State) (x : V 4) : Pack :=
  (u x,a x,parts a x)
def matrix (p : Pack) := p.1.cof p.2.1
def term (p : Pack) := lower 1 p.2.1 p.2.2 p.1
def vector (i : Fin 4) (p : Pack) :=
  Symbol.symbol (matrix p) (Pi.single i 1)
def pair (i : Fin 4) (p : Pack) : Pairing State :=
  Symbol.pair.comp (vector i p)
def field (q : Pack × State) : State →L[ℝ] ℝ :=
  Symbol.pair (q.2 - term q.1)

lemma cd_matrix : ContDiff ℝ ∞ matrix := by poly_fam

lemma cd_term (p : Pack) (h : (matrix p).det ≠ 0) :
    ContDiffAt ℝ ∞ term p := by poly_fam; exact h

section

variable (a : V 4 → TAlg) (u : V 4 → State)

lemma slow_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V 4 → E) :
    slowParts 1 f = parts f := by
  funext x i
  have e : slow 1 i = 1 := by fin_cases i <;> rfl
  unfold slowParts; rw [e,one_smul]

lemma residual_eq :
    residual a u = fun x => (∑ i, vector i (pack a u x) (pd i u x)) + term (pack a u x) := by
  funext x
  simp only [residual, Problem.resid, Problem.source, slow_one, Symbol.principal_eq, sub_zero]
  rfl

lemma pair_field (x) :
    ∑ i, pair i (pack a u x) (pd i u x) = field (pack a u x,residual a u x) := by
  rw [residual_eq]
  unfold field; simp only [add_sub_cancel_right,map_sum]
  rfl

lemma pair_sym (p) (i) (v z) : pair i p v z = pair i p z v :=
  (Symbol.symbol_symm ..).trans (Symbol.pd.symm ..)

lemma pair_pos (p) (h : Thread (matrix p) 0) (v) (n : v ≠ 0) :
    0 < pair 0 p v v :=
  (Symbol.symbol_dt_pos h.toTimeFrame n).trans_eq (Symbol.pd.symm ..)

variable {p : Pack}

lemma det_nb (h : (matrix p).det ≠ 0) : ∀ᶠ z in 𝓝 p, (matrix z).det ≠ 0 :=
  cd_matrix.continuous.matrix_det.continuousAt.eventually_ne h

lemma cd_vec (h : (matrix p).det ≠ 0) (i) : ContDiffAt ℝ ∞ (vector i) p :=
  ((Symbol.cd_symbol h).comp p cd_matrix.contDiffAt).clm_apply contDiffAt_const

lemma cd_pair (h : (matrix p).det ≠ 0) (i) : ContDiffAt ℝ ∞ (pair i) p :=
  contDiffAt_const.clm_comp (cd_vec h i)

lemma cd_field (q : Pack × State) (h : (matrix q.1).det ≠ 0) : ContDiffAt ℝ ∞ field q :=
  contDiffAt_const.clm_apply (contDiffAt_snd.sub ((cd_term _ h).comp q contDiffAt_fst))

lemma cd_residual (x) (dp : ContDiffAt ℝ ∞ (pack a u) x)
    (h : (matrix (pack a u x)).det ≠ 0) :
    ContDiffAt ℝ ∞ (residual a u) x := by
  rw [residual_eq]
  have du : ContDiffAt ℝ ∞ u x := dp.fst
  exact ContDiffAt.add (.sum fun i _ => ((cd_vec h i).comp x dp).clm_apply
    (du.pd i (by decide))) ((cd_term _ h).comp x dp)

end

variable {a : Hy (V 4 → TAlg)} {u : Hy (V 4 → State)} {L R T : Hy ℝ}

section point

lemma makePoint (input : Input L R T a u)
    (x : Hy (V 4)) (hx : Ev (x ∈ box L R)) :
    Point u (fun i y => pair i (pack a u y)) T x := by
  have sa : Smooth a x := (input.smooth x hx).left
  have su : Smooth u x := (input.smooth x hx).right
  have sda := smooth_parts sa
  have sp : Smooth (pack a u) x := by
    filter_upwards [sa.ev,su.ev,sda.ev] with _ b d r using d.prodMk (b.prodMk r)
  have ha := input.gauge x hx
  have da := steady_parts ha
  have hf := input.force x hx
  have lo := input.low x hx
  have bu : Small (u x) 1 := Budget.bound_base.mp lo.val
  have ba : Small (a x) 1 := ha.val
  obtain ⟨z,hz⟩ : ∃ z : Pack, Near (𝓝 z) (pack a u x) :=
    shadow (bu.prod (ba.prod da.val))
  obtain ⟨m,t,hm⟩ := input.robust x hx
  have ez : matrix z = m :=
    tendsto_nhds_unique (hz.map cd_matrix.continuous.continuousAt).tendsto hm.tendsto
  subst m
  refine ⟨input.one_le, su, fun l h => jet_small lo l h,
    .of_forall (by intro; exact pair_sym _),
    coercive (pair_pos z t) (hz.map (cd_pair t.det 0).continuousAt), ?_⟩
  intro n k M big b m ru
  have r := price_rule input.one_le m big b
  have rp : Rated (price T n M) k (pack a u) x :=
    ru.prod ((of_steady (ha.of_le (by decide)) sa input.one_le b m).prod
      (of_steady da sda input.one_le b m))
  have nb := det_nb t.det
  have sf : Smooth (residual a u) x := by
    filter_upwards [sp.ev,hz.ev nb] with _ h d using cd_residual a u x h d
  have rf := of_steady hf sf input.one_le b m
  obtain ⟨v,hv⟩ := shadow hf.val
  have near : Near (𝓝 (z,v)) (pack a u x,residual a u x) :=
    hz.tendsto.prodMk_nhds hv.tendsto
  exact ⟨fun i => rp.post (φ := pair i) r hz (nb.mono fun _ d => cd_pair d i),
    _, (rp.prod rf).post (φ := field) r near
      ((continuousAt_fst.eventually nb).mono fun _ d => cd_field _ d),
    .of_forall (by intro; exact .of_forall (pair_field a u))⟩
end point

def bot (r : ℝ) : V 4 := tx 0 (fun _ => -r)
def top (l r : ℝ) : V 4 := tx l (fun _ => r)

section
variable {l r : ℝ}

lemma corners (hl : l ∈ Icc 0 1) (hr : r ∈ Icc 0 1) :
    bot r ≤ top l r ∧ Icc (bot r) (top l r) ⊆ Box.unit 4 :=
  ⟨fun i => Fin.cases hl.1 (fun _ => neg_le_self hr.1) i,
    Icc_subset_Icc (fun i => Fin.cases (by change (-1:ℝ) ≤ 0; norm_num)
      (fun _ => neg_le_neg hr.2) i) (fun i => Fin.cases hl.2 (fun _ => hr.2) i)⟩

lemma mem (x : V 4) (p : 0 ≤ r) :
    x ∈ Icc (bot r) (top l r) ↔ x ∈ box l r := by
  change _ ↔ _ ∧ ‖sp x‖ ≤ r
  rw [pi_norm_le_iff_of_nonneg p]
  constructor
  · exact fun h => ⟨⟨h.1 0,h.2 0⟩, fun i => abs_le.mpr ⟨h.1 i.succ,h.2 i.succ⟩⟩
  · rintro ⟨⟨b,t⟩,h⟩
    exact ⟨fun i => Fin.cases b (fun j => (abs_le.mp (h j)).1) i,
      fun i => Fin.cases t (fun j => (abs_le.mp (h j)).2) i⟩

lemma edge {x : V 4} (h : x ∈ box l r) (s : Box.Side (bot r) (top l r) x) :
    x 0 = 0 ∨ ‖sp x‖ = r := by
  obtain ⟨i,e⟩ := s
  cases i using Fin.cases with
  | zero => exact .inl (e.resolve_right (fun p => p.2 rfl))
  | succ i =>
    right
    refine h.2.antisymm (le_trans ?_ (norm_le_pi_norm (sp x) i))
    change r ≤ |x i.succ|
    rcases e with b | ⟨t,_⟩
    · change x i.succ = -r at b
      rw [b,abs_neg]; exact le_abs_self _
    · rw [t]; exact le_abs_self _

end

theorem proof : API where
  tame {L R T a u} h y hy := by
    have c := (h.length.and h.radius).mono (fun p => corners p.1 p.2)
    have inc (x : Hy (V 4)) : Ev (x ∈ Icc (bot R) (top L R)) ↔ Ev (x ∈ box L R) :=
      ev_iff.mp (h.radius.mono (fun p => mem _ p.1))
    have side (x : Hy (V 4)) (hx : Ev (x ∈ box L R))
        (s : Ev (Box.Side (bot R) (top L R) x)) : SideData u T x := by
      rcases ev_or.mp ((hx.and s).mono fun p => edge p.1 p.2) with e|e
      · exact .initial (h.smooth x hx).right e (h.initial _ (hx.mono fun p => p.2))
      · exact fun l _ => steady_small (h.lateral x hx e) l
    intro j
    have est := estimate c.left c.right
      (fun x hx => makePoint h x ((inc x).mp hx))
      (fun x hx => side x ((inc x).mp hx)) (40+j) y ((inc y).mpr hy)
    simpa only [target,Nat.add_sub_cancel_left] using through_jet est (h.smooth _ hy).right

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Tame.proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Tame
