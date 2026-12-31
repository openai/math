module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderPoly

/-! # Tags: further tests and evaluation on jets

For Part V; see `Tagged.Basic` for the main calculus (`Good`) and cost test.

* `execTest`: computability.
* `arcTest`: polynomiality (as needed on reader arcs).
* `Quality.jet`: evaluation on jets.
* `Good.stable`, `Quality.stable`: Lipschitz properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Ultra.LocalTactic

open Ultra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l l' : ℕ} {s : Finset (Fin 4)} {r : Hy ℝ}

/-! ## Levels -/

/-- Restrict a test to a lower level. -/
def Test.shrink (T : Test l') (h : l ≤ l') : Test l :=
  { T with
    loc := T.loc.mono h
    rat' := fun hq => T.rat' (hq.mono h) }

section

variable {T : Test l'} {le : l ≤ l'}

theorem Good.up {p : TV (P ι)} (hp : Good (T.shrink le) s r p) : Good T s r p := by
  obtain ⟨⟨d, hd, hs⟩, he⟩ := hp
  exact ⟨⟨d, hd.mono le, hs⟩, fun hx ht => he hx (fun i n hn => ht i n (hn.mono le))⟩

theorem GoodReal.up {f : TV ((ι → ℝ) → ℝ)} (hf : GoodReal (T.shrink le) r f) :
    GoodReal T r f :=
  hf.good.up

end

theorem fits_uniform {α : Type*} (a : Hy (α → Prop)) (p : Hy (α → P ι))
    (h : ∀ u : Hy α, Ev (a u) → Fits l s (p u)) :
    ∃ d : Hy ℕ, Std l d ∧ Ev (∀ u, a u → Shape d s (p u)) := by
  refine std_uniformize (fun d u => a u → Shape d s (p u)) (.of_forall ?_) ?_
  · exact fun _ _ _ h hp hu => (hp hu).mono h
  · intro u
    by_cases hu : Ev (a u)
    · obtain ⟨d, hd, hs⟩ := h u hu
      exact ⟨d, hd, ev_imp.mpr (fun _ => hs)⟩
    · exact ⟨0, .const _, ev_imp.mpr (fun h => (hu h).elim)⟩

/-! ## Computability -/

section Exec

open Feas

variable {α : Sort*}

/-- Execute (restrict to the query rows). -/
def execAt (x : TV α) : Var α :=
  fun [i : UIdx] [q : Query i] => @x i ⟨0, q.row⟩

/-- Extend variables on queries to test variables. -/
def execLift (x : Var α) : TV α :=
  fun [i : UIdx] [u : Row i] => @x i ⟨u.nat⟩

def execActive (W : Work) : TV Prop :=
  fun [i : UIdx] [u : Row i] => u.val = 0 ∧ @W.active ⟨u.nat⟩

variable {W : Work} {plan : Plan}

theorem exec_rows {a : TV Prop} :
    OnRows (execActive W) a ↔ Here W (execAt a) := by
  constructor
  · intro h
    filter_upwards [h] with i hi
    intro q hq
    exact @hi ⟨0, q.row⟩ ⟨rfl, hq⟩
  · intro h
    filter_upwards [h] with i hi
    rintro ⟨x, n⟩ ⟨hx, hn⟩
    change x = 0 at hx
    subst x
    exact @hi ⟨n⟩ hn

/-- Computability test. Grade ignored. -/
def execTest (plan : Plan) (W : Work) (hl : l ≤ plan.k) : Test l where
  active := execActive W
  ok _ z := Comp plan W (execAt z)
  loc := by show_local; exact hl
  change' hx e := hx.congr (exec_rows.mp e)
  lower' h _ := h
  zero' := .zero
  rat' h := (Comp.rat_std (h.mono (hl.trans plan.early.le))).ofReal.congr
    (.of_all (Complex.ofReal_ratCast _))
  I' := .I
  conj' h := h.conj
  add' hx hy := hx.add hy
  mul' hx hy := hx.mul_complex hy

variable {hl : l ≤ plan.k} {p : TV (P ι)}

theorem exec_on {a : TV Prop} :
    (execTest plan W hl).On a ↔ Here W (execAt a) :=
  exec_rows

theorem exec_ok {x : TV ℂ} :
    (execTest plan W hl).ok r x ↔ Comp plan W (execAt x) := .rfl

theorem exec_real {x : TV ℝ} :
    (execTest plan W hl).ok r x ↔ Comp plan W (execAt x) :=
  exec_ok.trans ⟨fun h => h.re, fun h => h.ofReal⟩

theorem Good.fits_exec (hp : Good (execTest plan W hl) s r p)
    [Point] (ha : Active W) : Fits l s (execAt p) := by
  obtain ⟨d, hd, hs⟩ := hp.1
  exact ⟨d, hd, (exec_on.mp hs).ev ha⟩

theorem Good.runsP (hp : Good (execTest plan W hl) s r p) :
    RunsP l plan W (execAt p) := by
  intro x t hx ht
  exact hp.2 (x := execLift x) (t := execLift t)
    (fun j => (hx.app j).ofReal) ht

theorem Good.of_runsP (run : RunsP l plan W (execAt p))
    (fit : ∀ [Point], Active W → Fits l s (execAt p)) :
    Good (execTest plan W hl) s r p := by
  constructor
  · obtain ⟨d, hd, hs⟩ := fits_uniform (l := l) (s := s)
      (fun n => @W.active ⟨n⟩)
      (fun [i : UIdx] n => @p i ⟨0, n⟩)
      (fun n => @fit (fun [UIdx] => ⟨n⟩))
    refine ⟨d, hd, exec_on.mpr ?_⟩
    filter_upwards [hs] with i hi q
    exact hi q.row
  · intro x t hx ht
    exact run (x := execAt x) (t := execAt t)
      (.pi_fixed (fun j => exec_real.mp (hx j))) ht

theorem RunsP.good {p : Var (P ι)} (hp : RunsP l plan W p)
    (fit : ∀ [Point], Active W → Fits l s p) :
    Good (execTest plan W hl) s r (execLift p) :=
  .of_runsP hp fit

omit [DecidableEq ι] in
theorem RunsP.up {p : Var (P ι)} (hp : RunsP l plan W p) (hle : l ≤ l') :
    RunsP l' plan W p :=
  fun hx ht => hp hx (fun i n hn => ht i n (hn.mono hle))

end Exec

/-! ## Polynomial arcs -/

section Arcs

open Param

variable {α : Sort*}

/-- Restrict to arc rows. -/
def arcAt (x : TV α) : Hy (ℝ → α) :=
  fun [i : UIdx] t => @x i ⟨t, 0⟩

/-- Lift curves to test variables. -/
def arcLift (x : Hy (ℝ → α)) : TV α :=
  fun [i : UIdx] [u : Row i] => x u.val

def arcActive : TV Prop :=
  fun [i : UIdx] [u : Row i] => u.nat = 0 ∧ |u.val| ≤ 1

theorem arc_rows {a : TV Prop} :
    OnRows arcActive a ↔ ∀ t : Hy ℝ, Arc t → Ev (arcAt a t) := by
  constructor
  · intro h t ht
    filter_upwards [h, ht] with i hi ht
    exact @hi ⟨t, 0⟩ ⟨rfl, ht⟩
  · intro h
    have ha : Ev (∀ t, |t| ≤ 1 → arcAt a t) :=
      ev_forall.mpr (fun t => ev_imp.mpr (h t))
    filter_upwards [ha] with i hi
    rintro ⟨t, n⟩ ⟨hn, ht⟩
    change n = 0 at hn
    subst n
    exact hi t ht

/-- Polynomial arc test. Grade ignored. -/
def arcTest (hl : l ≤ YY) : Test l where
  active := arcActive
  ok _ z := APoly (arcAt z)
  loc := by show_local; exact hl
  change' hx e := hx.congr (arc_rows.mp e)
  lower' h _ := h
  zero' := .const _
  rat' _ := .const _
  I' := .const _
  conj' h := h.conj
  add' hx hy := hx.add hy
  mul' hx hy := hx.mul hy

variable {hl : l ≤ YY} {p : TV (P ι)}

theorem arc_on {a : TV Prop} :
    (arcTest hl).On a ↔ ∀ t : Hy ℝ, Arc t → Ev (arcAt a t) :=
  arc_rows

theorem arc_ok {x : TV ℂ} :
    (arcTest hl).ok r x ↔ APoly (arcAt x) := .rfl

theorem arc_real {x : TV ℝ} :
    (arcTest hl).ok r x ↔ APoly (arcAt x) :=
  arc_ok.trans ⟨fun h => h.re, fun h => h.ofReal⟩

theorem Good.fits_arc (hp : Good (arcTest hl) s r p)
    {t : Hy ℝ} (ht : Arc t) : Fits l s (arcAt p t) := by
  obtain ⟨d, hd, hs⟩ := hp.1
  exact ⟨d, hd, arc_on.mp hs t ht⟩

theorem Good.aPoly (hp : Good (arcTest hl) s r p) : APoly (arcAt p) := by
  refine .pi (fun x => .pi (fun t => ?_))
  exact hp.2 (x := x) (t := t) (fun _ => APoly.const _) (fun _ _ _ => APoly.const _)

theorem Good.of_aPoly (poly : APoly (arcAt p))
    (fit : ∀ t : Hy ℝ, Arc t → Fits l s (arcAt p t)) :
    Good (arcTest hl) s r p := by
  obtain ⟨d, hd, hs⟩ := fits_uniform (fun t => |t| ≤ 1) (arcAt p) fit
  refine .of_nodes hd (arc_on.mpr ?_) ?_
  · exact fun t ht => ev_imp.mp (ev_forall.mp hs t) ht
  · exact fun a _ n _ => (poly.apply (Taylor.node a)).apply (basis n)

theorem good_arc {p : Hy (ℝ → P ι)} (hp : APoly p)
    (fit : ∀ t : Hy ℝ, Arc t → Fits l s (p t)) :
    Good (arcTest hl) s r (arcLift p) :=
  .of_aPoly hp fit

end Arcs

/-! ## Quality on jets -/

section Jets
open scoped Ultra.Grow

open Param

variable [Scale] [Fact Scale.Ok]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {k : Hy ℕ} {q : Hy ℝ} {z : Hy E}
variable {α : Type} {u : Hy (Finset α)}

omit [Fact Scale.Ok] in
theorem jet_cong {f g : Hy (E → F)} (hf : Jet k q r f z) (e : Ev (∀ y, f y = g y)) :
    Jet k q r g z :=
  hf.congr (e.mono fun he => Filter.Eventually.of_forall (fun y => (he y).symm))

theorem jet_sum {f : Hy (E → α → F)}
    (hu : Std YY u.card)
    (hf : ∀ i : Hy α, Ev (i ∈ u) → Jet k q r (fun y => f y i) z) :
    Jet k q r (fun y => ∑ i ∈ u, f y i) z := by
  classical
  refine induction_subset hu (fun u => Jet k q r (fun y => ∑ i ∈ u, f y i) z)
    (by show_local) ?_ ?_
  · simp only [Finset.sum_empty]; exact Jet.zero
  · intro i v hi _ hn h
    exact jet_cong ((hf i hi).add h) (hn.mono fun hn y => (Finset.sum_insert hn).symm)

variable {K : Type} [NormedField K] [NormedAlgebra ℝ K]

theorem jet_prod {f : Hy (E → α → K)} {b : Hy (α → ℝ)}
    (hk : Std YY k) (hu : Std YY u.card)
    (hf : ∀ i : Hy α, Ev (i ∈ u) → Jet k q (b i) (fun y => f y i) z) :
    Jet k q (∑ i ∈ u, b i) (fun y => ∏ i ∈ u, f y i) z := by
  classical
  refine induction_subset hu (fun u => Jet k q (∑ i ∈ u, b i) (fun y => ∏ i ∈ u, f y i) z)
    (by show_local) ?_ ?_
  · simp only [Finset.sum_empty, Finset.prod_empty]
    exact Jet.const (by simp; ugrow [])
  · intro i v hi _ hn h
    refine jet_cong (((hf i hi).mul h hk).congr_cost ?_) ?_
    · exact hn.mono fun hn => (Finset.sum_insert hn).symm
    · exact hn.mono fun hn y => (Finset.prod_insert hn).symm

theorem jet_prod_unit {f : Hy (E → α → K)}
    (hk : Std YY k) (hu : Std YY u.card)
    (hf : ∀ i : Hy α, Ev (i ∈ u) → Jet k q 0 (fun y => f y i) z) :
    Jet k q 0 (fun y => ∏ i ∈ u, f y i) z :=
  (jet_prod (b := fun _ => 0) hk hu hf).congr_cost (.of_forall (by simp))

theorem jet_pow_unit {n : Hy ℕ} {f : Hy (E → K)}
    (hk : Std YY k) (hn : Std YY n) (hf : Jet k q 0 f z) :
    Jet k q 0 (fun y => f y ^ n) z := by
  have h : Std YY (Finset.range n).card := by ustd [hn]
  simpa using jet_prod_unit (f := fun y _ => f y) hk h (fun _ _ => hf)

variable {p : Hy (P ι)} {x : Hy (E → ι → ℝ)} {t : Hy (E → Tags)}

theorem jet_powMon {j : Hy (Multiset ι)}
    (hk : Std YY k) (hx : Jet k q 0 x z) (hj : Std YY j) :
    Jet k q 0 (fun y => Taylor.powMon j (x y)) z := by
  simp only [Taylor.powMon_eq_prod]
  refine jet_prod_unit hk (.const _) ?_
  intro i _
  obtain ⟨i', hi⟩ := finite_eq i
  exact jet_pow_unit hk (by ustd [hj, std_fin (l := YY) i])
    (jet_cong (hx.apply i') (hi.mono fun h _ => congrArg _ h.symm))

theorem Quality.jet (hp : Quality l s r p) (hl : l ≤ YY)
    (hk : Std YY k) (hx : Jet k q 0 x z)
    (b : Hy (Fin 4 → ℝ))
    (ht : ∀ i : Hy (Fin 4), Ev (i ∈ s) → ∀ n : Hy ℕ, Std l n →
      Jet k q (b i) (fun y => t y i n) z) :
    Jet k q (r + ∑ i ∈ s, b i) (fun y => p (x y) (t y)) z := by
  obtain ⟨d, hd, hs⟩ := hp.1
  refine jet_cong ?_ (hs.mono fun h y => (h.expand (x y) (t y)).symm)
  refine jet_sum (by ustd [hd.mono hl]) ?_
  intro j hj
  have hj' := std_mem (hd.map (Taylor.through ι)) hj
  refine jet_sum (by ustd [hd.mono hl]) ?_
  intro n hn
  refine Jet.mul ?_ (jet_prod hk (.const _) ?_) hk
  · exact ((Jet.const (hp.coeff scaleOk hl j n)).mul
      ((jet_powMon hk hx (hj'.mono hl)).map Complex.ofRealCLM) hk).congr_cost
      (.of_forall (add_zero _))
  · intro i hi
    exact ht i hi (n i) (hd.of_le ((hn.and hi).mono fun h =>
      ((mem_box.mp h.1).1 i h.2).le))

theorem Quality.typed (hp : Quality l s r p) (hl : l ≤ YY)
    (hx : Typed q 0 x z)
    (b : Hy (Fin 4 → ℝ))
    (ht : ∀ i : Hy (Fin 4), Ev (i ∈ s) → ∀ n : Hy ℕ, Std l n →
      Typed q (b i) (fun y => t y i n) z) :
    Typed q (r + ∑ i ∈ s, b i) (fun y => p (x y) (t y)) z :=
  fun _ hk => hp.jet hl hk (hx.jet hk) b (fun i hi n hn => (ht i hi n hn).jet hk)

theorem Quality.jet_empty {f : Hy ((ι → ℝ) → ℂ)} (hf : Quality l ∅ r (fun x _ => f x))
    (hl : l ≤ YY) (hk : Std YY k) (hx : Jet k q 0 x z) :
    Jet k q r (fun y => f (x y)) z :=
  (hf.jet (t := fun _ _ _ => 0) hl hk hx (fun _ => 0) (fun _ _ _ _ => Jet.zero)).congr_cost
    (.of_forall (by simp))

theorem Quality.typed_empty {f : Hy ((ι → ℝ) → ℂ)} (hf : Quality l ∅ r (fun x _ => f x))
    (hl : l ≤ YY) (hx : Typed q 0 x z) :
    Typed q r (fun y => f (x y)) z :=
  fun _ hk => hf.jet_empty hl hk (hx.jet hk)

end Jets

/-! ## Stability

Test on pairs: both sides pass `ok r`; difference passes `ok (r + g)`.
In particular, `Good` controls not just evaluations but their sensitivity
to all inputs (ordinary variables and tags).
-/

section Pairs

variable {T : Test l} {g : Hy ℝ}

/-- The scalar condition for a pair at grade `r` with gain `g`. -/
structure Test.Close (T : Test l) (g r : Hy ℝ) (a b : TV ℂ) : Prop where
  left : T.ok r a
  right : T.ok r b
  diff : T.ok (r + g) (a - b)

namespace Test.Close

open scoped ComplexConjugate

variable {a b a' b' : TV ℂ} {r' : Hy ℝ}

theorem refl (h : T.ok r a) : T.Close g r a a :=
  ⟨h, h, .cong .zero (.of_forall (sub_self _).symm)⟩

theorem lower (h : T.Close g r a b) (e : Ev (r' ≤ r)) : T.Close g r' a b :=
  ⟨h.left.lower e, h.right.lower e, h.diff.lower (e.mono fun e => by gcongr)⟩

theorem cong (h : T.Close g r a b) (ea : T.On (a = a')) (eb : T.On (b = b')) :
    T.Close g r a' b' :=
  ⟨h.left.cong ea, h.right.cong eb,
   h.diff.cong ((ea.and eb).mono fun h => by rw [h.1, h.2])⟩

theorem «conj» (h : T.Close g r a b) : T.Close g r (conj a) (conj b) :=
  ⟨h.left.conj, h.right.conj, h.diff.conj.cong (.of_forall (map_sub ..))⟩

theorem add (h : T.Close g r a b) (h' : T.Close g r a' b') :
    T.Close g r (a + a') (b + b') :=
  ⟨h.left.add h'.left, h.right.add h'.right,
   (h.diff.add h'.diff).cong (.of_forall (sub_add_sub_comm ..))⟩

theorem mul (h : T.Close g r a b) (h' : T.Close g r' a' b') :
    T.Close g (r + r') (a * a') (b * b') := by
  refine ⟨h.left.mul h'.left, h.right.mul h'.right, ?_⟩
  refine (((h.diff.mul h'.left).cast ?_).add ((h.right.mul h'.diff).cast ?_)).cong ?_
  · exact .of_forall (add_right_comm ..)
  · exact .of_forall (add_assoc ..).symm
  · exact .of_forall (by intros; rw [sub_mul, mul_sub]; abel)

variable {α : Type}

theorem sum {u : Hy (Finset α)} {f k : TV (α → ℂ)}
    (hu : Std l u.card) (h : ∀ i : Hy α, Ev (i ∈ u) → T.Close g r (f i) (k i)) :
    T.Close g r (∑ i ∈ u, f i) (∑ i ∈ u, k i) where
  left := .sum hu (fun i hi => (h i hi).left)
  right := .sum hu (fun i hi => (h i hi).right)
  diff := .cong (.sum (f := fun i => f i - k i) hu (fun i hi => (h i hi).diff))
    (.of_forall (Finset.sum_sub_distrib ..))

theorem cast (h : T.Close g r a b) (e : Ev (r = r')) : T.Close g r' a b :=
  h.lower (e.mono fun e => e.ge)

theorem mul_unit (h : T.Close g r a b) (h' : T.Close g 0 a' b') :
    T.Close g r (a * a') (b * b') :=
  (h.mul h').cast (.of_forall (add_zero _))

theorem iff_and : T.Close g r a b ↔ T.ok r a ∧ T.ok r b ∧ T.ok (r + g) (a - b) :=
  ⟨fun h => ⟨h.left, h.right, h.diff⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem prod {u : Hy (Finset α)} {f k : TV (α → ℂ)} {c : Hy (α → ℝ)}
    (hu : Std l u.card) (h : ∀ i : Hy α, Ev (i ∈ u) → T.Close g (c i) (f i) (k i)) :
    T.Close g (∑ i ∈ u, c i) (∏ i ∈ u, f i) (∏ i ∈ u, k i) := by
  classical
  refine induction_subset hu
    (fun u => T.Close g (∑ i ∈ u, c i) (∏ i ∈ u, f i) (∏ i ∈ u, k i)) ?_ ?_ ?_
  · simp only [iff_and]
    show_local [T.loc]
  · simp only [Finset.sum_empty, Finset.prod_empty]; exact .refl .one
  · intro i u hi _ hn ih
    refine (((h i hi).mul ih).cast (hn.mono fun hn => (Finset.sum_insert hn).symm)).cong ?_ ?_
    all_goals exact (On.of_ev hn).mono fun hn => (Finset.prod_insert hn).symm

theorem prod_unit {u : Hy (Finset α)} {f k : TV (α → ℂ)}
    (hu : Std l u.card) (h : ∀ i : Hy α, Ev (i ∈ u) → T.Close g 0 (f i) (k i)) :
    T.Close g 0 (∏ i ∈ u, f i) (∏ i ∈ u, k i) :=
  (prod (c := fun _ => 0) hu h).cast (.of_forall (by simp))

theorem pow_unit {n : Hy ℕ} (h : T.Close g 0 a b) (hn : Std l n) :
    T.Close g 0 (a ^ n) (b ^ n) := by
  have h' : Std l (Finset.range n).card := by ustd [hn]
  simpa using prod_unit (f := fun _ => a) (k := fun _ => b) h' (fun _ _ => h)

theorem powMon {x y : TV (ι → ℝ)} {j : Hy (Multiset ι)}
    (hj : Std l j) (hx : ∀ i : Hy ι, T.Close g 0 (x i) (y i)) :
    T.Close g 0 (Taylor.powMon j x) (Taylor.powMon j y) := by
  simp only [Taylor.powMon_eq_prod, Complex.ofReal_prod, Complex.ofReal_pow]
  refine prod_unit (.const _) ?_
  exact fun i _ => (hx i).pow_unit (by ustd [hj, std_fin (l := l) i])

end Test.Close

section

variable {p : TV (P ι)}

/-- A perturbation in the arguments that gains `g` propagates through
evaluation. Allows slots tested at any grades `b i`. -/
theorem Good.stable {x y : TV (ι → ℝ)} {t u : TV Tags}
    (hp : Good T s r p) (hx : ∀ i : Hy ι, T.Close g 0 (x i) (y i))
    (b : Hy (Fin 4 → ℝ))
    (ht : ∀ i : Hy (Fin 4), Ev (i ∈ s) → ∀ n : Hy ℕ, Std l n →
      T.Close g (b i) (t i n) (u i n)) :
    T.Close g (r + ∑ i ∈ s, b i) (p x t) (p y u) := by
  obtain ⟨d, hd, hs⟩ := hp.1
  refine Test.Close.cong ?_ (hs.mono fun h => (h.expand x t).symm)
    (hs.mono fun h => (h.expand y u).symm)
  refine Test.Close.sum (by ustd [hd]) ?_
  intro j hj
  have hj' := std_mem (hd.map (Taylor.through ι)) hj
  refine Test.Close.sum (by ustd [hd]) ?_
  intro n hn
  refine Test.Close.mul (.mul_unit (.refl (hp.coeff j n)) (.powMon hj' hx))
    (.prod (.const _) ?_)
  intro i hi
  exact ht i hi (n i) (hd.of_le ((hn.and hi).mono fun h => ((mem_box.mp h.1).1 i h.2).le))

variable {κ : Type} [Fintype κ] [DecidableEq κ] {u v : TV ((κ → ℝ) → ι → ℝ)}

theorem Good.comp_sub (hp : Good T s r p)
    (hu : ∀ i : Hy ι, GoodReal T 0 (fun x => u x i))
    (hv : ∀ i : Hy ι, GoodReal T 0 (fun x => v x i))
    (huv : ∀ i : Hy ι, GoodReal T g (fun x => u x i - v x i)) :
    Good T s (r + g) (fun x t => p (u x) t - p (v x) t) := by
  refine ⟨((hp.comp hu).sub (hp.comp hv)).1, ?_⟩
  intro x t hx ht
  refine ((hp.stable (g := g) (x := u x) (y := v x) (t := t) (u := t)
    ?_ (fun _ => 0) ?_).cast (.of_forall (by simp))).diff
  · intro i
    exact ⟨(hu i).eval hx, (hv i).eval hx,
      (((huv i).eval hx).cong (.of_forall (Complex.ofReal_sub ..))).cast
        (.of_forall (zero_add _).symm)⟩
  · exact fun i _ n h => .refl (ht i n h)

theorem GoodReal.comp_sub {f : TV ((ι → ℝ) → ℝ)} (hf : GoodReal T r f)
    (hu : ∀ i : Hy ι, GoodReal T 0 (fun x => u x i))
    (hv : ∀ i : Hy ι, GoodReal T 0 (fun x => v x i))
    (huv : ∀ i : Hy ι, GoodReal T g (fun x => u x i - v x i)) :
    GoodReal T (r + g) (fun x => f (u x) - f (v x)) :=
  .of_good (hf.good.comp_sub hu hv huv) (.of_forall fun _ _ => (Complex.ofReal_sub ..).symm)

end

open Param

variable [Scale] {p : Hy (P ι)} {x y : Hy (ι → ℝ)} {t u : Hy Tags}

theorem Quality.stable (hp : Quality l s r p) (h : Scale.Ok) (hl : l ≤ YY)
    (hx : ‖x‖ ≲[sub] 1) (hy : ‖y‖ ≲[sub] 1) (hxy : ‖x - y‖ ≲[sub] hh ^ g)
    (b : Hy (Fin 4 → ℝ))
    (ht : ∀ i : Hy (Fin 4), Ev (i ∈ s) → ∀ n : Hy ℕ, Std l n →
      (‖t i n‖ ≲[sub] hh ^ b i) ∧ (‖u i n‖ ≲[sub] hh ^ b i) ∧
      (‖t i n - u i n‖ ≲[sub] hh ^ (b i + g))) :
    ‖p x t - p y u‖ ≲[sub] hh ^ ((r + ∑ i ∈ s, b i) + g) := by
  refine ((hp.good h hl).stable (x := x) (y := y) (t := t) (u := u) (g := g)
    ?_ b (fun i hi n hn => Test.Close.iff_and.mpr (ht i hi n hn))).diff
  intro i
  refine ⟨cost_vars.mpr hx i, cost_vars.mpr hy i, cost_ok.mpr ?_⟩
  simp only [← Complex.ofReal_sub, Complex.norm_real, zero_add]
  exact (sub.of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_pi_norm (x - y) i)))).trans hxy

theorem Quality.stable_empty {f : Hy ((ι → ℝ) → ℂ)}
    (hf : Quality l ∅ r (fun x _ => f x)) (h : Scale.Ok) (hl : l ≤ YY)
    (hx : ‖x‖ ≲[sub] 1) (hy : ‖y‖ ≲[sub] 1) (hxy : ‖x - y‖ ≲[sub] hh ^ g) :
    ‖f x - f y‖ ≲[sub] hh ^ (r + g) := by
  simpa using hf.stable (t := 0) (u := 0) h hl hx hy hxy 0
    (fun i hi => (hi.exists.elim fun _ hi => (Finset.notMem_empty _ hi).elim))

end Pairs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged
