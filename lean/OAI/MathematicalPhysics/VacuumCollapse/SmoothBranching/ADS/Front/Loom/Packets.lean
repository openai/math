module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Weft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltraSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatAPI

/-!
# Moments and propagation

We ask for `L²` bounds after any word in the observables.
In the model evolution, this propagates over duration R as
long as the evolving center agrees with the symbol near it.

* `Wrapped`: all moments bounded. `Wound`: through n moments.
* `Supple.wound`, `Shaped.echo_wound`: using the commutator estimates.
* `Trail`: paths in finite spectral space.
* `Matched` (evolving centers), `Aligned` (also estimates).
* `Aligned.rate`, `propagate`: instantaneous energy and propagation.

Consequences of moment control:

* `extinguish_on`, `square_boot`: abstract bootstrap principles.
* `upgrade`: uniform-in-moment-degree polynomial losses are OK.
* `Wrapped.shift` and `Wrapped.sep`: changing center / orthogonality.
* `Wrapped.right`: moments involving right momentum as well.

Packet estimates in the sense of all moments. A spectral
assumption will give both a restriction on the center momentum
(for non-negligible packets) and an improved pointwise bound.

* `Spool`, `Ash`, `Tuned`; `freq_loc` and `Ash.spool`.
* `peak`, `tail`: peak size and tails.
* `cluster`: evaluation bound for a cluster by considering
  linear combinations, no density assumption needed.
* `Wrapped.bar`: conjugation symmetry.
* `supple_veil`: frequency cutoffs on the moment class.
* `Charged.launch`: preparing initial packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction Ultra.Grow

section

open Micro Ultra RM
open scoped ComplexConjugate Real

/-! ## The moment predicates -/

variable {ι κ : Type} {Θ : Hy (ι → Op)}
variable {b b' : Budget} {A B : Hy ℝ} {n : ℕ} {u v : Hy Line}

def Wound (b : Budget) (Θ : Hy (ι → Op)) (A : Hy ℝ) : ℕ → Hy Line → Prop
  | 0, u => Ev (FinSupp u) ∧ OBall b 1 u A
  | n + 1, u => Wound b Θ A n u ∧ ∀ i, Wound b Θ A n (Θ i u)

def Wrapped (b : Budget) (Θ : Hy (ι → Op)) (A : Hy ℝ) (u : Hy Line) : Prop :=
  ∀ n, Wound b Θ A n u

namespace Wound

theorem start (hu : Ev (FinSupp u)) (hv : OBall b 1 u A) : Wound b Θ A 0 u := ⟨hu, hv⟩

theorem step (h : Wound b Θ A n u) (g : ∀ i, Wound b Θ A n (Θ i u)) :
    Wound b Θ A (n + 1) u := ⟨h, g⟩

theorem drop (h : Wound b Θ A (n + 1) u) : Wound b Θ A n u := h.1

theorem one (h : Wound b Θ A (n + 1) u) (i : ι) : Wound b Θ A n (Θ i u) := h.2 i

theorem lower (h : Wound b Θ A n u) {m} (hm : m ≤ n) : Wound b Θ A m u := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih h.drop

theorem fin (h : Wound b Θ A n u) : Ev (FinSupp u) := (h.lower (Nat.zero_le _)).1

theorem cost (h : Wound b Θ A n u) : OBall b 1 u A := (h.lower (Nat.zero_le _)).2

end Wound

attribute [irreducible] Wound

/-- Compose a word of operators in application order. -/
def wind (Θ : ι → Op) : List ι → Line →ₗ[ℂ] Line
  | [] => .id
  | i :: l => (wind Θ l).comp (Θ i).run

theorem wind_nil (Θ : ι → Op) (u) : wind Θ [] u = u := rfl

theorem wind_cons (Θ : ι → Op) (i l u) : wind Θ (i :: l) u = wind Θ l (Θ i u) := rfl

theorem wind_append (Θ : ι → Op) (l k) (u) :
    wind Θ (l ++ k) u = wind Θ k (wind Θ l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih => exact ih (Θ i u)

theorem comb_eq (w y ξ l u) :
    comb w y ξ l u = wind (tooth w y ξ) l.reverse u := by
  induction l with
  | nil => rw [comb_nil, List.reverse_nil, wind_nil]
  | cons i l ih =>
    rw [comb_cons, List.reverse_cons, wind_append, wind_cons, wind_nil, ih]

attribute [irreducible] wind

namespace Wound

theorem many (h : Wound b Θ A n u) (l : List ι) {m} (hm : l.length + m ≤ n) :
    Wound b Θ A m (wind Θ l u) := by
  induction l generalizing u n with
  | nil =>
    simp only [wind_nil]
    exact h.lower (by simpa using hm)
  | cons i l ih =>
    rw [List.length_cons] at hm
    obtain _ | n := n
    · omega
    simp only [wind_cons]
    exact ih (h.one i) (by omega)

theorem words (h : Wound b Θ A n u) (l : List ι) (hl : l.length ≤ n) :
    Ev (FinSupp (wind Θ l u)) ∧ OBall b 1 (wind Θ l u) A :=
  have g := h.many l (m := 0) hl
  ⟨g.fin, g.cost⟩

theorem of_words (h : ∀ l : List ι, l.length ≤ n →
    Ev (FinSupp (wind Θ l u)) ∧ OBall b 1 (wind Θ l u) A) : Wound b Θ A n u := by
  induction n generalizing u with
  | zero =>
    have g := h [] (Nat.zero_le _)
    simp only [wind_nil] at g
    exact start g.1 g.2
  | succ n ih =>
    refine step (ih (fun l hl => h l (Nat.le_succ_of_le hl))) (fun i => ih fun l hl => ?_)
    simpa only [wind_cons] using h (i :: l) (Nat.succ_le_succ hl)

theorem mono (hu : Wound b Θ A n u) (h : b ≤ b') : Wound b' Θ A n u := by
  refine of_words fun l hl => ?_
  have g := hu.words l hl
  exact ⟨g.1, g.2.mono h⟩

theorem trans (hu : Wound b Θ A n u) (h : A ≲[b] B) : Wound b Θ B n u := by
  refine of_words fun l hl => ?_
  have g := hu.words l hl
  exact ⟨g.1, g.2.trans h⟩

theorem congr (hu : Wound b Θ A n u) (h : Ev (u = v)) : Wound b Θ A n v := by
  refine of_words fun l hl => ?_
  have g := hu.words l hl
  have e : Ev (wind Θ l u = wind Θ l v) := h.mono (fun h => by rw [h])
  exact ⟨(g.1.and e).mono (fun p => p.2 ▸ p.1), g.2.congr e⟩

theorem zero : Wound b Θ A n 0 := by
  refine of_words fun l hl => ?_
  simp only [map_zero]
  exact ⟨.of_forall (by exact FinSupp.zero), .zero⟩

theorem add (hu : Wound b Θ A n u) (hv : Wound b Θ A n v) : Wound b Θ A n (u + v) := by
  refine of_words fun l hl => ?_
  have g := hu.words l hl
  have g' := hv.words l hl
  simp only [map_add]
  exact ⟨(g.1.and g'.1).mono (fun p => p.1.add p.2), g.2.add g'.2⟩

theorem sub (hu : Wound b Θ A n u) (hv : Wound b Θ A n v) : Wound b Θ A n (u - v) := by
  refine of_words fun l hl => ?_
  have g := hu.words l hl
  have g' := hv.words l hl
  simp only [map_sub]
  exact ⟨(g.1.and g'.1).mono (fun p => p.1.sub p.2), g.2.sub g'.2⟩

theorem smul (hu : Wound b Θ A n u) {c : Hy ℂ} (h : ‖c‖ ≲[b] B) :
    Wound b Θ (B * A) n (c • u) := by
  refine of_words fun l hl => ?_
  have g := hu.words l hl
  simp only [map_smul]
  exact ⟨g.1.mono (fun h => h.smul _), g.2.smul h⟩

theorem sum (s : Finset κ) {f : Hy (κ → Line)}
    (h : ∀ i ∈ s, Wound b Θ A n (f i)) :
    Wound b Θ A n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Wound

namespace Wrapped

theorem fin (h : Wrapped b Θ A u) : Ev (FinSupp u) := (h 0).fin

theorem cost (h : Wrapped b Θ A u) : OBall b 1 u A := (h 0).cost

theorem one (h : Wrapped b Θ A u) (i : ι) : Wrapped b Θ A (Θ i u) :=
  fun n => (h (n + 1)).one i

theorem many (h : Wrapped b Θ A u) (l : List ι) : Wrapped b Θ A (wind Θ l u) :=
  fun n => (h (l.length + n)).many l (le_refl _)

theorem of_words (h : ∀ l : List ι, Ev (FinSupp (wind Θ l u)) ∧ OBall b 1 (wind Θ l u) A) :
    Wrapped b Θ A u := fun _ => .of_words (fun l _ => h l)

theorem mono (hu : Wrapped b Θ A u) (h : b ≤ b') : Wrapped b' Θ A u :=
  fun n => (hu n).mono h

theorem trans (hu : Wrapped b Θ A u) (h : A ≲[b] B) : Wrapped b Θ B u :=
  fun n => (hu n).trans h

theorem congr (hu : Wrapped b Θ A u) (h : Ev (u = v)) : Wrapped b Θ A v :=
  fun n => (hu n).congr h

theorem zero : Wrapped b Θ A 0 :=
  fun _ => .zero

theorem add (hu : Wrapped b Θ A u) (hv : Wrapped b Θ A v) : Wrapped b Θ A (u + v) :=
  fun n => (hu n).add (hv n)

theorem sub (hu : Wrapped b Θ A u) (hv : Wrapped b Θ A v) : Wrapped b Θ A (u - v) :=
  fun n => (hu n).sub (hv n)

theorem smul (hu : Wrapped b Θ A u) {c : Hy ℂ} (h : ‖c‖ ≲[b] B) :
    Wrapped b Θ (B * A) (c • u) :=
  fun n => (hu n).smul h

theorem sum (s : Finset κ) {f : Hy (κ → Line)}
    (h : ∀ i ∈ s, Wrapped b Θ A (f i)) :
    Wrapped b Θ A (∑ i ∈ s, f i) :=
  fun n => .sum s (fun i hi => h i hi n)

theorem build (P : Hy Line → Prop) (hu : P u)
    (h : ∀ v : Hy Line, P v → Ev (FinSupp v) ∧ OBall b 1 v A ∧ ∀ i, P (Θ i v)) :
    Wrapped b Θ A u := by
  intro n
  induction n generalizing u with
  | zero => exact .start (h _ hu).1 (h _ hu).2.1
  | succ _ ih => exact .step (ih hu) (fun i => ih ((h _ hu).2.2 i))

end Wrapped

/-! ## The energy -/

section
variable [Fintype ι]

def wad (Θ : ι → Op) : ℕ → Line → ℝ
  | 0, u => wnorm 1 u ^ 2
  | n + 1, u => wad Θ n u + ∑ i, wad Θ n (Θ i u)

theorem wad_zero (Θ : ι → Op) (u) : wad Θ 0 u = wnorm 1 u ^ 2 := by rw [wad]

theorem wad_succ (Θ : ι → Op) (n u) :
    wad Θ (n + 1) u = wad Θ n u + ∑ i, wad Θ n (Θ i u) := by rw [wad]

attribute [irreducible] wad

theorem wad_nonneg (Θ : ι → Op) (n u) : 0 ≤ wad Θ n u := by
  induction n generalizing u with
  | zero => rw [wad_zero]; exact sq_nonneg _
  | succ n ih =>
    rw [wad_succ]
    exact add_nonneg (ih _) (Finset.sum_nonneg (fun _ _ => ih _))

theorem Wound.energy (h : Wound b Θ A n u) : wad Θ n u ≲[b] A ^ 2 := by
  induction n generalizing u with
  | zero =>
    simp only [wad_zero]
    ugrow [h.cost.norm]
  | succ n ih =>
    simp only [wad_succ]
    exact (ih h.drop).add (cost_sum_real _ (fun i _ => ih (h.one i)))

theorem Wound.of_energy (hu : Ev (FinSupp u)) (cf : ∀ i, Ev ((Θ i).ColFin))
    (h : wad Θ n u ≲[b] A ^ 2) : Wound b Θ A n u := by
  induction n generalizing u with
  | zero =>
    simp only [wad_zero] at h
    exact .start hu (RBall.iff.mpr ⟨hu.mono (fun h => h.fits _), by aprice [h]⟩)
  | succ n ih =>
    simp only [wad_succ] at h
    refine .step (ih hu (.trans (.of_le (.of_forall (wad_nonneg ..)) (.of_forall ?_)) h))
      (fun i => ih (((cf i).and hu).mono fun p => p.1.ap p.2)
        (.trans (.of_le (.of_forall (wad_nonneg ..)) (.of_forall ?_)) h))
    · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => wad_nonneg ..))
    · exact le_add_of_nonneg_of_le (wad_nonneg ..)
        (Finset.single_le_sum (f := fun i => wad Θ n (Θ i u))
          (fun _ _ => wad_nonneg ..) (Finset.mem_univ i))

end

/-! ## Operators on the moment class -/

variable {p R w : Hy ℝ} {H X : Hy Op} {a : Hy Silk}

abbrev rakeTeeth (p R : ℝ) := tooth (rakeWidth p R)

def note (p R : ℝ) (a : Silk) (y : S3) (ξ : V 3) (j : Peg) : ℂ :=
  anvil p R a j y (chord p y ξ)

/-- The first commutator minus the corresponding scalar. -/
def echo (p R : ℝ) (H : Op) (a : Silk) (y : S3) (ξ : V 3) (j : Peg) (u : Line) : Line :=
  beat p R H y ξ j u - note p R a y ξ j • u

section

variable {y : Hy S3} {ξ : Hy (V 3)}

theorem Wound.first (h : Wound b (tooth w y ξ) A (n + 1) u) : First b w y ξ u A where
  fin := h.fin
  cost := h.cost
  mom j := (h.one j).cost

variable [HPeriod] [BaseAPI] [KernelAPI] [TranslateAPI]

theorem Supple.sub_wound (hx : Supple p 1 X) (ht : Taut p R)
    (f : ι → Peg) (hu : Wound b (rakeTeeth p R y ξ ∘ f) A n u) :
    Wound b (rakeTeeth p R y ξ ∘ f) A n (X u) := by
  induction n generalizing u X with
  | zero =>
    refine .start (hx.cab.mono fun h => h.ap _) ?_
    simpa only [one_mul] using ((hx.omb (by aprice [ht])).mono (Budget.base_le b)).ap hu.cost
  | succ n ih =>
    refine .step (ih hx hu.drop) (fun i => ?_)
    refine ((ih (hx.stable ht y ξ (f i)) hu.drop).add (ih hx (hu.one i))).congr
      (hu.fin.mono fun h => ?_)
    rw [ad_ap _ _ h, Function.comp_apply, sub_add_cancel]

theorem Supple.wound (hx : Supple p 1 X) (ht : Taut p R)
    (hu : Wound b (rakeTeeth p R y ξ) A n u) :
    Wound b (rakeTeeth p R y ξ) A n (X u) :=
  hx.sub_wound ht id hu

theorem Shaped.echo_wound [SnapAPI] (h : Shaped p H a) (ht : Taut p R)
    (hξ : ‖ξ‖ ≲[b] p) (j) (hu : Wound b (rakeTeeth p R y ξ) A (n + 1) u) :
    Wound b (rakeTeeth p R y ξ) A n (echo p R H a y ξ j u) := by
  induction n generalizing u with
  | zero =>
    refine .start ?_ (h.freeze hu.first ht hξ j)
    filter_upwards [hu.fin, (h.single ht y ξ j).cab] with _ hu hc
    exact (hc.ap u).sub (hu.smul _)
  | succ n ih =>
    refine .step (ih hu.drop) (fun i => ?_)
    have hd : Supple p 1 (ad (rakeTeeth p R y ξ i) (beat p R H y ξ j)) :=
      h.double ht y ξ i j
    refine ((ih (hu.one i)).add (hd.wound ht hu.drop.drop)).congr (hu.fin.mono fun hj => ?_)
    rw [echo, ad_ap _ _ hj, echo, map_sub, map_smul]
    abel

end

/-! ## Calculus on finite spectral paths

Instead of carrying a uniform support set, we restrict to paths
generated by finitely many scalar paths.
-/

inductive Trail (t : ℝ) : (ℝ → Line) → Line → Prop
  | const {u : Line} : FinSupp u → Trail t (fun _ => u) 0
  | add {f g : ℝ → Line} {u v : Line} :
    Trail t f u → Trail t g v → Trail t (fun s => f s + g s) (u + v)
  | smul {f : ℝ → Line} {u : Line} {c : ℝ → ℂ} {d : ℂ} :
    Trail t f u → HasDerivAt c d t →
    Trail t (fun s => c s • f s) (d • f t + c t • u)

namespace Trail

variable {t : ℝ} {f g : ℝ → Line} {U V : Line}

theorem fin (h : Trail t f U) (s : ℝ) : FinSupp (f s) := by
  induction h with
  | const hu => exact hu
  | add _ _ ih jh => exact ih.add jh
  | smul _ _ ih => exact ih.smul _

theorem zero : Trail t (fun _ => 0) 0 := .const .zero

theorem neg (h : Trail t f U) : Trail t (fun s => -f s) (-U) := by
  simpa using h.smul (hasDerivAt_const t (-1 : ℂ))

theorem sub (h : Trail t f U) (k : Trail t g V) :
    Trail t (fun s => f s - g s) (U - V) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem ap (h : Trail t f U) {X : Op} (hx : X.ColFin) :
    Trail t (fun s => X (f s)) (X U) := by
  induction h with
  | const hu =>
    rw [map_zero]
    exact .const (hx.ap hu)
  | add _ _ ih jh =>
    simp only [map_add]
    exact ih.add jh
  | smul _ hd ih =>
    simp only [map_add, map_smul]
    exact ih.smul hd

theorem sum (s : Finset ι) {f : ι → ℝ → Line} {v : ι → Line}
    (h : ∀ i ∈ s, Trail t (f i) (v i)) :
    Trail t (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (t := t))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem of_tone [BaseAPI] {S} (h : ∀ s, Tone S (f s))
    (hu : Tone S U) (hb : BddAbove S)
    (hd : ∀ i, HasDerivAt (fun s => f s i) (U i) t) : Trail t f U := by
  rw [funext (fun s => (h s).expansion hb), hu.expansion hb]
  exact sum _ fun i _ => by
    simpa using (Trail.const (FinSupp.unit i)).smul (hd i)

theorem linear_der (h : Trail t f U) (L : Line →ₗ[ℂ] ℂ) :
    HasDerivAt (fun s => L (f s)) (L U) t := by
  induction h with
  | const _ =>
    rw [map_zero]
    exact hasDerivAt_const ..
  | add _ _ ih jh =>
    simp only [map_add]
    exact ih.add jh
  | smul _ hd ih =>
    simp only [map_add, map_smul, smul_eq_mul]
    exact hd.mul ih

theorem pair_der (h : Trail t f U) (k : Trail t g V) :
    HasDerivAt (fun s => pair (f s) (g s)) (pair U (g t) + pair (f t) V) t := by
  induction h with
  | @const u _ =>
    rw [pair_zero_left, zero_add]
    exact k.linear_der (pairForm u)
  | add _ _ ih jh =>
    simp only [pair_add_left]
    rw [add_add_add_comm]
    exact ih.add jh
  | smul _ hd ih =>
    simp only [pair_add_left, pair_smul_left]
    rw [add_assoc, ← mul_add]
    exact (deriv_conj hd).mul ih

theorem energy_der (h : Trail t f U) :
    HasDerivAt (fun s => wnorm 1 (f s) ^ 2) (2 * (pair (f t) U).re) t := by
  have d := h.pair_der h
  rw [← conj_pair (f t) U] at d
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.add_re, Complex.conj_re, two_mul,
      fun s => ((h.fin s).fits 1).pair_self, Complex.ofReal_re] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d)

end Trail

/-! ## Matched centers -/

/-- Scalar center for a tooth. -/
def pegAt (w : ℝ) (y : S3) (ξ : V 3) : Peg → ℂ
  | .inl k => (w : ℂ)⁻¹ * ↑(y.1 k)
  | .inr i => ↑w * ↑(ξ i)

theorem tooth_diff (w y ξ z η j) :
    tooth w y ξ j = tooth w z η j - (pegAt w y ξ j - pegAt w z η j) • 1 := by
  cases j <;> simp only [tooth, pegAt, smul_sub, smul_smul, sub_smul] <;> abel

theorem tooth_diff_ap (w y ξ z η j u) :
    tooth w y ξ j u = tooth w z η j u - (pegAt w y ξ j - pegAt w z η j) • u := by
  rw [tooth_diff w y ξ z η, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap]

def pegDot (w : ℝ) (y : ℝ → S3) (ξ : ℝ → V 3) (t : ℝ) (j : Peg) :=
  deriv (fun s => pegAt w (y s) (ξ s) j) t

/-- The center evolution cancels the first commutator's leading scalar. -/
def Matched (p R : ℝ) (a : Silk) (y : ℝ → S3) (ξ : ℝ → V 3) (t : ℝ) : Prop :=
  ∀ j, ∃ d : ℂ, HasDerivAt (fun s => pegAt (rakeWidth p R) (y s) (ξ s) j) d t ∧
    ↑R * Complex.I * d = note p R a (y t) (ξ t) j

def fault (R : ℝ) (H : Op) (u v : Line) : Line :=
  (R : ℂ) • (Complex.I • v - H u)

theorem pair_move {I J : Type} (X : MatOp I J) {u} (hu : FinSupp u) (v) :
    pair (X u) v = pair u (X† v) := by
  rw [MatOp.run_dag, hu.pair_adj]

theorem pair_move' {I J : Type} (X : MatOp I J) (u) {v} (hv : FinSupp v) :
    pair (X u) v = pair u (X† v) := by
  rw [← conj_pair v, ← conj_pair (X† v), pair_move _ hv, MatOp.dag_dag]

theorem pair_real {H : Op} (h : H† = H) {u} (hu : FinSupp u) :
    (pair u (H u)).im = 0 := by
  have e := conj_pair u (H u)
  rw [pair_move _ hu, h] at e
  exact Complex.conj_eq_iff_im.mp e

theorem pair_fault (R : ℝ) {H : Op} (h : H† = H) {u} (hu : FinSupp u) (v) :
    R * (pair u v).re = (pair u (fault R H u v)).im := by
  rw [fault, pair_smul_right, pair_sub_right, pair_smul_right,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.sub_im, pair_real h hu, Complex.I_mul_im, sub_zero]

section

variable {p R : ℝ} {a : Silk} {y : ℝ → S3} {ξ : ℝ → V 3} {t : ℝ}

theorem Matched.der (h : Matched p R a y ξ t) (j) :
    HasDerivAt (fun s => pegAt (rakeWidth p R) (y s) (ξ s) j)
      (pegDot (rakeWidth p R) y ξ t j) t ∧
    ↑R * Complex.I * pegDot (rakeWidth p R) y ξ t j = note p R a (y t) (ξ t) j := by
  obtain ⟨d, hd, e⟩ := h j
  rw [pegDot, hd.deriv]
  exact ⟨hd, e⟩

def leanTooth (w : ℝ) (y : ℝ → S3) (ξ : ℝ → V 3) (t : ℝ) (j : Peg) (u v : Line) : Line :=
  tooth w (y t) (ξ t) j v - pegDot w y ξ t j • u

theorem Matched.trail [BaseAPI] [TranslateAPI] (h : Matched p R a y ξ t) (j)
    {f v} (hf : Trail t f v) :
    Trail t (fun s => rakeTeeth p R (y s) (ξ s) j (f s))
      (leanTooth (rakeWidth p R) y ξ t j (f t) v) := by
  rw [funext (fun s => tooth_diff_ap (rakeWidth p R) (y s) (ξ s) (y t) (ξ t) j (f s))]
  have d := (h.der j).1.sub_const (pegAt (rakeWidth p R) (y t) (ξ t) j)
  have k := hf.smul d
  simp only [sub_self, zero_smul, add_zero] at k
  exact (hf.ap (cf_tooth _ _ _ _)).sub k

theorem Matched.fault_eq (h : Matched p R a y ξ t) (H : Op) (j)
    {u} (hu : FinSupp u) (v) :
    fault R H (rakeTeeth p R (y t) (ξ t) j u)
        (leanTooth (rakeWidth p R) y ξ t j u v)
      = rakeTeeth p R (y t) (ξ t) j (fault R H u v) +
        echo p R H a (y t) (ξ t) j u := by
  simp only [fault, rakeTeeth, leanTooth, echo, beat, ad_ap _ _ hu, MatOp.smul_ap,
             map_sub, map_smul, smul_sub, smul_smul, ← mul_assoc, (h.der j).2]
  abel

end

/-! ## The instantaneous energy estimate -/

variable {t : Hy ℝ}

def Slope (R t A : Hy ℝ) (F : Hy (ℝ → ℝ)) : Prop :=
  Ev (DifferentiableAt ℝ F t) ∧ R * deriv F t ≲[.base] A

namespace Slope

variable {F G : Hy (ℝ → ℝ)}

theorem mk (d : Hy ℝ) (hd : Ev (HasDerivAt F d t)) (h : R * d ≲[.base] A) :
    Slope R t A F :=
  ⟨hd.mono (fun hd => hd.differentiableAt),
   .trans (.of_abs_le (hd.mono (fun hd => by rw [hd.deriv]))) h⟩

theorem trans (h : Slope R t A F) (g : A ≲[.base] B) : Slope R t B F :=
  ⟨h.1, h.2.trans g⟩

theorem add (h : Slope R t A F) (k : Slope R t A G) :
    Slope R t A (fun s => F s + G s) := by
  refine mk (deriv F t + deriv G t)
    ((h.1.and k.1).mono fun p => p.1.hasDerivAt.add p.2.hasDerivAt) ?_
  simp only [mul_add]
  exact h.2.add k.2

theorem total [Fintype ι] {F : Hy (ι → ℝ → ℝ)} (h : ∀ i, Slope R t A (F i)) :
    Slope R t A (fun s => ∑ i, F i s) := by
  refine mk (∑ i, deriv (F i) t) ?_ ?_
  · have e : Ev (∀ i, DifferentiableAt ℝ (F i) t) :=
      Filter.eventually_all.mpr (fun i => (h i).1)
    exact e.mono fun d => HasDerivAt.fun_sum (fun i _ => (d i).hasDerivAt)
  · simp only [Finset.mul_sum]
    exact cost_sum_real _ (fun i _ => (h i).2)

theorem energy {f : Hy (ℝ → Line)}
    (hd : Ev (Trail t f v)) (hs : Ev (H† = H))
    (hu : OBall .base 1 (f t) A)
    (hf : OBall .base 1 (fault R H (f t) v) A) :
    Slope R t (A ^ 2) (fun s => wnorm 1 (f s) ^ 2) := by
  refine mk _ (hd.mono (fun h => h.energy_der)) ?_
  have e : Ev (R * (pair (f t) v).re = (pair (f t) (fault R H (f t) v)).im) := by
    filter_upwards [hd, hs] with _ hd hs using pair_fault R hs (hd.fin t) v
  have i : (pair (f t) (fault R H (f t) v)).im ≲[.base] A * A :=
    .trans (.of_abs_le (.of_forall ((Complex.abs_im_le_norm _).trans (le_abs_self _))))
      (cost_pair hu hf)
  aprice [e, i]

end Slope

abbrev teethAt (p R : ℝ) (y : ℝ → S3) (ξ : ℝ → V 3) (t : ℝ) :=
  rakeTeeth p R (y t) (ξ t)

variable {y : Hy (ℝ → S3)} {ξ : Hy (ℝ → V 3)} {f : Hy (ℝ → Line)}

section

variable [HPeriod]

/-- Hypotheses on the Hamiltonian, at one instant. -/
structure Aligned (p R : Hy ℝ) (y : Hy (ℝ → S3)) (ξ : Hy (ℝ → V 3))
    (t : Hy ℝ) (H : Hy Op) : Prop where
  self : Ev (H† = H)
  shape : ∃ a : Hy Silk, Shaped p H a ∧ Ev (Matched p R a y ξ t)
  freq : ‖ξ t‖ ≲[.base] p

variable [BaseAPI] [KernelAPI] [TranslateAPI] [SnapAPI]

theorem Aligned.slope (h : Aligned p R y ξ t H) (ht : Taut p R)
    (hd : Ev (Trail t f v))
    (hu : Wound .base (teethAt p R y ξ t) A n (f t))
    (hf : Wound .base (teethAt p R y ξ t) A n (fault R H (f t) v)) :
    Slope R t (A ^ 2) (fun s => wad (teethAt p R y ξ s) n (f s)) := by
  induction n generalizing f v with
  | zero =>
    simp only [wad_zero]
    exact .energy hd h.self hu.cost hf.cost
  | succ n ih =>
    simp only [wad_succ]
    refine (ih hd hu.drop hf.drop).add (.total (fun j => ?_))
    obtain ⟨a, ha, hm⟩ := h.shape
    refine ih (v := leanTooth (rakeWidth p R) y ξ t j (f t) v) ?_ (hu.one j) ?_
    · filter_upwards [hm, hd] with _ hm hd using hm.trail j hd
    · refine ((hf.one j).add (ha.echo_wound ht h.freq j hu)).congr ?_
      filter_upwards [hm, hu.fin] with _ hm hu using (hm.fault_eq H j hu v).symm

/-- The instantaneous energy estimate on a true solution. -/
theorem Aligned.rate (h : Aligned p R y ξ t H) (ht : Taut p R)
    (hd : Ev (Trail t f v)) (hv : Ev (Complex.I • v = H (f t))) (n) :
    Slope R t (wad (teethAt p R y ξ t) n (f t))
      (fun s => wad (teethAt p R y ξ s) n (f s)) := by
  have e : Ev (0 ≤ wad (teethAt p R y ξ t) n (f t)) := .of_forall (wad_nonneg ..)
  refine (h.slope (A := √(wad (teethAt p R y ξ t) n (f t))) ht hd ?_ ?_).trans
    (by aprice [e])
  · exact .of_energy (hd.mono (fun h => h.fin _)) (fun j => .of_forall (cf_tooth _ _ _ _))
      (by aprice [e])
  · exact Wound.zero.congr (hv.mono (fun h => by rw [fault, h, sub_self, smul_zero]))

end

/-! ## Grönwall -/

theorem grow_unit (G d : ℝ → ℝ) (C : ℝ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (d t) t)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≤ C * G t) :
    G 1 ≤ rexp C * G 0 := by
  let F (t : ℝ) := rexp (C * (1 - t)) * G t
  have k t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt F (rexp (C * (1 - t)) * (d t - C * G t)) t := by
    have e (x : ℝ) : x * (d t - C * G t) = x * (C * -1) * G t + x * d t := by ring
    rw [e]
    exact (((hasDerivAt_id' t).const_sub 1).const_mul C).exp.mul (hd t ht)
  have am : AntitoneOn F (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (k t ht).continuousAt.continuousWithinAt)
      (fun t ht => (k t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (h t (interior_subset ht))))
  simpa [F] using am ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

theorem grow_seg (G : ℝ → ℝ) (s t C : ℝ)
    (hd : ∀ z ∈ Set.uIcc s t, DifferentiableAt ℝ G z)
    (h : ∀ z ∈ Set.uIcc s t, deriv G z * (t - s) ≤ C * G z) :
    G t ≤ rexp C * G s := by
  let r (u) := s + u * (t - s)
  have mem u (hu : u ∈ Set.Icc (0 : ℝ) 1) : r u ∈ Set.uIcc s t := by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨u, hu, rfl⟩
  have d u : HasDerivAt r (t - s) u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (t - s)).const_add s
  simpa [r] using grow_unit (G ∘ r) (fun u => deriv G (r u) * (t - s)) C
    (fun u hu => (hd _ (mem u hu)).hasDerivAt.comp u (d u))
    (fun u hu => h _ (mem u hu))

variable {s : Hy ℝ}

theorem grow_bound (G : Hy (ℝ → ℝ)) (hn : Ev (∀ z, 0 ≤ G z))
    (h : ∀ z : Hy ℝ, Ev (z ∈ Set.uIcc s t) → Slope R z (G z) G)
    (hst : t - s ≲[.base] R) :
    G t ≲[.base] G s := by
  obtain ⟨C, hc, _, hg⟩ := Budget.base.uniform (fun z => z ∈ Set.uIcc s t)
    (fun z => deriv G z * (t - s)) G
    (fun z hz => by aprice [hst, (h z hz).2])
  have hd : Ev (∀ z ∈ Set.uIcc s t, DifferentiableAt ℝ G z) :=
    ev_forall.mpr (fun z => ev_imp.mpr (fun hz => (h z hz).1))
  have k : Ev (G t ≤ rexp C * G s) := by
    filter_upwards [hg, hd, hn] with _ hg hd hn
    exact grow_seg G s t C hd (fun z hz => (le_abs_self _).trans
      (by simpa only [abs_of_nonneg (hn z)] using hg z hz))
  refine .trans (.of_le (hn.all t) k) ?_
  aprice [hc]

variable [HPeriod] [BaseAPI] [KernelAPI] [TranslateAPI] [SnapAPI]

/-- Transport moment bounds along a trajectory. -/
theorem propagate (ht : Taut p R) (hst : t - s ≲[.base] R)
    (h : ∀ z : Hy ℝ, Ev (z ∈ Set.uIcc s t) →
      ∃ (H : Hy Op) (v : Hy Line), Aligned p R y ξ z H ∧
        Ev (Trail z f v) ∧ Ev (Complex.I • v = H (f z)))
    (hu : Wrapped b (teethAt p R y ξ s) A (f s)) :
    Wrapped b (teethAt p R y ξ t) A (f t) := by
  have hf : Ev (FinSupp (f t)) := by
    obtain ⟨_, _, _, hd, _⟩ := h t (.of_forall Set.right_mem_uIcc)
    exact hd.mono (fun h => h.fin _)
  intro n
  refine .of_energy hf (fun j => .of_forall (cf_tooth _ _ _ _)) ?_
  let G : Hy (ℝ → ℝ) := fun z => wad (teethAt p R y ξ z) n (f z)
  have k := grow_bound G (.of_forall (fun z => wad_nonneg ..)) ?_ hst
  · exact (k.mono (Budget.base_le b)).trans (hu n).energy
  · intro z hz
    obtain ⟨H, v, ha, hd, hv⟩ := h z hz
    exact ha.rate ht hd hv n

end

section

open Micro Ultra RM
open scoped ComplexConjugate Real

/-! ## Moment upgrades

All standard moments are controlled. This has some strong
consequences once losses can be subpower. We will use a simple
bootstrap principle: in a family uniformly controlled by
one fixed polynomial, if any large value could be amplified by
a power (to another value in the family), there can be no
such large value to begin with.
-/

section

variable [Request] [Design] [Scene]

theorem huge_inv : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨y, hy⟩ := std_zero_iff.mp hx
  price [hy]

variable {D C : Hy ℝ}

theorem overtake (hd : 1 ≺[faint] D) (hc : C ≲[coarse] 1) :
    ∃ n : ℕ, C ≺[faint] D ^ n := by
  have hx : Huge 0 |D| := by
    intro x h
    obtain ⟨y, hy⟩ := std_zero_iff.mp h
    aprice [hd, hy]
  have hc' : C ≲[Budget.poly 0 |D|] 1 :=
    hc.mono ((huge_inv.poly_le_iff_lt hx).mpr (by aprice [hd]))
  obtain ⟨r, hr, e⟩ := hx.poly_ok_iff.mp ((Budget.bound_one _).mp hc')
  obtain ⟨a, ha⟩ := std_zero_iff.mp hr
  obtain ⟨n, hn⟩ := exists_nat_gt a
  have g : Ev (|C| ≤ |D ^ n|) := by
    filter_upwards [e, ha, hx.one_lt] with _ e ha h
    rw [ha] at e
    rw [abs_pow, ← Real.rpow_natCast]
    exact e.trans (Real.rpow_le_rpow_of_exponent_le h.le hn.le)
  refine ⟨n + 1, ?_⟩
  have g' : Ev (D ^ n ≠ 0) := by aprice [hd]
  simp only [pow_succ]
  aprice [g, g', hd]

universe u

theorem extinguish_on (hd : 1 ≺[faint] D) (hc : C ≲[coarse] 1)
    {α : Type u} (P : α → Prop) (val : α → Hy ℝ)
    (cost : ∀ i, P i → val i ≲[faint] C)
    (amp : ∀ i, P i → ∃ j, P j ∧ D * val i ≲[faint] val j)
    {i} (hi : P i) : val i ≺[coarse] 1 := by
  intro h
  obtain ⟨n, hn⟩ := overtake hd (show C / val i ≲[coarse] 1 by aprice [hc, h])
  have k (r : ℕ) : ∃ y, P y ∧ D ^ r * val i ≲[faint] val y := by
    induction r with
    | zero => exact ⟨i, hi, by ugrow []⟩
    | succ r ih =>
      obtain ⟨y, py, hy⟩ := ih
      obtain ⟨z, pz, hz⟩ := amp y py
      exact ⟨z, pz, by simp only [pow_succ]; aprice [hy, hz]⟩
  obtain ⟨y, py, hy⟩ := k n
  aprice [h, hn, hy, cost y py]

theorem square_boot (hc : C ≲[coarse] 1) {α : Type u} (val : α → Hy ℝ)
    (cost : ∀ i, val i ≲[faint] C)
    (sq : ∀ i, ∃ j, val i ^ 2 ≲[faint] val j)
    (i) : val i ≲[faint] 1 := by
  by_contra h
  have hd : 1 ≺[faint] val i := h
  have k := extinguish_on hd hc (fun j => val i ≲[faint] val j) val
    (fun j _ => cost j) ?_ (i := i) (.refl _)
  · aprice [hd, k]
  · intro j hj
    obtain ⟨k, hk⟩ := sq j
    exact ⟨k, by aprice [hd, hj, hk]⟩

end

variable {ι : Type}

/-- Self-adjoint on finite vectors. -/
def Balanced (Θ : ι → Op) : Prop :=
  ∀ i, (Θ i).ColFin ∧ (Θ i)† = Θ i

theorem Balanced.wind_fin {Θ : ι → Op} (h : Balanced Θ) {u} (hu : FinSupp u)
    (l : List ι) : FinSupp (wind Θ l u) := by
  induction l generalizing u with
  | nil => rwa [wind_nil]
  | cons i l ih => rw [wind_cons]; exact ih ((h i).1.ap hu)

theorem Balanced.move {Θ : ι → Op} (h : Balanced Θ) {u} (hu : FinSupp u)
    (l : List ι) (v) :
    pair (wind Θ l u) v = pair u (wind Θ l.reverse v) := by
  induction l generalizing u with
  | nil => rw [wind_nil, List.reverse_nil, wind_nil]
  | cons i l ih =>
    rw [wind_cons, ih ((h i).1.ap hu), pair_move _ hu, (h i).2,
        List.reverse_cons, wind_append, wind_cons, wind_nil]

theorem Balanced.double {Θ : ι → Op} (h : Balanced Θ) {u} (hu : FinSupp u)
    (l : List ι) :
    wnorm 1 (wind Θ l u) ^ 2 ≤ wnorm 1 u * wnorm 1 (wind Θ (l ++ l.reverse) u) := by
  have e := (hu.fits 1).self.pair_le_one ((h.wind_fin hu (l ++ l.reverse)).fits 1).self
  rw [wind_append, ← h.move hu, ((h.wind_fin hu l).fits 1).pair_self,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at e
  rwa [wind_append]

variable {Θ : Hy (ι → Op)} {C : Hy ℝ} {u v : Hy Line}

theorem upgrade [Request] [Design] [Scene]
    (hb : Ev (Balanced Θ)) (hu : Ev (FinSupp u)) (cost : wnorm 1 u ≲[faint] 1)
    (hc : C ≲[coarse] 1)
    (crude : ∀ l : List ι, wnorm 1 (wind Θ l u) ≲[faint] C) :
    Wrapped faint Θ 1 u := by
  refine .of_words fun l => ?_
  have hf := (hb.and hu).mono (fun p => p.1.wind_fin p.2 l)
  refine ⟨hf, RBall.iff.mpr ⟨hf.mono (fun h => h.fits _),
    square_boot hc (fun l => wnorm 1 (wind Θ l u)) crude ?_ l⟩⟩
  intro w
  refine ⟨w ++ w.reverse, .trans
    (.of_le (.of_forall (sq_nonneg _)) ((hb.and hu).mono (fun p => p.1.double p.2 w)))
    (by ugrow [cost])⟩

theorem Wrapped.upgrade [Request] [Design] [Scene]
    (h : Wrapped faint Θ C u) (hb : Ev (Balanced Θ))
    (cost : wnorm 1 u ≲[faint] 1) (hc : C ≲[coarse] 1) :
    Wrapped faint Θ 1 u :=
  Loom.upgrade hb h.fin cost hc (fun l => (h.many l).cost.norm)

theorem balanced_tooth [BaseAPI] [TranslateAPI] (w y ξ) :
    Balanced (tooth w y ξ) :=
  fun _ => ⟨cf_tooth _ _ _ _, dag_tooth ..⟩

/-! ## Moment centers -/

variable {w : Hy ℝ} {y z : Hy S3} {ξ η : Hy (V 3)}

theorem Wrapped.shift_by {b : Budget} (h : Wrapped b (tooth w y ξ) C u)
    (g : ∀ j : Peg, ‖pegAt w z η j - pegAt w y ξ j‖ ≲[b] 1) :
    Wrapped b (tooth w z η) C u := by
  refine .build (Wrapped b (tooth w y ξ) C) h (fun v hv => ⟨hv.fin, hv.cost, fun j => ?_⟩)
  exact ((hv.one j).sub ((hv.smul (g j)).trans (by ugrow []))).congr
    (.of_forall (tooth_diff_ap ..).symm)

theorem Wrapped.shift {b : Budget} (h : Wrapped b (tooth w y ξ) C u)
    (hy : dist z y ≲[b] w) (he : w * ‖η - ξ‖ ≲[b] 1) :
    Wrapped b (tooth w z η) C u := by
  refine h.shift_by ?_
  rintro (k|i)
  · simp only [pegAt, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, ← Complex.ofReal_sub]
    have g : ‖z.1 k - y.1 k‖ ≲[b] w := .trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall ?_)) hy
    · aprice [g]
    · intro _
      change _ ≤ dist z.1 y.1
      rw [dist_eq_norm]
      exact norm_le_pi_norm (z.1 - y.1) k
  · simp only [pegAt, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    have g : Ev (‖η i - ξ i‖ ≤ ‖η - ξ‖) := .of_forall (norm_le_pi_norm (η - ξ) i)
    aprice [g, he]

section
variable [TranslateAPI]

theorem pair_gap (w y ξ z η j) {u} (hu : FinSupp u) (v) :
    ‖pegAt w z η j - pegAt w y ξ j‖ * ‖pair u v‖ ≤
      ‖pair (tooth w y ξ j u) v‖ + ‖pair u (tooth w z η j v)‖ := by
  refine le_trans (le_of_eq ?_) (norm_sub_le ..)
  rw [pair_move _ hu, dag_tooth, tooth_diff_ap w z η y ξ, pair_sub_right, pair_smul_right,
      sub_sub_cancel, norm_mul]

variable [Request] [Design] [Scene]

theorem Wrapped.sep_by (hu : Wrapped faint (tooth w y ξ) 1 u)
    (hv : Wrapped faint (tooth w z η) 1 v)
    (j : Peg) (hd : 1 ≺[faint] ‖pegAt w z η j - pegAt w y ξ j‖) :
    ‖pair u v‖ ≺[coarse] 1 := by
  refine extinguish_on hd (Budget.Bound.refl (b := coarse) 1)
    (fun p : Hy (Line × Line) =>
      Wrapped faint (tooth w y ξ) 1 p.1 ∧ Wrapped faint (tooth w z η) 1 p.2)
    (fun p => ‖pair p.1 p.2‖) ?_ ?_ (i := (u, v)) ⟨hu, hv⟩
  · exact fun _ h => (cost_pair h.1.cost h.2.cost).trans (by ugrow [])
  · rintro p ⟨h, k⟩
    have e := h.fin.mono (fun h => pair_gap w y ξ z η j h p.2)
    have alt : Ev (‖pair p.1 (tooth w z η j p.2)‖ ≤ ‖pair (tooth w y ξ j p.1) p.2‖) ∨
        Ev (‖pair (tooth w y ξ j p.1) p.2‖ ≤ ‖pair p.1 (tooth w z η j p.2)‖) :=
      ev_or.mp (.of_forall (le_total ..))
    rcases alt with a|a
    · exact ⟨(tooth w y ξ j p.1, p.2), ⟨h.one j, k⟩, by aprice [e, a]⟩
    · exact ⟨(p.1, tooth w z η j p.2), ⟨h, k.one j⟩, by aprice [e, a]⟩

theorem Wrapped.sep (hu : Wrapped faint (tooth w y ξ) 1 u)
    (hv : Wrapped faint (tooth w z η) 1 v) (hd : 1 ≺[faint] w * ‖η - ξ‖) :
    ‖pair u v‖ ≺[coarse] 1 := by
  obtain ⟨i, hi⟩ := maximal_coord (η - ξ)
  refine hu.sep_by hv (.inr i) ?_
  simp only [pegAt, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real]
  simp only [Pi.sub_apply] at hi
  aprice [hi, hd]

end

/-! ## Right momenta on the moment class -/

abbrev dial (k : Fin 4) : LFour := ContinuousLinearMap.proj k

theorem shade_cm (L : LFour) : Cm S3 1 (shade L) :=
  sph.cm_incl.postcomp (Complex.ofRealCLM.comp L).contDiff

theorem hod_r_comm [BaseAPI] (k i) :
    sframeOp i ⊚ hod k - hod k ⊚ sframeOp i =
      tint (shade (knotBase k (axis i))) := by
  rw [hod]
  refine (comm_sframeOp_sscalarOp (shade_cm (dial k)) i).trans ?_
  refine congrArg tint (funext fun x => ?_)
  refine (frD_clm S3.frame sph.cm_incl.cmAt
    (Complex.ofRealCLM.comp (dial k)) i).trans ?_
  change (Qderiv i sph.incl x k : ℂ) = _
  rw [Qderiv_incl]
  change _ = (knotBase k (axis i) x.1 : ℂ)
  rw [knotBase, knot_apply, mulQL_apply, pureQL_apply]
  rfl

theorem hod_l_comm [TranslateAPI] (k i) :
    rightGen i ⊚ hod k - hod k ⊚ rightGen i =
      tint (shade ((dial k).comp (twist i))) := by
  rw [hod]
  refine (comm_rightGen_sscalarOp (shade_cm (dial k)) i).trans ?_
  refine congrArg tint (funext fun x => ?_)
  rw [← ink_eq (shade_cm (dial k)), ink]
  exact (shade_der (dial k) x i).deriv

theorem ad_flip (A B : Op) : ad A B = -ad B A := by
  rw [ad, ad, neg_sub]

theorem ad_left (A B : Op) (c : ℂ) : ad (A - c • 1) B = ad A B := by
  rw [ad_sub, ad_smul, ad_one, smul_zero, sub_zero]

theorem ad_right (A B : Op) (c : ℂ) : ad A (B - c • 1) = ad A B := by
  rw [ad_flip, ad_left, ← ad_flip]

theorem pos_ad (X Z : Op) {w : ℝ} (hw : w ≠ 0) (y ξ k) (c : ℂ)
    (h : X ⊚ hod k - hod k ⊚ X = Z) :
    ad (tooth w y ξ (.inl k)) ((w : ℂ) • ((-Complex.I) • X - c • 1)) =
      Complex.I • Z := by
  rw [tooth, ad_smul, ad_left, ad_scal, ad_right, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hw), one_smul, ad_scal, ad_flip, ad, h, neg_smul_neg]

theorem pos_ad_l [TranslateAPI] {w : ℝ} (hw : w ≠ 0) (y ξ k i) :
    ad (tooth w y ξ (.inl k)) (tooth w y ξ (.inr i)) =
      Complex.I • tint (shade ((dial k).comp (twist i))) := by
  rw [tooth.eq_2, rod]
  exact pos_ad _ _ hw _ _ _ _ (hod_l_comm ..)

theorem pos_ad_r [BaseAPI] {w : ℝ} (hw : w ≠ 0) (y ξ ζ k i) :
    ad (tooth w y ξ (.inl k)) (toothR w ζ i) =
      Complex.I • tint (shade (knotBase k (axis i))) :=
  pos_ad _ _ hw _ _ _ _ (hod_r_comm ..)

theorem mixed_ad [TranslateAPI] (w y ξ ζ j i) :
    ad (tooth w y ξ (.inr j)) (toothR w ζ i) = 0 := by
  rw [tooth, toothR, ad_smul, ad_left, ad_scal, ad_right, ad_scal, rod, ad_smul,
      ad, sframeOp_rightGen, sub_self]
  simp only [smul_zero]

theorem cf_toothR [BaseAPI] (w ζ i) : (toothR w ζ i).ColFin :=
  (((colFin_sframeOp i).smul _).sub (.smul .one _)).smul _

theorem shade_op (L : LFour) :
    tint (shade L) = ∑ k, (L (Pi.single k 1) : ℂ) • hod k := by
  unfold tint
  simp_rw [hod, ← map_smul sscalarOp, ← map_sum]
  refine congrArg _ (funext fun x => ?_)
  have g : ∑ k, x.1 k • Pi.single k (1 : ℝ) = x.1 := by
    funext i
    simp [Pi.single_apply]
  rw [shade]
  conv_lhs => rw [← g]
  simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul,
             Finset.sum_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

theorem hod_center {w : ℝ} (hw : w ≠ 0) (y ξ k u) :
    hod k u = (w : ℂ) • tooth w y ξ (.inl k) u + (y.1 k : ℂ) • u := by
  rw [tooth, MatOp.smul_ap, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hw),
      one_smul, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap, sub_add_cancel]

variable {b : Budget} {n : ℕ}

theorem Wound.scale (h : Wound b Θ C n u)
    {c : Hy ℂ} (hc : ‖c‖ ≲[b] 1) : Wound b Θ C n (c • u) :=
  (h.smul hc).trans (by ugrow [])

theorem coord_bound (k : Fin 4) (y : Hy S3) : ‖y.1 k‖ ≲[.base] 1 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..))) (val_bound y)

theorem Wound.coord (h : Wound b Θ C n u) (hw : Ev (0 < w)) (low : w ≲[b] 1)
    (k) (hp : Wound b Θ C n (tooth w y ξ (.inl k) u)) :
    Wound b Θ C n (hod k u) := by
  have h₁ : ‖(w : ℂ)‖ ≲[b] 1 := by simp only [Complex.norm_real]; ugrow [low]
  have h₂ : ‖(y.1 k : ℂ)‖ ≲[b] 1 := by
    simp only [Complex.norm_real]
    exact (coord_bound _ y).mono (Budget.base_le b)
  exact ((hp.scale h₁).add (h.scale h₂)).congr
    (hw.mono fun g => (hod_center g.ne' y ξ k u).symm)

theorem Wound.shade_op' (g : ∀ k : Fin 4, Wound b Θ C n (hod k u)) (L : LFour) :
    Wound b Θ C n (tint (shade L) u) := by
  simp only [shade_op, MatOp.sum_ap, MatOp.smul_ap]
  exact .sum _ (fun k _ => (g k).scale (by ugrow []))

theorem Wound.shade_ap (h : Wound b Θ C n u) (hw : Ev (0 < w)) (low : w ≲[b] 1)
    (hp : ∀ k, Wound b Θ C n (tooth w y ξ (.inl k) u)) (L : LFour) :
    Wound b Θ C n (tint (shade L) u) :=
  Wound.shade_op' (fun k => h.coord hw low k (hp k)) L

variable [BaseAPI] [TranslateAPI]

theorem Wound.ad_r (h : Wound b (tooth w y ξ) C (n + 1) u)
    (hw : Ev (0 < w)) (low : w ≲[b] 1) (ζ : Hy (V 3)) (j i) :
    Wound b (tooth w y ξ) C n (ad (tooth w y ξ j) (toothR w ζ i) u) := by
  cases j with
  | inl k =>
    have g := h.drop.shade_ap hw low (fun k => h.one (.inl k)) (knotBase k (axis i))
    refine (g.scale (c := Complex.I) (by ugrow [])).congr (hw.mono (fun h => ?_))
    rw [pos_ad_r h.ne', MatOp.smul_ap]
  | inr j =>
    simp only [mixed_ad, MatOp.zero_ap]
    exact .zero

theorem Wound.right (h : Wound b (tooth w y ξ) C (n + 1) u)
    (hw : Ev (0 < w)) (low : w ≲[b] 1) (hξ : w ^ 2 * ‖ξ‖ ≲[b] 1) (i) :
    Wound b (tooth w y ξ) C n (toothR w (rightAt y ξ) i u) := by
  induction n generalizing u with
  | zero =>
    exact .start (h.fin.mono (fun h => (cf_toothR _ _ _).ap h)) (h.first.toothR_cost hw hξ i)
  | succ n ih =>
    refine .step (ih h.drop) (fun j => ?_)
    exact ((h.drop.ad_r hw low _ j i).add (ih (h.one j))).congr
      (h.fin.mono (fun h => by rw [ad_ap _ _ h, sub_add_cancel]))

theorem Wrapped.right (h : Wrapped b (tooth w y ξ) C u)
    (hw : Ev (0 < w)) (low : w ≲[b] 1) (hξ : w ^ 2 * ‖ξ‖ ≲[b] 1) (i) :
    Wrapped b (tooth w y ξ) C (toothR w (rightAt y ξ) i u) :=
  fun _ => (h _).right hw low hξ i

end

open Micro Ultra RM MeasureTheory
open scoped ComplexConjugate Real

/-! ## Spectral estimates -/

section
variable {u v : Line} {a b : ℝ}

theorem wnorm_dom {I : Type} {v : Arr I} {w z : Wt I} {c : ℝ}
    (h : Fits w v) (hc : 0 ≤ c)
    (g : ∀ i, v i ≠ 0 → z i ≤ c * w i) :
    wnorm z v ≤ c * wnorm w v := by
  refine (h.self.dom_mul hc ?_).wnorm_le
  intro i
  by_cases e : v i = 0
  · simp [e]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (g i e) (norm_nonneg _)

theorem wnorm_smul {I : Type} {w : Wt I} {v : Arr I} (h : Fits w v) (c : ℂ) :
    wnorm w (c • v) = ‖c‖ * wnorm w v := by
  rcases eq_or_ne c 0 with rfl|hc
  · simp
  refine (h.self.smul _).wnorm_le.antisymm ?_
  have g := ((h.smul c).self.smul c⁻¹).wnorm_le
  rw [inv_smul_smul₀ hc, norm_inv] at g
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp g

variable [BaseAPI]

theorem Tone.upper (h : Tone (Set.Iic b) u) (hb : 0 ≤ b) :
    wnorm (spat 1) u ≤ b * wnorm 1 u := by
  refine wnorm_dom ((h.fin bddAbove_Iic).fits _) hb ?_
  intro i hi
  rw [Wt.one_apply, mul_one, spat_apply, Real.rpow_one]
  exact h hi

theorem Tone.upper2 (h : Tone (Set.Iic b) u) :
    wnorm (spat 2) u ≤ b ^ 2 * wnorm 1 u := by
  refine wnorm_dom ((h.fin bddAbove_Iic).fits _) (sq_nonneg b) ?_
  intro i hi
  rw [Wt.one_apply, mul_one, spat_apply, Real.rpow_two]
  exact pow_le_pow_left₀ (slam_pos _).le (h hi) _

theorem Tone.lower (h : Tone (Set.Icc a b) u) (ha : 0 < a) :
    a * wnorm 1 u ≤ wnorm (spat 1) u := by
  rw [← le_inv_mul_iff₀ ha]
  refine wnorm_dom ((h.fin bddAbove_Icc).fits _) (by positivity) ?_
  intro i hi
  rw [Wt.one_apply, spat_apply, Real.rpow_one, le_inv_mul_iff₀ ha, mul_one]
  exact (h hi).1

theorem Tone.bernstein (h : Tone (Set.Iic b) u) (hb : 1 ≤ b) (x : S3) :
    ‖face x u‖ ≤ 16 * (b * √b) * wnorm 1 u := by
  have f := h.fin bddAbove_Iic
  rw [face_def]
  exact (norm_le_pi_norm ..).trans
    (norm_stoFn_scaled hb (f.fits _).self ((f.fits _).self.mono h.upper2) x)

end

section

variable [TranslateAPI]

theorem gen_energy : Energy (spat 1) 1 (rightGen (I := Unit)) := by
  simpa only [one_mul] using energy_rightGen (I := Unit) (w := 1) (fun _ _ _ => rfl)

variable {u : Line}

theorem rod_wnorm (hu : FinSupp u) (i) :
    wnorm 1 (rod i u) = wnorm 1 (rightGen i u) := by
  rw [rod, MatOp.smul_ap, wnorm_smul (((colFin_rightGen i).ap hu).fits _), norm_neg,
      Complex.norm_I, one_mul]

theorem rod_le [BaseAPI] (hu : FinSupp u) (i) :
    wnorm 1 (rod i u) ≤ wnorm (spat 1) u := by
  rw [rod_wnorm hu]
  exact (gen_energy.ap i (hu.fits _).self).wnorm_le

theorem rod_high (hu : FinSupp u)
    (h : wnorm 1 u ≤ wnorm (spat 1) u / 8) :
    ∃ i, 9 * wnorm (spat 1) u / 16 ≤ wnorm 1 (rod i u) := by
  simp only [rod_wnorm hu]
  by_contra! g
  have e := gen_energy.wnorm_sq (hu.fits _)
  have q := add_lt_add_of_le_of_lt
    (pow_le_pow_left₀ (wnorm_nonneg ..) h 2)
    (Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty fun i _ =>
      pow_lt_pow_left₀ (g i) (wnorm_nonneg ..) (show (2:ℕ) ≠ 0 from by decide))
  rw [← e] at q
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at q
  linarith only [q, sq_nonneg (wnorm (spat 1) u)]

omit [TranslateAPI] in
theorem wnorm_rev {u v : Line} (hu : FinSupp u) (hv : FinSupp v) :
    |wnorm 1 u - wnorm 1 v| ≤ wnorm 1 (u - v) := by
  have h := ((hu.sub hv).fits 1).self
  have a := (h.add (hv.fits _).self).wnorm_le
  have b := ((hu.fits _).self.sub h).wnorm_le
  rw [sub_add_cancel] at a
  rw [sub_sub_cancel] at b
  exact abs_le.mpr ⟨by linarith only [b], by linarith only [a]⟩

variable [BaseAPI] {a b : ℝ} {ξ : V 3}

theorem Tone.rod_gap (h : Tone (Set.Icc a b) u) (ha : 8 ≤ a) (hab : a ≤ b)
    (hg : ‖ξ‖ ≤ a / 2 ∨ 2 * b ≤ ‖ξ‖) :
    ∃ i, (a * wnorm 1 u) / 16 ≤ |wnorm 1 (rod i u) - ‖ξ i‖ * wnorm 1 u| := by
  have f := h.fin bddAbove_Icc
  have na : 0 < a := by linarith only [ha]
  have n := wnorm_nonneg 1 u
  rcases hg with g|g
  · have low := h.lower na
    obtain ⟨i, hi⟩ := rod_high f
      (by linarith only [low, mul_le_mul_of_nonneg_right ha n])
    have k := mul_le_mul_of_nonneg_right ((norm_le_pi_norm ξ i).trans g) n
    exact ⟨i, le_trans (by linarith only [k, hi, low]) (le_abs_self _)⟩
  · obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖ξ i‖) Finset.univ_nonempty
    have high : 2 * b ≤ ‖ξ i‖ := g.trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ j)))
    have low := (rod_le f i).trans
      ((h.mono Set.Icc_subset_Iic_self).upper (na.le.trans hab))
    refine ⟨i, le_trans ?_ (neg_le_abs _)⟩
    have e : a / 16 + b ≤ ‖ξ i‖ := by linarith only [high, hab, ha]
    linarith only [low, mul_le_mul_of_nonneg_right e n]

theorem Tone.gap (h : Tone (Set.Icc a b) u) (ha : 8 ≤ a) (hab : a ≤ b)
    (hg : ‖ξ‖ ≤ a / 2 ∨ 2 * b ≤ ‖ξ‖) (w y) :
    ∃ i, ‖w‖ * ((a * wnorm 1 u) / 16) ≤ wnorm 1 (tooth w y ξ (.inr i) u) := by
  have f := h.fin bddAbove_Icc
  obtain ⟨i, hi⟩ := h.rod_gap ha hab hg
  refine ⟨i, ?_⟩
  have hv := (cf_rod i).ap f
  rw [tooth, MatOp.smul_ap, MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap,
      wnorm_smul ((hv.sub (f.smul _)).fits _), Complex.norm_real]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (wnorm_rev hv (f.smul _))) (norm_nonneg _)
  rw [wnorm_smul (f.fits _), Complex.norm_real]
  exact hi

end

/-! ## Spectral scale -/

variable {p R : Hy ℝ}
variable {u v : Hy Line}
variable {y : Hy S3} {ξ : Hy (V 3)}

section
variable [Request] [Design] [Scene]

theorem small_rake (h : RakeScale p R) : Ev (0 < rakeWidth p R ∧ rakeWidth p R ≤ 1) := by
  aprice [taut h]

theorem drift_high (h : RakeScale p R) : 1 ≺[faint] drift p R := by
  aprice [taut h, h.high]

/-- Supported up to frequency p (with base losses). -/
def Tuned (p : Hy ℝ) (u : Hy Line) : Prop :=
  ∃ a : Hy ℝ, Ev (1 ≤ a) ∧ a ≲[.base] p ∧ Ev (Tone (Set.Iic a) u)

/-- Negligible. -/
def Ash (u : Hy Line) : Prop :=
  Ev (FinSupp u) ∧ wnorm 1 u ≺[coarse] 1

/-- Localized to a phase-space cell. -/
abbrev Spool (p R : Hy ℝ) (y : Hy S3) (ξ : Hy (V 3)) (u : Hy Line) :=
  Wrapped faint (rakeTeeth p R y ξ) 1 u

variable [BaseAPI] [TranslateAPI]

theorem ash_gap (h : Spool p R y ξ u) {a b : Hy ℝ}
    (hab : Ev (8 ≤ a ∧ a ≤ b))
    (high : 1 ≺[faint] ‖rakeWidth p R‖ * a)
    (band : Ev (Tone (Set.Icc a b) u))
    (gap : Ev (‖ξ‖ ≤ a / 2 ∨ 2 * b ≤ ‖ξ‖)) : Ash u := by
  refine ⟨h.fin, extinguish_on (α := Hy Line) high (.refl (b := coarse) 1)
    (fun u => Spool p R y ξ u ∧ Ev (Tone (Set.Icc a b) u))
    (fun u => wnorm 1 u)
    (fun _ h => h.1.cost.norm) ?_ (i := u) ⟨h, band⟩⟩
  rintro v ⟨hv, bv⟩
  have e : Ev (∃ i, ‖rakeWidth p R‖ * ((a * wnorm 1 v) / 16) ≤
      wnorm 1 (rakeTeeth p R y ξ (.inr i) v)) := by
    filter_upwards [bv, hab, gap] with _ bv hab gap using bv.gap hab.1 hab.2 gap _ y
  obtain ⟨i, hi⟩ := ev_some_std e
  exact ⟨rakeTeeth p R y ξ (.inr i) v,
    ⟨hv.one _, bv.mono (fun b => b.tooth_inr ..)⟩,
    by aprice [hab, hi, show Ev (0 ≤ wnorm 1 v) from .of_forall (wnorm_nonneg ..)]⟩

theorem freq_loc (h : Spool p R y ξ u) (scale : RakeScale p R)
    {a b : Hy ℝ} (lo : p ≲[faint] a) (hab : Ev (0 < a ∧ a ≤ b))
    (band : Ev (Tone (Set.Icc a b) u)) (live : ¬ Ash u) :
    Ev (a / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * b) := by
  by_contra g
  refine live (ash_gap h (by aprice [taut scale, scale.high, lo, hab])
    (by aprice [drift_high scale, lo]) band (by aprice [g]))

end

namespace Tuned

variable [BaseAPI]

theorem fin (h : Tuned p u) : Ev (FinSupp u) := by
  obtain ⟨_, _, _, e⟩ := h
  exact e.mono fun e => e.fin bddAbove_Iic

theorem point (h : Tuned p u) (hp : Ev (0 ≤ p)) (x : Hy S3) :
    ‖face x u‖ ≲[.base] (p * √p) * wnorm 1 u := by
  obtain ⟨a, ha, ga, e⟩ := h
  refine .trans (.of_le (.of_forall (norm_nonneg _))
    ((e.and ha).mono (fun h => h.1.bernstein h.2 x))) ?_
  aprice [hp, ha, ga]

variable [TranslateAPI]

theorem tooth_ap (h : Tuned p u) (w : Hy ℝ) (y : Hy S3) (ξ : Hy (V 3)) (j) :
    Tuned p (tooth w y ξ j u) := by
  obtain ⟨a, ha, ga, e⟩ := h
  exact ⟨a + 1, by aprice [ha], by aprice [ha, ga], e.mono (fun e => e.tooth_ap ..)⟩

theorem rod_cost (h : Tuned p u) (i) : wnorm 1 (rod i u) ≲[.base] p * wnorm 1 u := by
  obtain ⟨a, ha, ga, e⟩ := h
  refine .trans (b := .base) (y := a * wnorm 1 u)
    (.of_le (.of_forall (wnorm_nonneg ..)) ?_) (by ugrow [ga])
  filter_upwards [e, ha] with _ e ha using
    (rod_le (e.fin bddAbove_Iic) i).trans (e.upper (zero_le_one.trans ha))

end Tuned

theorem cost_hod [BaseAPI] (k) (hu : Ev (FinSupp u)) :
    wnorm 1 (hod k u) ≲[.base] wnorm 1 u := by
  have h : OBall .base 1 u (wnorm 1 u) :=
    RBall.iff.mpr ⟨hu.mono (fun hu => hu.fits _), .refl _⟩
  simp only [hod]
  have e := (cost_tint (f := fun x => x.1 k) (A := 1) hu h
    (.of_forall (shade_cm (dial k)).continuous)
    (fun x => by simp only [Complex.norm_real]; exact coord_bound k x)).norm
  exact e.trans (by ugrow [])

section

variable [Request] [Design] [Scene]

namespace Ash

theorem less (h : Ash u) {C : Hy ℝ} (hc : C ≲[coarse] 1) (fv : Ev (FinSupp v))
    (g : wnorm 1 v ≲[coarse] C * wnorm 1 u) : Ash v :=
  ⟨fv, by aprice [g, hc, h.2]⟩

theorem smul (h : Ash u) {c : Hy ℂ} (hc : ‖c‖ ≲[coarse] 1) : Ash (c • u) := by
  refine h.less hc (h.1.mono (fun hu => hu.smul _))
    (.of_le (.of_forall (wnorm_nonneg ..)) ?_)
  exact h.1.mono fun hu => (wnorm_smul (hu.fits _) _).le

theorem sub (h : Ash u) (g : Ash v) : Ash (u - v) := by
  have e : Ev (0 ≤ wnorm 1 (u - v) ∧ wnorm 1 (u - v) ≤ wnorm 1 u + wnorm 1 v) := by
    filter_upwards [h.1, g.1] with _ hu hv using
      ⟨wnorm_nonneg .., ((hu.fits _).self.sub (hv.fits _).self).wnorm_le⟩
  exact ⟨(h.1.and g.1).mono (fun p => p.1.sub p.2), by aprice [e, h.2, g.2]⟩

theorem cost (h : Ash u) : OBall faint 1 u 1 :=
  RBall.iff.mpr ⟨h.1.mono (fun hu => hu.fits _), by aprice [h.2]⟩

variable [BaseAPI] [TranslateAPI]

theorem spool (h : Ash u) (hu : Tuned p u) (hs : RakeScale p R)
    (hξ : ‖ξ‖ ≲[coarse] 1) : Spool p R y ξ u := by
  refine .build (fun u => Tuned p u ∧ Ash u) ⟨hu, h⟩ ?_
  rintro v ⟨g, e⟩
  refine ⟨e.1, e.cost, fun j => ⟨g.tooth_ap .., ?_⟩⟩
  cases j with
  | inl k =>
    have a : Ash (hod k v) := e.less (.refl 1)
      (e.1.mono (fun h => (cf_hod k).ap h)) (by aprice [cost_hod k e.1])
    simp only [rakeTeeth, tooth, MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap]
    refine (a.sub (e.smul ?_)).smul ?_
    · simp only [Complex.norm_real]
      exact (coord_bound k y).mono (Budget.base_le _)
    · simp only [norm_inv, Complex.norm_real]
      aprice [taut hs, hs.p_poly]
  | inr i =>
    have a : Ash (rod i v) := e.less hs.p_poly
      (e.1.mono (fun h => (cf_rod i).ap h)) ((g.rod_cost i).mono (Budget.base_le _))
    simp only [rakeTeeth, tooth, MatOp.smul_ap, MatOp.sub_ap, MatOp.one_ap]
    refine (a.sub (e.smul ?_)).smul ?_
    · simp only [Complex.norm_real]
      exact .trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_le_pi_norm ..))) hξ
    · simp only [Complex.norm_real]
      aprice [small_rake hs]

end Ash

end

/-! ## Pointwise bounds -/

section

variable [BaseAPI]
attribute [local instance] unit_top

theorem low_point {u : Line} (hu : FinSupp u) (x : S3) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 1) :
    ∃ v : V 3, ‖v‖ ≤ 4 * r ∧
      (r ^ 3 / 4) * ‖face (x * S3.exp v) u‖ ^ 2 ≤ wnorm 1 u ^ 2 := by
  let f (z : S3) := ‖face z u‖ ^ 2
  let g (z : S3) := f (x * z)
  let s := Metric.closedBall (1 : S3) r
  have hs : IsCompact s := isCompact_closedBall ..
  have hg : Continuous g :=
    ((continuous_face hu).norm.pow 2).comp (continuous_const.mul continuous_id)
  obtain ⟨z, hz, lo⟩ := hs.exists_isMinOn ⟨1, Metric.mem_closedBall_self hr.1.le⟩ hg.continuousOn
  obtain ⟨e, k⟩ := log_ok ((Metric.mem_closedBall.mp hz).trans hr.2)
  refine ⟨S3.log z, (norm_le_rad _).trans (k.trans (by gcongr; exact hz)), ?_⟩
  rw [e]
  calc
    _ ≤ area3.real s * g z :=
      mul_le_mul_of_nonneg_right (S3.area_closedBall _ hr.1.le hr.2).1 (sq_nonneg _)
    _ = ∫ _ in s, g z ∂area3 := (setIntegral_const ..).symm
    _ ≤ ∫ t in s, g t ∂area3 :=
      setIntegral_mono_on (integrable_const _).integrableOn (area_int hg).integrableOn
        hs.measurableSet (fun _ h => lo h)
    _ ≤ ∫ t, g t ∂area3 :=
      setIntegral_le_integral (area_int hg) (.of_forall (fun _ => sq_nonneg _))
    _ = ∫ t, f t ∂area3 :=
      (S3.area_mp_mul_left x).integral_comp
        ((continuous_const.mul continuous_id).measurableEmbedding (mul_right_injective x)) f
    _ = _ := (face_parseval (hu.fits _)).symm

variable [TranslateAPI]
open scoped Matrix

theorem catch_face {u : Line} (h : FinSupp u) {w : ℝ} (hw : w ≠ 0) (y ξ x v t) :
    HasDerivAt
      (fun s => catchUp (v ⬝ᵥ ξ) s * face (x * S3.exp (s • v)) u)
      (catchUp (v ⬝ᵥ ξ) t * ∑ i, (Complex.I * ↑(v i) / (w : ℂ)) *
        face (x * S3.exp (t • v)) (tooth w y ξ (.inr i) u)) t := by
  let L := face (x * S3.exp (t • v))
  have k := congrArg (fun X : Op => L (X u)) (right_rev y v ξ hw)
  simp only [MatOp.sub_ap, MatOp.smul_ap, MatOp.one_ap, MatOp.sum_ap, map_sub, map_sum,
             map_smul, smul_eq_mul] at k
  rw [← k, mul_sub, sub_eq_neg_add, ← mul_assoc, ← neg_mul, ← mul_neg]
  exact (catch_deriv _ t).mul (deriv_face h x v t)

theorem peak_interp {b : Budget} {r w B C : Hy ℝ}
    (hw : Ev (0 < w)) (hr : Ev (0 < r ∧ r ≤ 1)) (hu : Ev (FinSupp u))
    (g : ∀ (i : Fin 3) (x : Hy S3),
      ‖face x (tooth w y ξ (.inr i) u)‖ ≲[b] B)
    (small : wnorm 1 u ≲[b] r * √r * C)
    (balance : r * B ≲[b] w * C) (x : Hy S3) :
    ‖face x u‖ ≲[b] C := by
  obtain ⟨v, hv⟩ := ev_exists.mp ((hu.and hr).mono fun p => low_point p.1 x p.2)
  let F : Hy (ℝ → ℂ) := fun s => catchUp (v ⬝ᵥ ξ) s * face (x * S3.exp (s • v)) u
  have k : ‖F 1 - F 0‖ ≲[b] C := by
    refine mvt_rate F _ ((hu.and hw).mono (fun p => catch_face p.1 p.2.ne' y ξ x v)) ?_
    intro t _
    simp only [norm_mul, catch_norm, one_mul]
    refine cost_sum _ (fun i _ => ?_)
    simp only [norm_mul]
    aprice [hw, hr, balance, hv, cost_rev (b := b) w v i, g i (x * S3.exp (t • v))]
  have e : ‖F 1‖ ≲[b] C := by
    simp only [F, norm_mul, catch_norm, one_mul, one_smul]
    aprice [hr, small, hv]
  have h : ‖F 0‖ ≲[b] C := by
    have q : Ev (‖F 0‖ ≤ ‖F 1‖ + ‖F 1 - F 0‖) := .of_forall
      (by intro; simpa only [sub_sub_cancel] using norm_sub_le (F 1) (F 1 - F 0))
    exact .trans (.of_le (.of_forall (norm_nonneg _)) q) (e.add k)
  simpa only [F, norm_mul, catch_norm, one_mul, zero_smul, S3.exp_zero, mul_one] using h

end

abbrev massWidth (p R : ℝ) : ℝ := rakeWidth p R * √(rakeWidth p R)

section

variable [Request] [Design] [Scene] [BaseAPI] [TranslateAPI]

theorem peak_step (hu : Spool p R y ξ u) (hs : RakeScale p R)
    {D : Hy ℝ} (big : 1 ≺[faint] D) {x : Hy S3}
    (high : D ^ 4 ≲[faint] massWidth p R * ‖face x u‖) :
    ∃ (i : Fin 3) (z : Hy S3),
      D * ‖face x u‖ ≲[faint] ‖face z (rakeTeeth p R y ξ (.inr i) u)‖ := by
  by_contra! g
  have k := peak_interp (b := faint) (r := rakeWidth p R / D ^ 2)
    (B := D * ‖face x u‖) (C := ‖face x u‖ / D)
    (w := rakeWidth p R) (y := y) (ξ := ξ)
    ?_ ?_ hu.fin ?_ ?_ ?_ x
  · aprice [k, big, high]
  · aprice [small_rake hs]
  · aprice [small_rake hs, big]
  · intro i z
    change ‖face z (rakeTeeth p R y ξ (.inr i) u)‖ ≲[faint] _
    aprice [g i z]
  · aprice [hu.cost.norm, high, big, small_rake hs]
  · aprice [big]

theorem peak (hu : Spool p R y ξ u) (t : Tuned p u) (hs : RakeScale p R)
    (x : Hy S3) : ‖face x u‖ ≲[faint] (massWidth p R)⁻¹ := by
  by_contra g
  let D : Hy ℝ := √(√(massWidth p R * ‖face x u‖))
  have big : 1 ≺[faint] D := by unfold D; aprice [g, small_rake hs]
  have high : D ^ 4 ≲[faint] massWidth p R * ‖face x u‖ := by unfold D; aprice []
  have k := extinguish_on (α := Hy (Line × S3)) big
    (show p * √p ≲[coarse] 1 by aprice [hs.p_poly])
    (fun i => Spool p R y ξ i.1 ∧ Tuned p i.1 ∧
      D ^ 4 ≲[faint] massWidth p R * ‖face i.2 i.1‖)
    (fun i => ‖face i.2 i.1‖) ?_ ?_ (i := (u, x)) ⟨hu, t, high⟩
  · change ‖face x u‖ ≺[coarse] 1 at k
    aprice [k, g, small_rake hs]
  · rintro i ⟨h, t, _⟩
    aprice [t.point (by aprice [hs.p_pos]) i.2, h.cost.norm]
  · rintro i ⟨h, t, e⟩
    obtain ⟨j, z, l⟩ := peak_step h hs big e
    refine ⟨(rakeTeeth p R y ξ (.inr j) i.1, z),
      ⟨h.one _, t.tooth_ap .., ?_⟩, l⟩
    aprice [e, l, big]

theorem tail (hu : Spool p R y ξ u) (t : Tuned p u) (hs : RakeScale p R)
    {x : Hy S3} (hg : rakeWidth p R ≺[faint] dist x y) :
    ‖face x u‖ ≺[coarse] 1 := by
  refine extinguish_on (α := Hy Line)
    (show 1 ≺[faint] dist x y / ‖rakeWidth p R‖ by aprice [hg, small_rake hs])
    (show (massWidth p R)⁻¹ ≲[coarse] 1 by aprice [taut hs, hs.p_poly])
    (fun v => Spool p R y ξ v ∧ Tuned p v) (fun v => ‖face x v‖)
    (fun v h => peak h.1 h.2 hs x) ?_ (i := u) ⟨hu, t⟩
  rintro v ⟨h, tv⟩
  obtain ⟨k, hk⟩ := coord_face h.fin (rakeWidth p R) y ξ x
  exact ⟨tooth (rakeWidth p R) y ξ (.inl k) v, ⟨h.one _, tv.tooth_ap ..⟩,
    by aprice [hk]⟩

end

/-! ## Synthesis -/

section

variable {ι : Type} {b : Budget} {Θ : Hy (ι → Op)}
variable {J : Hy Type} [∀ [UIdx], Nonempty J]
variable {s : [UIdx] → Finset J} {f : [UIdx] → J → Line} {c : [UIdx] → J → ℂ}
variable {A B : Hy ℝ} {n : ℕ}

theorem Wound.hsum
    (h : ∀ j : ([UIdx] → J), Ev (j ∈ s) → Wound b Θ A n (f j)) :
    Wound b Θ (s.card * A) n (∑ j ∈ s, f j) := by
  refine .of_words fun l hl => ?_
  simp only [map_sum]
  have k j hj := (h j hj).words l hl
  refine ⟨?_, .hsum_const (fun j hj => (k j hj).2)⟩
  have e : Ev (∀ j ∈ s, FinSupp (wind Θ l (f j))) :=
    ev_forall'.mpr (fun j => ev_imp.mpr (fun hj => (k j hj).1))
  exact e.mono (fun h => .sum h)

theorem Wrapped.hsum
    (h : ∀ j : ([UIdx] → J), Ev (j ∈ s) → Wrapped b Θ A (f j)) :
    Wrapped b Θ (s.card * A) (∑ j ∈ s, f j) :=
  fun n => .hsum (fun j hj => h j hj n)

end

theorem compress_eq {I K : Type} (T : MatOp I K) (s : Finset I) (c) :
    (∑ j ∈ s, c j • T.col j) = T (projOp ↑s c) := by
  funext k
  rw [apply_proj_sum, MatOp.mat_run, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm ..)

theorem compress_cost {b : Budget} {I K : Hy Type}
    {T : [UIdx] → MatOp I K} {c : [UIdx] → Arr I} {A B : Hy ℝ}
    (s : [UIdx] → Finset I) (h : OMB b 1 1 T A) (g : OBall b 1 c B) :
    OBall b 1 (∑ j ∈ s, c j • T.col j) (A * B) := by
  simp only [compress_eq]
  obtain ⟨r, hr, gr⟩ := g
  refine h.ap ⟨r, hr.mono (fun h => ?_), gr⟩
  exact Ball.proj h _

theorem cost_sq_dual {b : Budget} {I : Hy Type} {s : [UIdx] → Finset I} {v : [UIdx] → Arr I}
    {A : Hy ℝ}
    (h : ∀ c : ([UIdx] → Arr I), OBall b 1 c 1 →
      ‖∑ j ∈ s, c j * v j‖ ≲[b] A) :
    (∑ j ∈ s, ‖v j‖ ^ 2) ≲[b] A ^ 2 := by
  have g : OBall b 1 (projOp ↑s (fun j => conj (v j))) A := by
    refine cost_dual fun c _ hc => ?_
    simpa only [pair_projOp_sum, ← map_mul, ← map_sum, Complex.norm_conj] using h c hc
  simpa only [wnorm_proj_sq, Wt.one_apply, one_mul, Complex.norm_conj] using g.norm.pow 2

section

variable [Request] [Design] [Scene] [BaseAPI] [TranslateAPI]
variable {J : Hy Type} [∀ [UIdx], Nonempty J] {s : [UIdx] → Finset J}
variable {T : [UIdx] → MatOp J Note}

theorem synth_spool
    (hc : ↑s.card ≲[coarse] 1)
    (h : ∀ j : ([UIdx] → J), Ev (j ∈ s) → Spool p R y ξ (T.col j))
    (ht : OMB faint 1 1 T 1) {c : [UIdx] → Arr J} (g : OBall faint 1 c 1) :
    Spool p R y ξ (∑ j ∈ s, c j • T.col j) := by
  refine (Wrapped.hsum (A := 1) (fun j hj => ?_)).upgrade
    (.of_forall (balanced_tooth _ _ _))
    ((compress_cost s ht g).norm.trans (by ugrow [])) (by ugrow [hc])
  refine ((h j hj).smul (B := 1) ?_).trans (by ugrow [])
  simpa only [Wt.one_apply, one_mul] using g.coord j

/-- Evaluation sum for a cluster. -/
theorem cluster (scale : RakeScale p R)
    {a : Hy ℝ} (ha : Ev (1 ≤ a)) (ga : a ≲[.base] p)
    (band : Ev (∀ j ∈ s, Tone (Set.Iic a) (T.col j)))
    (hc : ↑s.card ≲[coarse] 1)
    (h : ∀ j : ([UIdx] → J), Ev (j ∈ s) → Spool p R y ξ (T.col j))
    (ht : OMB faint 1 1 T 1) (x : Hy S3) :
    (∑ j ∈ s, ‖face x (T.col j)‖ ^ 2) ≲[faint] ((massWidth p R)⁻¹) ^ 2 := by
  refine cost_sq_dual (fun c g => ?_)
  have t : Tuned p (∑ j ∈ s, c j • T.col j) :=
    ⟨a, ha, ga, band.mono (fun b => .sum (fun j hj => (b j hj).smul _))⟩
  simpa only [map_sum, map_smul, smul_eq_mul] using
    peak (synth_spool hc h ht g) t scale x

end

/-! ## Conjugation -/

section

theorem slam_bar (k) : slam (sbarIdx k) = slam k := by
  simp [slam]

theorem Tone.bar {s} {u : Line} (h : Tone s u) : Tone s (sbarOp u) := by
  intro i hi
  rw [sbarOp_apply] at hi
  rw [← slam_bar]
  refine h (q := (sbarIdx i.1, i.2)) (fun e => hi ?_)
  rw [e, map_zero, mul_zero]

theorem cost_bar {b : Budget} {C : Hy ℝ}
    (h : OBall b 1 u C) : OBall b 1 (sbarOp u) C := by
  obtain ⟨r, hr, g⟩ := h
  exact ⟨r, hr.mono (fun h => sbar_ball (fun _ _ _ => rfl) h), g⟩

variable [BaseAPI]

theorem fin_bar {u : Line} (h : FinSupp u) : FinSupp (sbarOp u) := by
  obtain ⟨_, g⟩ := exists_tone h
  exact g.bar.fin bddAbove_Iic

theorem sbar_ap (T : Op) {u} (hu : FinSupp u) :
    sbarOp (T u) = sbarMat T (sbarOp u) :=
  (sbarMat_ap_sbarOp (.of_finSupp hu)).symm

theorem sbar_hod (k) : sbarMat (hod k) = hod k := by
  rw [hod, sbarMat_sscalarOp]
  simp only [Complex.conj_ofReal]

variable [TranslateAPI]

omit [BaseAPI] in
theorem sbar_rod (i) : sbarMat (rod i) = -rod i := by
  simp [rod, sbarMat_rightGen]

def parity : Peg → ℂ
  | .inl _ => 1
  | .inr _ => -1

theorem sbar_tooth (w y ξ j) :
    parity j • sbarMat (tooth w y ξ j) = tooth w y (-ξ) j := by
  cases j with
  | inl k =>
    rw [parity, one_smul, tooth, map_smulₛₗ, map_sub, map_smulₛₗ, sbar_hod, sbarMat_one,
        tooth, map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
  | inr i =>
    rw [parity, neg_one_smul, tooth, map_smulₛₗ, map_sub, map_smulₛₗ, sbar_rod, sbarMat_one,
        tooth, Complex.conj_ofReal, Complex.conj_ofReal, Pi.neg_apply, Complex.ofReal_neg,
        neg_smul, ← smul_neg, neg_sub', neg_neg]

variable {b : Budget} {w C : Hy ℝ}

theorem Wound.bar {n} (h : Wound b (tooth w y ξ) C n u) :
    Wound b (tooth w y (-ξ)) C n (sbarOp u) := by
  induction n generalizing u with
  | zero => exact .start (h.fin.mono fin_bar) (cost_bar h.cost)
  | succ n ih =>
    refine .step (ih h.drop) (fun j => ?_)
    refine ((ih (h.one j)).scale (c := parity j) (by ugrow [])).congr (h.fin.mono (fun e => ?_))
    rw [sbar_ap _ e, ← MatOp.smul_ap, sbar_tooth]

theorem Wrapped.bar (h : Wrapped b (tooth w y ξ) C u) :
    Wrapped b (tooth w y (-ξ)) C (sbarOp u) :=
  fun n => (h n).bar

end

/-! ## Spectral cutoffs -/

/-- Band of ratio 2ⁿ around p. -/
abbrev belt (p : ℝ) (n : ℕ) : Set ℝ := Set.Icc (p / 2 ^ n) (2 ^ n * p)

section
variable {p x y : ℝ} {n m : ℕ}

theorem belt_mono (hp : 0 < p) (h : n ≤ m) : belt p n ⊆ belt p m := by
  have g := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  exact Set.Icc_subset_Icc (div_le_div_of_nonneg_left hp.le (by positivity) g)
    (mul_le_mul_of_nonneg_right g hp.le)

theorem belt_self (hp : 0 < p) (n : ℕ) : p ∈ belt p n :=
  belt_mono hp (Nat.zero_le n) (by simp [belt])

theorem belt_step (h : x ∈ belt p n) (g : y ∈ Set.Icc (x / 2) (2 * x)) :
    y ∈ belt p (n + 1) := by
  refine ⟨?_, ?_⟩
  · rw [pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right h.1 (by norm_num)).trans g.1
  · rw [pow_succ', mul_assoc]
    exact g.2.trans (by gcongr; exact h.2)

theorem belt_ratio (hp : 0 < p) : x ∈ belt p n ↔ x / p ∈ belt 1 n := by
  simp only [belt, Set.mem_Icc, mul_one, div_le_iff₀ hp, le_div_iff₀ hp,
             div_mul_eq_mul_div, one_mul]

def visor (n : ℕ) (x : ℝ) :=
  Real.smoothTransition (2 ^ (n + 1) * x - 1) * Real.smoothTransition (2 - x / 2 ^ n)

theorem visor20 : visor 20 = rakeCut := rfl

theorem visor_norm (n x) : ‖visor n x‖ ≤ 1 := by
  rw [visor, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

theorem visor_one (h : x ∈ belt 1 n) : visor n x = 1 := by
  have a : 1 ≤ x * 2 ^ n := (div_le_iff₀ (by positivity)).mp h.1
  have b : x / 2 ^ n ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by simpa using h.2)
  rw [visor, pow_succ, Real.smoothTransition.one_of_one_le (by linarith only [a]),
      Real.smoothTransition.one_of_one_le (by linarith only [b]), one_mul]

theorem visor_supp (h : visor n x ≠ 0) : x ∈ belt 1 (n + 1) := by
  constructor
  · by_contra! g
    have a := (lt_div_iff₀ (by positivity)).mp g
    exact h (by
      rw [visor, Real.smoothTransition.zero_of_nonpos (by linarith only [a]), zero_mul])
  · by_contra! g
    have b : 2 < x / 2 ^ n := (lt_div_iff₀ (by positivity)).mpr
      (by simpa only [pow_succ', mul_one] using g)
    exact h (by
      rw [visor, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr b.le), mul_zero])

theorem visor_ring (n) : RingCut (visor n) where
  smooth :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _)))
  supp := ⟨2 ^ (n + 1), one_le_pow₀ (by norm_num), fun x h => by
    simpa only [belt, Set.mem_Icc, one_div, mul_one] using visor_supp h⟩

variable {I : Type}

abbrev veil (n : ℕ) (p : ℝ) : SOp I I := ringOp (visor n) p

abbrev shadeVal (n : ℕ) (p : ℝ) (q : S3.Freq × I) : ℂ :=
  visor n (slam q.1 / p)

theorem shadeVal_one (hp : 0 < p) {q : S3.Freq × I} (h : slam q.1 ∈ belt p n) :
    shadeVal n p q = 1 := by
  rw [shadeVal, visor_one ((belt_ratio hp).mp h), Complex.ofReal_one]

theorem shadeVal_supp (hp : 0 < p) {q : S3.Freq × I} (h : shadeVal n p q ≠ 0) :
    slam q.1 ∈ belt p (n + 1) :=
  (belt_ratio hp).mpr (visor_supp (Complex.ofReal_ne_zero.mp h))

theorem veil_eq (n p) : veil (I := I) n p = MatOp.diag (shadeVal n p) := rfl

theorem dag_veil (n p) : (veil (I := I) n p)† = veil n p := by
  rw [veil_eq, MatOp.dag_diag]
  congr 1
  exact funext (fun _ => Complex.conj_ofReal _)

theorem veil_mbd (n p) : MBd 1 1 (veil (I := I) n p) 1 :=
  .diag zero_le_one (fun q => by
    rw [Wt.one_apply, one_mul, Complex.norm_real]
    simpa using visor_norm n (slam q.1 / p))

theorem veil_ap (n p) (u : SField I) (q) :
    veil n p u q = shadeVal n p q * u q :=
  MatOp.diag_ap ..

theorem veil_tone (hp : 0 < p) (n) (u : Line) :
    Tone (belt p (n + 1)) (veil n p u) := by
  intro q h
  rw [veil_ap] at h
  exact shadeVal_supp hp (left_ne_zero_of_mul h)

theorem Tone.veil_eq {u : Line} (h : Tone (belt p n) u) (hp : 0 < p) :
    veil n p u = u := by
  funext q
  rw [veil_ap]
  by_cases e : u q = 0
  · rw [e, mul_zero]
  · rw [shadeVal_one hp (h e), one_mul]

theorem bar_veil (n p) (u : SField I) :
    sbarOp (veil n p u) = veil n p (sbarOp u) := by
  funext q
  simp only [veil_ap, sbarOp_apply, map_mul, shadeVal, slam_bar, Complex.conj_ofReal]
  rw [mul_left_comm]

theorem deck_veil (hp : 0 < p) (n) : Deck (notes (belt p (n + 1))) (veil n p) := by
  intro i j h
  rw [veil_eq, MatOp.diag_get] at h
  obtain rfl : i = j := by
    by_contra g
    exact h (by rw [unit_of_ne g, mul_zero])
  have k := shadeVal_supp hp (left_ne_zero_of_mul h)
  exact ⟨k, k⟩

theorem veil_comm {X : Op} (h : ∀ ⦃q j⦄, X.get q j ≠ 0 → sShell q = sShell j)
    (n p) : X ⊚ veil n p = veil n p ⊚ X := by
  refine MatOp.ext fun i j => ?_
  rw [veil_eq, MatOp.mul_diag_get, MatOp.diag_mul_get]
  by_cases e : X.get i j = 0
  · rw [e, zero_mul, mul_zero]
  · rw [mul_comm, shadeVal, shadeVal, slam_shell (h e)]

theorem veil_turn [TranslateAPI] (n p) (s) :
    turnOp s (veil n p) = veil n p := by
  rw [turnOp_def, dag_rightShift, ← veil_comm (fun _ _ => rightShift_support _),
      veil_eq, ← MatOp.mul_assoc_diag, ← rightShift_mul, mul_inv_cancel,
      rightShift_one, MatOp.one_mul]

end

section

variable [HPeriod] [SpatAPI]

theorem pic_veil (hp : Ev (1 ≤ p)) (n : ℕ) :
    Pic p 1 (veil n p) (fun _ ξ => visor n (rad ξ)) := by
  have e : (fun (_ : S3) (ξ : V 3) => Matrix.of fun (_ _ : Unit) => (visor n (rad ξ) : ℂ)) =
      (fun _ ξ => visor n (rad ξ) • (1 : Uni)) := by
    funext _ ξ
    ext i j : 2
    cases i; cases j
    simp
  intro m
  apply (congrArg (fun f => Snap .space .base 1 p 1 m 2 (veil n p) f) e).mpr
  exact Spat.RollOps.snap (visor_ring n) hp m

variable [SnapAPI] [BaseAPI] [KernelAPI] [TranslateAPI]

theorem supple_veil (hp : Ev (1 ≤ p)) (n : ℕ) :
    Supple p 1 (veil n p) :=
  (pic_veil hp n).supple hp
    (hp.mono (fun h => (deck_veil (zero_lt_one.trans_le h) n).cab (finite_notes bddAbove_Icc)))
    (.of_forall (fun s => veil_turn n _ s))

theorem Wrapped.veil_ap {b : Budget} {A : Hy ℝ} {ι : Type} {g : ι → Peg}
    (h : Wrapped b (rakeTeeth p R y ξ ∘ g) A u) (ht : Taut p R) (n : ℕ) :
    Wrapped b (rakeTeeth p R y ξ ∘ g) A (veil n p u) :=
  fun k => (supple_veil ht.1 n).sub_wound ht g (h k)

end

/-! ## Consequences for the raw frame -/

namespace Coil

/-- Sanitize the momentum centers from the raw construction. -/
def launch (p : ℝ) (c : Coil) (j : Fin c.n) : V 3 :=
  if ‖c.ξ j‖ ∈ belt p 39 then c.ξ j else fun _ => p

theorem launch_mem {p : ℝ} (hp : 0 < p) (c : Coil) (j) :
    ‖c.launch p j‖ ∈ belt p 39 := by
  unfold launch
  split
  · assumption
  · simpa [Real.norm_of_nonneg hp.le] using belt_self hp 39

instance (c : Coil) : NeZero c.n := ⟨c.pos.ne'⟩

namespace Spans

variable {p : ℝ} {c : Coil}

theorem tone (h : c.Spans p) (j) : Tone (belt p 38) (c.mat.col j) :=
  fun _ e => h.support e

theorem ball (h : c.Spans p) (j) : Ball 1 (c.mat.col j) 1 := by
  simpa using h.norm.col j

variable [BaseAPI] {u : Line}

theorem resolves (h : c.Spans p) (hu : Tone (belt p 34) u) :
    c.mat (c.mat† u) = u := by
  rw [← MatOp.mul_ap_finSupp (hu.fin bddAbove_Icc),
      hu.expansion bddAbove_Icc, map_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hm : i ∈ notes (belt p 34) := by simpa using hi
  rw [map_smul, MatOp.ap_unit, h.gram _ hm]

omit [BaseAPI] in
theorem finite_parseval {I : Type} [Fintype I] (v : Arr I) :
    wnorm 1 v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have h := wnorm_proj_sq 1 Finset.univ v
  have e : projOp ↑(Finset.univ : Finset I) v = v :=
    funext (fun _ => projOp_mem v (by simp))
  rw [e] at h
  simpa using h

theorem parseval (h : c.Spans p) (hu : Tone (belt p 34) u) :
    wnorm 1 u ^ 2 = ∑ j, ‖pair (c.mat.col j) u‖ ^ 2 := by
  simp_rw [← MatOp.dag_ap, ← finite_parseval]
  have f := hu.fin bddAbove_Icc
  have g : FinSupp (c.mat† u) := Set.toFinite _
  apply Complex.ofReal_injective
  rw [← (f.fits 1).pair_self, ← (g.fits 1).pair_self, pair_move _ f,
      MatOp.dag_dag, h.resolves hu]

theorem test (h : c.Spans p) (hu : Tone (belt p 34) u) :
    ∃ j : Fin c.n, wnorm 1 u ^ 2 ≤ c.n * ‖pair (c.mat.col j) u‖ ^ 2 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖pair (c.mat.col j) u‖ ^ 2) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  rw [h.parseval hu]
  simpa using Finset.sum_le_sum hj

end Spans
end Coil

theorem belt_tuned (hp : Ev (1 ≤ p)) (n : ℕ)
    (h : Ev (Tone (belt p n) u)) : Tuned p u :=
  ⟨2 ^ n * p, hp.mono (fun hp => one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hp),
    by ugrow [], h.mono (fun h => h.mono Set.Icc_subset_Iic_self)⟩

theorem belt_bound {q : Hy ℝ} (hp : Ev (0 < p)) (n : ℕ)
    (h : Ev (q ∈ belt p n)) : q ≲[.base] p := by
  refine .trans (.of_le ?_ (h.mono And.right)) (by ugrow [])
  filter_upwards [hp, h] with _ hp h using (div_nonneg hp.le (by positivity)).trans h.1

variable [Request] [Design] [Scene] [BaseAPI]

theorem belt_loc [TranslateAPI] (hs : RakeScale p R)
    (h : Spool p R y ξ u) (n : ℕ) (band : Ev (Tone (belt p n) u)) (live : ¬ Ash u) :
    Ev (‖ξ‖ ∈ belt p (n + 1)) := by
  have e : p ≲[faint] p / 2 ^ n := by aprice [show 1 ≤ (2:ℝ) ^ n from one_le_pow₀ (by norm_num)]
  have g := freq_loc h hs e (hs.p_pos.mono (fun hp => ⟨by positivity,
      (belt_self hp n).1.trans (belt_self hp n).2⟩)) band live
  filter_upwards [g] with _ g
  exact ⟨by rw [pow_succ, ← div_div]; exact g.1.le,
    by rw [pow_succ', mul_assoc]; exact g.2.le⟩

namespace Charged

variable {c : Hy Coil}

theorem ash_test (h : Charged p R c) (band : Ev (Tone (belt p 34) u))
    (test : ∀ j : ([UIdx] → Fin c.n), ‖pair (c.mat.col j) u‖ ≺[coarse] 1) :
    Ash u := by
  obtain ⟨j, hj⟩ := ev_exists'.mp ((h.spans.and band).mono (fun h => h.1.test h.2))
  exact ⟨band.mono (fun h => h.fin bddAbove_Icc), by aprice [h.count, test j, hj]⟩

variable [TranslateAPI]

theorem raw (h : Charged p R c) (j : [UIdx] → Fin c.n) :
    Spool p R (c.y j) (c.ξ j) (c.mat.col j) := by
  obtain ⟨C, hc, g⟩ := h.moments
  refine upgrade (.of_forall (balanced_tooth _ _ _))
    (h.spans.mono (fun h => (h.tone j).fin bddAbove_Icc))
    (.of_le (.of_forall (wnorm_nonneg ..)) (h.spans.mono (fun h => (h.ball j).wnorm_le)))
    hc ?_
  intro l
  simpa only [comb_eq, List.reverse_reverse] using g l.reverse j

theorem launch (h : Charged p R c) (hs : RakeScale p R) (j : [UIdx] → Fin c.n) :
    Spool p R (c.y j) (c.launch p j) (c.mat.col j) := by
  have band := h.spans.mono (fun h => h.tone j)
  by_cases a : Ash (c.mat.col j)
  · have e := belt_bound hs.p_pos 39 (hs.p_pos.mono (fun hp => c.launch_mem hp j))
    exact a.spool (belt_tuned (taut hs).1 38 band) hs (by aprice [e, hs.p_poly])
  · have e := belt_loc hs (h.raw j) 38 band a
    refine (h.raw j).shift_by (fun k => .of_le (.of_forall (norm_nonneg _)) ?_)
    filter_upwards [e] with _ e
    have g : c.launch p j = c.ξ j := ite_eq_left e
    rw [g, sub_self, norm_zero]
    exact zero_le_one

end Charged

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
