module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.ModelTools
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualBrick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Actor

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Sources and transposition for the actor calculation

Local interaction algebra for the passage from crossing model
to exact actor (`Actor`).
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

/-!
# Interaction series

In comparing exact slot sources with local models we use two kinds
of equivalence:

* modulo **tiny** error (small to all orders), a congruence for all
  the multilinear operations on polynomially bounded fields;
* modulo **faint** error (small when tested against smooth fields),
  for the final full-slot source.

Here we treat generic local interactions (wave or constraint). We stay
at the multilinear level; the jet-coordinate tables are for interfacing
to the local model and for later transposition.

The key decomposition is `Tame.full`: isolate binary terms coupling
a singleton with a triple. Even a *slack* error in that triple input
(e.g. those nonlocal feedback effects which might not be tiny) is
harmless, since multiplying by the singleton makes it faint.
-/

@[expose] public section
open SmoothBranching.Cc

variable {E F J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J]

open Finset

abbrev triple (i : Fin 4) : Slot := univ.erase i

theorem card_triple (i : Fin 4) : (triple i).card = 3 := by
  simp [triple, card_erase_of_mem]

/-! ## Local interaction series -/

abbrev Series (E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J] :=
  ∀ n, Ground (E [×n]→L[ℝ] J → ℝ)

/-- Input at frozen environment via a linear map of jets. -/
def feed (e : Jet2 G →L[ℝ] E) (u : U) : Ground E :=
  fun t x => e (u.j2 t x)

/-- Nonlinear part of a mixed coefficient. -/
def force (L : Series E J) (a : Slot → Ground E) (S : Slot) : Ground (J → ℝ) :=
  ∑ n ∈ Icc 2 S.card, ∑ w ∈ parts S n, fun t x =>
    L n t x (fun l => a (w l) t x)

def board (L : Series E J) (e : Jet2 G →L[ℝ] E) : Board J :=
  fun t x n i => L n t x (fun l => e (jetBasis ℝ (i l)))

/-- Binary interaction on two fields via a table. -/
def duet (τ : Board J) (u v : U) : Ground (J → ℝ) :=
  fun t x =>
    let f := coords (u.j2 t x)
    let g := coords (v.j2 t x)
    ∑ i, (f (i 0) * g (i 1) + g (i 0) * f (i 1)) • τ t x 2 i

/-- Minus Taylor coefficients (same sign as local model). -/
def series (f : E → J → ℝ) (z : Ground E) : Series E J :=
  fun n t x => -(n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f (z t x)

theorem force_series (f : E → J → ℝ) (z : Ground E) (a : Slot → Ground E) (S : Slot) :
    force (series f z) a S =
    -(fun t x => Slots.mixSrc f (z t x) (fun i => a i t x) S) := by
  funext t x
  simp [force, series, Slots.mixSrc, coefD]

/-! ## Binary coupling and coordinate expansions -/

def symTwo : (E [×2]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
  let c := ((continuousMultilinearCurryRightEquiv' ℝ 1 E F).trans
    (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F))).toContinuousLinearEquiv.toContinuousLinearMap
  c + (ContinuousLinearMap.flipₗᵢ ℝ E E F).toContinuousLinearEquiv.toContinuousLinearMap.comp c

theorem symTwo_apply (L : E [×2]→L[ℝ] F) (a b : E) :
    symTwo L a b = L ![a, b] + L ![b, a] := by
  have v (a b : E) : ![a, b] = Fin.snoc (Fin.snoc 0 a) b := by
    funext i; fin_cases i <;> rfl
  rw [v, v]
  rfl

def couple (L : Series E J) (a b : Ground E) : Ground (J → ℝ) :=
  fun t x => symTwo (L 2 t x) (a t x) (b t x)

theorem couple_sub (L : Series E J) (a b c : Ground E) :
    couple L a (b - c) = couple L a b - couple L a c := by
  funext t x
  exact map_sub _ (b t x) (c t x)

section
variable (L : Series E J) (e : Jet2 G →L[ℝ] E)

theorem eval (n : ℕ) (t x) (v : Fin n → Jet2 G) :
    L n t x (fun i => e (v i)) =
    ∑ k, (∏ i, coords (v i) (k i)) • board L e t x n k := by
  have h (i) : e (v i) = ∑ j, coords (v i) j • e (jetBasis ℝ j) := by
    simp_rw [← map_smul, ← map_sum, sum_jetBasis]
  simp_rw [h]
  rw [ContinuousMultilinearMap.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ, board]

theorem force_feed (p : Slot → U) (S : Slot) :
    force L (fun A => feed e (p A)) S = interaction (board L e) p S := by
  funext t x j
  simp only [force, Finset.sum_apply, feed, interaction, mix, Pi.one_apply, one_mul]
  refine sum_congr rfl fun n _ => sum_congr rfl fun w _ => ?_
  rw [eval L e n t x (fun l => (p (w l)).j2 t x), Finset.sum_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem couple_feed (u v : U) :
    couple L (feed e u) (feed e v) = duet (board L e) u v := by
  funext t x
  have h (a b : Jet2 G) : ![e a, e b] = fun l => e (![a, b] l) := by
    funext i; fin_cases i <;> rfl
  simp only [couple, feed, symTwo_apply, h, eval, duet, Fin.prod_univ_two, ← sum_add_distrib,
    ← add_smul]
  rfl

end

/-! ## Singling out mixed terms involving a triple -/

attribute [local irreducible] parts

open Classical in
theorem select {F : Type} [AddCommMonoid F] (f : ∀ n : ℕ, (Fin n → Slot) → F)
    (hf : ∀ n, 2 ≤ n → ∀ w, IsPart univ w → ¬Large univ w → f n w = 0) :
    ∑ n ∈ Icc 2 (univ : Slot).card, ∑ w ∈ parts univ n, f n w =
      ∑ i, (f 2 ![{i}, triple i] + f 2 ![triple i, {i}]) := by
  let S : Slot := univ
  have hS : 3 ≤ S.card := by simp [S]
  trans ∑ i ∈ S, ∑ n ∈ Icc 2 S.card, ∑ w ∈ parts S n,
    if Tip S i w then f n w else 0
  · symm
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    replace hn := (mem_Icc.mp hn).1
    rw [sum_comm]
    refine sum_congr rfl fun w hw => ?_
    replace hw := mem_parts.mp hw
    by_cases h : Large S w
    · obtain ⟨i, hi, ht⟩ := (large_iff hw).mp h
      rw [sum_eq_single_of_mem i hi, ite_eq_left ht]
      exact fun j hj he => ite_eq_right (fun h' => he (h'.unique ht hw hj hi hS hn))
    · simp [hf n hn w hw h]
  refine sum_congr rfl fun i hi => ?_
  have hc : 2 ≤ S.card := by omega
  have ne : ![{i}, triple i] ≠ ![triple i, {i}] := by
    intro e
    have : ({i} : Slot) = triple i := congrFun e 0
    simpa [card_triple] using congrArg card this
  rw [sum_eq_single_of_mem 2 (mem_Icc.mpr ⟨le_rfl, hc⟩)]
  · rw [← sum_filter, tip_parts hi hc, sdiff_singleton_eq_erase, sum_pair ne]
  · intro n hn hne
    exact sum_eq_zero fun _ hw => ite_eq_right fun ht =>
      hne (ht.two (mem_parts.mp hw) hi (mem_Icc.mp hn).1)

theorem split_force (L : Series E J) (b c : Slot → Ground E)
    (low : ∀ A : Slot, A.card ≤ 2 → c A = b A) (zero : ∀ i, b (triple i) = 0) :
    force L c univ - force L b univ = ∑ i, couple L (b {i}) (c (triple i)) := by
  funext t x
  simp only [force, Finset.sum_apply, Pi.sub_apply, ← sum_sub_distrib]
  rw [select]
  · have ht (A B : Slot) (d : Slot → Ground E) :
        (fun l => d (![A, B] l) t x) = ![d A t x, d B t x] := by
      funext l; fin_cases l <;> rfl
    refine sum_congr rfl fun i _ => ?_
    simp only [ht, couple]
    rw [low _ (by simp), sub_add_sub_comm, ← symTwo_apply, ← symTwo_apply,
      zero, Pi.zero_apply, Pi.zero_apply, map_zero, sub_zero]
  · intro n hn w hw h
    refine sub_eq_zero.mpr (congrArg _ (funext fun l => ?_))
    have hc : (w l).card ≤ 2 := by
      have := card_lt_card (hw.ssubset hn l)
      have hu : (univ : Slot).card = 4 := by simp
      by_contra! hh
      exact h ⟨l, by omega⟩
    rw [low _ hc]

/-! ## Tiny congruence -/

variable [Zoom] {P : Hy ℝ}
variable {u v : Hy (Ground E)}

/-- Two polynomially bounded fields that agree up to a tiny error. -/
structure Twin (P : Hy ℝ) (u v : Hy (Ground E)) : Prop where
  left : Fast P u
  right : Fast P v
  tiny : Tiny P (u - v)

namespace Twin

theorem refl (h : Fast P u) : Twin P u u :=
  ⟨h, h, by simp only [sub_self]; exact .zero⟩

theorem sum {ι : Type} {s : Finset ι} {a b : Hy (ι → Ground E)}
    (h : ∀ i ∈ s, Twin P (a i) (b i)) :
    Twin P (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  refine ⟨.sum fun i hi => (h i hi).left, .sum fun i hi => (h i hi).right, ?_⟩
  simp only [← sum_sub_distrib]
  exact .sum fun i hi => (h i hi).tiny

theorem map (h : Twin P u v) (f : E →L[ℝ] F) :
    Twin P (fun t x => f (u t x)) (fun t x => f (v t x)) :=
  ⟨h.left.map f, h.right.map f, (h.tiny.map f).congr
    (.of_forall <| funext fun _ => funext fun _ => map_sub f _ _)⟩

theorem clm {a b : Hy (Ground (E →L[ℝ] F))}
    (g : Twin P a b) (h : Twin P u v) :
    Twin P (fun t x => a t x (u t x)) (fun t x => b t x (v t x)) := by
  refine ⟨g.left.bilinear_one h.left (.id ..), g.right.bilinear_one h.right (.id ..), ?_⟩
  exact Tiny.trans (v := fun t x => b t x (u t x)) (g.tiny.bilinear h.left (.id ..))
    ((h.tiny.bilinear g.right (.flip (.id ..))).congr
      (.of_forall <| funext fun t => funext fun x => map_sub (b t x) _ _))

theorem eval {n : ℕ} {a b : Hy (Ground (E [×n]→L[ℝ] F))}
    {u v : Hy (Fin n → Ground E)} (g : Twin P a b) (h : ∀ i, Twin P (u i) (v i)) :
    Twin P (fun t x => a t x (fun i => u i t x)) (fun t x => b t x (fun i => v i t x)) := by
  induction n with
  | zero =>
    have e (f : Fin 0 → Ground E) (t x) : (fun i => f i t x) = 0 := Subsingleton.elim ..
    simp only [e]
    exact g.map (ContinuousMultilinearMap.apply ℝ _ F 0)
  | succ n ih =>
    let c := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    have e (L : E [×(n + 1)]→L[ℝ] F) (f : Fin (n + 1) → Ground E) (t x) :
        L (fun i => f i t x) = c L (f 0 t x) (fun i => f i.succ t x) :=
      congrArg L (Fin.cons_self_tail (fun i => f i t x)).symm
    simp only [e]
    exact ih ((g.map c).clm (h 0)) (fun i => h i.succ)

end Twin

/-! ## Series estimates -/

def Tame (P : Hy ℝ) (L : Hy (Series E J)) : Prop :=
  ∀ n, Mild P (L n)

theorem Tame.series {f : Hy (E → J → ℝ)} {z : Hy (Ground E)}
    (h : ∀ n : ℕ, Mild P (fun t x => iteratedFDeriv ℝ n f (z t x))) :
    Tame P (series f z) :=
  fun n => (h n).map (-(n.factorial : ℝ)⁻¹ • .id ℝ _)

namespace Tame

variable {L : Hy (Series E J)} {a c : Hy (Slot → Ground E)}

theorem mild_board (h : Tame P L) (e : Jet2 G →L[ℝ] E) (n : ℕ) :
    Mild P (fun t x => board L e t x n) :=
  .pi fun i => (h n).map (ContinuousMultilinearMap.apply ℝ _ _ (fun l => e (jetBasis ℝ (i l))))

theorem twin (h : Tame P L) (S : Slot)
    (ht : ∀ A, A.Nonempty → A ⊂ S → Twin P (a A) (c A)) :
    Twin P (force L a S) (force L c S) := by
  refine Twin.sum fun n hn => Twin.sum fun w hw => ?_
  replace hw := mem_parts.mp hw
  exact Twin.eval (.refl (h n).fast)
    (fun l => ht _ (hw.nonempty l) (hw.ssubset (mem_Icc.mp hn).1 l))

theorem fast (h : Tame P L) (ha : ∀ A, Fast P (a A)) (S : Slot) :
    Fast P (force L a S) :=
  (h.twin S (fun A _ _ => .refl (ha A))).left

theorem faint_couple (h : Tame P L) (hu : Faint P u) (hv : Slack P v) :
    Faint P (couple L u v) :=
  (hu.apply (Mild.slack ((h 2).map symTwo))).bilinear hv (.id ..)

omit [Zoom] in
theorem feed_zero (e : Jet2 G →L[ℝ] E) : feed e 0 = 0 := by
  funext t x
  change e (j2 (0 : V 4 → G) (tx t x)) = 0
  rw [Stab.Laser.j2_zero, map_zero]

/-- Approximation at full order. The triples are given to lower
precision than the singles and pairs. -/
theorem full (h : Tame P L) (hp : P ≲[poly] 1) (e : Jet2 G →L[ℝ] E)
    (p v : Hy (Slot → U))
    (pf : ∀ A, Faint P (p A))
    (pz : ∀ i, Ev (p (triple i) = 0))
    (ha : ∀ A, Fast P (a A))
    (low : ∀ A : Slot, A.Nonempty → A.card ≤ 2 → Twin P (a A) (feed e (p A)))
    (high : ∀ i, Slack P (a (triple i) - feed e (v (triple i)))) :
    Faint P (force L a univ - (interaction (board L e) p univ +
      ∑ i, duet (board L e) (p {i}) (v (triple i)))) := by
  -- Replace singles and pairs in the exact interaction by model inputs.
  let b : Hy (Slot → Ground E) := fun A => feed e (p A)
  let c : Hy (Slot → Ground E) := fun A => if A.card ≤ 2 then b A else a A
  have twin (A : Slot) (hA : A.Nonempty) : Twin P (a A) (c A) := by
    unfold c
    by_cases hh : A.card ≤ 2
    · simp only [hh, ↓reduceIte]
      exact low A hA hh
    · simp only [hh, ↓reduceIte]
      exact .refl (ha A)
  have f₁ := (h.twin univ (fun A hA _ => twin A hA)).tiny.faint hp
  -- Coupling to the remaining triple-slot error is faint.
  have f₂ : Faint P (∑ i, couple L (b {i}) (a (triple i) - feed e (v (triple i)))) :=
    .sum fun i _ => h.faint_couple ((pf _).j2.map e) (high i)
  simp only [← force_feed, ← couple_feed]
  apply (f₁.add f₂).congr
  have bz : Ev (∀ i, b (triple i) = 0) :=
    Filter.eventually_all.mpr fun i => (pz i).mono fun e' =>
      (congrArg (feed e) e').trans (feed_zero e)
  filter_upwards [bz] with k hk
  have hsplit := split_force L b c (fun A hA => ite_eq_left hA) hk
  have hc (i) : c (triple i) = a (triple i) := ite_eq_right (by rw [card_triple]; decide)
  simp only [hc] at hsplit
  simp only [couple_sub, sum_sub_distrib, ← hsplit]
  rw [← add_sub_assoc, sub_add_sub_cancel, sub_sub]

end Tame

end

/-!
# Quadratic interaction as an adjoint source

When a singleton couples with an unknown triple-slot solution in
the final source, integrate by parts to take all derivatives off the
unknown. This produces an emitter: an adjoint right-hand side built
locally from that singleton by a differential operator of order at
most two. Its symbol has the opposite-frequency pairing from
`Bsource`.
-/

section
open SmoothBranching.Cc

open Stabilization.Sweep Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor
open Stabilization.Branching.Rig.Probe.Gaussian
open Set Filter MeasureTheory

local notation "H" => Ten ℂ

/-- Apply local emitter operator. -/
@[expose] public def emit (d : Diff2) (u : U) : U :=
  fun t x => d t x (u.j2 t x)

/-! ## Brick integration by parts -/

local notation "R" => Ground ℝ
local notation "I" => JetIx SymIx

def avg (P : ℝ) : R →ₗ[ℝ] ℝ :=
  (integralL (volume.restrict (brick 0 P))).comp
    (show R →ₗ[ℝ] (V 4 → ℝ) from
      { toFun := Ground.uncurry
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

theorem avg_dot {J : Type} [Fintype J] (P : ℝ) (u v : Ground (J → ℝ)) :
    avg P (fun t x => u t x ⬝ᵥ v t x) = brickForm 0 P u v :=
  (brickForm_apply ..).symm

abbrev D (l : Fin 4) (a : R) : R := Ground.curry (pd l a.uncurry)

variable [Zoom] {P : Hy ℝ}

section
variable {a b : Hy R}

theorem avg_eq (h : Fast P a) : Ev (avg P a = ∫ x in brick 0 P, a.uncurry x) :=
  (h.contDiff 0).mono fun g => integralL_eq _
    (g.continuous.continuousOn.integrableOn_compact (brick_compact _ _))

theorem mul (h : Fast P a) (g : Fast P b) : Fast P (a * b) :=
  h.bilinear_one g (.mul ℝ ℝ)

theorem D_mul (h : Fast P a) (g : Fast P b) (l : Fin 4) :
    Ev (D l (a * b) = D l a * b + a * D l b) := by
  filter_upwards [h.contDiff 1, g.contDiff 1] with i h g
  funext t x
  have := pd_mul (i := l) (h.differentiable (by simp) (tx t x)) (g.differentiable (by simp) _)
  rw [Ground.uncurry_tx, Ground.uncurry_tx] at this
  exact this

theorem ibp (h : Fast P a) (g : Fast P b) (l : Fin 4) :
    Ev (avg P (a * D l b) = -avg P (D l a * b)) := by
  filter_upwards [avg_eq (mul h (g.pd l)), avg_eq (mul (h.pd l) g), h.time, h.space, h.contDiff 1,
    g.time, g.space, g.contDiff 1] with i e f t s h r q g
  rw [e, f]
  have mu (a b : R) (x) : (a * b).uncurry x = a.uncurry x * b.uncurry x := rfl
  simp only [mu, Ground.uncurry_curry]
  exact brick_ibp t s h r q g (.mul ℝ ℝ) l

end

/-! ## Jet coordinates and derivative order -/

section
omit [Zoom]

def row (i : I) : Jet2 G →L[ℝ] ℝ :=
  (.proj i : (I → ℝ) →L[ℝ] ℝ).comp coordsL.toContinuousLinearMap

def coord (i : I) (u : U) : R := fun t x => coords (u.j2 t x) i

def up (l : Fin 4) (i : I) : I :=
  match i with
  | (.val, k) => (.d l, k)
  | (.d j, k) => (.dd l j, k)
  | _ => i

abbrev ord (i : I) := order i.1

theorem ord_up (l : Fin 4) {i : I} (hi : ord i < 2) : ord (up l i) = ord i + 1 := by
  rcases i with ⟨i, k⟩
  cases i
  · rfl
  · rfl
  · exact (lt_irrefl _ hi).elim

theorem fourier_up (l : Fin 4) {i : I} (hi : ord i < 2) (ξ : V 4) (A : H) :
    fourier ξ A (up l i) = (Complex.I * ξ l) * fourier ξ A i := by
  rcases i with ⟨i, k⟩
  cases i with
  | val => simp [fourier, up, fourierFactor]
  | d j =>
    simp only [fourier, up, fourierFactor]
    linear_combination - (ξ l : ℂ) * (ξ j : ℂ) * A k * Complex.I_sq
  | dd => exact (lt_irrefl _ hi).elim

end

theorem fast_coord {u : Hy U} (h : Fast P u) (i : I) : Fast P (coord i u) :=
  h.j2.map (row i)

theorem D_coord {u : Hy U} (h : Fast P u) (l : Fin 4) {i : I} (hi : ord i < 2) :
    Ev (D l (coord i u) = coord (up l i) u) := by
  rcases i with ⟨i, k⟩
  cases i with
  | val =>
    filter_upwards [h.contDiff 1] with a ha
    funext t x
    exact pd_apply (ha.differentiable (by simp) (tx t x)) k
  | d j =>
    filter_upwards [(h.pd j).contDiff 1] with a ha
    funext t x
    refine (pd_apply (ha.differentiable (by simp) (tx t x)) k).trans ?_
    rw [Ground.uncurry_curry]
    rfl
  | dd => exact (lt_irrefl _ hi).elim

/-! ## What to accumulate in a transposition -/

abbrev Density := U → U → R
abbrev Symbol := Ground (V 4 → H → H)

/-- The bilinear density `b`, tested on any two polynomially bounded
fields, amounts to pairing the image of the first by a local operator
with the second; moreover that operator has symbol `s`. -/
def Transpose (P : Hy ℝ) (b : Hy Density) (s : Hy Symbol) : Prop :=
  ∃ d : Hy Diff2, Mild P d ∧ Ev (∀ t x, principal (d t x) = s t x) ∧
    ∀ {u v : Hy U}, Fast P u → Fast P v →
      Ev (brickForm 0 P (emit d u) v = avg P (b u v))

namespace Transpose
open scoped SmoothBranching.FilterAll

variable {b b' : Hy Density} {s s' : Hy Symbol}

theorem via (h : Transpose P b s) (hs : Ev (s = s'))
    (hb : ∀ {u v : Hy U}, Fast P u → Fast P v → Ev (avg P (b u v) = avg P (b' u v))) :
    Transpose P b' s' := by
  obtain ⟨d, m, g, r⟩ := h
  refine ⟨d, m, (filter_all _i => fun t x => ((¡g) t x).trans (congrFun (congrFun (¡hs) t) x)), fun hu hv => ?_⟩
  exact filter_all _i => (¡(r hu hv)).trans (¡(hb hu hv))

theorem zero : Transpose P 0 0 := by
  refine ⟨0, .zero, .of_forall ?_, fun {u v} _ _ => .of_forall ?_⟩
  · intro i t x
    funext ξ A
    exact map_zero packC
  · intro i
    change brickForm 0 P 0 v = avg P 0
    rw [map_zero, LinearMap.zero_apply, map_zero]

omit [Zoom] in
theorem add_principal (a b : DiffCoeff) :
    principal (a + b) = principal a + principal b := by
  funext ξ A
  simp only [Pi.add_apply, principal, onComplex, ← map_add]
  rfl

theorem add (h : Transpose P b s) (g : Transpose P b' s') :
    Transpose P (b + b') (s + s') := by
  obtain ⟨d, m, e, f⟩ := h; obtain ⟨c, n, a, r⟩ := g
  refine ⟨d + c, m.add n, ?_, fun {u v} hu hv => ?_⟩
  · filter_upwards [e, a] with i h g t x
    exact (add_principal _ _).trans (congrArg₂ (·+·) (h t x) (g t x))
  · filter_upwards [f hu hv, r hu hv] with i h g
    change brickForm 0 P (emit d u + emit c u) v = avg P (b u v + b' u v)
    rw [map_add, LinearMap.add_apply, map_add, h, g]

theorem sum {ι : Type} [Fintype ι] {b : Hy (ι → Density)} {s : Hy (ι → Symbol)}
    (h : ∀ i, Transpose P (b i) (s i)) : Transpose P (∑ i, b i) (∑ i, s i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Transpose

/-! ## Transposing one monomial -/

def mono (a : R) (i j : I) : Density :=
  fun u v => a * coord i u * coord j v

def sym (a : R) (i j : I) : Symbol :=
  fun t x ξ A k => if ord i + ord j = 2 then
    a t x * (fourier ξ A i * fourier (-ξ) (Pi.single k 1) j)
  else 0

def unit (i : I) (k : SymIx) : DiffCoeff :=
  (ContinuousLinearMap.single ℝ _ k).comp (row i)

section
omit [Zoom]

theorem unit_complex (z : Jet2 H) (i : I) (k l : SymIx) (a : ℝ) :
    onComplex (a • unit i k) z l = if l = k then a * coords z i else 0 := by
  change (⟨a * (Pi.single k (coords (realJet z) i) : G) l,
    a * (Pi.single k (coords (imagJet z) i) : G) l⟩ : ℂ) = _
  split_ifs with h
  · rw [h, Pi.single_eq_same, Pi.single_eq_same]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases i with ⟨i, _⟩; cases i <;> rfl
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases i with ⟨i, _⟩; cases i <;> rfl
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mul_zero]
    rfl

theorem coords_top (i : I) (ξ : V 4) (A : H) :
    coords (0, fun j k => (-(ξ j : ℂ) * (ξ k : ℂ)) • A) i =
      if ord i = 2 then fourier ξ A i else 0 := by
  rcases i with ⟨i, _⟩
  cases i <;> rfl

theorem unit_symbol (i : I) (k : SymIx) (a : R) (t x) :
    principal (a t x • unit i k) = sym a i (.val, k) t x := by
  funext ξ A l
  rw [principal, unit_complex, coords_top, sym]
  simp only [show ord (.val, k) = 0 from rfl, Nat.add_zero,
    show fourier (-ξ) (Pi.single l 1) (.val, k) = 1 * (Pi.single l 1 : H) k from rfl, one_mul]
  by_cases h : l = k
  · rw [h, Pi.single_eq_same, ite_eq_left rfl, mul_one, mul_ite_zero]
  · rw [ite_eq_right h, Pi.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero, ite_self]

end

theorem base {a : Hy R} (ha : Mild P a) (i : I) (k : SymIx) :
    Transpose P (mono a i (.val, k)) (sym a i (.val, k)) := by
  refine ⟨fun t x => a t x • unit i k, ha.map (.toSpanSingleton ℝ (unit i k)),
    .of_forall (unit_symbol i k a), ?_⟩
  intro u v _ _
  refine .of_forall ?_
  intro r
  rw [← avg_dot]
  congr 1
  funext t x
  change ((a t x • Pi.single k (coord i u t x) : G) ⬝ᵥ v t x)
    = a t x * coord i u t x * v t x k
  rw [← Pi.single_smul, single_dotProduct]
  rfl

omit [Zoom] in
theorem sym_up (a : R) (l : Fin 4) {i j : I} (h : ord i + ord j < 2) :
    sym (-D l a) i j + sym (-a) (up l i) j = sym a i (up l j) := by
  have hi : ord i < 2 := by omega
  have hj : ord j < 2 := by omega
  funext t x ξ A k
  simp only [Pi.add_apply, sym, ord_up l hi, ord_up l hj, ite_eq_right h.ne, zero_add]
  rw [show ord i + 1 + ord j = ord i + (ord j + 1) by omega]
  split_ifs
  · rw [fourier_up l hi, fourier_up l hj]
    simp only [Pi.neg_apply, Complex.ofReal_neg]
    ring
  · rfl

def Transfer (P : Hy ℝ) (j : I) : Prop :=
  ∀ ⦃a : Hy R⦄, Mild P a → ∀ (i : I), ord i + ord j ≤ 2 →
    Transpose P (mono a i j) (sym a i j)

theorem step {j : I} (hj : ord j < 2) (ih : Transfer P j)
    (l : Fin 4) : Transfer P (up l j) := by
  intro a ha i h
  rw [ord_up l hj] at h
  have hi : ord i < 2 := by omega
  have h' : ord i + ord j < 2 := by omega
  have lower := ih (ha.pd l).neg i h'.le
  have top := ih ha.neg (up l i) (by rw [ord_up l hi]; omega)
  refine (lower.add top).via (.of_forall (sym_up a l h')) ?_
  intro u v hu hv
  have hc := fast_coord hu i
  filter_upwards [ibp (mul ha.fast hc) (fast_coord hv j) l, D_mul ha.fast hc l,
    D_coord hu l hi, D_coord hv l hj] with k e f g r
  simp only [mono, Pi.add_apply]
  rw [← r, e, f, g, ← map_neg, ← add_mul, neg_mul, neg_mul, ← neg_add, neg_mul]

theorem transfer (j : I) : Transfer P j := by
  rcases j with ⟨j, k⟩
  have b : Transfer P (.val, k) := fun ⦃_⦄ ha i _ => base ha i k
  have d (l) : Transfer P (.d l, k) := step (by simp [ord, order]) b l
  cases j with
  | val => exact b
  | d l => exact d l
  | dd l m => exact step (by simp [ord, order]) (d m) l

theorem transpose_mono {a : Hy R} (ha : Mild P a) (i j : I)
    (high : 2 < ord i + ord j → Ev (a = 0)) :
    Transpose P (mono a i j) (sym a i j) := by
  rcases le_or_gt (ord i + ord j) 2 with h | h
  · exact transfer j ha i h
  refine Transpose.zero.via (.of_forall ?_) (fun {u v} _ _ => (high h).mono ?_)
  · intro r; funext t x ξ A k
    rw [sym, ite_eq_right h.ne']
    rfl
  · intro _ e; rw [mono, e, zero_mul, zero_mul]; rfl

/-! ## Summing the interaction table -/

variable {J : Type} [Fintype J]

@[expose] public def dot : (J → ℝ) →L[ℝ] (J → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

section
variable (τ : Board J) (z : Ground (J → ℝ))

def density : Density :=
  fun u v t x => duet τ u v t x ⬝ᵥ z t x

def weight (i : Fin 2 → I) : R :=
  fun t x => τ t x 2 i ⬝ᵥ z t x

def symbol : Symbol :=
  ∑ i, (sym (weight τ z i) (i 0) (i 1) + sym (weight τ z i) (i 1) (i 0))

omit [Zoom] in
theorem density_eq :
    density τ z = ∑ i, (mono (weight τ z i) (i 0) (i 1) + mono (weight τ z i) (i 1) (i 0)) := by
  funext u v t x
  simp only [density, duet, sum_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_apply,
    Pi.add_apply, mono, weight, coord, Pi.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Zoom] in
theorem symbol_eq (t x ξ A k) :
    symbol τ z t x ξ A k = ∑ i,
      (if jetDegree i = 2 then (weight τ z i t x : ℂ) else 0) *
        (fourier ξ A (i 0) * fourier (-ξ) (Pi.single k 1) (i 1) +
          fourier (-ξ) (Pi.single k 1) (i 0) * fourier ξ A (i 1)) := by
  simp only [symbol, Finset.sum_apply, Pi.add_apply, sym, jetDegree, Fin.sum_univ_two, ord]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm (order (i 1).1)]
  split_ifs
  · rw [mul_add, mul_comm (fourier ξ A (i 1))]
  · rw [add_zero, zero_mul]

end

theorem transpose_board {τ : Hy (Board J)} {z : Hy (Ground (J → ℝ))}
    (h : MildBoard P τ) (g : Mild P z) :
    Transpose P (density τ z) (symbol τ z) := by
  simp only [density_eq]
  refine Transpose.sum fun i => ?_
  have w : Mild P (weight τ z i) := ((h.mild 2).apply i).bilinear_one g dot
  have hi (d : 2 < ord (i 0) + ord (i 1)) : Ev (weight τ z i = 0) := by
    have : 2 < jetDegree i := by rw [jetDegree, Fin.sum_univ_two]; exact d
    filter_upwards [h.high 2 i le_rfl this] with k hk
    funext t x
    rw [weight, hk, zero_dotProduct]
    rfl
  exact (transpose_mono w _ _ hi).add (transpose_mono w _ _ (by rwa [Nat.add_comm]))

/-! ## Identifying the symbol -/

omit [Zoom] in
theorem symbol_zero (τ : Board J) (z : Ground (J → ℝ))
    (h : ∀ i, jetDegree i = 2 → ∀ t x, τ t x 2 i = 0) :
    symbol τ z = 0 := by
  funext t x ξ A k
  rw [symbol_eq]
  exact Finset.sum_eq_zero fun i _ => by
    split_ifs with hi
    · rw [weight, h i hi, zero_dotProduct, Complex.ofReal_zero, zero_mul]
    · rw [zero_mul]

section
omit [Zoom]

theorem binary_eq (T : JetTable SymIx) (ξ η : V 4) (A B : H) :
    binary T ξ η A B =
    ∑ i, (fourier ξ A (i 0) * fourier η B (i 1) +
      fourier η B (i 0) * fourier ξ A (i 1)) • tick T 2 i := by
  funext l
  simp only [binary_def, halfBin, LinearMap.mk₂_apply, Pi.add_apply, ← Finset.sum_add_distrib,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_add]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser in
theorem symbol_B (τ : Board SymIx) (u z : U)
    (h : ∀ i, jetDegree i = 2 → ∀ t x, τ t x 2 i = topTable Reduced.form (u t x) 2 i)
    (t x ξ A) :
    symbol τ z t x ξ A = Bsource (u t x) ξ A (cVec (z t x)) := by
  funext k
  rw [symbol_eq, Bsource, binary_eq, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  refine congrArg₂ _ rfl ?_
  rw [dotProduct_comm]
  split_ifs with hi
  · simp only [weight, h i hi, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, tick, ite_eq_left hi]
    rfl
  · exact (Finset.sum_eq_zero (fun _ _ => by rw [tick, ite_eq_right hi, zero_mul])).symm

end

/-- Emitter transposing a wave and an auxiliary (constraint) binary
interaction. The auxiliary board has vanishing second-order symbol. -/
public theorem emitter {h : Hy Cell} {τ : Hy (Board SymIx)} {κ : Hy (Board J)}
    {z : Hy U} {w : Hy (Ground (J → ℝ))}
    (ht : WaveBoard P h τ) (hc : MildBoard P κ)
    (low : ∀ i, jetDegree i = 2 → Ev (∀ t x, κ t x 2 i = 0))
    (hz : Mild P z) (hw : Mild P w) :
    ∃ d : Hy Diff2, Emitter P h z d ∧ ∀ {u v : Hy U}, Fast P u → Fast P v →
      Ev (brickForm 0 P (emit d u) v =
        brickForm 0 P (duet τ u v) z + brickForm 0 P (duet κ u v) w) := by
  obtain ⟨d, m, s, e⟩ := (transpose_board ht.toMildBoard hz).add (transpose_board hc hw)
  refine ⟨d, ⟨m, ?_⟩, ?_⟩
  · have l : Ev (∀ i, jetDegree i = 2 → ∀ t x, κ t x 2 i = 0) :=
      eventually_all.mpr fun i => eventually_all.mpr (low i)
    have r : Ev (∀ i, jetDegree i = 2 → ∀ t x, τ t x 2 i =
        topTable Reduced.form (h.u t x) 2 i) :=
      eventually_all.mpr fun i => eventually_all.mpr (ht.top 2 i le_rfl)
    filter_upwards [s, l, r] with i s l r t x ξ A
    rw [s, symbol_zero _ _ l, add_zero, symbol_B _ _ _ r]
  · intro u v hu hv
    filter_upwards [e hu hv] with i e
    rw [e, Pi.add_apply, Pi.add_apply, map_add, ← avg_dot, ← avg_dot]
    rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Actor
