module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glint.CurvatureMoment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWitnessDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Curvature signal calculus

The deterministic leading-order asymptotics combined with the Gaussian moment
argument of `Moment`. This reduces the curvature tests to showing:

1. On every spectral mode, Q (normalized Kretschmann) vanishes.
2. On at least one input reachable in the spectral span, both Q and
   the full witness determinant test P are nonvanishing at subpower size.

See `Physical.curvature` below. The signal polynomials are explicit,
with the key rule for evaluating on sums of exponential tones
(`signal_tones`).

Internal to `First.Curvature`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glint

noncomputable section
open scoped Dominance Est TensRing
set_option autoImplicit false
open scoped Accelerate FastAdditive

/-! ## Curvature signal algebra -/

section
open Finset
open scoped EstAuto

abbrev I := Fin 4
abbrev Word := List I

/-- Shuffle product (jet of product). -/
def shuffle (f g : Word → ℝ) (w : Word) : ℝ :=
  ∑ j : Fin (splits w).length, f ((splits w).get j).1 * g ((splits w).get j).2

theorem shuffle_eq (f g : Word → ℝ) (w : Word) :
    shuffle f g w = ((splits w).map (fun p => f p.1 * g p.2)).sum := by
  rw [← List.ofFn_get (splits w), List.map_ofFn, List.sum_ofFn]
  rfl

theorem split_length (w : Word) (j : Fin (splits w).length) :
    ((splits w).get j).1.length + ((splits w).get j).2.length = w.length := by
  simpa using (splits_perm ((splits w).get_mem j)).length_eq

/-- Get a matrix derivative from jet data. Extend beyond 11 arbitrarily. -/
def jetAt (v : Data) (w : Word) (a b : I) : ℝ :=
  if h : w.length ≤ 11 then v (⟨w, h⟩, a, b) else 0

/-- First-kind Christoffel on the wave jet. -/
def crLow (v : Data) (w : Word) (a i j : I) : ℝ :=
  (1/2) * (jetAt v (w++[i]) j a + jetAt v (w++[j]) i a - jetAt v (w++[a]) i j)

/-- Leading curvature. -/
def R (v : Data) (w : Word) : Arr4 4 :=
  fun a b i j => crLow v (w++[i]) a j b - crLow v (w++[j]) a i b

/-- Leading scalar readings at derivative w. `n = 0` gives Kretschmann:
same contraction as `Mat.pair4`, using the Leibniz rule.
Thereafter iterate Box, frozen. -/
def signal (g : Mat 4) (v : Data) : ℕ → Word → ℝ
  | 0, w =>
    ∑ a, ∑ b, ∑ c, ∑ d, g.inv a c * g.inv b d *
      ∑ i, ∑ j, ∑ k, ∑ l, g.inv i k * g.inv j l *
        shuffle (fun u => R v u a b i j) (fun u => R v u c d k l) w
  | n+1, w => ∑ i, ∑ j, g.inv i j * signal g v n (w++[i, j])

def Q (g : Mat 4) (v : Data) : ℝ := signal g v 0 []

/-- Signal version of `witMat`. -/
def panel (g : Mat 4) (v : Data) : Mat 5 :=
  fun a => X.cons (-(witPower true a : ℝ) * signal g v a [])
    (fun i => signal g v a [i])

def P (g : Mat 4) (v : Data) : ℝ := Q g v * (panel g v).det

variable {K : Scale} {g : ℋ (Mat 4)}

section Degrees
variable {d : ℕ}

lemma Hom.funScale {r : ℋ ℝ} {f : ℋ (Data → ℝ)} (hr : K.Bd 0 r) (hf : Hom K d f) :
    Hom K d (fun z => r * f z) := Hom.smul hr hf

lemma hom_jet (w : Word) (i j) : Hom K 1 (fun v => jetAt v w i j) := by
  by_cases h : w.length ≤ 11
  · simp only [jetAt, dite_eq_left h]; exact Hom.var _
  simp only [jetAt, dite_eq_right h]; exact Hom.zero

lemma hom_crLow (w : Word) (a i j) : Hom K 1 (fun v => crLow v w a i j) :=
  Hom.smul (c := 1/2) (by dominance)
    (((hom_jet _ _ _).add (hom_jet _ _ _)).sub (hom_jet _ _ _))

lemma hom_R (w : Word) (a b i j) : Hom K 1 (fun v => R v w a b i j) :=
  (hom_crLow _ _ _ _).sub (hom_crLow _ _ _ _)

lemma hom_signal (hg : K.Bd 0 g.inv) (n : ℕ) (w : Word) :
    Hom K 2 (fun v => signal g v n w) := by
  induction n generalizing w with
  | zero =>
    unfold signal shuffle
    iterate 4 refine .fun_sum fun _ => ?_
    refine .funScale (by est) ?_
    iterate 4 refine .fun_sum fun _ => ?_
    refine .funScale (by est) (.fun_sum fun j => ?_)
    exact (hom_R _ _ _ _ _).mul (hom_R _ _ _ _ _)
  | succ n ih =>
    unfold signal
    exact .fun_sum fun _ => .fun_sum fun _ => .funScale (by est) (ih _)

lemma hom_Q (hg : K.Bd 0 g.inv) : Hom K 2 (Q g) := hom_signal hg 0 []

lemma hom_panel (hg : K.Bd 0 g.inv) (a j : Fin 5) : Hom K 2 (fun v => panel g v a j) := by
  cases j using Fin.cases with
  | zero =>
    simp only [panel, X.cons_zero]
    exact .funScale (by est) (hom_signal hg _ _)
  | succ j =>
    simp only [panel, X.cons_succ]
    exact hom_signal hg _ _

lemma hom_P (hg : K.Bd 0 g.inv) : Hom K 12 (P g) := by
  have h : Hom K 10 (fun v => (panel g v).det) := by
    simp only [Mat.det, Matrix.det_apply', Mat.toMatrix, Matrix.of_apply]
    refine .fun_sum fun σ => .funScale (by est) ?_
    simpa only [card_univ, Fintype.card_fin] using
      (Hom.fun_prod (s := univ) (fun i => hom_panel hg (σ i) i))
  exact (hom_Q hg).mul h

end Degrees

/-! ## Evaluation on plane waves -/

/-- Riemann symbol (real exponential convention). -/
def symb (k : X 4) (p : Mat 4) : Arr4 4 :=
  fun a b i j => (1/2) *
    (k i * (k b * p j a - k a * p j b)
     - k j * (k b * p i a - k a * p i b))

lemma mn_append (w u : Word) (k : X 4) : mn (w++u) k = mn w k * mn u k := by simp [mn]

lemma R_symbol {k : X 4} {p : Mat 4} {w : Word} {v : Data} {s : ℝ}
    (e : ∀ i j a b, jetAt v (w++[i]++[j]) a b = s * k i * k j * p a b) :
    R v w = s • symb k p := by
  ext
  simp only [R, crLow, e, Pi.smul_apply, smul_eq_mul, symb]
  ring

lemma R_tone (k : X 4) (p : Mat 4) (w : Word) (h : w.length ≤ 9) :
    R (tone k p) w = mn w k • symb k p := by
  refine R_symbol fun i j a b => ?_
  rw [jetAt, dite_eq_left (by simp only [List.length_append, List.length_singleton]; omega)]
  simp [tone, mn, mul_assoc]

lemma R_chord (k : X 4) (p : Mat 4) (b : Bool) :
    R (chord k p b) [] = phase b 2 • symb k p := by
  exact R_symbol fun i j a d => by simp [jetAt, chord, tone, mn, mul_assoc]

lemma shuffle_nil (f g : Word → ℝ) : shuffle f g [] = f [] * g [] := by
  simp [shuffle_eq, splits_nil]

lemma Q_chord (g : Mat 4) (k : X 4) (p : Mat 4) (b : Bool) :
    Q g (chord k p b) = (phase b 2)^2 * g.pair4 (symb k p) (symb k p) := by
  simp only [Q, signal, shuffle_nil, R_chord, Pi.smul_apply, smul_eq_mul]
  unfold Mat.pair4 Mat.pair
  tens_ring

variable {ι : Type} [Fintype ι]

lemma jetAt_sum (v : ι → Data) (w : Word) (i j) :
    jetAt (∑ l, v l) w i j = ∑ l, jetAt (v l) w i j := by
  by_cases h : w.length ≤ 11 <;> simp [jetAt, h]

lemma R_sum (v : ι → Data) (w : Word) (a b i j) :
    R (∑ l, v l) w a b i j = ∑ l, R (v l) w a b i j := by
  simp only [R, crLow, jetAt_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]

lemma mn_shuffle (w : Word) (k l : X 4) :
    shuffle (fun u => mn u k) (fun u => mn u l) w = mn w (k+l) := by
  induction w using List.reverseRecOn with
  | nil => simp [shuffle_eq, splits_nil, mn]
  | append_singleton w i ih =>
    rw [shuffle_eq, splits_snoc, mn_append, ← ih, shuffle_eq]
    simp only [List.map_append, List.map_map, Function.comp_def, List.sum_append, mn_append]
    simp only [show ∀ k, mn [i] k = k i from by simp [mn], Pi.add_apply]
    rw [mul_add]
    congr 1
    · rw [← List.sum_map_mul_right]
      simp [mul_right_comm]
    · rw [← List.sum_map_mul_right]
      simp [mul_assoc]

lemma signal_zero_tones (g : Mat 4) (k : ι → X 4) (p : ι → Mat 4)
    (w : Word) (h : w.length ≤ 9) :
    signal g (∑ i, tone (k i) (p i)) 0 w =
    ∑ i, ∑ j, mn w (k i + k j) * g.pair4 (symb (k i) (p i)) (symb (k j) (p j)) := by
  have h₁ (j) : ((splits w).get j).1.length ≤ 9 := by have := split_length w j; omega
  have h₂ (j) : ((splits w).get j).2.length ≤ 9 := by have := split_length w j; omega
  have sym (u : Word) (hu : u.length ≤ 9) (a b i j) :
      R (∑ m, tone (k m) (p m)) u a b i j =
      ∑ m, mn u (k m) * symb (k m) (p m) a b i j := by
    rw [R_sum]
    exact sum_congr rfl fun _ _ => by rw [R_tone _ _ _ hu]; rfl
  simp only [← mn_shuffle]
  unfold signal shuffle Mat.pair4 Mat.pair
  tens_ring [fun j => sym _ (h₁ j), fun j => sym _ (h₂ j)]

theorem signal_tones (g : Mat 4) (k : ι → X 4) (p : ι → Mat 4)
    (n : ℕ) (w : Word) (h : w.length + 2*n ≤ 9) :
    signal g (∑ i, tone (k i) (p i)) n w =
    ∑ i, ∑ j, mn w (k i + k j) * (g.inv.bil (k i + k j) (k i + k j))^n *
      g.pair4 (symb (k i) (p i)) (symb (k j) (p j)) := by
  induction n generalizing w with
  | zero =>
    simpa only [pow_zero, mul_one] using signal_zero_tones g k p w (by omega)
  | succ n ih =>
    have hw (i j : I) : (w++[i, j]).length + 2*n ≤ 9 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have tail (i j : I) (k : X 4) : mn [i, j] k = k i * k j := by simp [mn]
    simp only [signal, ih _ (hw _ _), mn_append, tail, pow_succ]
    unfold Mat.bil
    tens_ring

end

/-!
## Curvature signal on the stick

Internal to `First.Curvature`.
We track jets at a stick sample, using local wavelength units. At leading order:

* the metric and inverse are frozen;
* at positive derivative orders a stronger estimate: we know also the
  1/N term from the wave and the first derivative of the background;
* thus curvature, Kretschmann, box iterates and witness determinants,
  scaled with appropriate powers of wavelength and N, match the signal
  polynomials on wave sample data, up to power-small errors.
-/

open scoped EvRW

open Filter
open Finset hiding Icc Ioo
open scoped Topology EstAuto

variable {N : Scale}

/-! ## Matching jets modulo tiny -/

structure Match (N : Scale) (x y : ℋ ℝ) : Prop where
  bd : N.Bd 0 y
  err : Tiny N (x-y)

namespace Match
variable {x y x' y' : ℋ ℝ}

lemma congr (h : Match N x y) (e : Ev (x = x')) : Match N x' y := by evrw [← e]; exact h

lemma refl (h : N.Bd 0 x) : Match N x x := ⟨h, .of_zero (by evt []; simp)⟩

lemma zero : Match N 0 0 := refl .zero

lemma ofTiny (h : Tiny N x) : Match N x 0 := ⟨.zero, by simpa⟩

lemma bd_left (h : Match N x y) : N.Bd 0 x := by dominance only [h.err, h.bd]

lemma add (h : Match N x y) (h' : Match N x' y') : Match N (x+x') (y+y') :=
  ⟨h.bd.add h'.bd, (h.err.add h'.err).congr' (by intro; ring)⟩

lemma sub (h : Match N x y) (h' : Match N x' y') : Match N (x-x') (y-y') :=
  ⟨by dominance only [h.bd, h'.bd],
    (h.err.sub h'.err).congr' (by intro; ring)⟩

lemma mul (h : Match N x y) (h' : Match N x' y') : Match N (x*x') (y*y') :=
  ⟨by dominance only [h.bd, h'.bd],
    ((h.err.mul h'.bd_left).add (h'.err.rmul h.bd)).congr' (by intro; ring)⟩

variable {ι : Type} {s : Finset ι} {u v : ℋ (ι → ℝ)}

lemma sum (h : ∀ i, Match N (u i) (v i)) :
    Match N (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  rw [← sum_fn, ← sum_fn]
  exact sum_hom_rel .zero (fun i _ _ => (h i).add)

lemma prod (h : ∀ i, Match N (u i) (v i)) :
    Match N (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  rw [← prod_fn, ← prod_fn]
  exact prod_hom_rel (refl (x := 1) (by dominance)) (fun i _ _ => (h i).mul)

lemma det {d : ℕ} {A B : ℋ (Mat d)} (h : ∀ i j, Match N (A i j) (B i j)) :
    Match N A.det B.det := by
  simp only [Mat.det, Matrix.det_apply', Mat.toMatrix, Matrix.of_apply]
  exact sum fun σ => .mul (.refl (by est)) (.prod fun i => h (σ i) i)

lemma rel (h : Match N x y) (hy : N.Lo 0 y) : Ev (|x-y| < |y|) := by dominance only [h.err, hy]

end Match

abbrev Test := X 4 → ℝ

/-- Model for jets at local wavelength L, with common scaling factor r. -/
structure Model (N : Scale) (p : ℋ (X 4)) (L : ℋ ℝ) (n : ℕ)
    (r : ℋ ℝ) (f : ℋ Test) (F : ℋ (Word → ℝ)) : Prop where
  reg : Ev (CAt n f p)
  jet (w : Word) : w.length ≤ n → Match N (r * L ^ w.length * pds w f p) (F w)

def frozen (c : ℝ) (w : Word) : ℝ := if w = [] then c else 0

namespace Model
variable {p : ℋ (X 4)} {L : ℋ ℝ} {n : ℕ} {r s : ℋ ℝ}
  {f g : ℋ Test} {F G : ℋ (Word → ℝ)}

lemma at_order (h : Model N p L n r f F) (w : Word) (hw : w.length ≤ n) :
    Ev (CAt w.length f p) := by
  evt [h.reg] with hf; exact hf.lower (by exact_mod_cast hw)

lemma lower (h : Model N p L n r f F) {m : ℕ} (hm : m ≤ n) : Model N p L m r f F :=
  ⟨by evt [h.reg] with hf; exact hf.lower (by exact_mod_cast hm),
   fun w hw => h.jet w (hw.trans hm)⟩

lemma val (h : Model N p L n r f F) : Match N (r * f p) (F []) := by simpa using h.jet [] (by simp)

lemma rescale (h : Model N p L n r f F) (e : Ev (r = s)) : Model N p L n s f F := by
  evrw [← e]; exact h

lemma swap (h : Model N p L n r f F) (e : Ev (F = G)) : Model N p L n r f G := by
  evrw [← e]; exact h

lemma germ (h : Model N p L n r f F) (e : Ev (f =ᶠ[𝓝 p] g)) : Model N p L n r g F :=
  ⟨by evt [h.reg, e] with hf e; exact hf.congr e.symm,
    fun w hw => (h.jet w hw).congr (by evt [e]; rw [pds_congr w e])⟩

lemma eqv (h : Model N p L n r f F) (e : Ev (f = g)) : Model N p L n r g F :=
  h.germ (by evt [e]; rw [e])

lemma zero : Model N p L n r (fun _ => 0) (fun _ => 0) := by
  refine ⟨by evt []; exact CAt.const _, fun w _ => ?_⟩
  exact Match.zero.congr (by evt []; simp)

lemma add (h : Model N p L n r f F) (k : Model N p L n r g G) :
    Model N p L n r (fun x => f x + g x) (fun w => F w + G w) :=
  ⟨by evt [h.reg, k.reg] with a b; exact a.add b,
    fun w hw => ((h.jet w hw).add (k.jet w hw)).congr (by
      evt [h.at_order w hw, k.at_order w hw] with a b; rw [pds_add w a b, mul_add])⟩

lemma sub (h : Model N p L n r f F) (k : Model N p L n r g G) :
    Model N p L n r (fun x => f x - g x) (fun w => F w - G w) :=
  ⟨by evt [h.reg, k.reg] with a b; exact a.sub b,
    fun w hw => ((h.jet w hw).sub (k.jet w hw)).congr (by
      evt [h.at_order w hw, k.at_order w hw] with a b; rw [pds_sub w a b, mul_sub])⟩

lemma sum {ι : Type} {u : ℋ (ι → Test)} {U : ℋ (ι → Word → ℝ)}
    {s : Finset ι} (h : ∀ i, Model N p L n r (u i) (U i)) :
    Model N p L n r (fun x => ∑ i ∈ s, u i x) (fun w => ∑ i ∈ s, U i w) := by
  rw [← sum_fn₂, ← sum_fn₂]
  exact sum_hom_rel zero (fun i _ _ => (h i).add)

lemma pds_mul_scaled (f g : Test) (p : X 4) (w : Word) (r s L : ℝ)
    (hf : CAt w.length f p) (hg : CAt w.length g p) :
    r * s * L ^ w.length * pds w (fun x => f x * g x) p =
    shuffle (fun u => r * L ^ u.length * pds u f p)
      (fun v => s * L ^ v.length * pds v g p) w := by
  rw [pds_mul w hf hg, ← shuffle_eq (fun u => pds u f p) (fun v => pds v g p)]
  unfold shuffle
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← split_length w j, pow_add]
  ring

lemma mul (h : Model N p L n r f F) (k : Model N p L n s g G) :
    Model N p L n (r*s) (fun x => f x * g x) (shuffle F G) := by
  refine ⟨by evt [h.reg, k.reg] with a b; exact a.mul b, fun w hw => ?_⟩
  have hm : Match N (shuffle (fun u => r * L ^ u.length * pds u f p)
      (fun v => s * L ^ v.length * pds v g p) w) (shuffle F G w) :=
    .sum fun j => by
      have he := split_length w j
      exact (h.jet _ (by omega)).mul (k.jet _ (by omega))
  refine hm.congr ?_
  evt [h.at_order w hw, k.at_order w hw] with a b
  rw [pds_mul_scaled _ _ _ _ _ _ _ a b]

lemma frozen_right (F : Word → ℝ) (c : ℝ) :
    shuffle F (frozen c) = fun w => c * F w := by
  ext w
  rw [shuffle_eq, splits_head w, List.map_cons, List.sum_cons]
  have h : (((splits w).tail).map (fun p => F p.1 * frozen c p.2)).sum = 0 := by
    apply List.sum_eq_zero
    simp only [List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    simp [frozen, (splits_tail hp).2]
  rw [h]
  simp [frozen, mul_comm]

lemma coeff {c : ℋ ℝ} (h : Model N p L n 1 f (frozen c)) (k : Model N p L n r g G) :
    Model N p L n r (fun x => f x * g x) (fun w => c * G w) := by
  have m := k.mul h
  simp only [frozen_right, mul_one] at m
  exact m.eqv (by evt []; ext; exact mul_comm ..)

lemma coeff_mul {c d : ℋ ℝ} (h : Model N p L n 1 f (frozen c))
    (k : Model N p L n 1 g (frozen d)) :
    Model N p L n 1 (fun x => f x * g x) (frozen (c*d)) :=
  (h.coeff k).swap (by evt []; ext w; cases w <;> simp [frozen])

lemma frozen_model {c : ℋ ℝ} (hc : N.Bd 0 c) :
    Model N p L n 1 (fun _ => c) (frozen c) := by
  refine ⟨by evt []; exact CAt.const _, fun w _ => ?_⟩
  cases w with
  | nil => simpa [frozen] using Match.refl hc
  | cons i w =>
    simpa [frozen, pds_const_of_ne_nil (i::w) (by simp)] using (Match.zero (N := N))

lemma partial_model (h : Model N p L (n+1) r f F) (i : I) :
    Model N p L n (r*L) (pd i f) (fun w => F (w++[i])) :=
  ⟨by evt [h.reg] with hf; exact hf.pd i (by simp),
    fun w hw => (h.jet _ (by simp [hw])).congr (by
      evt []
      rw [pds_snoc]
      simp only [List.length_append, List.length_cons, List.length_nil]
      ring)⟩

-- Suppress a connection-times-field term, scaling out N.

lemma absorb (h : Model N p L n (N.val*L*r) f F) :
    Model N p L n (r*L) f (fun _ => 0) := by
  have tiny : Tiny N (N.val⁻¹) := by dominance
  refine ⟨h.reg, fun w hw => .ofTiny ((tiny.mul (h.jet w hw).bd_left).congr ?_)⟩
  evt []; simp only [mul_assoc, inv_mul_cancel_left₀ N.pos.ne']; ring

end Model

/-! ## From basic models to curvature -/

def onset (v : Data) (corr : Arr3 4) (w : Word) (i a b : I) : ℝ :=
  jetAt v (w++[i]) a b + frozen (corr i a b) w

/-- Track inputs for the leading signal algebra:
at order zero the metric itself freezes;
the scaled first derivative sees the wave jet as well as a possible macro background. -/
structure Feed (N : Scale) (p : ℋ (X 4)) (L : ℋ ℝ) (g : ℋ (X 4 → Mat 4)) (m : ℋ (Mat 4))
    (v : ℋ Data) (corr : ℋ (Arr3 4)) : Prop where
  det : Ev (m.det ≠ 0)
  field (i j) : Model N p L 11 1 (fun x => g x i j) (frozen (m i j))
  inv (i j) : Model N p L 11 1 (fun x => (g x).inv i j) (frozen (m.inv i j))
  slope (i a b) : Model N p L 10 (N.val*L) (fun x => pd i g x a b)
    (fun w => onset v corr w i a b)

namespace Feed

variable {p : ℋ (X 4)} {L : ℋ ℝ} {g : ℋ (X 4 → Mat 4)} {m : ℋ (Mat 4)}
  {v : ℋ Data} {corr : ℋ (Arr3 4)} (h : Feed N p L g m v corr)

def cr (m : Mat 4) (v : Data) (corr : Arr3 4) (w : Word) : Arr3 4 :=
  fun a i j => ∑ d, m.inv a d *
    ((1/2) * (onset v corr w i j d + onset v corr w j i d - onset v corr w d i j))

include h

lemma christ_model (a i j : I) : Model N p L 10 (N.val*L) (fun x => christ g x a i j)
    (fun w => cr m v corr w a i j) := by
  unfold cr christ
  refine Model.sum fun d => ?_
  have H := ((h.inv a d).lower (m := 10) (by decide)).coeff
    ((Model.frozen_model (c := 1/2) (by dominance)).coeff
      (((h.slope i j d).add (h.slope j i d)).sub (h.slope d i j)))
  exact H.eqv (by evt []; ext; ring)

lemma pd_christ (a i j b : I) : Model N p L 9 (N.val*L*L) (fun x => pd i (christ g) x a j b)
    (fun w => cr m v corr (w++[i]) a j b) := by
  apply ((h.christ_model a j b).partial_model i).germ
  have hc : UCAt 10 (christ g) p := .pi fun _ => .pi fun _ => .pi fun _ =>
    .of_ev (h.christ_model ..).reg
  evt [hc.ev_one (by decide)] with hreg
  filter_upwards [hreg.ev_nat] with y hy
  exact pd_clm i (.comp (.proj b) (.comp (.proj j) (.proj a))) hy.diff1

lemma curvature_model (a b i j) : Model N p L 9 (N.val*L*L)
    (fun x => curvature (christ g) x a b i j)
    (fun w => cr m v corr (w++[i]) a j b - cr m v corr (w++[j]) a i b) := by
  have sqr := Model.sum (s := univ) (fun d =>
    ((h.christ_model a i d).mul (h.christ_model d j b)).sub
      ((h.christ_model a j d).mul (h.christ_model d i b)))
  have tiny := (sqr.lower (m := 9) (by decide)).absorb
  simpa only [curvature, add_zero] using ((h.pd_christ a i j b).sub (h.pd_christ a j i b)).add tiny

omit h in
lemma lowered {m : Mat 4} (hd : m.det ≠ 0) (v corr w) (a b i j) :
    ∑ c, m a c * cr m v corr (w++[i]) c j b = crLow v (w++[i]) a j b := by
  have he (c) : cr m v corr (w++[i]) c j b =
      ∑ d, m.inv c d * crLow v (w++[i]) d j b := by
    simp [cr, onset, frozen, crLow]
  tens_ring [he, Mat.mm_inv_sum hd]

lemma riem_model (a b i j) : Model N p L 9 (N.val*L*L)
    (fun x => riem g x a b i j) (fun w => R v w a b i j) := by
  refine (Model.sum (s := univ) (fun c =>
    ((h.field a c).lower (by decide)).coeff (h.curvature_model c b i j))).swap ?_
  evt [h.det] with hd
  ext
  simp [mul_sub, sum_sub_distrib, lowered hd, R]

lemma kretsch_model : Model N p L 9 ((N.val*L*L)^2) (kretsch g) (signal m v 0) := by
  have hv (i j) := (h.inv i j).lower (m := 9) (by decide)
  simp only [sq]
  change Model _ _ _ _ _ _ (fun w => signal m v 0 w)
  unfold kretsch Mat.pair4 signal
  iterate 4 refine .sum fun _ => ?_
  refine ((hv _ _).coeff_mul (hv _ _)).coeff ?_
  unfold Mat.pair
  iterate 4 refine .sum fun _ => ?_
  refine (((hv _ _).coeff_mul (hv _ _)).coeff ((h.riem_model ..).mul (h.riem_model ..))).eqv ?_
  evt []; ext; rw [mul_assoc _ (riem ..)]

lemma reading_model (a n : ℕ) (hn : n+2*a ≤ 9) :
    Model N p L n ((N.val*L*L)^2 * L ^ (2*a))
      ((box g)^[a] (kretsch g)) (signal m v a) := by
  induction a generalizing n with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, mul_one]
    exact h.kretsch_model.lower (by omega)
  | succ a ih =>
    have hf := ih (n+2) (by omega)
    simp only [Function.iterate_succ_apply']
    change Model _ _ _ _ _ (fun x => box g _ x) (fun w => signal m v _ w)
    unfold box Mat.trace signal
    refine .sum fun i => .sum fun j => ((h.inv i j).lower (by omega)).coeff ?_
    -- Connection terms are suppressed:
    have tiny := (Model.sum (s := univ) (fun k =>
      ((h.christ_model k i j).lower (m := n) (by omega)).mul
        ((hf.partial_model k).lower (by omega)))).absorb
    unfold hess
    have H := (hf.partial_model j).partial_model i
    simp only [List.append_assoc] at H
    have t := H.sub tiny
    simp only [sub_zero] at t
    exact t.rescale (by evt []; ring)

/-! Convert reading models to the tests by scaling the witness matrix. -/

def grow (n L : ℝ) : X 5 := fun a => (n*L*L)^2 * L ^ (2*a.val)
def cols (L : ℝ) : X 5 := X.cons 1 (fun _ => L)
def stretch (r c : X 5) (B : Mat 5) : Mat 5 := fun a j => r a * (c j * B a j)

omit h in
lemma stretch_det (r c : X 5) (B : Mat 5) :
    (stretch r c B).det = (∏ a, r a) * ((∏ j, c j) * B.det) :=
  (Matrix.det_mul_column r (Matrix.of fun a j => c j * B a j)).trans
    (congrArg _ (Matrix.det_mul_row c B.toMatrix))

lemma witness_model (a : Fin 5) :
    Model N p L 1 (grow N.val L a) (fun x => witScalars true g x a) (signal m v a) :=
  h.reading_model a 1 (by omega)

lemma panel_match (a j) :
    Match N (stretch (grow N.val L) (cols L) (witMat g p) a j) (panel m v a j) := by
  cases j using Fin.cases with
  | zero =>
    simp only [stretch, cols, witMat, panel, X.cons_zero, one_mul, witWeight]
    exact ((Match.refl (x := -(witPower true a : ℝ)) (by est)).mul
      (h.witness_model a).val).congr (by evt []; ring)
  | succ i =>
    have hc : UCAt 1 (witScalars true g) p := .pi fun a => .of_ev (h.witness_model a).reg
    simp only [stretch, cols, witMat, panel, X.cons_succ, witJac]
    refine ((h.witness_model a).partial_model i).val.congr ?_
    evt [hc.diff le_rfl] with hd
    rw [pd_apply i hd, mul_assoc]
    rfl

lemma witnessed (hp : N.Lo 0 (P m v)) : Ev (HasWitness g p) := by
  evt [((h.kretsch_model.val).mul (Match.det h.panel_match)).rel hp] with he
  have hn {x y : ℝ} (h : |x-y| < |y|) : x ≠ 0 := by intro h0; simp [h0] at h
  rw [stretch_det] at he
  have h := hn he
  simp only [ne_eq, mul_eq_zero, not_or] at h
  exact ⟨h.1.2, h.2.2.2⟩

lemma positive (hq : N.Lo 0 (Q m v)) (hs : Ev (0 < Q m v)) : Ev (0 < kretsch g p) := by
  unfold Q at hs
  evt [h.kretsch_model.val.rel hq, hs] with he hs
  rw [abs_of_pos hs] at he
  exact pos_of_mul_pos_right (by linarith only [(abs_lt.mp he).1]) (sq_nonneg (N.val*L*L))

lemma negative (hq : N.Lo 0 (Q m v)) (hs : Ev (Q m v < 0)) : Ev (kretsch g p < 0) := by
  unfold Q at hs
  evt [h.kretsch_model.val.rel hq, hs] with he hs
  rw [abs_of_neg hs] at he
  exact neg_of_mul_neg_right (by linarith only [(abs_lt.mp he).2]) (sq_nonneg (N.val*L*L))

end Feed

/-! ## Local estimates at a sample -/

open Set

/-- Deterministic hypotheses on physical metric g, macro metric m, leading wave a,
stick z modeled on the segment based at x in direction y. -/
structure Physical (N : Scale) (m g a : ℋ (X 4 → Mat 4)) (x y : ℋ (X 4))
    (z : ℋ (ℝ → X 4)) : Prop where
  hx : Ev (x ≠ 0)
  safe : N.g.Safe {b | b.det ≠ 0} (m x)
  bg : ∀ p : ℋ (X 4), Ev (p ≠ 0) → N.g.Sym 12 m p (fun _ => (len p)⁻¹) 1
  wave : ∀ p : ℋ (X 4), Ev (p ≠ 0) → N.g.Sym 12 a p (fun _ => N.val / len p) 1
  remainder : ∀ p : ℋ (X 4), Ev (p ≠ 0) → ∃ b : ℝ, b < 0 ∧
    N.g.Sym 11 (N.val • (g - m) - a) p (fun _ => N.val / len p) (N.val ^ b)
  size : N.Mag 0.001 y
  close : ∀ t : ℋ ℝ, Ev (t ∈ Ioo (0 : ℝ) 1) →
    Tiny N ((N.val / len x) • (z t - x) - t • y)

namespace Physical
open scoped EO
variable {m g a : ℋ (X 4 → Mat 4)} {x y : ℋ (X 4)}
  {z : ℋ (ℝ → X 4)} {p : ℋ (X 4)} {t : ℋ ℝ}

local notation "L" => (len x / N.val)
local notation "seg" t:max => (x + L • (t • y))
local notation "Rate" => (fun (_ : I) => L⁻¹)

/-- Local stick-scale neighborhood (about N^0.001 wavelengths). -/
def Near (N : Scale) (x p : ℋ (X 4)) : Prop :=
  N.Bd 0.001 ((len x / N.val)⁻¹ • (p-x))

variable (h : Physical N m g a x y z)
include h

lemma lx : Ev (len x ≠ 0) := by simpa [len_ne_zero] using h.hx

lemma line_near (ht : Ev (t ∈ Icc 0 1)) : Near N x (seg t) := by
  have : Ev (|t| ≤ 1) := by evt [ht]; rw [abs_of_nonneg ht.1]; exact ht.2
  unfold Near
  simp only [add_sub_cancel_left]
  dominance only [this, h.size]

lemma shift_small (ht : Ev (t ∈ Ioo 0 1)) : Tiny N (L⁻¹ • (z t - seg t)) := by
  apply (h.close t ht).congr
  evt [h.lx] with hx
  rw [← sub_sub, smul_sub _ (z t-x), inv_smul_smul₀ (div_ne_zero hx (N.pos.ne')), inv_div]

lemma segment_near (ht : Ev (t ∈ Ioo 0 1))
    (hp : Ev (p ∈ segment ℝ (seg t) (z t))) : Near N x p := by
  have hs := h.line_near (t := t) (by evt [ht]; exact Set.Ioo_subset_Icc_self ht)
  unfold Near at *
  dominance only [hs, h.shift_small ht, seg_bound hp,
    show Ev (p-x = (p-seg t)+(seg t-x)) by evt []; abel]

lemma stick_near (ht : Ev (t ∈ Ioo 0 1)) : Near N x (z t) :=
  h.segment_near ht (by evt []; exact right_mem_segment ..)

omit h in
lemma Near.compare (hp : Near N x p) : N.g.Dom (len x) (len p) := by
  unfold Near at hp
  dominance only [hp, Ev.all (len_le_double (p-x)),
    show Ev (|len p - len x| ≤ len (p-x)) by evt []; exact abs_len_sub_len_le ..]

lemma nonzero (hp : Near N x p) : Ev (p ≠ 0) := by
  have : Ev (len p ≠ 0) := by dominance only [hp.compare, h.lx]
  simpa [len_ne_zero] using this

lemma bg' (hp : Near N x p) : N.g.Sym 12 m p (fun _ => (len x)⁻¹) 1 :=
  (h.bg p (h.nonzero hp)).cost fun _ => by dominance only [hp.compare, h.lx]

lemma wave' (hp : Near N x p) : N.g.Sym 12 a p Rate 1 :=
  (h.wave p (h.nonzero hp)).cost fun _ => by dominance only [hp.compare, h.lx]

lemma rem' (hp : Near N x p) :
    ∃ b : ℋ ℝ, Tiny N b ∧ N.g.Sym 11 (N.val • (g - m) - a) p Rate b := by
  obtain ⟨b, hb, hh⟩ := h.remainder p (h.nonzero hp)
  exact ⟨N.val ^ b, by dominance, hh.cost fun _ => by dominance only [hp.compare, h.lx]⟩

lemma diff (hp : Near N x p) : N.g.Sym 11 (g-m) p Rate N.val⁻¹ := by
  obtain ⟨b, hb, hh⟩ := h.rem' hp
  have ht := (hh.mono (t := 1) (by dominance only [hb])).add
    ((h.wave' hp).lower (by decide))
  have hs := (Gauge.Sym.const (a := N.val⁻¹) Gauge.Dom.refl).smul ht
  have hn [Cur] := N.pos.ne'
  simpa [hn] using! hs

lemma bg_event (hp : Near N x p) : N.Bd (-0.5) (m p - m x) := by
  have hb := jump (x := x) (y := p) fun q hq =>
    (h.bg' (p := q) (by unfold Near at *; dominance only [hp, seg_bound hq])).lower (by decide)
  unfold Near at hp
  dominance only [hb, hp]

/-! Wave-scale estimates about any near point.

* The macro jet freezes to the value at x (`jump` at order zero;
  direct bound `macro_gain` for positive derivatives). So the metric
  freezes too, by `diff`. Then so does its inverse.
* These smallness estimates in the symbol calculus translate to
  precise leading-order calculations on jets (`normalized` to
  `freeze`). -/

local notation "dust" => (N.val ^ (-0.5 : ℝ))

omit h in
lemma macro_gain {f : ℋ (X 4 → Mat 4)}
    (hm : N.g.Drift 11 f p (fun _ => (len x)⁻¹) 1) :
    N.g.Drift 11 f p Rate dust :=
  hm.reprice (fun _ => by dominance) (fun _ => by dominance)

lemma field_err (hp : Near N x p) :
    N.g.Sym 11 (fun q => g q - m x) p Rate dust := by
  have hd := macro_gain ((h.bg' hp).lower (l := 11) (by decide)).drift
  have he : N.g.Sym 11 (fun q => m q - m x) p Rate dust :=
    (hd.sub (.const _)).sym (by dominance only [h.bg_event hp])
  simpa using ((h.diff hp).mono (t := dust) (by dominance)).add he

omit h in
lemma safe_inv {m : ℋ (Mat 4)} (hs : N.g.Safe {b | b.det ≠ 0} m) : N.g.Dom m.inv 1 :=
  hs.dom_of_continuousOn (fun _ hb => (Mat.continuousAt_inv hb).continuousWithinAt)

lemma field_reg (hp : Near N x p) : N.g.Sym 11 g p Rate 1 := by
  have hs := (h.field_err hp).mono (t := 1) (by dominance)
  simpa using hs.add (Gauge.Sym.const h.safe.dom)

lemma inv_err (hp : Near N x p) :
    N.g.Sym 11 (fun q => (g q).inv - (m x).inv) p Rate dust := by
  have safe : N.g.Safe {b | b.det ≠ 0} (g p) :=
    h.safe.perturb (isOpen_ne_fun Mat.continuous_det continuous_const)
      (by simp only [dist_eq_norm]; dominance only [(h.field_err hp).val])
  have hg := (h.field_reg hp).mat_inv safe.mem (safe_inv safe)
  simpa using hg.mat_inv_sub (Q := fun _ => m x) (Gauge.Sym.const (safe_inv h.safe))
    safe.mem h.safe.mem (h.field_err hp)

omit h in
lemma normalized {k l : ℕ∞} {r b : ℋ ℝ} {f : ℋ Test}
    (hf : N.g.Sym k f p (fun _ => r⁻¹) b) (w : Word) (hw : l + w.length ≤ k) :
    N.g.Sym l (fun q => r^w.length * pds w f q) p (fun _ => r⁻¹) b := by
  refine ((Gauge.Sym.const Gauge.Dom.refl).mul (hf.pds w hw)).mono ?_
  simp only [List.map_const', List.prod_replicate, inv_pow]
  suffices ∀ s : ℋ ℝ, N.g.Dom (s*(b*s⁻¹)) b from this _
  intro; dominance

omit h in
lemma model_zero {k : ℕ} {b : ℋ ℝ} {f : ℋ Test}
    (hf : N.g.Sym k f p Rate b) (hb : Tiny N b) :
    Model N p L k 1 f (fun _ => 0) := by
  refine ⟨hf.uc.ev_nat, fun w hw => .ofTiny ?_⟩
  simp only [one_mul]
  have hj := (normalized (l := 0) hf w (by enat_omega)).val
  dominance only [hb, hj]

omit h in
lemma freeze {f : ℋ (X 4 → Mat 4)} {c : ℋ (Mat 4)}
    (he : N.g.Sym 11 (fun q => f q - c) p Rate dust) (hc : N.g.Dom c 1)
    (i j : I) : Model N p L 11 1 (fun q => f q i j) (frozen (c i j)) := by
  have h0 := model_zero ((he.apply i).apply j) (by dominance)
  have hc : N.Bd 0 c := by dominance
  simpa using h0.add (Model.frozen_model (c := c i j) (by est))

lemma sample_eq (ht : Ev (t ∈ Icc 0 1)) (s : Slot) :
    Ev (sample N.val a x y t s = L ^ s.1.val.length *
      pds s.1.val (fun q => a q s.2.1 s.2.2) (seg t)) := by
  have he := h.wave' (h.line_near ht)
  have hl : (s.1.val.length : ℕ∞) ≤ 12 := by
    exact_mod_cast s.1.property.trans (show 11 ≤ 12 by decide)
  evt [he.uc _ hl, (he.apply s.2.1).uc _ hl] with h1 h2
  rw [pds_apply _ h2, pds_apply _ h1]
  rfl

lemma sample_bd (ht : Ev (t ∈ Icc 0 1)) : N.Bd 0 (sample N.val a x y t) := by
  refine .pi fun s => ?_
  evrw [h.sample_eq ht s]
  have hs := ((h.wave' (h.line_near ht)).apply s.2.1).apply s.2.2
  exact Scale.Bd.zero_iff.mpr (normalized hs s.1.val (l := 1)
    (by have := s.1.property; enat_omega)).val

lemma sample_cts : Ev (ContinuousOn (sample N.val a x y) (Icc 0 1)) := by
  suffices Ev (∀ t ∈ Icc (0 : ℝ) 1, CAt 12 a (seg t)) by
    evt [this]
    refine continuousOn_pi.mpr (fun s t ht => ContinuousAt.continuousWithinAt ?_)
    have hc := ((this t ht).pds (l := 0) s.1.val
      (by have := s.1.property; enat_omega)).continuousAt
    have hr := hc.comp (f := fun t : ℝ => seg t) (x := t) (by fun_prop)
    exact continuousAt_const.mul
      (continuousAt_pi.mp (continuousAt_pi.mp hr s.2.1) s.2.2)
  exact Ev.forall_imp.mpr fun _ ht => (h.wave' (h.line_near ht)).uc.ev_nat

/-- Unbending: the wave jet at the stick point agrees with the sample jet,
using the spare derivative for the small jump off the straight line. -/
lemma wave_jet (ht : Ev (t ∈ Ioo 0 1)) (i j) :
    Model N (z t) L 11 1 (fun q => a q i j) (fun w => jetAt (sample N.val a x y t) w i j) := by
  have h₁ := h.stick_near ht
  have ht' : Ev (t ∈ Icc 0 1) := by evt [ht]; exact Set.Ioo_subset_Icc_self ht
  refine ⟨(((h.wave' h₁).apply i).apply j).uc 11 (by decide), fun w hw => ?_⟩
  simp only [jetAt, dite_eq_left hw, one_mul]
  constructor
  · est [h.sample_bd ht']
  evrw [h.sample_eq ht' (⟨w, hw⟩, i, j)]
  let f : ℋ Test := fun q => L ^ w.length * pds w (fun q => a q i j) q
  change Tiny N (f (z t) - f (seg t))
  have he (q : ℋ (X 4)) (hq : Ev (q ∈ segment ℝ (seg t) (z t))) :
      N.g.Sym 1 f q Rate 1 := by
    have hn := h.segment_near ht hq
    exact normalized (((h.wave' hn).apply i).apply j) w (by enat_omega)
  dominance only [jump he, h.shift_small ht]

omit h in
lemma weighted {n : ℕ} {f : ℋ Test} {F : ℋ (Word → ℝ)} {c : ℋ ℝ}
    (hc : Ev (CAt n f p))
    (hf : Model N p L n 1 (fun q => c * f q) F) :
    Model N p L n c f F := by
  refine ⟨hc, fun w hw => (hf.jet w hw).congr ?_⟩
  evt [hc]
  have he : pds w (fun q => c * f q) p = c * pds w f p :=
    pds_clm (ContinuousLinearMap.mul ℝ ℝ c) w (hc.lower (by exact_mod_cast hw))
  rw [he]; ring

lemma onset_diff (ht : Ev (t ∈ Ioo 0 1)) (i j) :
    Model N (z t) L 11 N.val (fun q => g q i j - m q i j)
      (fun w => jetAt (sample N.val a x y t) w i j) := by
  apply weighted (((h.diff (h.stick_near ht)).apply i).apply j).uc.ev_nat
  obtain ⟨b, hb, he⟩ := h.rem' (h.stick_near ht)
  have h0 := model_zero ((he.apply i).apply j) hb
  simpa using h0.add (h.wave_jet ht i j)

lemma onset_bg (hp : Near N x p) (i a b) :
    Model N p L 10 (N.val * L) (fun q => pd i m q a b)
      (frozen ((len x) * pd i m p a b)) := by
  have hr := (h.bg' hp).pd (l := 11) i (by decide)
  let f : ℋ (X 4 → Mat 4) := fun q => (len x) • pd i m q
  have hf : N.g.Sym 11 f p (fun _ => (len x)⁻¹) 1 :=
    ((Gauge.Sym.const Gauge.Dom.refl).smul hr).mono (by dominance)
  have hfz : N.g.Sym 11 (fun q => f q - f p) p Rate dust :=
    (macro_gain hf.drift).center
  have hw := weighted ((hr.apply a).apply b).uc.ev_nat (c := len x)
    (freeze hfz hf.val a b)
  exact (hw.lower (by decide)).rescale (by evt []; rw [mul_comm, div_mul_cancel₀ _ N.pos.ne'])

lemma feed (ht : Ev (t ∈ Ioo 0 1)) :
    Feed N (z t) L g (m x) (sample N.val a x y t)
      (fun i => (len x) • pd i m (z t)) := by
  have hp := h.stick_near ht
  refine ⟨h.safe.mem, freeze (h.field_err hp) h.safe.dom,
    freeze (h.inv_err hp) (safe_inv h.safe), fun i a b => ?_⟩
  apply (((h.onset_diff ht a b).partial_model i).add (h.onset_bg hp i a b)).germ
  evt [(h.field_reg hp).uc.ev_one (by decide), (h.bg' hp).uc.ev_one (by decide)] with h1 h2
  filter_upwards [h1.ev_nat, h2.ev_nat] with q hg hm
  let entry : Mat 4 →L[ℝ] ℝ := .comp (.proj b) (.proj a)
  change pd i (fun q => entry ((g-m) q)) q + _ = _
  rw [pd_clm _ _ (hg.diff1.sub hm.diff1), show pd i (g-m) q = _ from pd_sub i hg.diff1 hm.diff1]
  exact sub_add_cancel _ _

open Spectrum

/-- Reduction to two signal polynomial identities. -/
theorem curvature {s : ℋ Spectrum} (line : HasLine N s a) (base : Base N s x)
    (zero : Ev (∀ ξ, s.d x ξ ≠ 0 → ∀ a b, Q (m x) (noteMode s x a b ξ) = 0))
    (rich : ∃ v : ℋ Data, Reach N (covar s x) v ∧ N.Lo 0 (Q (m x) v) ∧ N.Lo 0 (P (m x) v)) :
    Ev ((∃ t ∈ Ioo (0 : ℝ) 1, 0 < kretsch g (z t)) ∧
      (∃ t ∈ Ioo (0 : ℝ) 1, kretsch g (z t) < 0) ∧
      (∃ t ∈ Ioo (0 : ℝ) 1, HasWitness g (z t))) := by
  have hw := of_line h.hx h.size line h.sample_cts (fun _ => h.sample_bd)
  have hi := Scale.Bd.zero_iff.mpr (safe_inv h.safe)
  have hz := base.mean hw (hom_Q hi) zero
  obtain ⟨v, hv, hq, hp⟩ := rich
  simp only [Ev.and_iff, Ev.exists_iff]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, hlo, hpos⟩ := hw.positive (hom_Q hi) hv hq hz
    exact ⟨t, ht, (h.feed ht).positive hlo hpos⟩
  · obtain ⟨t, ht, hlo, hneg⟩ := hw.negative (hom_Q hi) hv hq hz
    exact ⟨t, ht, (h.feed ht).negative hlo hneg⟩
  · obtain ⟨t, ht, hlo⟩ := hw.test (hom_P hi) hv hp
    exact ⟨t, ht, (h.feed ht).witnessed hlo⟩

end Physical

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Glint
