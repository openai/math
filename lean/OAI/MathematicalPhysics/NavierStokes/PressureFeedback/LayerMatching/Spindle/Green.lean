module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
import OAI.Algebra.BigOperators.SumPair
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Chorus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.Analysis.AsymptoticField.MultiPCF
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The slot Laplacian

Inverting in the frozen pivot on deep legs. Construct a Green
operator on symbols. Safety hypotheses on the Laplacian symbol:
a lower bound on permitted nonzero frequencies;
and a jet condition on all capped frequencies. We truncate the
reciprocal near zero so that the solution operator is defined
even on data outside the gate subspace. It has controlled cost
and commutes with angular translations. Right inverse modulo
mean on the required prefix.

The jet condition at a point p asks that the Laplacian symbol
at a fixed angular frequency should meet the symbol bounds with
cost no more than its size there (or a specified tiny threshold,
whichever is bigger). This will follow from control on *relative*
variation of the frozen frame; so we ask it as a simple value
comparison through ledger shifts.
-/

open OAI.Algebra.BigOperators OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LayerMatching

open Analysis.AsymptoticField Set
open PressureFeedback NonlinearStack
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

namespace Spindle
open SymbolAlgebra DifferentialLayer
open Real (exp exp_pos exp_le_exp)

variable [Scale]
variable {I : Type} [Fintype I] [DecidableEq I]

variable {w : World I} {J : ℕ} {s : Score w J}

@[expose] public section

variable (s) (i : Fin (J + 1)) (W : DifferentialLayer.Mat3 w.Sym) (c : ℝ)

/-- Covector at one frequency, in slot units. -/
def freq (s : Score w J) (i : Fin (J + 1)) (p : Pt I) (m : I → 𝓡) : AsymptoticVector3 :=
  fun j => ∑ k ∈ s.angles i, s.wave k j (w.here p) * m k

section
variable {Y : Type} [CommRing Y]

/-- Slot Laplacian. -/
def lap (u : DifferentialLayer.Cell Y) (W : DifferentialLayer.Mat3 Y) (f : Y) : Y :=
  DifferentialLayer.divergence u.b (W *ᵥ DifferentialLayer.grad u.b f)

end

/-- Symbol of the positive operator, ignoring $4\pi^2$. -/
def symbol (s : Score w J) (i : Fin (J + 1))
    (W : DifferentialLayer.Mat3 w.Sym) (p : Pt I) (m : I → 𝓡) : 𝓡 :=
  let K := freq s i p m
  K ⬝ᵥ (A.mat (w.here p) W *ᵥ K)

def Integral (m : I → 𝓡) : Prop := ∀ k, m k ∈ cInt

/-- Frequency cap on each coordinate, including vanishing off this slot. -/
structure Cap (m : I → 𝓡) : Prop where
  integral : Integral m
  off (k : I) : s.slot k ≠ i → m k = 0
  bound (k : I) : ‖m k‖ ≤ ‖w.da k‖

/-- Respects gates at p, in core. -/
def Permit (p : Pt I) (m : I → 𝓡) : Prop :=
  p.2.1 ∈ s.core ∧ ∀ a, p.2 ∈ s.gate i a → m ⬝ᵥ a ∈ cInt

/-- Hypotheses on the Laplacian with coefficient matrix W. -/
structure Safe : Prop where
  score : s.OK
  pos : 0 < c
  angles : Fintype.card I ≤ 128
  band (k) : s.slot k = i → ‖w.da k‖ ≤ exp c
  early (j k) : s.Early 0 (W j k)
  stable (m) : Cap s i m → ∀ p ∈ w.S, ∀ v ∈ w.dirs, ∀ z : 𝓡, ‖z‖ < 1 →
    ‖symbol s i W (p + z • v) m‖ ≤ max ‖symbol s i W p m‖ (exp (-40 * c))
  lower (p) : p ∈ w.S → ∀ m, Cap s i m → Permit s i p m → m ≠ 0 →
    exp (-40 * c) < ‖symbol s i W p m‖

/-- Properties of a Green operator. -/
structure Green (T : w.Sym → w.Sym) : Prop where
  add (f g) : T (f + g) = T f + T g
  smul (x : 𝓡) (f) : T (x • f) = x • T f
  shift (a f) : T (w.shift a f) = w.shift a (T f)
  cost (f) : ‖T f‖ ≤ exp (300 * c) * ‖f‖
  compact ⦃f⦄ : s.stack.compactAt i.succ f → s.stack.compactAt i.succ (T f)
  inverse ⦃f⦄ : s.stack.compactAt i.succ f →
    (s.cell i).slow (lap (s.cell i) W (T f) - f)

end

section Series


/-! ## Frequency box at crew price c -/

variable (c : ℝ)

def width : 𝓡 := cceil (cpowN (2 * c))

def mode (n : 𝓡) : I → 𝓡 := MultiPCF.encode (width c) n

variable (I) in
def last : 𝓡 := (2 * width c + 1) ^ (Fintype.card I) - 1

variable (I) in
abbrev box := irange 0 (last I c)

/-- Sum and take real part. -/
def render (R : (I → 𝓡) → 𝓒) : 𝓡 :=
  cre (isum 0 (last I c) fun n => R (mode c n))

theorem int_width : width c ∈ cInt := cceil_mem _

theorem width_pos : 0 ≤ width c := (cpowN_pos _).le.trans (le_cceil _)

theorem ni_mode : NearlyInternalOn (mode (I := I) c) (box I c) :=
  (MultiPCF.ni_encode (int_width c) (width_pos c)).mono fun _ h => h.1

theorem integral_mode {n} (hn : n ∈ box I c) : Integral (mode (I := I) c n) :=
  MultiPCF.encode_mem (int_width c) hn.1

variable {c}

theorem norm_width (hc : 0 < c) : ‖width c‖ = exp (2 * c) := by
  rw [width, norm_cceil_eq (cpowN_pos _).le, norm_cpowN]
  rw [norm_cpowN]
  exact Real.one_le_exp (by positivity)

omit [DecidableEq I] in
theorem count (hc : 0 < c) (hn : Fintype.card I ≤ 128) :
    ‖isize 0 (last I c)‖ ≤ exp (256 * c) := by
  rw [last, isize_zero (pow_mem (MultiPCF.base_mem (int_width c)) _)
    (pow_nonneg (MultiPCF.base_pos (width_pos c)).le _)]
  have ha : 1 ≤ exp (2 * c) := Real.one_le_exp (by positivity)
  refine (MultiPCF.norm_size_le ha (norm_width hc).le hn).trans ?_
  rw [← Real.exp_nat_mul, ← mul_assoc]
  norm_num

variable (c) {R T : (I → 𝓡) → 𝓒}

theorem render_add (hr : NearlyInternal R) (ht : NearlyInternal T) :
    render c (fun m => R m + T m) = render c R + render c T := by
  unfold render
  rw [isum_add (hr.after (ni_mode c)) (ht.after (ni_mode c)), map_add]

theorem render_smul (hr : NearlyInternal R) (x : 𝓡) :
    render c (fun m => x • R m) = x * render c R := by
  unfold render
  rw [isum_smul (hr.after (ni_mode c)), map_smul, smul_eq_mul]

theorem render_congr (h : ∀ m, Integral m → R m = T m) : render c R = render c T :=
  congrArg cre (isum_congr fun _ hn => h _ (integral_mode c hn))

theorem render_zero : render c (fun _ : I → 𝓡 => 0) = 0 := by simp [render]

/-! ## Changing one slot of angles -/

def turn (p : Pt I) (a : I → 𝓡) : Pt I :=
  (p.1, p.2.1, p.2.2 + a)

omit [DecidableEq I] in
theorem turn_turn (p : Pt I) (a b) : turn (turn p a) b = turn p (a + b) := by
  simp [turn, add_assoc]

theorem turn_single (p : Pt I) (k) (t) :
    turn p (Pi.single k t) = p + t • ea k := by
  obtain ⟨_, _, _⟩ := p
  simp [turn, ea, ← Pi.single_smul]

omit [DecidableEq I] in
theorem turn_mem {p} (hp : p ∈ w.S) (a) : turn p a ∈ w.S := ⟨hp.1, hp.2.1, trivial⟩

variable (s) (i : Fin (J + 1))

def mask (a : I → 𝓡) (k : I) : 𝓡 := if s.slot k = i then a k else 0

/-- Move in the face of slot angles. -/
def face (p : Pt I) (a : I → 𝓡) : Pt I := turn p (mask s i a)

theorem face_mem {p} (hp : p ∈ w.S) (a) : face s i p a ∈ w.S := turn_mem hp _

theorem face_turn (p) (a b) : face s i (turn p a) b = turn (face s i p b) a := by
  rw [face, turn_turn, face, turn_turn, add_comm a]

theorem face_add (p) (a b) : face s i p (a + b) = face s i (face s i p a) b := by
  unfold face
  rw [turn_turn]
  congr 1
  funext k
  by_cases e : s.slot k = i <;> simp [mask, e]

theorem face_zero (p) : face s i p 0 = p := by
  have e : mask s i 0 = 0 := funext fun _ => by simp [mask]
  simp [face, turn, e]

variable {s i} {k : I}

theorem face_single (hk : s.slot k = i) (p t) :
    face s i p (Pi.single k t) = p + t • ea k := by
  rw [← turn_single, face]
  congr 1
  funext l
  rcases eq_or_ne l k with rfl | h
  · simp [mask, hk]
  · simp [mask, h]

theorem face_away (hk : s.slot k ≠ i) (p t) : face s i p (Pi.single k t) = p := by
  have e : mask s i (Pi.single k t) = 0 := by
    funext l
    rcases eq_or_ne l k with rfl | h
    · simp [mask, hk]
    · simp [mask, h]
  simp [face, turn, e]

variable {f g : w.Sym} {p : Pt I}

theorem slow_face (hw : w.OK) (hf : (s.cell i).slow f) (hp : p ∈ w.S) (a) :
    f (w.here (face s i p a)) = f (w.here p) := by
  refine hw.eq_of_indep hp fun k hk => Score.slow_iff.mp hf k ?_
  exact of_not_not fun h => hk (by simp [mask, h])

theorem slow (hw : w.OK)
    (h : ∀ p ∈ w.S, ∀ a, f (w.here (face s i p a)) = f (w.here p)) :
    (s.cell i).slow f :=
  Score.slow_iff.mpr fun _ hk => hw.indep_iff.mpr fun _ hp _ => by
    rw [← face_single hk, h _ hp]

/-! ## Reading a series -/

def phase (m a : I → 𝓡) := cchar 1 1 (m ⬝ᵥ a)

omit [DecidableEq I] in
theorem ni_pair {X : Type} {X₀ : ℕ → Type} [Model X X₀] {f g : X → I → 𝓡}
    (hf : NearlyInternal f) (hg : NearlyInternal g) : NearlyInternal (fun x => phase (f x) (g x)) :=
  NearlyInternalOn.cchar 1 (.const _) (.sum fun k _ => (hf.apply k).mul (hg.apply k))

omit [DecidableEq I] in
theorem ni_phase (a : I → 𝓡) : NearlyInternal (fun m => phase m a) :=
  ni_pair NearlyInternalOn.id (.const a)

/-- The symbol reads a series with these coefficients.
Tested on one slot face. -/
structure Spell (s : Score w J) (i : Fin (J + 1)) (p : Pt I) (c : ℝ) (f : w.Sym)
    (R : (I → 𝓡) → 𝓒) : Prop where
  ni : NearlyInternal R
  value (a) : f (w.here (face s i p a)) = render c (fun m => phase m a * R m)

variable {c}

namespace Spell

theorem zero : Spell s i p c 0 (fun _ => 0) :=
  ⟨.const _, fun a => by simp [render_zero]⟩

theorem add (hf : Spell s i p c f R) (hg : Spell s i p c g T) :
    Spell s i p c (f + g) (fun m => R m + T m) := by
  refine ⟨hf.ni.add hg.ni, fun a => ?_⟩
  simp only [A.add_apply, hf.value, hg.value, mul_add]
  exact (render_add _ ((ni_phase a).mul hf.ni) ((ni_phase a).mul hg.ni)).symm

theorem neg (hf : Spell s i p c f R) : Spell s i p c (-f) (fun m => -R m) := by
  refine ⟨hf.ni.neg, fun a => ?_⟩
  simpa [hf.value] using! (render_smul c ((ni_phase a).mul hf.ni) (-1)).symm

theorem sub (hf : Spell s i p c f R) (hg : Spell s i p c g T) :
    Spell s i p c (f - g) (fun m => R m - T m) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {α : Type} {f : α → w.Sym} {R : α → (I → 𝓡) → 𝓒} {t : Finset α}
    (h : ∀ j ∈ t, Spell s i p c (f j) (R j)) :
    Spell s i p c (∑ j ∈ t, f j) (fun m => ∑ j ∈ t, R j m) := by
  simpa only [← Finset.sum_apply] using sum_induction₂ (Spell s i p c) zero add h

theorem change (hf : Spell s i p c f R) (e : ∀ m, R m = T m) :
    Spell s i p c f T := funext e ▸ hf

theorem left (hw : w.OK) (hp : p ∈ w.S) (hg : (s.cell i).slow g)
    (hf : Spell s i p c f R) :
    Spell s i p c (g * f) (fun m => g (w.here p) • R m) := by
  refine ⟨(NearlyInternalOn.const _).smul hf.ni, fun a => ?_⟩
  simp only [A.mul_apply, hf.value, slow_face hw hg hp, mul_smul_comm]
  exact (render_smul _ ((ni_phase a).mul hf.ni) _).symm

end Spell

/-! ## Fast derivatives -/

def omega : 𝓒 := cfreq 1 1

theorem render_deriv (c : ℝ) {R T : 𝓡 → (I → 𝓡) → 𝓒}
    (hr : NearlyInternal (Function.uncurry R)) (ht : NearlyInternal (Function.uncurry T))
    (d : ∀ t m, HasDerivAt (fun z => R z m) (T t m) t) (t) :
    HasDerivAt (fun z => render c (R z)) (render c (T t)) t := by
  let X z n := R z (mode c n)
  have e z n v : dirDerivWithin univ v (fun u => X u n) z = v • T z (mode c n) := by
    rw [dirDerivWithin_univ, (d z (mode c n)).hasFDerivAt.fderiv]
    rfl
  have h : NearlyInternalOn (fun p : 𝓡 × 𝓡 => (p.1, mode (I := I) c p.2)) (univ ×ˢ box I c) :=
    NearlyInternalOn.id.fst.prod (ni_mode c).liftRight
  obtain ⟨j, j'⟩ := (isNIFunctional_isum ..).diff (f := X)
    (.of_isOpen isOpen_univ) uniqueDiffOn_univ
    (hr.after h) (fun _ _ _ _ => (d ..).differentiableAt.differentiableWithinAt) fun v => by
      simp only [e]
      exact (NearlyInternalOn.const v).smul (ht.after h)
  have j' := j' t trivial 1
  simp only [e, one_smul] at j'
  rw [dirDerivWithin_univ] at j'
  exact cre.hasFDerivAt.comp_hasDerivAt _ (j' ▸
    (j.differentiableAt (x := t) Filter.univ_mem).hasFDerivAt.hasDerivAt)

theorem angle_deriv (c : ℝ) (hr : NearlyInternal R) (k : I) (a) :
    HasDerivAt (fun t => render c (fun m => phase m (a + (Pi.single k t : I → 𝓡)) * R m))
      (render c (fun m => phase m a * (m k • (omega * R m)))) 0 := by
  have hp : NearlyInternal (fun u : 𝓡 × (I → 𝓡) => phase u.2 (a + Pi.single k u.1)) := by
    exact ni_pair NearlyInternalOn.id.snd
      ((NearlyInternalOn.const a).add (NearlyInternalOn.id.fst.pi_single k))
  let F (t : 𝓡) m := phase m (a + (Pi.single k t : I → 𝓡)) * R m
  let G (t : 𝓡) m := phase m (a + (Pi.single k t : I → 𝓡)) * (m k • (omega * R m))
  have d t m : HasDerivAt (fun z => F z m) (G t m) t := by
    simp only [F, G, phase, dotProduct_add, dotProduct_single]
    have d := (hasDerivAt_cchar 1 1 _).scomp t
      ((hasDerivAt_const_mul (m k)).const_add (m ⬝ᵥ a))
    rw [mul_smul_comm, mul_left_comm, ← mul_assoc, ← smul_mul_assoc]
    exact d.mul_const _
  have H := render_deriv c (R := F) (T := G)
    (hp.mul (hr.after NearlyInternalOn.id.snd))
    (hp.mul ((NearlyInternalOn.id.snd.apply k).smul
      ((NearlyInternalOn.const _).mul (hr.after NearlyInternalOn.id.snd))))
    d 0
  simpa [G] using H

theorem Spell.angle (hw : w.OK) (hp : p ∈ w.S) (hk : s.slot k = i)
    (hf : Spell s i p c f R) :
    Spell s i p c (w.daAngle k f) (fun m => m k • (omega * R m)) := by
  refine ⟨(NearlyInternalOn.id.apply k).smul ((NearlyInternalOn.const _).mul hf.ni), fun a => ?_⟩
  have d := hw.da_line (face_mem s i hp a) k f
  simp only [← face_single hk, ← face_add, hf.value] at d
  exact d.unique (angle_deriv c hf.ni k a)

theorem Spell.fast (hs : s.OK) (hp : p ∈ w.S) (hf : Spell s i p c f R) (j) :
    Spell s i p c (s.fast i j f) (fun m => freq s i p m j • (omega * R m)) := by
  rw [s.fast_apply]
  let T (k : I) m := s.wave k j (w.here p) • (m k • (omega * R m))
  refine (Spell.sum (R := T) fun k hk => ?_).change ?_
  · exact Spell.left hs.world hp (Score.slow_label (hs.label_wave ..))
      (hf.angle hs.world hp (Score.mem_angles.mp hk))
  · intro m
    simp [T, freq, Finset.sum_smul, mul_smul]

theorem Spell.flux (hs : s.OK) (hp : p ∈ w.S) {W : DifferentialLayer.Mat3 w.Sym}
    (hW : ∀ j k, (s.cell i).slow (W j k)) (hf : Spell s i p c f R) (j) :
    Spell s i p c ((W *ᵥ DifferentialLayer.grad (s.cell i).b f) j)
      (fun m => (A.mat (w.here p) W *ᵥ freq s i p m) j • (omega * R m)) := by
  let T k (m : I → 𝓡) := W j k (w.here p) • (freq s i p m k • (omega * R m))
  change Spell s i p c (∑ k, W j k * s.fast i k f) _
  refine (Spell.sum (R := T) fun k _ => ?_).change ?_
  · exact Spell.left hs.world hp (hW j k) (hf.fast hs hp k)
  · intro m
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul]
    rfl

theorem Spell.laplacian (hs : s.OK) (hp : p ∈ w.S) {W : DifferentialLayer.Mat3 w.Sym}
    (hW : ∀ j k, (s.cell i).slow (W j k)) (hf : Spell s i p c f R) :
    Spell s i p c (lap (s.cell i) W f)
      (fun m => symbol s i W p m • (omega ^ 2 * R m)) := by
  refine (Spell.sum (t := Finset.univ) (fun j _ => (hf.flux hs hp hW j).fast hs hp j)).change ?_
  intro m
  simp only [symbol, dotProduct, Finset.sum_smul, mul_smul, mul_smul_comm, sq, mul_assoc]

theorem Spell.blank (hf : Spell s i p c f R) (h : ∀ m, Integral m → m ≠ 0 → R m = 0)
    (a) : f (w.here (face s i p a)) = f (w.here p) := by
  nth_rw 2 [← face_zero s i p]
  rw [hf.value, hf.value]
  apply render_congr
  intro m hm
  by_cases e : m = 0
  · simp [phase, e]
  · rw [h m hm e, mul_zero, mul_zero]

/-! ## Taking coefficients -/

variable (s i)

def slice (f : w.Sym) (p : Pt I) (a : I → 𝓡) : 𝓒 :=
  f (w.here (face s i p a))

def coeff (f : w.Sym) (p : Pt I) (m : I → 𝓡) :=
  mpcf (slice s i f p) m

theorem regular_mask : Regular (mask s i) := by
  unfold mask
  refine RegularOn.pi fun k => ?_
  split_ifs
  · exact RegularOn.id.apply _
  · exact .const _

theorem regular_face : Regular (fun q : Pt I × (I → 𝓡) => face s i q.1 q.2) :=
  RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.fst.prod (RegularOn.id.fst.snd.snd.add
    ((regular_mask s i).after RegularOn.id.snd)))

theorem reg_slice (hw : w.OK) (f) :
    RegularOn (fun q => slice s i f q.1 q.2) (w.S ×ˢ univ) :=
  ((hw.reg f).comp ((regular_face s i).mono (subset_univ _)) (fun q h => face_mem s i h.1 q.2)).ofReal

theorem ni_slice (hw : w.OK) (hp : p ∈ w.S) (f) : NearlyInternal (slice s i f p) :=
  (reg_slice s i hw f).ni.holdLeft hp

theorem period_slice (hw : w.OK) (hp : p ∈ w.S) (f k) :
    Function.Periodic (slice s i f p) (Pi.single k 1) := by
  intro a
  rw [slice, slice, face_add]
  by_cases hk : s.slot k = i
  · rw [face_single hk, one_smul]
    exact congrArg _ (hw.loops f k _ (face_mem s i hp a))
  · rw [face_away hk]

-- Factor out complex product domain to keep elaboration cost low.
theorem reg_coeff_family {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {f : X → (I → 𝓡) → 𝓒} {S : Set X}
    (hf : RegularOn (fun q => f q.1 q.2) (S ×ˢ univ)) (hs : IsOpen S) :
    RegularOn (fun q => mpcf (f q.1) q.2) (S ×ˢ univ) := by
  refine RegularOn.mpcf (f := fun x => f x.1) ?_ RegularOn.id.snd (hs.prod isOpen_univ)
  exact hf.compLeft RegularOn.id.fst fun _ h => h.1

theorem reg_coeff (hw : w.OK) (f) :
    RegularOn (fun q => coeff s i f q.1 q.2) (w.S ×ˢ univ) :=
  reg_coeff_family (f := slice s i f) (reg_slice s i hw f) hw.open_S

theorem jet_coeff (hw : w.OK) (hp : p ∈ w.S) (f m) :
    JetBound w.dirs (fun p => coeff s i f p m) p ‖f‖ := by
  refine JetBound.mpcf (reg_slice s i hw f) hw.open_S hp (fun a => ?_) m
  have j := hw.jet (w.shift (mask s i a) f) hp
  rw [World.norm_shift] at j
  apply JetBound.ofReal (j.congr ?_)
  filter_upwards [hw.open_S.mem_nhds hp] with q hq
  exact (hw.shift_apply _ _ hq).symm

theorem coeff_add (hw : w.OK) (hp : p ∈ w.S) (f g m) :
    coeff s i (f + g) p m = coeff s i f p m + coeff s i g p m := by
  unfold coeff
  rw [← mpcf_add (ni_slice s i hw hp f) (ni_slice s i hw hp g)]
  congr 1
  funext a
  simp [slice]

theorem coeff_smul (hw : w.OK) (hp : p ∈ w.S) (x : 𝓡) (f m) :
    coeff s i (x • f) p m = x • coeff s i f p m := by
  unfold coeff
  rw [← mpcf_smul x (ni_slice s i hw hp f)]
  congr 1
  funext a
  rw [slice, slice, A.smul_apply, map_mul, Algebra.smul_def]

theorem coeff_face (hw : w.OK) (hp : p ∈ w.S) {m} (hm : Integral m) (f a) :
    coeff s i f (face s i p a) m = phase m a * coeff s i f p m := by
  rw [phase, coeff, coeff, ← mpcf_translate (ni_slice s i hw hp f) (period_slice s i hw hp f) hm]
  congr 1
  funext b
  rw [slice, slice, add_comm b a, face_add]

theorem coeff_congr {p q} {f g : w.Sym}
    (e : ∀ a, f (w.here (face s i p a)) = g (w.here (face s i q a))) (m) :
    coeff s i f p m = coeff s i g q m := by
  unfold coeff slice
  simp only [e]

theorem coeff_zero (hw : w.OK) (hp : p ∈ w.S) (m) : coeff s i 0 p m = 0 := by
  simpa using coeff_smul s i hw hp 0 0 m

variable {s i} {m : I → 𝓡}

theorem axis (hw : w.OK) (hp : p ∈ w.S) {n} (hn : n ∈ cInt) {a : I → 𝓡}
    (ne : pcf 1 (fun t => slice s i f p (a + (Pi.single k t : I → 𝓡))) n ≠ 0) (hz : n ≠ 0) :
    s.slot k = i ∧ ‖n‖ ≤ ‖w.da k‖ := by
  simp only [slice, face_add] at ne
  by_cases hk : s.slot k = i
  · simp only [face_single hk] at ne
    exact ⟨hk, le_of_not_gt fun h => ne (hw.spectrum f (face_mem s i hp a) _ hn h)⟩
  · simp only [face_away hk, pcf_const one_ne_zero _ hn, ite_eq_right hz] at ne
    exact (ne rfl).elim

theorem cap (hw : w.OK) (hp : p ∈ w.S) (hm : Integral m) (ne : coeff s i f p m ≠ 0) :
    Cap s i m := by
  have bound k (hz : m k ≠ 0) : s.slot k = i ∧ ‖m k‖ ≤ ‖w.da k‖ := by
    by_contra h
    exact ne (mpcf_eq_zero (ni_slice s i hw hp f) m k fun _ =>
      of_not_not fun he => h (axis hw hp (hm k) he hz))
  refine ⟨hm, fun k hk => of_not_not fun hz => hk (bound k hz).1, fun k => ?_⟩
  by_cases hz : m k = 0
  · simp [hz]
  exact (bound k hz).2

theorem spells (s : Score w J) (i : Fin (J + 1))
    (hw : w.OK) (hp : p ∈ w.S) (hc : 0 < c) (ha : ∀ k, s.slot k = i → ‖w.da k‖ ≤ exp c) (f) :
    Spell s i p c f (coeff s i f p) := by
  refine ⟨(reg_coeff s i hw f).ni.holdLeft hp, fun a => ?_⟩
  have cutoff (k : I) (x : I → 𝓡) (n : 𝓡) (hn : n ∈ cInt) (h : n ∉ irange (-(width c)) (width c)) :
      pcf 1 (fun t => slice s i f p (x + (Pi.single k t : I → 𝓡))) n = 0 := by
    have outside : width c < |n| := not_le.mp fun hin => h ⟨hn, abs_le.mp hin⟩
    by_contra ne
    obtain ⟨hk, u⟩ := axis hw hp hn ne (abs_pos.mp ((width_pos c).trans_lt outside))
    have lo := norm_mono (width_pos c) outside.le
    rw [norm_abs_eq_norm, norm_width hc] at lo
    have hc' : c < 2 * c := by rw [two_mul]; exact lt_add_of_pos_right _ hc
    exact (Real.exp_lt_exp.mpr hc').not_ge ((lo.trans u).trans (ha k hk))
  have e := mpcf_inversion (ni_slice s i hw hp f) (period_slice s i hw hp f)
    (int_width c) (width_pos c) cutoff a
  exact ((congrArg cre e).trans (cre_ofReal _)).symm

theorem gate_face (hs : s.OK) (hp : p ∈ w.S) {l a}
    (hl : l ≤ i) (h : p.2 ∈ s.gate l a) (b) :
    (face s i p b).2 ∈ s.gate l a := by
  refine hs.cylinder hp.2.1 h fun k hk => ?_
  have ne : s.slot k ≠ i := (hk.trans_le hl).ne
  simp [mask, ne]

theorem permit (hs : s.OK) (hp : p ∈ w.S)
    (hf : s.stack.compactAt i.succ f) (hm : Integral m)
    (ne : coeff s i f p m ≠ 0) : Permit s i p m := by
  constructor
  · by_contra h
    exact ne ((coeff_congr s i (q := p) (fun b => by
        rw [hf.2 _ (face_mem s i hp b) h, A.zero_apply]) m).trans
      (coeff_zero s i hs.world hp m))
  intro a h
  have shift : face s i p a = turn p a := by
    unfold face
    congr 1
    funext k
    by_cases hk : s.slot k = i
    · simp [mask, hk]
    · simp [mask, hk, hs.shift hp.2.1 h k hk]
  have e : coeff s i f (turn p a) m = coeff s i f p m :=
    coeff_congr s i (fun b => by
      rw [face_turn]
      exact hf.1.2 _ (face_mem s i hp b) i a (gate_face hs hp le_rfl h b)) m
  rw [← shift, coeff_face s i hs.world hp hm, phase, cchar, mul_one, div_one] at e
  exact wave_two_pi_mul_eq_one.mp (mul_right_cancel₀ ne (e.trans (one_mul _).symm))

end Series

variable (s) (i : Fin (J + 1)) (W : DifferentialLayer.Mat3 w.Sym) (c : ℝ)

/-! ## Truncated reciprocal -/

def dust (c : ℝ) := cpowN (-40 * c)

theorem dust_pos : 0 < dust c := cpowN_pos _

theorem norm_dust : ‖dust c‖ = exp (-40 * c) := norm_cpowN _

/-! ## Laplace symbol and regularized coefficient -/

theorem omega_norm : ‖omega‖ = 1 := by simp [omega, norm_cfreq]

def item (f : w.Sym) (p : Pt I) (m : I → 𝓡) : 𝓒 :=
  cinv (dust c) (symbol s i W p m) • ((omega ^ 2)⁻¹ * coeff s i f p m)

def solution (f : w.Sym) (p : Pt I) : 𝓡 :=
  render c (item s i W c f p)

def inverse (f : w.Sym) : w.Sym :=
  w.write (solution s i W c f)

namespace Safe

variable {s i W c}
variable (h : Safe s i W c)
include h
variable {p : Pt I} {f g : w.Sym}

theorem reg_symbol :
    RegularOn (fun q => symbol s i W q.1 q.2) (w.S ×ˢ univ) := by
  have get (u : w.Sym) :
      RegularOn (fun q : Pt I × (I → 𝓡) => u (w.here q.1)) (w.S ×ˢ univ) :=
    (h.score.world.reg u).liftLeft
  have freq : RegularOn (fun q => freq s i q.1 q.2) (w.S ×ˢ univ) :=
    .pi fun j => .sum fun k _ => (get (s.wave k j)).mul (RegularOn.id.snd.apply k)
  exact freq.dot (.pi fun j => (RegularOn.pi fun k => get (W j k)).dot freq)

theorem turn_symbol (hp : p ∈ w.S) (a m) :
    symbol s i W (turn p a) m = symbol s i W p m := by
  have u k j : s.wave k j (w.here (turn p a)) = s.wave k j (w.here p) :=
    h.score.world.eq_of_indep hp fun _ _ => (h.score.label_wave ..).indep _
  have v : A.mat (w.here (turn p a)) W = A.mat (w.here p) W :=
    Matrix.ext fun j k => h.score.world.eq_of_indep hp fun _ _ => h.early j k _ (Fin.zero_le _)
  unfold symbol freq
  simp only [u, v]

theorem reg_item (f) :
    RegularOn (fun q => item s i W c f q.1 q.2) (w.S ×ˢ univ) :=
  ((regular_cinv (dust_pos c)).after h.reg_symbol).smul
    ((RegularOn.const _).mul (reg_coeff s i h.score.world f))

omit h in
theorem reprice (hw : w.OK) {f : Pt I → 𝓡} {A : ℝ} (hf : w.Nice f)
    (bound : ∀ p ∈ w.S, ∀ v ∈ w.dirs, ∀ z : 𝓡, ‖z‖ < 1 → ‖f (p + z • v)‖ ≤ max ‖f p‖ A)
    (hp : p ∈ w.S) : JetBound w.dirs f p (max ‖f p‖ A) := by
  let U := w.S ∩ {q | ‖f q‖ ≤ max ‖f p‖ A}
  have region : DiscRegion 𝓡 U w.dirs :=
    ⟨hw.region.nhds, fun _ _ hq hv _ hz => ⟨hw.region.add_smul hq.1 hv hz,
      (bound _ hq.1 _ hv _ hz).trans (max_le hq.2 (le_max_right ..))⟩⟩
  obtain ⟨B, hf'⟩ := hf.jet
  have r : RegularOn f U := hf.reg.mono inter_subset_left
  exact ((DiscMap.of_cjet region r (fun _ hq => hf' _ hq.1)).rebind region
    (fun _ hq => hq.2)).cjet region r.ni ⟨hp, le_max_left ‖f p‖ A⟩

theorem jet (p) (hp : p ∈ w.S) (m) (hm : Cap s i m) :
    JetBound w.dirs (fun q => symbol s i W q m) p (max ‖symbol s i W p m‖ (exp (-40 * c))) := by
  have nice (j) : w.Nice (fun q => freq s i q m j) :=
    .sum _ fun k => (h.score.world.nice (s.wave k j)).mul (.const _)
  refine reprice h.score.world ?_ (h.stable m hm) hp
  exact .sum Finset.univ fun j =>
    (nice j).mul (.sum Finset.univ fun k => (h.score.world.nice (W j k)).mul (nice k))

theorem jet_item (hp : p ∈ w.S) (f) {m} (hm : Integral m) :
    JetBound w.dirs (fun q => item s i W c f q m) p (exp (40 * c) * ‖f‖) := by
  by_cases u : Cap s i m
  · have j := h.jet p hp m u
    rw [← norm_dust] at j
    have price : (max ‖symbol s i W p m‖ ‖dust c‖)⁻¹ ≤ exp (40 * c) := by rw [norm_dust]; trop
    have inv := (cjet_cinv (dust_pos c) _).mono price
    refine ((inv.comp_ball (f := fun q => symbol s i W q m) j).smul
      ((JetBound.const _).mul (jet_coeff s i h.score.world hp f m))).mono ?_
    simp [omega_norm]
  · refine ((JetBound.const (0 : 𝓒)).mono (by rw [norm_zero]; positivity)).congr ?_
    filter_upwards [h.score.world.open_S.mem_nhds hp] with q hq
    have : coeff s i f q m = 0 := of_not_not fun ne => u (cap h.score.world hq hm ne)
    rw [item, this, mul_zero, smul_zero]

/-! ## Solution -/

theorem ni (hp : p ∈ w.S) (f) : NearlyInternal (item s i W c f p) :=
  (h.reg_item f).ni.holdLeft hp

omit h in
theorem jet_render (hw : w.OK) {r : Pt I → (I → 𝓡) → 𝓒}
    (hr : RegularOn (fun q => r q.1 q.2) (w.S ×ˢ univ))
    {A B : ℝ} (hj : ∀ p ∈ w.S, ∀ m, Integral m → JetBound w.dirs (fun q => r q m) p A)
    (h : ‖isize 0 (last I c)‖ * A ≤ B) :
    RegularOn (fun p => render c (r p)) w.S ∧
      ∀ p ∈ w.S, JetBound w.dirs (fun q => render c (r q)) p B := by
  let F p n := r p (mode c n)
  have hn : NearlyInternalOn (fun q => F q.1 q.2) (w.S ×ˢ box I c) :=
    hr.ni.compRight (ni_mode c) (mapsTo_univ _ _)
  obtain ⟨r, j⟩ := regularOn_cjet_isum (f := F) hw.region hn
    (fun _ _ => hr.holdRight trivial)
    (fun _ hn _ hp => hj _ hp _ (integral_mode c hn))
  exact ⟨r.cre, fun p hp => (j p hp).cre.mono h⟩

theorem jet_solution (f) :
    RegularOn (solution s i W c f) w.S ∧
      ∀ p ∈ w.S, JetBound w.dirs (solution s i W c f) p (exp (300 * c) * ‖f‖) := by
  refine jet_render (r := item s i W c f) h.score.world (h.reg_item f)
    (fun _ hp _ hm => h.jet_item hp f hm) ?_
  trop [lin% h.pos, count h.pos h.angles]

/-- Depends only on the slot face, equivariantly under rotation
of any angles. -/
theorem solution_turn (hp : p ∈ w.S) (a)
    (e : ∀ b, f (w.here (turn (face s i p b) a)) = g (w.here (face s i p b))) :
    solution s i W c f (turn p a) = solution s i W c g p :=
  render_congr _ fun m _ => by
    rw [item, item, h.turn_symbol hp,
      coeff_congr s i (g := g) (q := p) (fun b => by rw [face_turn]; exact e b) m]

theorem loops (f) : w.Loops (solution s i W c f) := by
  intro k p hp
  have e q : turn q (Pi.single k 1) = q + ea k := by rw [turn_single, one_smul]
  rw [← e]
  apply h.solution_turn hp
  intro b
  rw [e]
  exact h.score.world.loops f k _ (face_mem s i hp b)

theorem apply (hp : p ∈ w.S) (f) :
    inverse s i W c f (w.here p) = solution s i W c f p :=
  h.score.world.write_apply ⟨(h.jet_solution f).1, h.loops f, _, (h.jet_solution f).2⟩ hp

theorem cost (f) : ‖inverse s i W c f‖ ≤ exp (300 * c) * ‖f‖ := by
  refine h.score.world.norm_le.mpr fun p hp => ?_
  rw [h.apply hp]
  exact ((h.jet_solution f).2 p hp).norm

theorem spell (hp : p ∈ w.S) (f) :
    Spell s i p c (inverse s i W c f) (item s i W c f p) := by
  refine ⟨h.ni hp f, fun a => ?_⟩
  rw [h.apply (face_mem s i hp a)]
  apply render_congr
  intro m hm
  rw [item, item, coeff_face s i h.score.world hp hm, face, h.turn_symbol hp, mul_smul_comm,
    mul_left_comm]

theorem item_lap (hp : p ∈ w.S) (hf : s.stack.compactAt i.succ f)
    {m} (hm : Integral m) (ne : m ≠ 0) :
    symbol s i W p m • (omega ^ 2 * item s i W c f p m) = coeff s i f p m := by
  by_cases hz : coeff s i f p m = 0
  · simp [item, hz]
  have lo : ‖dust c‖ < ‖symbol s i W p m‖ :=
    (norm_dust c).trans_lt (h.lower p hp m (cap h.score.world hp hm hz)
      (permit h.score hp hf hm hz) ne)
  have nn := norm_pos_iff.mp ((norm_nonneg _).trans_lt lo)
  rw [item, cinv_eq_of_lt (dust_pos c) lo, mul_smul_comm, smul_smul,
    mul_inv_cancel₀ nn, one_smul, mul_inv_cancel_left₀]
  exact pow_ne_zero _ (cfreq_ne_zero one_ne_zero one_ne_zero)

theorem laplace (hf : s.stack.compactAt i.succ f) :
    (s.cell i).slow (lap (s.cell i) W (inverse s i W c f) - f) := by
  apply slow h.score.world
  intro p hp a
  have ws j k : (s.cell i).slow (W j k) := ((h.early j k).mono (Fin.zero_le _)).slow
  exact (((h.spell hp f).laplacian h.score hp ws).sub
    (spells s i h.score.world hp h.pos h.band f)).blank
      (fun _ hm ne => sub_eq_zero.mpr (h.item_lap hp hf hm ne)) a

/-! ## Locality, covariance and linearity -/

theorem add (f g) :
    inverse s i W c (f + g) = inverse s i W c f + inverse s i W c g := by
  refine h.score.world.ext fun p hp => ?_
  rw [A.add_apply, h.apply hp, h.apply hp, h.apply hp, solution, solution, solution,
    ← render_add c (h.ni hp _) (h.ni hp _)]
  exact render_congr _ fun _ _ => by
    rw [item, item, item, coeff_add s i h.score.world hp, mul_add, smul_add]

theorem smul (x : 𝓡) (f) : inverse s i W c (x • f) = x • inverse s i W c f := by
  refine h.score.world.ext fun p hp => ?_
  rw [A.smul_apply, h.apply hp, h.apply hp, solution, solution, ← render_smul c (h.ni hp _)]
  exact render_congr _ fun _ _ => by
    rw [item, item, coeff_smul s i h.score.world hp, mul_smul_comm, smul_comm]

theorem turn_eq (hp : p ∈ w.S) (a)
    (e : ∀ b, f (w.here (turn (face s i p b) a)) = g (w.here (face s i p b))) :
    inverse s i W c f (w.here (turn p a)) = inverse s i W c g (w.here p) := by
  rw [h.apply (turn_mem hp a), h.apply hp]
  exact h.solution_turn hp a e

theorem shift (a f) :
    inverse s i W c (w.shift a f) = w.shift a (inverse s i W c f) := by
  refine h.score.world.ext fun p hp => ?_
  rw [h.score.world.shift_apply _ _ hp]
  exact (h.turn_eq hp a (fun b => (h.score.world.shift_apply _ _ (face_mem s i hp b)).symm)).symm

theorem compact (hf : s.stack.compactAt i.succ f) :
    s.stack.compactAt i.succ (inverse s i W c f) := by
  refine ⟨⟨fun k hk => ?_, fun p hp l a ha => ?_⟩, fun p hp hq => ?_⟩
  · refine h.score.world.indep_iff.mpr fun p hp t => ?_
    rw [← turn_single]
    refine h.turn_eq hp _ fun b => ?_
    rw [turn_single]
    exact h.score.world.indep_iff.mp (hf.1.1 k hk) _ (face_mem s i hp b) _
  · refine h.turn_eq hp a fun b => ?_
    rcases le_or_gt l i with le | gt
    · exact hf.1.2 _ (face_mem s i hp b) l a (gate_face h.score hp le ha b)
    · refine h.score.world.early_iff.mp hf.1.1 _ (face_mem s i hp b) _ fun k hk => ?_
      have ne : s.slot k ≠ l := ((show s.slot k ≤ i from Nat.le_of_lt_succ hk).trans_lt gt).ne
      rw [Pi.add_apply, h.score.shift hp.2.1 ha k ne, add_zero]
  · have e := h.turn_eq hp 0 (f := f) (g := 0) fun b => by
      rw [hf.2 _ (turn_mem (face_mem s i hp b) 0) hq, A.zero_apply]
    have z : inverse s i W c 0 = 0 := by simpa using h.smul 0 0
    simpa [turn, z] using e

/-- Existence of the Green operator under safety hypotheses. -/
public theorem green : ∃ T, Green s i W c T :=
  ⟨inverse s i W c, h.add, h.smul, h.shift, h.cost, fun _ => h.compact, fun _ => h.laplace⟩

end Safe
end Spindle
end PressureFeedback.LayerMatching

end

end OAI.MathematicalPhysics.NavierStokes
