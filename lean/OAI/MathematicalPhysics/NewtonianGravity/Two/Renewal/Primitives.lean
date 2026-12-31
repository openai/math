module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Memory

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

open Exec Set Metric

variable {d : ℕ}

namespace Digit

/-- A digit: data and scratch bits. -/
abbrev Glyph := Bool × Bool

/-- Layout of digit hardware (independent of resolution). -/
structure Stand (p : Problem d) where
  Key : Type
  spot : Zone p ↪ Key
  bead : Bool → Glyph → PC d

namespace Stand

variable {p : Problem d} (a : Stand p)

structure Valid : Prop where
  finite : Finite a.Key
  dyad (r g) : DyadPoint (a.bead r g)
  bound (r g) : ‖a.bead r g‖ ≤ 3/4
  sep (r) {g g'} : g ≠ g' → 1/4 ≤ dist (a.bead r g) (a.bead r g')

abbrev work : a.Key := a.spot none
abbrev white : a.Key := a.spot (some none)
abbrev target (i : p.doors) : a.Key := a.spot (some (some i))

/-- Button center. -/
def pin (hub : a.Key → PC d) (r : Bool) (b : a.Key × Glyph) :=
  hub b.1 + a.bead r b.2

end Stand

/-- Side magnification step, q side indexed by false.
On the p side the factor is the inverse. -/
def factor (r : Bool) : ℝ := if r then (4:ℝ)⁻¹ else 4

/-- Vector-field degree of generator. -/
def arity : Gen d → ℕ
  | .ct | .p _ | .q _ => 0
  | .ps _ | .qs _ | .mix _ _ => 1
  | .pc _ | .qc _ => 2

def zoom (C n : ℕ) := (C - 8) * n

def loss : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | _ => 0

/-- Actual stroke time in parent space. Factor is
`ell` (translation), `magnification⁻²` (linear),
or `1` (quadratic). -/
def ink (C n : ℕ) (t : Tick d) :=
  t.time * ((16 : ℝ) ^ (zoom C n * loss (arity t.gen)))⁻¹

/-- Placement scaled by `t` about `o`. -/
def scaled (o : PC d) (t : ℝ) : Aut d :=
  (dil t).trans (Equiv.addLeft o)

namespace Stock

variable (s : Stock d)

/-- Provides idle on workspace. -/
def idle (o : PC d) (t : s.Tok) : Prop :=
  s.fits (ball o 1) t (.refl _) (.refl _)

/-- Slot requirements for internal operations.
Quiet mode works in White only; must idle Work. -/
def safe (quiet : Bool) (work : PC d) (t : s.Tok) : Prop :=
  s.internal t ∧ (quiet = true → s.idle work t)

/-- Macro acts locally by F about o. -/
def acts (A : ℕ) (ts : List s.Tok) (o : PC d) (F : PC d → PC d) : Prop :=
  ∃ g : Aut d, (∀ z, g (o + z) = o + F z) ∧
    Steps (s.motion (ball o 1) A) ts (.refl _) g

/-- For building config validity. Finiteness of low fields inferable. -/
lemma lows : Nat.card s.cfg.Low ≤ resolution s.n ^ 65 :=
  ((Dial.card_low s.n).trans (cap.pow _ _)).le

lemma regs : resolution s.n ^ 600 ≤ Nat.card s.cfg.Reg :=
  ((Dial.card_chunk s.n 600).trans (cap.pow _ _)).ge

end Stock

/-- Slot primitives with macros of bounded length and cost. -/
structure Mounted (s : Stock d) (a : Stand s.req) (A : ℕ)
    (hub : a.Key → PC d) : Prop where
  dyad (k) : DyadPoint (hub k)
  disjoint : Pairwise (fun k l => Disjoint (ball (hub k) 1) (ball (hub l) 1))

  rest : ∃ t, s.internal t ∧ ∀ k, s.idle (hub k) t

  /-- Hop by translations on buttons. We only need identity indexing
  (between arbitrary rows) in quiet mode. -/
  hop (quiet r r' : Bool) (π : Equiv.Perm (a.Key × Glyph)) :
    (quiet = true → π = .refl _) →
    ∃ t, s.safe quiet (hub a.work) t ∧
      ∀ b : a.Key × Glyph, (quiet = true → b.1 = a.white) →
        s.fits (ball (a.pin hub r b) (1/16)) t (.refl _)
          (Equiv.addRight (a.pin hub r' (π b) - a.pin hub r b))

  diag (quiet r : Bool) :
    ∃ ts : List s.Tok, ts.length ≤ A ∧ (∀ t ∈ ts, s.safe quiet (hub a.work) t) ∧
      ∀ k, (quiet = true → k = a.white) →
        s.acts A ts (hub k) (fun z => (factor r • z.1, (factor r)⁻¹ • z.2))

  stroke (x : Tick d) :
    ∃ ts : List s.Tok, ts.length ≤ A ∧ (arity x.gen = 0 → ts.length = 1) ∧
      (∀ t ∈ ts, s.safe true (hub a.work) t) ∧
      s.acts A ts (hub a.white) (x.gen.step (ink s.C s.n x))

  gap : ∃ g : Gap s, g.Valid (fun i => scaled (hub (a.target i)) s.cfg.M⁻¹) ∧
    ∀ t ∈ g.send ++ [s.air] ++ g.recv, s.idle (hub a.work) t

open Filter in
def Primitives : Prop :=
  ∀ {d C : ℕ}, 2 ≤ d → 100000000 ≤ C → ∀ req : Problem d, req.Valid →
  ∀ a : Stand req, a.Valid →
  ∃ (Tok : Type) (T : Tok → Template d) (B A : ℕ) (radius : ℝ),
    Finite Tok ∧ (∀ t, (T t).Valid) ∧ req.q.radius < radius ∧
    ∀ lanes : Lanes d, ∀ᶠ n : ℕ in atTop,
      ∃ slot air,
        let s : Stock d := { n, C, req, lanes, Tok, radius, slot, air }
        s.cfg.Valid ∧ s.cfg.Modeled B T ∧ ∃ hub, Mounted s a A hub

/-! ## Some shared estimates -/

open Filter in
lemma linear_bound (a b : ℕ) :
    ∀ᶠ n in atTop, a + b*n ≤ 4^n := by
  filter_upwards [eventually_ge_atTop (a+b)] with n hn
  have h : n ≤ 2^n := Nat.lt_two_pow_self.le
  calc
    _ ≤ a * 2^n + b * 2^n := Nat.add_le_add
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ..)) (Nat.mul_le_mul_left _ h)
    _ = (a+b) * 2^n := (Nat.add_mul ..).symm
    _ ≤ 2^n * 2^n := Nat.mul_le_mul_right _ (hn.trans h)
    _ = _ := (mul_pow ..).symm

theorem scaled_apply (o : PC d) {t : ℝ} (ht : t ≠ 0) (z : PC d) :
    scaled o t z = o + t • z :=
  congrArg (o + ·) (dil_apply ht z)

end Digit

variable {f g h : Aut d} {R S : ℝ}

namespace Exec.IsAffineBound

open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add, map_sub → clm_sub

lemma nonneg (hf : IsAffineBound R f) : 0 ≤ R :=
  let ⟨_, hl, _⟩ := hf
  (norm_nonneg _).trans hl

lemma mono (hf : IsAffineBound R f) (hrs : R ≤ S) : IsAffineBound S f :=
  let ⟨L, hl, e⟩ := hf
  ⟨L, hl.trans hrs, e⟩

lemma of_clm (L : PC d →L[ℝ] PC d) (hL : ‖L‖ ≤ R)
    (o : PC d) (e : ∀ z, f z = o + L z) : IsAffineBound R f :=
  ⟨L, hL, fun z => by rw [e z, e 0, clm_zero, add_zero]⟩

lemma norm_sub_le (hf : IsAffineBound R f) (x y : PC d) :
    ‖f x - f y‖ ≤ R * ‖x - y‖ := by
  obtain ⟨L, hl, e⟩ := hf
  rw [e x, e y, add_sub_add_left_eq_sub, ← clm_sub]
  exact L.le_of_opNorm_le hl _

lemma trans (hf : IsAffineBound R f) (hg : IsAffineBound S g) :
    IsAffineBound (R * S) (f.trans g) := by
  have hS := hg.nonneg
  obtain ⟨L, hl, el⟩ := hf
  obtain ⟨P, hp, ep⟩ := hg
  refine of_clm (P.comp L) ?_ (g 0 + P (f 0)) (fun z => ?_)
  · rw [mul_comm]
    exact (P.opNorm_comp_le L).trans (mul_le_mul hp hl (norm_nonneg _) hS)
  · rw [Equiv.trans_apply, ep, el z, clm_add, ← add_assoc]
    rfl

lemma refl : IsAffineBound 1 (.refl (PC d)) :=
  of_clm _ ContinuousLinearMap.norm_id_le 0 (fun z => (zero_add z).symm)

lemma addLeft (o : PC d) : IsAffineBound 1 (.addLeft o) :=
  of_clm _ ContinuousLinearMap.norm_id_le o (fun _ => rfl)

lemma addRight (o : PC d) : IsAffineBound 1 (.addRight o) :=
  of_clm _ ContinuousLinearMap.norm_id_le o (fun z => add_comm z o)

end Exec.IsAffineBound

namespace Digit

variable {s : Stock d} {D E : Set (PC d)} {t : s.Tok} {ts : List s.Tok}

lemma Stock.fits.pre (h₁ : s.fits D t f g) (h₂ : MapsTo h E D) :
    s.fits E t (h.trans f) (h.trans g) :=
  let ⟨v, hv, hc, hm, e⟩ := h₁
  ⟨v, hv, hc, hm.comp h₂, congrArg h.trans e⟩

lemma Steps.motion_pre (h₁ : Steps (s.motion D S) ts f g)
    (ha : IsAffineBound R h) (hm : MapsTo h E D) :
    Steps (s.motion E (R*S)) ts (h.trans f) (h.trans g) := by
  induction ts generalizing f with
  | nil => exact congrArg h.trans h₁
  | cons t ts ih =>
    obtain ⟨_, ⟨hs, ht⟩, p⟩ := h₁
    exact Steps.cons ⟨ha.trans hs, ht.pre hm⟩ (ih p)

lemma Steps.motion_mono (h₁ : Steps (s.motion D R) ts f g)
    (hrs : R ≤ S) : Steps (s.motion D S) ts f g := by
  induction ts generalizing f with
  | nil => exact h₁
  | cons t ts ih =>
    obtain ⟨_, ⟨hs, ht⟩, p⟩ := h₁
    exact Steps.cons ⟨hs.mono hrs, ht⟩ (ih p)

/-- Stretch each side uniformly. -/
def stretchCLM (q p : ℝ) : PC d →L[ℝ] PC d :=
  (q • ContinuousLinearMap.id ℝ _).prodMap (p • ContinuousLinearMap.id ℝ _)

lemma stretchCLM_apply (q p : ℝ) (z : PC d) :
    stretchCLM q p z = (q • z.1, p • z.2) := rfl

lemma stretchCLM_bound (d : ℕ) (q p : ℝ) :
    ‖stretchCLM (d := d) q p‖ ≤ max |q| |p| := by
  have h := (abs_nonneg q).trans (le_max_left _ |p|)
  refine ContinuousLinearMap.opNorm_le_bound _ h fun z => ?_
  rw [stretchCLM_apply, Prod.norm_def]
  simp only [norm_smul, Real.norm_eq_abs]
  exact max_le (mul_le_mul (le_max_left ..) (norm_fst_le z) (norm_nonneg _) h)
    (mul_le_mul (le_max_right ..) (norm_snd_le z) (norm_nonneg _) h)

/-- Stretch as an equivalence (dummy values at zeros). -/
def stretch (q p : ℝ) : Aut d :=
  (dil q).prodCongr (dil p)

variable {q p : ℝ}

lemma stretch_apply (hq : q ≠ 0) (hp : p ≠ 0) (z : PC d) :
    stretch q p z = (q • z.1, p • z.2) :=
  Prod.ext (dil_apply hq z.1) (dil_apply hp z.2)

lemma stretchBound (hq : q ≠ 0) (hp : p ≠ 0) :
    IsAffineBound (max |q| |p|) (stretch (d := d) q p) :=
  .of_clm _ (stretchCLM_bound _ _ _) 0 fun _ => by
    rw [zero_add, stretchCLM_apply, stretch_apply hq hp]

lemma stretch_comp {q' p' : ℝ}
    (hq : q ≠ 0) (hp : p ≠ 0) (hq' : q' ≠ 0) (hp' : p' ≠ 0) (z : PC d) :
    stretch q p (stretch q' p' z) = stretch (q*q') (p*p') z := by
  rw [stretch_apply hq hp, stretch_apply hq' hp',
      stretch_apply (mul_ne_zero hq hq') (mul_ne_zero hp hp')]
  exact Prod.ext (smul_smul ..) (smul_smul ..)

end Digit

lemma Exec.IsAffineBound.scaled (o : PC d) {t : ℝ} (ht : t ≠ 0) :
    IsAffineBound |t| (Digit.scaled o t) :=
  of_clm _ ((Digit.stretchCLM_bound d t t).trans_eq (max_self _))
    o (Digit.scaled_apply o ht)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
