module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Action
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Low
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt

/-!
# The quartic identity in the sky frame (V K5–6)

Continues the algebra of Quartic.Action.

* Diagonalization: contact squares, rank-one deWitt terms.
* Bridge from `Low.Solved`: the `Run` package and low-column equations
  in the chord ring. Application of the action algebra.
* Sky frame: Helmholtz `box`, null and collinear identities.

## Diagonalization

The deWitt pairing is a finite real combination of
rank-one forms. Similarly the contact term (fourth order of the
action on the first column alone) is a combination of squares of
quadratic forms on 2-jets. We do this explicitly by the difference
of squares trick, using only polynomiality and degree bookkeeping.
No preferred decomposition; make a fixed choice with smooth
coefficients depending on the background.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped ER.PolyRel.Tactic
section
open Chord ER ER.Raw

/-! ### Slots and background -/

/-- Scalar bits of a metric perturbation 2-jet. -/
inductive Slot
  | val (i : IdS)
  | fst (i : Fin 4) (s : IdS)
  | snd (i j : Fin 4) (s : IdS)
  deriving DecidableEq

-- Use a noncomputable enumeration (avoid reduction).

instance : Finite Slot := by
  let f : IdS ⊕ (Fin 4 × IdS) ⊕ (Fin 4 × Fin 4 × IdS) → Slot
    | .inl i => .val i
    | .inr (.inl p) => .fst p.1 p.2
    | .inr (.inr p) => .snd p.1 p.2.1 p.2.2
  refine Finite.of_surjective f ?_
  intro s
  cases s with
  | val i => exact ⟨.inl i, rfl⟩
  | fst i j => exact ⟨.inr (.inl (i, j)), rfl⟩
  | snd i j k => exact ⟨.inr (.inr (i, j, k)), rfl⟩

instance : Fintype Slot := Fintype.ofFinite _

abbrev Slots (R : Type) := Slot → R

namespace Slots

variable {R : Type} (j : Slots R)

def val : Ten R := fun s => j (.val s)
def fst : Four (Ten R) := fun i s => j (.fst i s)
def snd : Four (Four (Ten R)) := fun i l s => j (.snd i l s)

/-- Quadratic Ricci term at given background inverse. -/
def source [CommRing R] [Algebra ℚ R] (u : Ten R) (x : Slots R) :=
  Form.nonlinear u u x.val x.fst x.snd

end Slots

def Frame.slots (b : Frame) (V : Ten Poly) : Slots Poly
  | .val i => V i
  | .fst i s => b.grad V i s
  | .snd i j s => b.hess V i j s

abbrev Background := Ten ℝ × Ten ℝ
def background (g : Ten ℝ) : Background := (g, invTen g)

/-! ### Rank-one forms and quadratic forms -/

variable {ι : Type}

/-- Signed sum of two components. -/
abbrev Rank (ι : Type) := (ι × ι) × Bool

def read {R : Type} [AddCommGroup R] (r : Rank ι) (x : ι → R) : R :=
  if r.2 then x r.1.1 + x r.1.2 else x r.1.1 - x r.1.2

theorem read_add {R : Type} [AddCommGroup R] (r : Rank ι) (x y : ι → R) :
    read r (x+y) = read r x + read r y := by
  simp only [read, Pi.add_apply]
  split <;> abel

theorem map_read {R S : Type} [AddCommGroup R] [AddCommGroup S]
    {F : Type} [FunLike F R S] [AddMonoidHomClass F R S] (f : F) (r : Rank ι)
    (x : ι → R) :
    f (read r x) = read r (f ∘ x) := by
  simp only [read, Function.comp_apply]
  split
  · exact map_add ..
  · exact map_sub ..

def cross {R : Type} [Mul R] (x : ι → R) (ij : ι × ι) := x ij.1 * x ij.2

/-- Real coefficients of a quadratic form. -/
abbrev Form2 (ι : Type) := ι × ι → ℝ

namespace Form2

def weight (q : Form2 ι) (r : Rank ι) :=
  if r.2 then q r.1 / 4 else -(q r.1 / 4)

def one [DecidableEq ι] (i : ι × ι) (c : ℝ) : Form2 ι := Pi.single i c

def pm [DecidableEq ι] (r : Rank (ι × ι)) : Form2 ι :=
  one r.1.1 1 + one r.1.2 (if r.2 then 1 else -1)

variable [Fintype ι]

def act (q : Form2 ι) (x : ι → Poly) := ∑ i, real (q i) * cross x i

def actC (q : Form2 ι) (x : ι → ℂ) := ∑ i, ↑(q i) * cross x i

/-- Symmetric polarization, normalized to give the form on diagonal. -/
def pol (q : Form2 ι) (x y : ι → ℂ) :=
  (q.actC (x+y) - q.actC x - q.actC y)/2

theorem act_zero (x) : act (0 : Form2 ι) x = 0 := by simp [act]

theorem act_add (q q' : Form2 ι) (x) :
    act (q+q') x = act q x + act q' x := by
  simp only [act, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem act_one [DecidableEq ι] (i : ι × ι) (c) (x) :
    act (one i c) x = real c * cross x i := by
  simp only [act, one, Pi.single_apply, apply_ite real, map_zero, ite_mul, zero_mul]
  simp

theorem act_pm [DecidableEq ι] (r : Rank (ι × ι)) (x) :
    act (pm r) x = read r (cross x) := by
  rw [pm, act_add, act_one, act_one, read]
  split <;> simp [sub_eq_add_neg]

/-- Signed squares. -/
theorem act_sq (q : Form2 ι) (x) :
    act q x = ∑ r, real (q.weight r) * read r x ^ 2 := by
  rw [act, Fintype.sum_prod_type (fun r : Rank ι => _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, weight, read, Bool.false_eq_true, ↓reduceIte, cross, map_neg]
  have h : real (q i) = 4 * real (q i / 4) := by
    simpa only [map_mul, map_ofNat] using congrArg real (show q i = 4 * (q i / 4) by ring)
  rw [h]
  ring

end Form2

/-- Scalar quadratic in jet entries, arising in square decompositions. -/
abbrev Square := Form2 Slot

/-!
### Polynomial expressions

The bookkeeping for diagonalization:

* Inductively define `Book.Expr` for expanded polynomials, to show by
  `PolyRel` that our scalar expressions (Lagrangian `lag`, each exchange
  source via `src`, and deWitt square on the diagonal `dw`) are polynomials
  in the slots with smooth real background-dependent coefficients.
  (For `dw`, slots just index tensor components.) And likewise
  homogeneity of degree two for the last two kinds.
* By induction, degree-two expressions admit smooth-background families
  of `Form2` representing them. Similarly, for the general polynomials
  we extract the degree-four part via a `Form2` on slot pairs.
-/

namespace Book

abbrev Vars (ι : Type) := Background × (ι → Poly)

abbrev Nice (f : Background → ℝ) := ContDiff ℝ (⊤ : ℕ∞) f

def word (l : List ι) (x : ι → Poly) := (l.map x).prod

theorem word_append (l k : List ι) (x) :
    word (l ++ k) x = word l x * word k x := by simp [word]

/-- Family polynomial with smooth real coefficients; optionally homogeneous
in field inputs. -/
inductive Expr (graded : Bool) (d : ℤ) : (Vars ι → Poly) → Prop
  | zero : Expr graded d (fun _ => 0)
  | base (l : List ι) (f : Background → ℝ) (h : Nice f)
      (deg : graded = true → l.length = d) :
      Expr graded d (fun v => real (f v.1) * word l v.2)
  | add {f g} (h : Expr graded d f) (k : Expr graded d g) :
      Expr graded d (fun v => f v + g v)

variable {graded : Bool} {d e : ℤ} {f g : Vars ι → Poly}

theorem Expr.mul (h : Expr graded d f) (k : Expr graded e g) :
    Expr graded (d+e) (fun v => f v*g v) := by
  induction h with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih jh =>
    simp only [add_mul]
    exact ih.add jh
  | base l f hf hd =>
    induction k with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih jh =>
      simp only [mul_add]
      exact ih.add jh
    | base m g hg he =>
      have hm : graded = true → (l ++ m).length = d+e := fun hh => by
        rw [List.length_append, Nat.cast_add, hd hh, he hh]
      convert Expr.base (l ++ m) (fun z => f z*g z) (hf.mul hg) hm using 1
      funext
      rw [map_mul, word_append, mul_mul_mul_comm]

theorem exprCoef {f : Background → ℝ} (h : Nice f) :
    Expr (ι := ι) graded 0 (fun v => real (f v.1)) := by
  simpa only [word, List.map_nil, List.prod_nil, mul_one] using
    Expr.base (graded := graded) (d := 0) (ι := ι) [] f h (fun _ => rfl)

def rel (ι : Type) (graded : Bool) : PolyRel (Vars ι) Poly Poly where
  rel d f _ := Expr graded d f
  zero _ := .zero
  rat q := by
    rw [← real.map_rat_algebraMap q]
    exact exprCoef contDiff_const
  add := Expr.add
  mul := Expr.mul

def flat (v : Vars ι) : Ten Poly := real ∘ v.1.1
def up (v : Vars ι) : Ten Poly := real ∘ v.1.2
def field (v : Vars ι) := v.2

variable (graded)

theorem flat_ok (i : IdS) : (rel ι graded).rel 0 (fun x => flat x i) (flat (0 : Vars ι) i) :=
  exprCoef (f := fun z => z.1 i) ((contDiff_apply ℝ ℝ i).comp contDiff_fst)

theorem up_ok (i : IdS) : (rel ι graded).rel 0 (fun x => up x i) (up (0 : Vars ι) i) :=
  exprCoef (f := fun z => z.2 i) ((contDiff_apply ℝ ℝ i).comp contDiff_snd)

theorem field_ok (d : ℤ) (hd : graded = true → 1 = d) (i : ι) :
    (rel ι graded).rel d (fun x => field x i) (field 0 i) := by
  have h : graded = true → [i].length = d := hd
  simpa only [map_one, word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, one_mul] using!
    Expr.base [i] (fun _ => 1) contDiff_const h

def lag (z : Vars Slot) :=
  Form.lagrangian (flat z) (up z) (Slots.val z.2) (Slots.fst z.2) (Slots.snd z.2)

def src (z : Vars Slot) := Slots.source (up z) z.2

def dw (z : Vars IdS) := deWitt (up z) z.2 z.2

theorem lag_ok : Expr false 0 lag :=
  Form.lagrangian.polyrel (rel Slot false) flat _ (flat_ok false) up _ (up_ok false)
    (fun z => Slots.val z.2) (Slots.val (field 0))
    (fun _ => field_ok false 0 (by simp) _)
    (fun z => Slots.fst z.2) (Slots.fst (field 0))
    (fun _ _ => field_ok false 0 (by simp) _)
    (fun z => Slots.snd z.2) (Slots.snd (field 0))
    (fun _ _ _ => field_ok false 0 (by simp) _)

theorem src_ok (r : Rank IdS) : Expr true 2 (fun z => read r (src z)) := by
  have h : ∀ i, (rel Slot true).rel 2 (fun z => src z i) (src 0 i) :=
    Form.nonlinear.polyrel (rel Slot true) 1 up _ (up_ok true) up _ (up_ok true)
      (fun z => Slots.val z.2) (Slots.val (field 0))
      (fun _ => field_ok true 1 (fun _ => rfl) _)
      (fun z => Slots.fst z.2) (Slots.fst (field 0))
      (fun _ _ => field_ok true 1 (fun _ => rfl) _)
      (fun z => Slots.snd z.2) (Slots.snd (field 0))
      (fun _ _ _ => field_ok true 1 (fun _ => rfl) _)
  unfold read
  by_cases hr : r.2 = true
  · simp only [ite_eq_left hr]
    exact (rel Slot true).add (h _) (h _)
  · simp only [ite_eq_right hr]
    exact (rel Slot true).sub (h _) (h _)

theorem dw_ok : Expr true 2 dw :=
  deWitt.polyrel (rel IdS true) 0 1 1 up _ (up_ok true)
    field _ (field_ok true _ (fun _ => rfl)) field _ (field_ok true _ (fun _ => rfl))

variable {graded}

private theorem one_nice [DecidableEq ι] {c : Background → ℝ}
    (hc : Nice c) (p a : ι × ι) : Nice (fun z => Form2.one p (c z) a) := by
  simp only [Form2.one, Pi.single_apply]
  split
  · exact hc
  · exact contDiff_const

/-- Homogeneous expression of degree two → quadratic form. -/
theorem Expr.two [Fintype ι] (h : Expr true 2 f) :
    ∃ q : Background → Form2 ι, (∀ i, Nice (fun z => q z i)) ∧ ∀ z, f z = (q z.1).act z.2 := by
  classical
  induction h with
  | zero => exact ⟨0, (fun _ => contDiff_const), fun _ => (Form2.act_zero _).symm⟩
  | add _ _ ih jh =>
    obtain ⟨p, cp, hp⟩ := ih
    obtain ⟨q, cq, hq⟩ := jh
    exact ⟨p+q, fun i => (cp i).add (cq i), fun z => by
      simp only [hp, hq, Pi.add_apply, Form2.act_add]⟩
  | base l c hc deg =>
    have hl : l.length = 2 := by exact_mod_cast deg rfl
    obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hl
    refine ⟨fun z => Form2.one (i, j) (c z), one_nice hc _, fun z => ?_⟩
    simp [Form2.act_one, cross, word]

end Book

namespace Chord

/-- Pure degree. -/
def PureDegree (d : ℕ) (f : Poly) : Prop := Supp (fun t => t.n = d) f

theorem PureDegree.real (x) : PureDegree 0 (real x) := Supp.monomial _ rfl

variable {f g : Poly} {d e : ℕ}

theorem PureDegree.add (h : PureDegree d f) (k : PureDegree d g) : PureDegree d (f+g) := Supp.add h k

theorem PureDegree.mul (h : PureDegree d f) (k : PureDegree e g) : PureDegree (d+e) (f*g) :=
  Supp.mul h k fun _ _ _ hm hi hj => hm.n.symm.trans (congrArg₂ _ hi hj)

theorem PureDegree.coeff (h : PureDegree d f) {t} (ne : t.n ≠ d) : f.cf t = 0 :=
  by_contra fun hn => ne (h t hn)

theorem PureDegree.van (h : PureDegree d f) : Van .plain d f :=
  Van.of_coeff fun t ht => h.coeff (fun e => by simp [e] at ht)

end Chord

namespace Book

theorem pure_word (x : ι → Poly) (hx : ∀ i, PureDegree 1 (x i)) (l) :
    PureDegree l.length (word l x) := by
  induction l with
  | nil => exact Supp.monomial _ rfl
  | cons i l ih =>
    simpa only [word, List.length_cons, List.map_cons, List.prod_cons,
      Nat.add_comm 1] using (hx i).mul ih

/-- Any polynomial expression → quadratic form on pairs of inputs,
reading degree four on pure linear inputs. -/
theorem Expr.four [Fintype ι] {f : Vars ι → Poly} (h : Expr false 0 f) :
    ∃ q : Background → Form2 (ι × ι),
      (∀ i, Nice (fun z => q z i)) ∧
      ∀ z : Vars ι, (∀ i, PureDegree 1 (z.2 i)) →
        (f z).cf Key.target = ((q z.1).act (cross z.2)).cf Key.target := by
  classical
  induction h with
  | zero =>
    refine ⟨0, fun _ => contDiff_const, fun _ _ => ?_⟩
    rw [Pi.zero_apply, Form2.act_zero]
  | add _ _ ih jh =>
    obtain ⟨p, cp, hp⟩ := ih
    obtain ⟨q, cq, hq⟩ := jh
    refine ⟨p+q, fun i => (cp i).add (cq i), fun z hz => ?_⟩
    simp only [cf_add, hp z hz, hq z hz, Pi.add_apply, Form2.act_add]
  | base l c hc _ =>
    by_cases hl : l.length = 4
    · obtain ⟨i, j, k, m, rfl⟩ := List.length_eq_four.mp hl
      refine ⟨fun z => Form2.one ((i, j), k, m) (c z), one_nice hc _, fun z _ => ?_⟩
      simp [Form2.act_one, word, cross, mul_assoc]
    · refine ⟨0, fun _ => contDiff_const, fun z hz => ?_⟩
      rw [Pi.zero_apply, Form2.act_zero, cf_zero]
      exact ((PureDegree.real _).mul (pure_word _ hz l)).coeff (by rw [zero_add]; exact Ne.symm hl)

end Book

/-! ### Fixed decompositions -/

abbrev Contact := Rank (Slot × Slot)
abbrev Exc := Rank IdS

/-- Elementary quadratic for a contact interaction. -/
def contact (r : Contact) : Square := Form2.pm r

/-- Smooth coefficient for each contact interaction. -/
def contactCoef (g : Ten ℝ) : Contact → ℝ :=
  (Book.lag_ok.four.choose (background g)).weight

/-- Coefficient for each exchange interaction. -/
def fac (g : Ten ℝ) : Exc → ℝ :=
  ((Book.dw_ok.two).choose (background g)).weight

/-- Exchange source as quadratic jet form; corresponds to rank reading. -/
def exchange (g : Ten ℝ) (r : Exc) : Square :=
  (Book.src_ok r).two.choose (background g)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {g : E → Ten ℝ}

variable (hg : CAt ⊤ g x) (ht : Temporal (unpack (g x)))
include hg ht

theorem background_reg : CAt ⊤ (fun x => background (g x)) x :=
  hg.prodMk (hg.thenPost (invTen_reg ht.lorentz.det))

private theorem weight_reg {q : Background → Form2 ι}
    (hq : ∀ i, Book.Nice (fun z => q z i)) (r : Rank ι) :
    CAt ⊤ (fun x => (q (background (g x))).weight r) x := by
  have h := ((background_reg hg ht).thenPost (hq r.1).contDiffAt).div_const 4
  unfold Form2.weight
  split
  · exact h
  · exact h.neg

theorem contactCoef_reg (r : Contact) : CAt ⊤ (fun x => contactCoef (g x) r) x :=
  weight_reg hg ht Book.lag_ok.four.choose_spec.1 r

theorem fac_reg (r : Exc) : CAt ⊤ (fun x => fac (g x) r) x :=
  weight_reg hg ht Book.dw_ok.two.choose_spec.1 r

theorem exchange_reg (r : Exc) : CAt ⊤ (fun x => exchange (g x) r) x :=
  contDiffAt_pi.mpr fun i => (background_reg hg ht).thenPost
    ((Book.src_ok r).two.choose_spec.1 i).contDiffAt

end

namespace Frame

variable (b : Frame)

def play (q : Square) (V : Ten Poly) := q.act (b.slots V)

theorem play_exchange (r) (V) :
    b.play (exchange b.g r) V = read r (b.Q V) :=
  ((Book.src_ok r).two.choose_spec.2 ((background b.g), b.slots V)).symm

theorem slots_pure {V} {d} (h : ∀ i, PureDegree d (V i)) (s) : PureDegree d (b.slots V s) := by
  cases s with
  | val _ => exact h _
  | fst _ _ => exact b.D_supp (h _) _
  | snd _ _ _ => exact b.D_supp (b.D_supp (h _) _) _

/-- Contact part is sum of squares. -/
theorem action_contact {V} (h : ∀ i, PureDegree 1 (V i)) :
    (b.action V).cf Key.target =
      (∑ r, real (contactCoef b.g r) * b.play (contact r) V ^ 2).cf Key.target := by
  let z := (background b.g, b.slots V)
  have he := Book.lag_ok.four.choose_spec.2 z (b.slots_pure h)
  change (Book.lag z).cf _ = _
  simp only [play, contact, Form2.act_pm]
  rw [he, Form2.act_sq]
  rfl

end Frame

variable (g : Ten ℝ)

theorem dw_diag (h : Ten Poly) :
    deWitt (real ∘ invTen g) h h =
      ∑ r, real (fac g r) * read r h ^ 2 := by
  change Book.dw (background g, h) = _
  rw [Book.dw_ok.two.choose_spec.2, Form2.act_sq]
  rfl

theorem dw_sum {R : Type} [CommRing R] [Algebra ℚ R] (u h k : Ten R) :
    deWitt u (h+k) (h+k) = deWitt u h h + 2 * deWitt u h k + deWitt u k k := by
  rw [Form.deWitt_add, deWitt_comm _ (h+k), deWitt_comm _ (h+k),
    Form.deWitt_add, Form.deWitt_add, deWitt_comm _ k h, two_mul]
  simp only [add_assoc]

theorem dw_split (h k : Ten Poly) :
    deWitt (real ∘ invTen g) h k =
      ∑ r, real (fac g r) * (read r h * read r k) := by
  let D := deWitt (real ∘ invTen g)
  have e : 2 * deWitt (real ∘ invTen g) h k =
      D (h+k) (h+k) - D h h - D k k := by
    dsimp only [D]
    rw [dw_sum]
    abel
  have h2 : IsUnit (2 : Poly) := IsUnit.of_mul_eq_one half (by rw [two_mul, half_add_half])
  apply h2.mul_left_cancel
  rw [e]
  unfold D
  rw [dw_diag, dw_diag, dw_diag, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [read_add]
  ring

theorem Frame.pair_split (b : Frame) (H K) :
    b.pair H K = ∑ r, real (fac b.g r) * (read r H * read r K) :=
  dw_split ..

-- Transfer from Poly to complex scalars by embedding.

namespace Chord

def chordC : ℂ →+* Poly := C.comp Smooth.K

theorem chordC_real (x : ℝ) : chordC x = real x := rfl

theorem chordC_injective : Function.Injective chordC := by
  intro x y e
  have h := congrArg (fun a : Poly => (a.cf 0).val 0) e
  simpa [chordC] using h

end Chord

theorem Form2.chordC_actC [Fintype ι] (q : Form2 ι) (x) :
    chordC (q.actC x) = q.act (chordC ∘ x) := by
  simp only [actC, cross, map_sum, map_mul, chordC_real]
  rfl

theorem exchange_actC (r : Exc) (x : Slots ℂ) :
    (exchange g r).actC x = read r (Slots.source (cup g) x) := by
  apply chordC_injective
  have he : chordC ∘ Slots.source (cup g) x = Book.src (background g, chordC ∘ x) := by
    funext i
    simp only [Book.src, Slots.source, Function.comp_apply]
    polygraph chordC
  rw [Form2.chordC_actC, map_read, he]
  exact ((Book.src_ok r).two.choose_spec.2 (background g, chordC ∘ x)).symm

theorem dw_split_complex (h k : Ten ℂ) :
    deWitt (cup g) h k = ∑ r, (fac g r : ℂ) * (read r h * read r k) := by
  apply chordC_injective
  have he : chordC (deWitt (cup g) h k) =
      deWitt (real ∘ invTen g) (chordC ∘ h) (chordC ∘ k) := by polygraph chordC
  rw [he, dw_split, map_sum]
  simp only [map_mul, map_read, chordC_real]

end

/-!
## Taking the low columns of a solution

Bridge from Rows series to the chord ring. We also package the
hypotheses shared between both scattering claims as a Run, a single
experiment with incidence data, metric series and through-order equations.
-/

section
open Chord ER Focus Focus.Rows

namespace Key

-- Each plain key corresponds to a tone (Rows index).
-- `split_project` is the inverse on factorizations: given such a tone,
-- the pairs multiplying to it all come from pairs of plain keys.

/-- Variation marker as Boolean. -/
def δ (t : Key) : Bool := decide (t.v = 1)

@[simp] theorem toNat_δ (t) : (δ t).toNat = t.v.val := by
  by_cases e : t.v = 1
  · simp [δ, e]
  · have : t.v = 0 := by omega
    simp [δ, this]

def tone (t : Key) : Tone := ⟨t.p, t.m, t.δ⟩

@[simp] theorem n_tone (t) : (tone t).n = t.n := rfl
@[simp] theorem k_tone (t) : (tone t).k = t.k := rfl
@[simp] theorem δ_tone (t) : (tone t).δ = t.δ := rfl
@[simp] theorem tone_zero : tone 0 = 0 := rfl

def opp (t : Key) : Key := ⟨t.m, t.p, t.v, t.e, t.h⟩
@[simp] theorem opp_opp (t) : (opp t).opp = t := rfl
@[simp] theorem n_opp (t) : (opp t).n = t.n := Nat.add_comm ..
@[simp] theorem k_opp (t) : (opp t).k = -t.k := (neg_sub ..).symm
@[simp] theorem tone_opp (t) : tone (opp t) = (tone t).opp := rfl

/-- No probe or insert. -/
abbrev Plain (t : Key) := t.e = 0 ∧ t.h = 0

abbrev Allowed (w : Bool) (t : Key) := t.Plain ∧ t.δ ≤ w

theorem allowed_zero (w) : Allowed w 0 := ⟨⟨rfl, rfl⟩, Bool.false_le _⟩

variable {i j t : Key} {w : Bool}

theorem allowed_opp : Allowed w (opp t) ↔ Allowed w t := Iff.rfl

theorem Mix.tone (h : Mix i j t) : Tone.Mix i.tone j.tone t.tone :=
  ⟨h.n, h.k, by simpa only [δ_tone, toNat_δ] using h.v⟩

theorem Mix.plain (h : Mix i j t) : t.Plain ↔ i.Plain ∧ j.Plain := by
  unfold Plain
  have := h.e
  have := h.h
  omega

theorem Mix.allowed (h : Mix i j t) : Allowed w t ↔ Allowed w i ∧ Allowed w j := by
  have := h.v
  cases w
  · have b : ∀ z : Bool, z ≤ false ↔ z = false := by decide
    simp only [Allowed, δ, h.plain, b, decide_eq_false_iff_not]
    omega
  · simp [Allowed, h.plain]

def project (i : Tone) : Key :=
  ⟨⟨i.p%3, by omega⟩, ⟨i.m%3, by omega⟩, if i.δ then 1 else 0, 0, 0⟩

theorem project_tone (h : t.Plain) : project t.tone = t := by
  refine Key.ext ?_ ?_ ?_ h.1.symm h.2.symm
  · exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  · exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  · simp only [tone, project, δ, decide_eq_true_eq]
    split <;> omega

theorem split_project {x y} (h : Tone.Mix x y t.tone) (hp : t.Plain) :
    Mix (project x) (project y) t ∧ (project x).tone = x ∧ (project y).tone = y := by
  have hn := h.n
  have hk := h.k
  simp only [Tone.n, Tone.k, tone] at hn hk
  have exp : x.p + y.p = t.p.val := by omega
  have exm : x.m + y.m = t.m.val := by omega
  have p (z : Tone) (hz : z.p < 3) : (project z).p.val = z.p :=
    Nat.mod_eq_of_lt hz
  have m (z : Tone) (hz : z.m < 3) : (project z).m.val = z.m :=
    Nat.mod_eq_of_lt hz
  have d (z : Tone) : (project z).δ = z.δ := by
    rcases z with ⟨_, _, _ | _⟩ <;> rfl
  have xp := p x (by omega)
  have xm := m x (by omega)
  have yp := p y (by omega)
  have ym := m y (by omega)
  refine ⟨?_, Tone.ext xp xm (d x), Tone.ext yp ym (d y)⟩
  constructor
  · rw [xp, yp, exp]
  · rw [xm, ym, exm]
  · rw [← toNat_δ, ← toNat_δ (project y), d, d, h.d, δ_tone, toNat_δ]
  · rw [hp.1]; rfl
  · rw [hp.2]; rfl

end Key

namespace Chord.Smooth

def valueHom : Smooth →+* (X 3 → ℂ) where
  toFun := val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable (f g : Smooth)

@[simp] theorem val_zero : val 0 = 0 := rfl
@[simp] theorem val_one : val 1 = 1 := rfl
@[simp] theorem val_add : (f+g).val = f.val + g.val := rfl
@[simp] theorem val_mul : (f*g).val = f.val * g.val := rfl
@[simp] theorem val_neg : (-f).val = -f.val := rfl
@[simp] theorem val_sub : (f-g).val = f.val - g.val := rfl
@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → Smooth) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum valueHom f s

end Chord.Smooth

namespace Bridge
open Low

/-- Correspondence up to order n, cutting off variations beyond w.
E.g., if w is false, `p` contains no variations through this order,
even though `f` may have some; similarly for probes and insertions. -/
def Matches (w : Bool) (n : ℕ) (p : Poly) (f : Tune) :=
  ∀ t, t.n ≤ n →
    (p.cf t).val = if Key.Allowed w t then coef t.tone f else 0

variable {w : Bool} {n : ℕ} {p q : Poly} {f k : Tune}

theorem Matches.zero : Matches w n 0 0 := by
  intro t _
  simp

theorem Matches.add (h : Matches w n p f) (g : Matches w n q k) :
    Matches w n (p+q) (f+k) := by
  intro t ht
  rw [cf_add, Smooth.val_add, h t ht, g t ht, coef_add]
  split
  · rfl
  · exact zero_add _

theorem Matches.rat (x : ℚ) :
    Matches w n (algebraMap ℚ _ x) (algebraMap ℚ _ x) := by
  intro t _
  change ((Chord.C (algebraMap ℚ Smooth x)).cf t).val = _
  rw [cf_C, coef_algebraMap]
  by_cases e : t = 0
  · subst t
    rw [ite_eq_left rfl, ite_eq_left (Key.allowed_zero _), Key.tone_zero, ite_eq_left rfl]
    exact Smooth.valueHom.map_rat_algebraMap x
  · rw [ite_eq_right e, Smooth.val_zero]
    split
    · rename_i hw
      have hne : t.tone ≠ 0 := by
        intro h
        apply e
        rw [← Key.project_tone hw.1, h]
        rfl
      rw [ite_eq_right hne]
    · rfl

theorem Matches.mul (h : Matches w n p f) (g : Matches w n q k) :
    Matches w n (p*q) (f*k) := by
  intro t ht
  rw [cf_mul, Smooth.val_sum]
  split
  · rename_i hw
    rw [coef_mul]
    refine Finset.sum_bij'
      (fun z _ => (z.1.tone, z.2.tone))
      (fun z _ => (Key.project z.1, Key.project z.2))
      (fun _ hz => Tone.mem_splits.mpr (Key.mem_splits.mp hz).tone)
      (fun _ hz => Key.mem_splits.mpr (Key.split_project (Tone.mem_splits.mp hz) hw.1).1)
      ?_ ?_ ?_
    · intro z hz
      obtain ⟨hi, hj⟩ := (Key.mem_splits.mp hz).plain.mp hw.1
      rw [Key.project_tone hi, Key.project_tone hj]
    · intro z hz
      obtain ⟨_, hi, hj⟩ := Key.split_project (Tone.mem_splits.mp hz) hw.1
      rw [hi, hj]
    · intro z hz
      have hm := Key.mem_splits.mp hz
      obtain ⟨hi, hj⟩ := hm.allowed.mp hw
      have := hm.n
      rw [Smooth.val_mul, h z.1 (by omega), g z.2 (by omega), ite_eq_left hi, ite_eq_left hj]
  · rename_i hw
    refine Finset.sum_eq_zero fun z hz => ?_
    have hm := Key.mem_splits.mp hz
    have := hm.n
    rw [Smooth.val_mul, h z.1 (by omega), g z.2 (by omega)]
    split
    · rw [ite_eq_right, mul_zero]
      exact fun hj => hw (hm.allowed.mpr ⟨‹_›, hj⟩)
    · exact zero_mul _

def compareRows (w : Bool) (n : ℕ) : PolyRel Unit Poly Tune where
  rel _ a := Matches w n (a ())
  zero _ := .zero
  rat := Matches.rat
  add := Matches.add
  mul := Matches.mul

theorem Matches.D (h : Matches w n p f) (g : Ten ℝ) (i) :
    Matches w n (derivatives (J g) i p) (D g i f) := by
  intro t ht
  rw [cf_derivatives]
  split
  · rename_i hw
    rw [Smooth.lab_eq, Fin.sum_univ_succ]
    simp only [Smooth.partialAt_zero, Smooth.partialAt_succ, Smooth.val_add,
      Smooth.val_mul, Smooth.K_val, Smooth.val_sum, Smooth.val_D, h t ht,
      ite_eq_left hw, Low.D, coef_add, coef_smul, coef_angDer, Key.k_tone, coef_sum, coef_map]
    rfl
  · rename_i hw
    have h0 : p.cf t = 0 :=
      Smooth.ext (by rw [h t ht, ite_eq_right hw, Smooth.val_zero]; intro; rfl)
    rw [h0, map_zero, Smooth.val_zero]

end Bridge

/-- One phase experiment, through order n (2 or 3 here), possibly with no
variation. -/
structure Run where
  g : Ten ℝ
  n : ℕ
  var : Bool
  M : Ten Low.Tune
  d₀ : X 3
  H : Low.Amp
  test : X 3 → ℝ
  two : 2 ≤ n
  solved : Low.Solved g M n var
  leading : Low.Leading g M var d₀ H test

namespace Run
open Bridge

variable (r : Run)

def y := if r.var then r.test else 0

def frame : Frame := ⟨r.g, r.solved.temporal, Low.J r.g⟩

abbrev Used (t : Key) := t.n ≠ 0 ∧ t.n ≤ r.n ∧ Key.Allowed r.var t

/-- Realize low columns in the chord ring. -/
def pert (i : IdS) : Poly := ⟨fun t =>
  if h : r.Used t then
    ⟨coef t.tone (r.M i), fun x => r.solved.smooth t.tone h.2.1 h.2.2.2 i x (Set.mem_univ x)⟩
  else 0⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem pert_read (i t) :
    ((r.pert i).cf t).val = if r.Used t then coef t.tone (r.M i) else 0 := by
  rw [pert, cf_mk]
  split <;> rfl

theorem unused (i) {t} (ht : ¬r.Used t) : (r.pert i).cf t = 0 := by
  erw [pert, cf_mk, dite_eq_right ht]

theorem small : Frame.Small r.pert := fun i => Van.of_coeff fun t ht =>
  r.unused i (fun h => h.1 (by rw [Flag.deg_plain] at ht; omega))

theorem full_matches (i) : Matches r.var r.n (r.frame.M r.pert i) (r.M i) := by
  intro t ht
  rw [Frame.M, Frame.flat, Pi.add_apply, cf_add, Function.comp_apply, real, RingHom.comp_apply,
    cf_C, Smooth.val_add, r.pert_read]
  by_cases e : t = 0
  · subst t
    rw [ite_eq_left rfl, ite_eq_left (Key.allowed_zero _), ite_eq_right (show ¬r.Used 0 from fun h => h.1 rfl),
      add_zero]
    exact (r.solved.base false (Bool.false_le _) i).symm
  rw [ite_eq_right e, Smooth.val_zero, zero_add]
  by_cases hn : t.n = 0
  · rw [ite_eq_right (show ¬r.Used t from fun h => h.1 hn)]
    split
    · rename_i hw
      have hm : t.tone = ⟨0, 0, t.δ⟩ := by
        unfold Key.n at hn
        refine Tone.ext ?_ ?_ rfl <;> dsimp only [Key.tone] <;> omega
      have hd : t.δ = true := Bool.eq_true_of_not_eq_false fun he => e (by
        rw [← Key.project_tone hw.1, hm, he]
        rfl)
      rw [hm, r.solved.base _ hw.2, hd]
      rfl
    · rfl
  · simp [Used, ht, hn]

theorem jet_matches (i) :
    Matches r.var r.n ((r.frame.jet r.pert) i) ((Low.inp r.g r.M) i) := by
  rw [Frame.jet, ← r.frame.d4_M, ← r.frame.dd4_M]
  cases i with
  | g _ => exact r.full_matches _
  | p _ _ => exact (r.full_matches _).D r.g _
  | q _ _ _ => exact ((r.full_matches _).D r.g _).D r.g _
  | data _ => exact Matches.zero

theorem num_matches (i) :
    Matches r.var r.n ((r.frame.jet r.pert).num i) ((Low.inp r.g r.M).num i) :=
  Inp.num.polyrel (compareRows r.var r.n) 0
    (fun _ => r.frame.jet r.pert) (Low.inp r.g r.M) r.jet_matches i

/-- Transfer the reduced equation via the polynomial numerator. -/
theorem reduced (i) : Van .plain (r.n+1) (r.frame.R r.pert i) := by
  apply r.frame.R_of_num r.small
  apply Van.of_coeff
  intro t ht
  rw [Flag.deg_plain] at ht
  have hn : t.n ≤ r.n := by omega
  apply Smooth.ext
  rw [r.num_matches i t hn, Smooth.val_zero]
  split
  · rename_i hw
    rw [r.solved.reduced t.tone hn hw.2]
    intro; rfl
  · intro; rfl

end Run

namespace Chord

/-- Chord reality condition. -/
def Echo (f : Poly) : Prop :=
  ∀ t x, (f.cf t.opp).val x = star ((f.cf t).val x)

def pureRel : PolyRel Unit Poly Poly where
  rel d f _ := Supp (fun t => (t.n : ℤ) = d) (f ())
  zero _ := .zero
  rat _ := Supp.monomial _ rfl
  add := Supp.add
  mul h k := Supp.mul h k fun _ _ _ m hi hj => by
    rw [← m.n, Nat.cast_add]; exact congrArg₂ _ hi hj

theorem pure_iff {d f} : PureDegree d f ↔ pureRel.rel d (fun _ => f) f :=
  ⟨fun h t ne => congrArg _ (h t ne), fun h t ne => Int.ofNat_inj.mp (h t ne)⟩

theorem PureDegree.eq {f d} (hf : PureDegree d f) (hv : Van .plain (d+1 : ℤ) f) : f = 0 := by
  refine ext fun t => ?_
  rw [cf_zero]
  by_contra ne
  have hn : t.n = d := hf t ne
  exact ne (hv.coeff (by simp [hn]))

end Chord

namespace Frame

variable (b : Frame) {U : Ten Poly} {d : ℕ} (h : ∀ i, PureDegree d (U i))

theorem up_pure (i) : PureDegree 0 (b.up i) := PureDegree.real _

include h

theorem grad_pure (s i) : PureDegree d (b.grad U s i) := b.D_supp (h i) s
theorem hess_pure (s t i) : PureDegree d (b.hess U s t i) := b.D_supp (b.grad_pure h t i) s

theorem P_pure (i) : PureDegree d (b.P U i) := by
  have hu := b.up_pure
  have hh := b.hess_pure h
  unfold P
  simp only [pure_iff, Nat.cast_zero] at *
  change PolyRel.rel _ _ _ _
  polyrel

theorem Q_pure (i) : PureDegree (2*d) (b.Q U i) := by
  have hu := b.up_pure
  have hg := b.grad_pure h
  have hh := b.hess_pure h
  unfold Q
  simp only [pure_iff, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat] at *
  change PolyRel.rel _ _ _ _
  polyrel

end Frame

/-! ### First and second columns -/

namespace Run

variable (r : Run)

def col (d : ℕ) : Ten Poly := fun i => part d (r.pert i)

abbrev U := r.col 1
abbrev Y := r.col 2
abbrev W := r.col 3

theorem pure (d i) : PureDegree d (r.col d i) := part_supp _ _

theorem col_read {t : Key} (ht : t.n ≠ 0) (hn : t.n ≤ r.n) (hp : t.Plain) (x i) :
    ((r.col t.n i).cf t).val x =
      if t.δ ≤ r.var then Low.field r.M t.n t.k t.δ x i else 0 := by
  rw [col, cf_part, ite_eq_left rfl, r.pert_read]
  simp only [Used, eq_true ht, hn, Key.Allowed, eq_true hp, true_and]
  split
  · rw [← cell_self]
    rfl
  · rfl

theorem pert_degree_zero {t : Key} (ht : t.n = 0) (i) :
    (r.pert i).cf t = 0 :=
  (r.small i).coeff (by simp [ht])

theorem col_unused {t} (ht : ¬r.Used t) (d i) : (r.col d i).cf t = 0 := by
  rw [col, cf_part, r.unused i ht, ite_self]

theorem no_probe (d i) : Clear .probe (r.col d i) :=
  .of_cf fun _ he => r.col_unused (fun h =>
    absurd (show (0 : Fin 2) = 1 from h.2.2.1.1.symm.trans he) (by decide)) ..

theorem no_insert (d i) : Clear .insert (r.col d i) :=
  .of_cf fun _ he => r.col_unused (fun h =>
    absurd (show (0 : Fin 2) = 1 from h.2.2.1.2.symm.trans he) (by decide)) ..

theorem echo (d i) : Echo (r.col d i) := by
  intro t x
  rw [col, cf_part, cf_part, Key.n_opp]
  split
  · rw [r.pert_read, r.pert_read]
    simp only [Used, Key.n_opp, Key.allowed_opp, Key.tone_opp]
    split
    · rename_i hw
      rw [r.solved.real t.tone hw.2.1 hw.2.2.2]
      rfl
    · simp
  · simp

theorem lead_W (i) : Van .plain 4 (((r.U+r.Y)+r.W) i - r.pert i) := by
  apply Van.of_coeff
  intro t ht
  rw [Flag.deg_plain] at ht
  simp only [U, Y, W, col, Pi.add_apply, cf_sub, cf_add, cf_part]
  have h : t.n = 0 ∨ t.n = 1 ∨ t.n = 2 ∨ t.n = 3 := by omega
  rcases h with h | h | h | h
  · simp [r.pert_degree_zero h]
  all_goals simp [h]

private theorem drop_col {u y f : Poly} {m : ℤ} (hf : Van .plain 1 f)
    (hm : 0 ≤ m) (h : Van .plain (1+m) (u+y - f)) (hy : Van .plain (1+m) y) :
    Lead .plain m 1 f u := by
  refine (Lead.of_right hf hm ?_).symm
  have h' := h.sub hy
  rwa [sub_right_comm, add_sub_cancel_right] at h'

theorem lead_Y (i) : Lead .plain 2 1 (r.pert i) ((r.U+r.Y) i) :=
  drop_col (r.small i) (by decide) ((r.lead_W i).mono (by decide)) (r.pure 3 i).van

theorem lead_U (i) : Lead .plain 1 1 (r.pert i) (r.U i) :=
  drop_col (r.small i) (by decide) ((r.lead_Y i).symm.delta.mono (by decide)) (r.pure 2 i).van

theorem through_two (i) :
    Van .plain 3 ((r.frame.P r.U + r.frame.P r.Y + r.frame.Q r.U) i) := by
  have hr := r.reduced i
  rw [r.frame.R_eq r.small, Pi.add_apply] at hr
  have hl := (r.frame.P_lead r.lead_Y i).symm.delta
  rw [r.frame.P_add] at hl
  have hq := (r.frame.N_quad r.lead_U i).symm.delta
  have he : Van .plain 3 _ := hl.add hq
  rw [sub_add_sub_comm] at he
  have := r.two
  have hs := he.add (hr.mono (by omega))
  rw [sub_add_cancel] at hs
  exact hs

theorem P_U : r.frame.P r.U = 0 := by
  funext i
  apply (r.frame.P_pure (r.pure 1) i).eq
  have hy := (r.frame.P_pure (r.pure 2) i).van
  have hq := (r.frame.Q_pure (r.pure 1) i).van
  have ht := (r.through_two i).mono (by decide : (2 : ℤ) ≤ 3)
  have hs := (ht.sub hq).sub hy
  rw [Pi.add_apply, add_sub_cancel_right, Pi.add_apply, add_sub_cancel_right] at hs
  exact hs

theorem P_Y : r.frame.P r.Y = - r.frame.Q r.U := by
  apply eq_neg_of_add_eq_zero_left
  funext i
  have ht := r.through_two i
  rw [r.P_U, zero_add] at ht
  exact ((r.frame.P_pure (r.pure 2) i).add (r.frame.Q_pure (r.pure 1) i)).eq ht

/-- If the leading wave obeys Lorenz, gauge starts at degree two. -/
theorem gauge_second (h : r.frame.C₁ r.U = 0) (i) :
    Van .plain 2 (r.frame.C r.pert i) := by
  have hc := (r.frame.C_lin r.lead_U i).delta
  rw [h, Pi.zero_apply, sub_zero] at hc
  exact hc

/-- Apply action algebra, given an incident chord and the gauge bound. -/
theorem interaction {V : Ten Poly} (hn : 3 ≤ r.n)
    (hv : ∀ i, PureDegree 1 (V i)) (hc : ∀ i, Clear .insert (V i))
    (hu : ∀ i, V i - mark .probe (V i) = r.U i)
    (hp : r.frame.P V = 0) (hl : r.frame.C₁ V = 0)
    (hg : ∀ i, Van .plain 3 (r.frame.C r.pert i)) :
    r.frame.Interaction r.pert V r.Y r.W := by
  refine ⟨r.small, fun i => (r.reduced i).mono (by omega), hg, fun i => (hv i).van, hp, hl,
    hc, fun i => (r.pure _ i).van, r.no_probe _, r.no_insert _, fun i => (r.pure _ i).van, ?_⟩
  intro i
  have hw := r.lead_W i
  rw [Pi.add_apply, Pi.add_apply, ← hu, sub_add_eq_add_sub, sub_add_eq_add_sub,
    sub_right_comm] at hw
  have h := hw.raise.add (((hv i).van.mark .probe).mono (by decide))
  rw [sub_add_cancel] at h
  exact h

end Run
end

/-!
## Change of frame to scalar Helmholtz
-/

open scoped ER.Tensor
open Chord ER

def lapse2 (g : Ten ℝ) := Mat.lapse (unpack g) ^ 2

theorem lapse2_pos {g} (h : Temporal (unpack g)) : 0 < lapse2 g :=
  sq_pos_of_pos (Temporal.lapse_pos h)

theorem pull_inv_frame {g} (h : Temporal (unpack g)) :
    Mat.pull (unpack (invTen g)) (Low.J g).tp = (lapse2 g)⁻¹ • mink 3 := by
  rw [invTen_unpack, Low.J, ← Mat.inv_pull, Oriented.skyFrame_pull h,
    Mat.inv_smul, mink_inv]
  rfl

/-- Lab to axis waves in tensor form. -/
theorem frame_sums {g} (h : Temporal (unpack g)) (i j) :
    ∑ a, ∑ b, unpack (invTen g) a b * Low.J g i a * Low.J g j b =
      (lapse2 g)⁻¹ * mink 3 i j := by
  have he := congrFun (congrFun (pull_inv_frame h) i) j
  refine Eq.trans ?_ he
  simp only [Mat.pull, Mat.mm, Mat.tp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace Chord.Smooth
open scoped TensRing

/-- Helmholtz at key. -/
def box (t : Key) (a : Smooth) :=
  (∑ i, D i (D i a)) + K ((t.k : ℂ) ^ 2) * a

theorem box_val (t) (a) : (box t a).val = hel t.k a.val := by
  ext x : 1
  rw [box, val_add, val_sum, val_mul, K_val, Pi.add_apply, Pi.mul_apply,
    Finset.sum_apply, hel, Complex.real_smul]
  push_cast
  rfl

theorem wave_axis (t) (a : Smooth) :
    ∑ i, ∑ j, K (mink 3 i j) * partialAt t i (partialAt t j a) = box t a := by
  have hd (i) :
      (∑ j, K (mink 3 i j) * partialAt t i (partialAt t j a)) =
        K (mink 3 i i) * partialAt t i (partialAt t i a) := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro j _ hj
    simp [mink, Ne.symm hj]
  simp only [hd]
  rw [Fin.sum_univ_succ, box, add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [partialAt_succ]
    simp [mink]
  · rw [partialAt_zero, partialAt_zero, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    simp only [mink, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination -(t.k : ℂ)^2 * Complex.I_sq

theorem wave_lab {g} (h : Temporal (unpack g)) (t) (a : Smooth) :
    ∑ i, ∑ j, K (unpack (invTen g) i j : ℝ) *
      lab (Low.J g) t i (lab (Low.J g) t j a) =
    K ((lapse2 g)⁻¹ : ℝ) * box t a := by
  have he (i j) := congrArg (K ∘ Complex.ofReal) (frame_sums h i j)
  simp only [Function.comp_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    map_sum, map_mul] at he
  rw [← wave_axis]
  simp only [lab_eq, map_sum, partialAt_mul_K]
  tens_ring [he]

theorem box_add (t) (a b) : box t (a+b) = box t a + box t b := by
  simp only [box, map_add, Finset.sum_add_distrib, mul_add]
  rw [add_add_add_comm]

end Chord.Smooth

namespace Chord

def helmOp : Poly →+ Poly :=
  AddMonoidHom.mk' (fun p => Chord.mk fun t => Smooth.box t (p.cf t))
    (fun _ _ => Chord.ext fun _ => by rw [cf_add, cf_mk, cf_add]; exact Smooth.box_add ..)

@[simp] theorem cf_helmOp (p : Poly) (t) :
    (helmOp p).cf t = Smooth.box t (p.cf t) := rfl

theorem cf_real_mul (x : ℝ) (p : Poly) (t) :
    (real x * p).cf t = Smooth.K x * p.cf t := cf_C_mul ..

end Chord

namespace Run

variable (r : Run)

theorem wave_helm {ι : Type} (H : ι → Poly) (i) :
    Raw.wave r.frame.up (dd4 r.frame.D H) i =
      real ((lapse2 r.g)⁻¹) * helmOp (H i) := by
  ext t : 1
  simp only [Raw.wave, dd4, Frame.up, unpack, Function.comp_apply, cf_sum,
    cf_real_mul, Frame.cf_D, cf_helmOp]
  exact Smooth.wave_lab r.solved.temporal t _

theorem wave_helm' {ι : Type} (H : ι → Poly) (i) :
    real (lapse2 r.g) * Raw.wave r.frame.up (dd4 r.frame.D H) i =
      helmOp (H i) := by
  rw [wave_helm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (lapse2_pos r.solved.temporal).ne',
    map_one, one_mul]

theorem P_helm (H) (i) :
    real (2 * lapse2 r.g) * r.frame.P H i = - helmOp (H i) := by
  rw [← r.wave_helm', Frame.P, Form.linear, Pi.smul_apply, smul_eq_mul, map_mul,
    map_ofNat, ← mul_assoc, mul_right_comm 2 _ (-half), mul_neg, two_mul half,
    half_add_half, neg_one_mul, neg_mul]

theorem P_of_helm {H} (h : ∀ i, helmOp (H i) = 0) : r.frame.P H = 0 := by
  funext i
  rw [Frame.P, Form.linear, Pi.smul_apply, Frame.hess, wave_helm, h, mul_zero, smul_zero]
  rfl

theorem helm_U (i) : helmOp (r.U i) = 0 := by
  rw [← neg_eq_zero, ← P_helm, r.P_U, Pi.zero_apply, mul_zero]

theorem helm_Y (i) :
    helmOp (r.Y i) = real (2 * lapse2 r.g) * r.frame.Q r.U i := by
  rw [← neg_inj, ← P_helm, P_Y, Pi.neg_apply, mul_neg]

theorem helm_Y_read (s : Exc) :
    helmOp (read s r.Y) =
      real (2 * lapse2 r.g) * r.frame.play (exchange r.g s) r.U := by
  change _ = _ * r.frame.play (exchange r.frame.g s) _
  rw [Frame.play_exchange, map_read]
  unfold read
  simp only [Function.comp_apply, helm_Y]
  split
  · rw [mul_add]
  · rw [mul_sub]

theorem gauge_equation {d : ℕ} (hd : d ≤ r.n)
    (hc : ∀ i, Van .plain d (r.frame.C r.pert i)) (i) :
    Van .plain (d+1 : ℤ) (helmOp (r.frame.C r.pert i)) := by
  rw [← r.wave_helm']
  exact (r.frame.wave_C r.small (fun j => (r.reduced j).mono (by omega)) hc i).right _

end Run

/-! ### Sky pairs -/

open ER.Raw

theorem skyQ_eq {g} (h : Temporal (unpack g)) (d : X 3) :
    Mat.skyQ (unpack g) d = (Low.J g).tp.mv (X.cons 1 (-d)) := by
  rw [Low.J, ← Oriented.skyQ_frame h d, Mat.tp_inv, Mat.inv_mv_mv]
  rw [Mat.det_tp]
  exact (Oriented.skyFrame_det h).ne'

theorem sky_bil {g} (h : Temporal (unpack g)) (d e : X 3) :
    bil (cup g) (cq g d) (cq g e) =
      Complex.ofReal ((lapse2 g)⁻¹ * (-1 + d ⬝ᵥ e)) := by
  have he : Mat.bil (unpack (invTen g)) (Mat.skyQ (unpack g) d)
      (Mat.skyQ (unpack g) e) = (lapse2 g)⁻¹ * (-1 + d ⬝ᵥ e) := by
    rw [skyQ_eq h, skyQ_eq h, ← Mat.pull_bil, pull_inv_frame h, Mat.smul_bil, mink_bil]
    simp
  rw [← he]
  simp only [Mat.bil, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

theorem sky_null {g} (h : Temporal (unpack g)) {d} (hd : d ∈ shell 3) :
    quad (cup g) (cq g d) = 0 := by
  change len d = 1 at hd
  rw [quad, sky_bil h, ← len_sq_dot, hd]
  norm_num

/-- Null rank-one interaction, used in the detector gain. -/
theorem null_pair {u : Ten ℂ} {ξ η : Four ℂ} (h : quad u ξ = 0) :
    deWitt u (symMul ξ ξ) (symMul η η) = (bil u ξ η)^2 := by
  ein_tensor [deWitt, pair, tr, symMul, raiseBoth_pair, quad, bil] with [h]

variable {g : Ten ℝ} {d : X 3} {h k : Ten ℂ}

theorem conj_dw :
    star (deWitt (cup g) h k) = deWitt (cup g) (star h) (star k) :=
  deWitt.polyrel (PolyRel.graph (starRingEnd ℂ)) 0 0 0
    (fun _ => cup g) _ (fun _ => Complex.conj_ofReal _)
    (fun _ => h) _ (fun _ => rfl)
    (fun _ => k) _ (fun _ => rfl)

theorem intensity_eq :
    (intensity g h h : ℂ) = deWitt (cup g) (star h) h := by
  rw [intensity, ← Complex.conj_eq_iff_re, starRingEnd_apply, conj_dw,
    star_star, deWitt_comm]

theorem conj_symC :
    star (symC (cup g) (cq g d) h) = symC (cup g) (cq g d) (star h) :=
  funext <| symC.polyrel (PolyRel.graph (starRingEnd ℂ)) 0 0 0
    (fun _ => cup g) _ (fun _ => Complex.conj_ofReal _)
    (fun _ => cq g d) _ (fun _ => Complex.conj_ofReal _)
    (fun _ => h) _ (fun _ => rfl)

theorem star_sqQ :
    star (symMul (cq g d) (cq g d)) = symMul (cq g d) (cq g d) :=
  funext <| symMul.polyrel (PolyRel.graph (starRingEnd ℂ)) 0 0
    (fun _ => cq g d) _ (fun _ => Complex.conj_ofReal _)
    (fun _ => cq g d) _ (fun _ => Complex.conj_ofReal _)

theorem symC_smul (u ξ) (z : ℂ) : symC u ξ (z • h) = z • symC u ξ h :=
  (symC_linear u ξ).map_smul ..

theorem Czero.add (a : Czero g d h) (b : Czero g d k) : Czero g d (h+k) := by
  rw [Czero, (symC_linear _ _).map_add, a, b, add_zero]

theorem Czero.conj (a : Czero g d h) : Czero g d (star h) := by
  rw [Czero, ← conj_symC, a, star_zero]

theorem Circular.conj (a : Circular g d h) : Circular g d (star h) :=
  ⟨a.1.conj, by rw [← conj_dw, a.2, star_zero]⟩

/-! ### Collinear interaction -/

/-- Plane-wave 2-jet with frequency covector ξ. -/
def planeJet (ξ : Four ℂ) (z : ℂ) (h : Ten ℂ) : Slots ℂ
  | .val s => h s
  | .fst i s => ξ i * (z*h s)
  | .snd i j s => ξ i * ξ j * (z^2*h s)

theorem conj_planeJet :
    star (planeJet (cq g d) Complex.I h) =
      planeJet (cq g d) (-Complex.I) (star h) := by
  funext s
  cases s <;> simp [planeJet, cq]

theorem source_joint {u ξ} (hn : quad u ξ = 0)
    {l : Ten ℂ} (hh : symC u ξ h = 0) (hk : symC u ξ k = 0)
    {x : Slots ℂ} (hx : x.val = h) (hp : x.fst = fun i => (ξ i) • k)
    (hq : x.snd = fun i j => (ξ i * ξ j) • l) :
    Slots.source u x =
      (-(half * half * deWitt u k k)) • symMul ξ ξ := by
  have hw : wave (Form.raiseMix u u h)
      (fun i j => (ξ i * ξ j) • l) = 0 := by
    funext s
    simp only [wave, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    change quad (raiseBoth u h) ξ * l s = 0
    rw [quad_raise_null hn hh, zero_mul]
  rw [Slots.source, Form.nonlinear, hx, hp, hq, hw, smul_zero, add_zero,
    quadratic_null hn hk]

/-- Beat tensor: polarization of the quadratic Ricci term. -/
def beat (g : Ten ℝ) (x y : Slots ℂ) : Ten ℂ :=
  (half : ℂ) •
    (Slots.source (cup g) (x+y) - Slots.source (cup g) x - Slots.source (cup g) y)

theorem beat_read (r : Exc) (x y : Slots ℂ) :
    read r (beat g x y) = (exchange g r).pol x y := by
  have hl (a b c : Ten ℂ) : read r ((half : ℂ) • (a-b-c)) =
      (read r a - read r b - read r c)/2 := by
    have he : (half : ℂ) = 1/2 := by unfold half; norm_num
    simp only [he, read, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split <;> ring
  rw [beat, hl, Form2.pol, exchange_actC, exchange_actC, exchange_actC]

theorem circular_self (ht : Temporal (unpack g)) (hd : d ∈ shell 3)
    (hc : Circular g d h) (z : ℂ) :
    Slots.source (cup g) (planeJet (cq g d) z h) = 0 := by
  rw [source_joint (l := (z^2) • h) (sky_null ht hd) hc.1 (hc.smul z).1
    (x := planeJet (cq g d) z h) rfl rfl rfl,
    (hc.smul z).2, mul_zero, neg_zero, zero_smul]

theorem circular_beat (ht : Temporal (unpack g)) (hd : d ∈ shell 3)
    (hc : Circular g d h) (kc : Circular g d k) (z w : ℂ) :
    beat g (planeJet (cq g d) z h) (planeJet (cq g d) w k) =
      (-(z*w*deWitt (cup g) h k/4)) • symMul (cq g d) (cq g d) := by
  let ξ := cq g d
  let x := planeJet ξ z h + planeJet ξ w k
  have hp : x.fst = fun i => (ξ i) • (z • h + w • k) := by
    funext i
    rw [smul_add]
    rfl
  have hq : x.snd = fun i j => (ξ i * ξ j) • (z^2 • h + w^2 • k) := by
    funext i j
    rw [smul_add]
    rfl
  rw [beat, circular_self ht hd hc, circular_self ht hd kc, sub_zero, sub_zero,
    source_joint (sky_null ht hd) (hc.1.add kc.1)
      ((hc.smul z).1.add (kc.smul w).1) (x := x) rfl hp hq,
    dw_sum, (hc.smul z).2, (kc.smul w).2, Form.deWitt_smul_left, Form.deWitt_smul, smul_smul]
  refine congrArg (fun c : ℂ => c • _) ?_
  unfold half
  norm_num
  ring

theorem beat_conj (ht : Temporal (unpack g)) (hd : d ∈ shell 3)
    (hc : Circular g d h) :
    beat g (planeJet (cq g d) Complex.I h) (star (planeJet (cq g d) Complex.I h)) =
      (-((intensity g h h : ℂ)/4)) • symMul (cq g d) (cq g d) := by
  rw [conj_planeJet, circular_beat ht hd hc hc.conj, mul_neg, ← sq, Complex.I_sq, neg_neg,
    one_mul, intensity_eq, deWitt_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
