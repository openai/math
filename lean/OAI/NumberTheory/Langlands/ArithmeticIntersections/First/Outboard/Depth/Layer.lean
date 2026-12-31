module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Shuttle

import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# First-stage slots: Sharp radix on thickness grades

Definitions and statements in this file. We descend the actual shuttles:
for any thickness grade, quotient by the restriction (in the dual
orientation); for the shift s and prime p, descend the radix to
a bundle arrow on that grade. `Rule` says this is sharp (including
exact loss) with SP bounds; proved in `Rule`. For P1.fixed:slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth

open OrdFrame Mixed Digit
open scoped Ac

/-! ## Thickness grades and sharp depth: statements -/

section

/-- Ages low and high on a single band. `A` uses the inverted labels as on Outboard. -/
structure Coat (K : GField) where
  L : ℝ
  band : FBand L
  A : Set K.G
  low : ℝ
  high : ℝ
  nn : 0 ≤ low
  le : low ≤ high

namespace Coat
variable {K : GField} (σ : Coat K)

def piece (h : ℝ) : Piece K :=
  ⟨.colored σ.band.lo σ.band.hi σ.A h, Profile.step_bar ..⟩

abbrev thick := σ.piece σ.high
abbrev thin := σ.piece σ.low
def age : ℝ := σ.high - σ.low
def lower (p : Nat.Primes) (s : ℝ) : ℝ := max (s - σ.age * logP p) 0 * σ.band.lower
def upper (p : Nat.Primes) (s : ℝ) : ℝ := (s + σ.age * logP p) * σ.band.upper

def loss (ρ s : ℝ) : ℝ := ρ * σ.A.ncard * s * (σ.age * σ.band.moment)
end Coat

/-- Two slots at one width with admissible chart offsets. -/
structure Pairing {K : GField} (σ : Coat K) where
  thick : Chart K
  thin : Chart K
  thick_eq : thick.p = σ.thick
  thin_eq : thin.p = σ.thin
  width : thin.w = thick.w
  drop : thick.a ≤ thin.a

/-- Moving between widths, allowing offset drops, by radix with prime
specified separately. (Dual direction throughout.) -/
structure Step {K : GField} {σ : Coat K} (g g' : Pairing σ) (s : ℝ) : Prop where
  nn : 0 ≤ s
  width : g.thick.w = g'.thick.w + s
  thick : g'.thick.a ≤ g.thick.a
  thin : g'.thin.a ≤ g.thin.a

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
    {σ : Coat (T.K n)} {g g' : Pairing σ} {p : Nat.Primes} {s : ℝ}

local notation "K" => T.K n

/-- Actual grade bundle. Dual quotient by restriction, with lifting of
representatives as supplied by LooseQuo (existence below). -/
structure Layer (g : Pairing σ) where
  obj : y.L.C
  q : Mor (y.slot g.thick) obj
  strict : y.L.Strict q
  epic : (y.L.gen.map q).Epic
  ker : (y.L.gen.map q).ker = (y.L.gen.map (y.shuttle g.thin g.thick 0)).range
  desc {X : y.L.C} (f : Mor (y.slot g.thick) X) :
    (y.L.gen.map q).ker ≤ (y.L.gen.map f).ker → ∃ k, q ≫ₐ k = f

/-- Descent square saying this arrow is the induced grade radix (in particular
on windows, since generic equality implies window equality). -/
def Descends {y : Yoke o T n} (l : Layer y g) (l' : Layer y g')
    (p : Nat.Primes) (s : ℝ) (f : Mor l.obj l'.obj) : Prop :=
  y.L.gen.map (l.q ≫ₐ f) =
    y.L.gen.map (y.shuttle g.thick g'.thick (Finsupp.single p s) ≫ₐ l'.q)

/-- SP sharpness on the arrow with indicated depths, and exact loss.
We specify reduced kernel length at **each** v over p; hence also their
weighted sum. In primal orientation this is cokernel length (equivalently
kernel length since source and target lengths agree). -/
structure Sharp (σ : Coat K) (p : Nat.Primes) (s : ℝ)
    {X Y : y.L.C} (f : Mor X Y) : Prop where
  iso : (y.L.gen.map f).IsIso
  ordered : 0 ≤ σ.lower p s ∧ σ.lower p s ≤ σ.upper p s
  loss : y.L.deg Y - y.L.deg X = σ.loss y.m.ρ s
  zero (v : FinPlace K) (hv : v.p = p) (a b : ℝ) (h : a ≤ b)
    (short : b - a ≤ σ.lower p s) : (y.L.winAt v a b).map f = 0
  exact (v : FinPlace K) (hv : v.p = p) (a b : ℝ) (long : σ.upper p s ≤ b - a) :
    rk (((y.L.winAt v a b).map f).ker) = y.L.deg Y - y.L.deg X
  away (v : FinPlace K) (hv : v.p ≠ p) (a b : ℝ) (h : a ≤ b) :
    ((y.L.winAt v a b).map f).IsIso

/-- Rule 5 at this first stage, including on all thickness grades:
any one-band thickness step, any admissible charts, any layer representatives
and induced arrow. (Their existence and direct whole-slot specialization
separately.) -/
def Rule : Prop :=
  ∀ (σ : Coat K) (p : Nat.Primes), σ.band.len ≤ logP p →
    ∀ (s : ℝ) (g g' : Pairing σ), Step g g' s →
      ∀ (l : Layer y g) (l' : Layer y g') (f), Descends l l' p s f → Sharp y σ p s f

end

/-! ## Thickness parameters and pairing availability -/

section

variable {K : GField} {σ : Coat K}

namespace Coat
variable (σ)

lemma age_nonneg : 0 ≤ σ.age := sub_nonneg.mpr σ.le

lemma ordered (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ σ.lower p s ∧ σ.lower p s ≤ σ.upper p s := by
  have h := mul_nonneg σ.age_nonneg (logP_pos p).le
  have u := add_nonneg hs h
  constructor
  · exact mul_nonneg (le_max_right _ _) σ.band.lower_pos.le
  · exact mul_le_mul (max_le (by linarith) u) σ.band.lower_lt_upper.le σ.band.lower_pos.le u

lemma sub : σ.thin.f ≤ σ.thick.f := by
  intro z
  simp only [thin, thick, piece, Profile.colored, Profile.coe_bar, Set.indicator]
  split
  · exact max_le_max_right _ σ.le
  · exact le_rfl

lemma piece_zero : (σ.piece 0).f = 0 := by
  ext z
  simp [piece, Profile.colored, Profile.coe_bar]

lemma mass {t : ℝ} (ht : 0 ≤ t) : (σ.piece t).f.mass =
    σ.band.len * (σ.A.ncard / Nat.card K.G) * t := by
  rw [piece, Profile.mass_colored, max_eq_left ht, ← FBand.len, max_eq_left σ.band.len_pos.le]

lemma slope {o : OrdFrame} (m : o.Axes) {t : ℝ} (ht : 0 ≤ t) :
    m.r K * (σ.piece t).f.moment = m.ρ * σ.A.ncard * (t * σ.band.moment) := by
  obtain rfl | h := ht.eq_or_lt
  · rw [σ.piece_zero, Profile.moment_zero]; ring
  exact Machine.faceValue_slope m ⟨σ.band, t, h⟩ σ.A

lemma narrow (p : Nat.Primes) (h : σ.band.len ≤ 0.54) :
    σ.band.len ≤ logP p :=
  h.trans (tapeBandwidth_lt_logPrime p).le

/-- Whole slot: thinner age zero. -/
def whole {L : ℝ} (B : Box L) (A : Set K.G) : Coat K :=
  ⟨L, B.band, A, 0, B.age, le_rfl, B.pos.le⟩

/-- Pairing at the same offset exists given the thicker slot chart. -/
def pair (c : Chart K) (hc : c.p.f = σ.thick.f) : Pairing σ where
  thick := c
  thin := { c with
    p := σ.thin
    fits := (Profile.mass_le_mass σ.sub).trans_lt (hc ▸ c.fits) }
  thick_eq := by
    suffices ∀ a b : Piece K, a.f = b.f → a = b from this _ _ hc
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h; rfl
  thin_eq := rfl
  width := rfl
  drop := le_rfl

end Coat

lemma Pairing.restrict (g : Pairing σ) : Move g.thin g.thick 0 :=
  ⟨.zero g.width.ge, by rw [g.thin_eq, g.thick_eq]; exact σ.sub, g.drop⟩

variable {g g' : Pairing σ} {s : ℝ}

lemma Step.fat (h : Step g g' s) (p : Nat.Primes) :
    Move g.thick g'.thick (Finsupp.single p s) where
  nn := Finsupp.single_nonneg.mpr h.nn
  le := by simp [h.width]
  sub := by rw [g.thick_eq, g'.thick_eq]
  decrease := h.thick

lemma Step.slim (h : Step g g' s) (p : Nat.Primes) :
    Move g.thin g'.thin (Finsupp.single p s) where
  nn := Finsupp.single_nonneg.mpr h.nn
  le := by simp [g.width, g'.width, h.width]
  sub := by rw [g.thin_eq, g'.thin_eq]
  decrease := h.thin

end

/-! ## Grade quotient and descended radix -/

section

variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
    {σ : Coat (T.K n)} {g g' : Pairing σ} {p : Nat.Primes} {s : ℝ}

local notation "K" => T.K n

abbrev Pairing.incl (g : Pairing σ) (y : Yoke o T n) :=
  y.shuttle g.thin g.thick 0

lemma Pairing.snug (g : Pairing σ) (y : Yoke o T n) : y.L.Snug (g.incl y) :=
  y.shuttle_snug g.restrict g.width

theorem layer_exists (g : Pairing σ) : Nonempty (Layer y g) := by
  obtain ⟨X, q, u, v, w, h⟩ := (y.M.ar n).loose_quot .all _ _
    (y.L.d_range_ne_bot (g.incl y)) (by simp)
  exact ⟨⟨X, q, u, v, w, w.symm ▸ h⟩⟩

variable {y}
namespace Layer
variable (l : Layer y g)

lemma win_epic (v : FinPlace K) (a b : ℝ) : ((y.L.winAt v a b).map l.q).Epic :=
  l.strict.epic l.epic v a b

lemma win_ker (v : FinPlace K) (a b : ℝ) :
    ((y.L.winAt v a b).map l.q).ker =
      ((y.L.winAt v a b).map (g.incl y)).range := by
  rw [← l.strict.sp_ker, l.ker, ← (g.snug y).strict.sp_range]

lemma span : y.L.spanLen l.obj = y.L.spanLen (y.slot g.thick) - y.L.spanLen (y.slot g.thin) := by
  have h := (len _).ker_add_rk (y.L.gen.map l.q)
  rw [l.ker, ← Length.rk, Length.rk_monic _ (g.snug y).monic, Length.rk_epic _ l.epic] at h
  exact eq_sub_iff_add_eq'.mpr h

lemma span_eq (l' : Layer y g') : y.L.spanLen l.obj = y.L.spanLen l'.obj := by
  rw [l.span, l'.span, y.span_slot (g.thick_eq.trans g'.thick_eq.symm),
    y.span_slot (g.thin_eq.trans g'.thin_eq.symm)]

lemma size : y.L.spanLen l.obj = y.m.ρ * σ.A.ncard * (σ.age * σ.band.len) := by
  rw [l.span, y.slot_size, y.slot_size, g.thick_eq, g.thin_eq, σ.mass σ.nn,
    σ.mass (σ.nn.trans σ.le), Axes.r, ← (show Nat.card (T.K n).G = Module.finrank ℚ (T.K n)
      from (T.K n).card_G), Coat.age]
  field_simp

lemma deg : y.L.deg l.obj = y.L.deg (y.slot g.thick) - y.L.deg (y.slot g.thin) := by
  have h := l.strict
  rw [AR.Strict, l.epic.range, l.ker, (g.snug y).range,
    ← y.L.coe_deg, ← y.L.coe_deg, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
  exact eq_sub_iff_add_eq.mpr h

end Layer

lemma Step.square (h : Step g g' s) (p : Nat.Primes) (y : Yoke o T n) :
    y.L.gen.map (g.incl y ≫ₐ y.shuttle g.thick g'.thick (Finsupp.single p s)) =
      y.L.gen.map (y.shuttle g.thin g'.thin (Finsupp.single p s) ≫ₐ g'.incl y) := by
  rw [y.shuttle_comp g.restrict (h.fat p), y.shuttle_comp (h.slim p) g'.restrict,
    zero_add, add_zero]

theorem Step.descends (h : Step g g' s) (p : Nat.Primes)
    (l : Layer y g) (l' : Layer y g') :
    ∃ f, Descends l l' p s f := by
  have hz : y.L.gen.map (g'.incl y) ≫ₐ y.L.gen.map l'.q = 0 :=
    Mor.range_le_ker_iff.mp l'.ker.ge
  let r := y.shuttle g.thick g'.thick (Finsupp.single p s)
  have : (y.L.gen.map l.q).ker ≤ (y.L.gen.map (r ≫ₐ l'.q)).ker := by
    rw [l.ker, Mor.range_le_ker_iff, AF.map_seq, ← Mor.seq_assoc, ← AF.map_seq,
      h.square p y, AF.map_seq, Mor.seq_assoc, hz, Mor.seq_zero]
  obtain ⟨f, hf⟩ := l.desc _ this
  exact ⟨f, congrArg y.L.gen.map hf⟩

namespace Descends
variable {l : Layer y g} {l' : Layer y g'} {f : Mor l.obj l'.obj}

lemma unique (d : Descends l l' p s f) {f'} (d' : Descends l l' p s f') :
    y.L.gen.map f = y.L.gen.map f' := by
  apply l.epic.cancel.mp
  rw [← AF.map_seq, ← AF.map_seq, d, d']

lemma win (d : Descends l l' p s f) (v : FinPlace K) (a b : ℝ) :
    let F := y.L.winAt v a b
    F.map l.q ≫ₐ F.map f =
      F.map (y.shuttle g.thick g'.thick (Finsupp.single p s)) ≫ₐ F.map l'.q := by
  dsimp only
  rw [← AF.map_seq, ← AF.map_seq]
  exact y.L.winAt_map_congr v d a b

lemma iso (d : Descends l l' p s f) (h : Step g g' s) :
    (y.L.gen.map f).IsIso := by
  apply AR.iso_span_epic (l.span_eq l')
  apply Mor.Epic.of_seq (f := y.L.gen.map l.q)
  rw [← AF.map_seq, d, AF.map_seq]
  exact (y.shuttle_iso (h.fat p) (g.thick_eq.trans g'.thick_eq.symm)).epic.seq l'.epic

lemma away (d : Descends l l' p s f) (h : Step g g' s) (v : FinPlace K)
    (hv : v.p ≠ p) (a b : ℝ) (hab : a ≤ b) : ((y.L.winAt v a b).map f).IsIso := by
  apply AR.iso_span_epic (y.L.span_eq_win (l.span_eq l') v a b)
  apply Mor.Epic.of_seq (f := (y.L.winAt v a b).map l.q)
  rw [d.win v a b]
  exact (y.shuttle_win_iso (h.fat p) (g.thick_eq.trans g'.thick_eq.symm)
    v (by simp [hv]) hab).epic.seq (l'.win_epic v a b)

end Descends

lemma charge (y : Yoke o T n) {c d : Chart (T.K n)} (e : c.p = d.p)
    (w : c.w = d.w + s) :
    y.L.deg (y.slot d) - y.L.deg (y.slot c) = y.m.r K * c.p.f.moment * s := by
  calc
    _ = Machine.faceValue y.m c.p.f c.w - Machine.faceValue y.m d.p.f d.w := by
      rw [← y.slot_price, ← y.slot_price]
      ring
    _ = _ := by rw [e, Machine.faceValue_sub, w]; ring

lemma Step.loss (h : Step g g' s) (l : Layer y g) (l' : Layer y g') :
    y.L.deg l'.obj - y.L.deg l.obj = σ.loss y.m.ρ s := by
  have w : g.thin.w = g'.thin.w + s := by rw [g.width, g'.width, h.width]
  rw [l.deg, l'.deg, sub_sub_sub_comm, charge y (g.thick_eq.trans g'.thick_eq.symm) h.width,
    charge y (g.thin_eq.trans g'.thin_eq.symm) w, g.thick_eq, g.thin_eq, σ.slope y.m σ.nn,
    σ.slope y.m (σ.nn.trans σ.le), Coat.loss, Coat.age]
  ring

lemma Sharp.weighted {X Y : y.L.C} {f : Mor X Y} (h : Sharp y σ p s f)
    (a b : ℝ) (long : σ.upper p s ≤ b - a) :
    ∑ v ∈ FinPlace.placesOver K p, v.toPlace.weight * rk (((y.L.winAt v a b).map f).ker) =
      y.L.deg Y - y.L.deg X := by
  calc
    _ = ∑ v ∈ FinPlace.placesOver K p, v.toPlace.weight * (y.L.deg Y - y.L.deg X) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [h.exact v ((v.mem_placesOver _).mp hv) a b long]
    _ = _ := by rw [← Finset.sum_mul, FinPlace.sum_weight_placesOver, one_mul]

def Layer.whole (g : Pairing σ) (y : Yoke o T n) (h : σ.low = 0) : Layer y g where
  obj := y.slot g.thick
  q := aid _
  strict := (y.L.snug_of_iso (by rw [AF.map_aid]; exact .aid _) rfl).strict
  epic := by rw [AF.map_aid]; exact (Mor.IsIso.aid _).epic
  ker := by
    rw [AF.map_aid, (Mor.IsIso.aid _).monic.ker]
    symm
    apply (len_faithful _).sb_eq_zero.mp
    rw [← Length.rk, Length.rk_monic _ (g.snug y).monic]
    change y.L.spanLen _ = _
    rw [y.slot_size, g.thin_eq, Coat.thin, h, σ.piece_zero, Profile.mass_zero, mul_zero]
  desc f _ := ⟨f, Mor.aid_seq f⟩

theorem Rule.slot (r : Rule y) (σ : Coat K) (zero : σ.low = 0) (p : Nat.Primes)
    (len : σ.band.len ≤ logP p) (c d : Chart K)
    (hc : c.p.f = σ.thick.f) (hd : d.p.f = σ.thick.f)
    (hs : 0 ≤ s) (w : c.w = d.w + s) (drop : d.a ≤ c.a) :
    Sharp y σ p s (y.shuttle c d (Finsupp.single p s)) := by
  apply r σ p len s (σ.pair c hc) (σ.pair d hd) ⟨hs, w, drop, drop⟩
    (.whole _ y zero) (.whole _ y zero)
  let f := y.shuttle c d (Finsupp.single p s)
  change y.L.gen.map (aid _ ≫ₐ f) = y.L.gen.map (f ≫ₐ aid _)
  rw [Mor.aid_seq, Mor.seq_aid]

theorem Rule.box (r : Rule y) {L : ℝ} (B : Box L) (short : B.band.len ≤ 0.54)
    (A : Set (T.K n).G) (c d : Chart K)
    (hc : c.p.f = B.colored A) (hd : d.p.f = B.colored A)
    (p : Nat.Primes) (hs : 0 ≤ s) (w : c.w = d.w + s) (drop : d.a ≤ c.a) :
    Sharp y (.whole B A) p s (y.shuttle c d (Finsupp.single p s)) :=
  r.slot _ rfl p ((Coat.whole B A).narrow p short) c d hc hd hs w drop

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Depth
