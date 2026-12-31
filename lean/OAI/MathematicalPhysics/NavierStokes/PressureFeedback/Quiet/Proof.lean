module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Statement
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Stencil
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Perform
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Play.Pulse
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Rotate
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Descend
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

section
/-!
## Preparing one upgrade

Package averaging for use on a word's raw leading term, with positive
weights realized by explicit durations. And some routine certification
of intermediate words.
-/

variable [Scale]
open scoped Hyper

/-- Rotation stencil with weights `δᵢⁿ`. We separate off the identity
sample at `m` (for it, record duration only; tag unused). Also supply
the "half" duration `shrink` for the opening trick. -/
structure Wheel (n : ℕ) (q : ℝ) where
  m : Hyper ℕ
  many : 0 < m
  count : Cost q m.up
  tag : Hyper (ℕ → Token)
  δ : Hyper (ℕ → Beat)
  speed ⦃i⦄ : i ≤ m → Speed q (δ i)
  zero ⦃b f⦄ : Windless b f → ∀ ⦃x⦄, x ∈ b.safe →
    Tally m (fun i => dur (δ i) ^ n • Tag.pullback (tag i) f x) (-(dur (δ m) ^ n • f x))
  shrink : Tempo
  slow : Speed 1 shrink
  half : dur shrink ^ n = 1 / 2

variable {n : ℕ} {q : ℝ} {b : Room} {D : Deck b} {w : Word}

private lemma root_cost {x : Hyper ℝ} (hn : 0 < n) (hq : 1 ≤ q) (hx : 0 < x)
    (h : Cost q (x ^ n)) : Cost q x := by
  rcases le_total x 1 with k | k
  · exact (Cost.one.mono hq).of_le hx.le k
  exact h.of_le hx.le (le_self_pow₀ k hn.ne')

private def root (n : ℕ) (x : ℝ) : Beat :=
  if h : 0 < x then ⟨x ^ (n : ℝ)⁻¹, Real.rpow_pos_of_pos h _⟩ else 1

private lemma rooting {x : Hyper ℝ} {a : 𝓡} {δ : Tempo}
    (hn : 0 < n) (hq : 1 ≤ q) (ha : Solid q⁻¹ a) (hu : ‖a‖ ≤ 1)
    (hx : x.ProjectsTo a) (e : δ = ⌜root n (↧x)⌝) :
    Speed q δ ∧ dur δ ^ n = a := by
  have hp : 0 < x := Hyper.slow_zero.moderate.represents.lt hx (by simpa using ha.pos)
  have k : len δ ^ n = x := by
    rw [e]
    transfer i [hp]
    rw [root, dite_eq_left hp]; exact Real.rpow_inv_natCast_pow hp.le hn.ne'
  rw [← k] at hx
  have cv : Cost q (len δ) :=
    root_cost hn hq (len_pos _) ⟨hx.moderate, by rw [hx.col]; exact hu.trans hq⟩
  refine ⟨⟨cv, root_cost hn hq (inv_pos.mpr (len_pos δ)) ?_⟩,
    (cv.mod.represents.pow n).col.symm.trans hx.col⟩
  rw [inv_pow]
  have r := hx.inv ha.pos.ne'
  refine ⟨r.moderate, ?_⟩
  rw [r.col, norm_inv]
  exact inv_le_of_inv_le₀ (zero_lt_one.trans_le hq) ha.le

private lemma half_exists (hn : 0 < n) : ∃ δ, Speed 1 δ ∧ dur δ ^ n = 1 / 2 := by
  obtain ⟨x, hx⟩ := Hyper.exists_projectsTo (1 / 2 : 𝓡)
  have e : ‖(1 / 2 : 𝓡)‖ = 1 := by rw [norm_div, norm_one, norm_ofNat_col, div_one]
  have h : Solid (1 : ℝ)⁻¹ (1 / 2) := ⟨one_half_pos, by rw [e, inv_one]⟩
  exact ⟨_, rooting hn le_rfl h e.le hx rfl⟩

private lemma durations (p : Fan q⁻¹) (hn : 0 < n) (hq : 1 ≤ q) :
    ∃ δ : Hyper (ℕ → Beat), ∀ i < p.m,
      Speed q (δ i) ∧ dur (δ i) ^ n = p.weight i := by
  obtain ⟨F, h⟩ := p.ni_weight
  let δ := Hyper.mk (fun j => root n ∘ F j)
  refine ⟨δ, fun i hi =>
    rooting hn hq (p.low hi) (p.high hi) (Hyper.projectsTo_mk.mpr (h hi i.mk_seq)) ?_⟩
  transfer j; rfl

private lemma home {r : ℝ} (p : Fan r) (f x) : (p.tag p.n).pullback f x = f x := by
  rw [Tag.pullback, p.home]
  simpa only [p.home] using (p.tag p.n).left (f x)

lemma Wheel.exists_exp (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    Nonempty (Wheel n (Real.exp s)) := by
  let q := Real.exp s
  have hq : 1 ≤ q := (Real.one_lt_exp_iff.mpr hs).le
  obtain ⟨p⟩ : Nonempty (Fan q⁻¹) := by simpa [q, Real.exp_neg] using Fan.nonempty hs
  obtain ⟨t, ht⟩ := NearlyInternalOn.hyper_extension p.ni_tag
  obtain ⟨δ, hd⟩ := durations p hn hq
  obtain ⟨z, hz, e⟩ := half_exists hn
  have h : p.n < p.m := p.length.symm ▸ lt_add_one _
  refine ⟨{
    m := p.n
    many := ?_
    count := ?_
    tag := t
    δ := δ
    speed := fun i hi => (hd i (hi.trans_lt h)).1
    zero := ?_
    shrink := z
    slow := hz
    half := e
  }⟩
  · have z := p.many
    rw [p.length] at z
    transfer i [z]; omega
  · have cm : Cost q p.m.up := ⟨p.size.moderate, by
      change ‖p.m.colNat‖ ≤ _
      simpa using (inv_mul_le_iff₀ (zero_lt_one.trans_le hq)).mp p.count⟩
    exact cm.of_le (Hyper.up_nonneg _) (Hyper.up_le.mpr h.le)
  intro b f hf x hx
  have k := p.zero hf hx
  rw [p.length] at k
  have z := k.pop
  rw [zero_sub, Stencil.term, home] at z
  rw [(hd _ h).2]
  exact z.congr fun i hi => by rw [Stencil.term, (hd _ (hi.trans h)).2, ht (mem_univ i)]

def Wheel.weight (c : Wheel n q) (i) := dur (c.δ i) ^ n

lemma Wheel.cancel (c : Wheel n q) (r : Register D n) (hg : Graded D n w)
    {x} (hx : x ∈ b.safe) :
    Tally c.m (fun i => c.weight i • Tag.pullback (c.tag i) (r.raw w) x)
      (-(c.weight c.m • r.raw w x)) := by
  have z := (c.zero (hg.grade.windless r.v) hx).smul (elapsed w ^ n)
  rw [smul_neg, smul_comm] at z
  exact z.congr fun i _ => by rw [smul_comm, Tag.pullback, Tag.pullback, Register.raw, map_smul]; rfl

/-! ### Layer and cost accounting -/

/-- A uniform replacement of all letters by words. Grade `n`,
reduced-length ceiling `height`, time-and-count budget `p`, same free
endpoints as the letters, all words of the same time shape. -/
structure Layer (D : Deck b) (n : ℕ) (p : ℝ) where
  B : Batch
  height : ℕ
  price (a) : Price (.std height) p (B a)
  uniform (a c) : shape (B a) = shape (B c)
  endpt (a) : walk (B a) = tick a
  graded (a) : Graded D n (B a)

/-- Context of a single upgrade from grade `n`. From a layer at
budget `p`, use a wheel at budget `q`; aim for budget `p * q^5`. -/
structure Round (D : Deck b) (n : ℕ) (p q : ℝ) extends Layer D n p where
  c : Wheel n q
  cap : p * q ^ 5 ≤ D.cap

namespace Round

variable {p : ℝ} (s : Round D n p q)

/-- Bookkeeping: the syntax in the upgrade construction will yield
intermediate words at cost levels `k ≤ 5`. Each level adds 1
to the reduced-length ceiling and multiplies the budget by `q`;
we charge a level per stretching, chaining loops or closing an excursion.
We also keep the free endpoint and factorization through the current
layer. Thus a certificate at level ≤5 implies admissibility and
grade `n` (by inheritance). -/
structure Cert (k : ℕ) (w : Word) (dest : Stop) : Prop where
  price : Price (.std (s.height + k)) (p * q ^ k) w
  walk : walk w = dest
  blocks : Blocks s.B w

include s

lemma big : 1 ≤ q := s.c.count.big s.c.many

lemma low : 1 ≤ p := (s.price (guest 0)).big

lemma pos : 0 < n := (s.graded (guest 0)).grade.pos

lemma atom (a) : s.Cert 0 (s.B a) (tick a) :=
  ⟨by simpa using s.price a, s.endpt a, .single ..⟩

lemma mirror (a) : s.Cert 0 (s.B (rev a)) (tick a)⁻¹ := tick_rev a ▸ s.atom (rev a)

lemma step_mono {k j : ℕ} (h : k ≤ j) : p * q ^ k ≤ p * q ^ j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.big h) (zero_le_one.trans s.low)

namespace Cert

variable {s} {k j : ℕ} {z : Stop} {u v : Word}

lemma up (h : s.Cert k w z) (l : k ≤ j) : s.Cert j w z :=
  ⟨h.price.mono (by transfer i; omega) (s.step_mono l), h.walk, h.blocks⟩

lemma loop (h : s.Cert k u 1) (g : s.Cert k v z) : s.Cert k (u ++ v) z :=
  ⟨h.price.loop g.price h.walk, by rw [walk_append, h.walk, g.walk, one_mul],
    h.blocks.append g.blocks⟩

lemma close {a} (h : s.Cert k u (tick a)) (g : s.Cert k v (tick a)⁻¹) :
    s.Cert (k + 1) (u ++ v) 1 := by
  have hp := h.price.excursion g.price (by rw [h.walk, rank_tick])
  exact ⟨hp.mono (by transfer i; omega) (s.step_mono (Nat.le_succ _)),
    by rw [walk_append, h.walk, g.walk, mul_inv_cancel], h.blocks.append g.blocks⟩

lemma stretch {δ} (h : s.Cert k w z) (g : Speed q δ) : s.Cert (k + 1) (stretch δ w) z := by
  refine ⟨?_, by rw [walk_stretch, h.walk], h.blocks.stretch _⟩
  rw [pow_succ, ← mul_assoc]
  exact (h.price.stretch g).mono (by transfer i; omega) le_rfl

lemma chain {f : BatchN} (h : ∀ i < s.c.m, s.Cert k (f i) 1) :
    s.Cert (k + 1) (chain s.c.m f) 1 := by
  have hl i hi := (h i hi).walk
  refine ⟨?_, walk_chain hl, .chain fun i hi => (h i hi).blocks⟩
  rw [pow_succ, ← mul_assoc]
  exact (Price.chain s.c.many s.c.count (fun i hi => (h i hi).price) hl).mono
    (by transfer i; omega) le_rfl

lemma ok (h : s.Cert k w z) (hk : k ≤ 5 := by decide) : Admits D w :=
  h.price.mono (D.high _) ((s.step_mono hk).trans s.cap)

lemma grade [Play.Laws] (h : s.Cert k w z) (hk : k ≤ 5 := by decide) : Graded D n w :=
  h.blocks.inherits (h.ok hk) s.pos s.graded

end Cert

end Round

end

section
/-!
## The upgrade

Paper III RX.u. Improve cancellation from grade n to n+1.

A closed word: tour through the rotations (each nonhome sample of
the stencil) then finish at home with the desired letter and its
reverse. Can *open* this at home to finish at the desired letter,
without changing the raw leading term.

During the opened tour, insert the closed word at each visited
rotation. Scale the time of each copy (including the opened copy at
home) for the desired weighting. Thus the result has the desired
endpoint and its raw leading term is precisely the rotation average
of that of the closed word. By incompressibility: zero.
-/

variable [Scale]
open scoped Hyper

namespace Round

variable {b : Room} {D : Deck b} {n : ℕ} {p q : ℝ} (s : Round D n p q)

/-! ### The words -/

def couple (a) := s.B a ++ s.B (rev a)
def tiny (a) := stretch s.c.shrink (s.B a)
def duo (a) := s.tiny a ++ s.B (rev a)

/-- Same raw leading term as `couple`: two forward calls at scale
`2^(-1/n)` (in time), each contributing half. -/
def trio (a) := s.duo a ++ s.tiny a

def rotate (i) := turn (s.c.tag i)

lemma visits_ex : ∃ f : BatchN, ∀ i, f i = s.couple (s.rotate i) := by
  transfer i
  exact ⟨_, fun _ => rfl⟩

def visits := s.visits_ex.choose
lemma visit (i) : s.visits i = s.couple (s.rotate i) := s.visits_ex.choose_spec _

/-- Go to each orientation and return (except the final, home
orientation). -/
def tour := chain s.c.m s.visits

/-- The closed word C. If we ended with `trio` instead, this
would be the open word O. -/
def closed (a) := s.tour ++ s.couple a

def gift (a i) := stretch (s.c.δ i) (s.closed a)
def outward (i) := stretch (s.c.δ s.c.m) (s.B (s.rotate i))
def inward (i) := stretch (s.c.δ s.c.m) (s.B (rev (s.rotate i)))
def laden (a i) := s.gift a i ++ s.inward i
/-- Leg in the output word: this part of the tour scaled by
`δₘ`, with C at scale `δᵢ` inserted at the visited orientation. -/
def leg (a i) := s.outward i ++ s.laden a i

lemma legs_ex :
    ∃ f : Hyper (Letter → ℕ → Score), ∀ a i, f a i = s.leg a i := by
  transfer i
  exact ⟨_, fun _ _ => rfl⟩

def legs := s.legs_ex.choose
lemma legs_eq (a i) : s.legs a i = s.leg a i := s.legs_ex.choose_spec ..

def trail (a) := chain s.c.m (s.legs a)

def resolve (a) := stretch (s.c.δ s.c.m) (s.trio a)

/-- O at scale `δₘ`, with insertions. Aim for its raw leading term
to be the stencil average of that of C, hence zero. -/
def output (a) := s.trail a ++ s.resolve a

lemma internal_output : ∃ B : Batch, ∀ a, B a = s.output a := by
  transfer i
  exact ⟨_, fun _ => rfl⟩

lemma shape_closed (a d) : shape (s.closed a) = shape (s.closed d) := by
  simp only [closed, couple, shape_append]
  rw [s.uniform a d, s.uniform (rev a) (rev d)]

lemma shape_out (a d) : shape (s.output a) = shape (s.output d) := by
  have ht : shape (s.trail a) = shape (s.trail d) := by
    refine shape_chain fun i _ => ?_
    simp only [s.legs_eq, leg, laden, gift, shape_append]
    rw [shape_stretch (s.shape_closed a d)]
  have he : shape (s.trio a) = shape (s.trio d) := by
    simp only [trio, duo, tiny, shape_append]
    rw [shape_stretch (s.uniform a d), s.uniform (rev a) (rev d)]
  simp only [output, resolve, shape_append]
  rw [ht, shape_stretch he]

/-! ### Certification -/

variable (a : Symbol) {i : Hyper ℕ}

lemma c_couple : s.Cert 1 (s.couple a) 1 :=
  (s.atom a).close (s.mirror a)

lemma c_tiny : s.Cert 1 (s.tiny a) (tick a) :=
  (s.atom a).stretch (s.c.slow.mono s.big)

lemma c_duo : s.Cert 2 (s.duo a) 1 :=
  (s.c_tiny a).close ((s.mirror a).up (by decide))

lemma c_trio : s.Cert 2 (s.trio a) (tick a) :=
  (s.c_duo a).loop ((s.c_tiny a).up (by decide))

lemma c_visit (i) : s.Cert 1 (s.visits i) 1 := by rw [s.visit]; exact s.c_couple _

lemma c_tour : s.Cert 2 s.tour 1 := Cert.chain fun i _ => s.c_visit i

lemma c_closed : s.Cert 2 (s.closed a) 1 := s.c_tour.loop ((s.c_couple a).up (by decide))

lemma c_gift (hi : i < s.c.m) : s.Cert 3 (s.gift a i) 1 :=
  (s.c_closed a).stretch (s.c.speed hi.le)

lemma c_outward (i) : s.Cert 1 (s.outward i) (tick (s.rotate i)) :=
  (s.atom _).stretch (s.c.speed le_rfl)

lemma c_inward (i) : s.Cert 1 (s.inward i) (tick (s.rotate i))⁻¹ :=
  (s.mirror _).stretch (s.c.speed le_rfl)

lemma c_laden (hi : i < s.c.m) : s.Cert 3 (s.laden a i) (tick (s.rotate i))⁻¹ :=
  (s.c_gift a hi).loop ((s.c_inward i).up (by decide))

lemma c_leg (hi : i < s.c.m) : s.Cert 4 (s.leg a i) 1 :=
  ((s.c_outward i).up (j := 3) (by decide)).close (s.c_laden a hi)

lemma c_legs (hi : i < s.c.m) : s.Cert 4 (s.legs a i) 1 := by
  rw [s.legs_eq]; exact s.c_leg a hi

lemma c_trail : s.Cert 5 (s.trail a) 1 := Cert.chain fun _ => s.c_legs a

lemma c_resolve : s.Cert 3 (s.resolve a) (tick a) :=
  (s.c_trio a).stretch (s.c.speed le_rfl)

lemma c_output : s.Cert 5 (s.output a) (tick a) :=
  (s.c_trail a).loop ((s.c_resolve a).up (by decide))

/-! ### Raw calculation -/

variable [Play.Laws] (r : Register D n) {x : AsymptoticVector3} (hx : x ∈ b.safe)
include hx

lemma couple_raw :
    r.raw (s.couple a) x =
      r.raw (s.B a) x + D.star (tick a) (r.raw (s.B (rev a))) x := by
  rw [← s.endpt a]
  exact r.append (s.c_couple a).ok (s.graded _) (s.graded _) hx

lemma trio_raw : r.raw (s.trio a) x = r.raw (s.couple a) x := by
  have he := r.append (s.c_trio a).ok (s.c_duo a).grade (s.c_tiny a).grade hx
  have hd := r.append (s.c_duo a).ok (s.c_tiny a).grade (s.graded _) hx
  have ht := r.stretch (s.c_tiny a).ok (s.graded _) hx
  rw [← duo] at hd
  rw [← tiny] at ht
  rw [trio, he, hd, (s.c_duo a).walk, D.star_one, (s.c_tiny a).walk, ht,
      s.c.half, s.couple_raw a r hx]
  module

omit [Play.Laws] in
lemma star_rotate (i f) :
    D.star (tick (s.rotate i)) f x = Tag.pullback (s.c.tag i) f x :=
  D.star_turn _ hx f

lemma laden_raw (hi : i < s.c.m) :
    r.raw (s.laden a i) x =
      s.c.weight i • r.raw (s.closed a) x +
      s.c.weight s.c.m • r.raw (s.B (rev (s.rotate i))) x := by
  rw [laden, r.append (s.c_laden a hi).ok (s.c_gift a hi).grade (s.c_inward i).grade hx,
    (s.c_gift a hi).walk, D.star_one,
    gift, r.stretch (s.c_gift a hi).ok (s.c_closed a).grade hx,
    inward, r.stretch (s.c_inward i).ok (s.graded _) hx]
  rfl

/-- Leg contribution = original scaled tour leg, plus the
corresponding stencil term applied to C. -/
lemma legs_raw (hi : i < s.c.m) :
    r.raw (s.legs a i) x =
      s.c.weight s.c.m • r.raw (s.visits i) x +
      s.c.weight i • Tag.pullback (s.c.tag i) (r.raw (s.closed a)) x := by
  rw [s.legs_eq, leg, r.append (s.c_leg a hi).ok (s.c_outward i).grade (s.c_laden a hi).grade hx,
    (s.c_outward i).walk, s.star_rotate hx,
    outward, r.stretch (s.c_outward i).ok (s.graded _) hx,
    s.visit, s.couple_raw _ r hx, s.star_rotate hx]
  unfold Tag.pullback
  rw [s.laden_raw a r (Tag.safe _ hx) hi, map_add, map_smul, map_smul, smul_add]
  rw [← Wheel.weight]
  abel

/-- Thus for all legs together: scaled tour contribution plus
(the stencil applied to C, leaving out the final sample). -/
lemma trail_raw :
    r.raw (s.trail a) x =
      s.c.weight s.c.m • r.raw s.tour x + -(s.c.weight s.c.m • r.raw (s.closed a) x) := by
  have ht := r.chain s.c_tour.ok (fun i _ => (s.c_visit i).grade)
    (fun i _ => (s.c_visit i).walk) hx
  have hl := r.chain (s.c_trail a).ok (fun _ hi => (s.c_legs a hi).grade)
    (fun _ hi => (s.c_legs a hi).walk) hx
  have hc := s.c.cancel r (s.c_closed a).grade hx
  exact (hl.congr fun _ hi => s.legs_raw a r hx hi).unique
    ((ht.smul _).add hc)

/-- Finish with the trio, converting that tour contribution into
exactly the missing term. -/
lemma zero : r.raw (s.output a) x = 0 := by
  rw [output, r.append (s.c_output a).ok (s.c_trail a).grade (s.c_resolve a).grade hx,
    (s.c_trail a).walk, D.star_one, s.trail_raw a r hx,
    resolve, r.stretch (s.c_resolve a).ok (s.c_trio a).grade hx, s.trio_raw a r hx,
    closed, r.append (s.c_closed a).ok s.c_tour.grade (s.c_couple a).grade hx,
    s.c_tour.walk, D.star_one, smul_add, ← Wheel.weight]
  abel

omit hx

lemma improved : Graded D (n + 1) (s.output a) :=
  Graded.next (s.c_output a).grade (fun r _ hx => s.zero a r hx)

/-- One upgrade step, returning a new layer factored through this one. -/
lemma upgrade :
    ∃ t : Layer D (n + 1) (p * q ^ 5), ∀ a, Blocks s.B (t.B a) := by
  obtain ⟨f, e⟩ := s.internal_output
  exact ⟨{
    B := f
    height := s.height + 5
    price := fun a => (e a).symm ▸ (s.c_output a).price
    uniform := fun a d => by rw [e, e]; exact s.shape_out ..
    endpt := fun a => (e a).symm ▸ (s.c_output a).walk
    graded := fun a => (e a).symm ▸ s.improved a
  }, fun a => (e a).symm ▸ (s.c_output a).blocks⟩

end Round

/-! ### Iteration and saturation -/

namespace Deck

variable {b : Room} (D : Deck b)

/-- Stage `n`: a layer at grade `n+1`, with room in the budget. -/
abbrev Stage (n : ℕ) := (p : {p // p < D.cap}) × Layer D (n + 1) p

variable [Play.Laws]

lemma first : Nonempty (D.Stage 0) := by
  obtain ⟨f, e⟩ : ∃ f : Batch, ∀ a, f a = strike a := by transfer i; exact ⟨_, fun _ => rfl⟩
  exact ⟨⟨⟨1, D.cap_large⟩, {
    B := f
    height := 1
    price a := (e a).symm ▸ Price.strike a
    uniform a c := by rw [e, e]; exact shape_strike ..
    endpt a := (e a).symm ▸ walk_strike a
    graded a := by
      rw [e]
      have ok : Admits D (strike a) :=
        (Price.strike a).mono (D.high 1) D.cap_large.le
      exact ⟨ok, ok.ready.grade_one⟩
  }⟩⟩

lemma advance {n} (s : D.Stage n) :
    ∃ t : D.Stage (n + 1), ∀ a, Blocks s.2.B (t.2.B a) := by
  have cont : Continuous (fun x => s.1.val * Real.exp x ^ 5) := by fun_prop
  have k := (cont.continuousAt (x := 0)).eventually
    (gt_mem_nhds (a := D.cap) (by simpa using s.1.property))
  obtain ⟨x, c, hx⟩ := (k.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨wheel⟩ := Wheel.exists_exp (Nat.zero_lt_succ n) hx
  obtain ⟨t, h⟩ := Round.upgrade ⟨s.2, wheel, c.le⟩
  exact ⟨⟨⟨_, c⟩, t⟩, h⟩

def layers (n : ℕ) : D.Stage n := match n with
  | 0 => Classical.choice D.first
  | n + 1 => (D.advance (layers n)).choose

lemma coherent {n m} (h : n ≤ m) :
    ∀ a, Blocks (D.layers n).2.B ((D.layers m).2.B a) := by
  induction m, h using Nat.le_induction with
  | base => exact Blocks.single _
  | succ m _ ih =>
    intro a
    rw [layers.eq_2]
    exact ((D.advance (D.layers m)).choose_spec a).trans ih

/-- To achieve infinite-order cancellation we will factor through
every standard stage. This condition for stage `n` doesn't mention
the semantics directly, making the diagonal argument easy. -/
def target (n : ℕ) (B : Batch) : Prop :=
  (∀ a, Admits D (B a)) ∧ (∀ a c, shape (B a) = shape (B c)) ∧
    (∀ a, walk (B a) = tick a) ∧ (∀ a, Blocks (D.layers n).2.B (B a))

lemma closed (n : ℕ) : Hyper.Closed (D.target n) := by
  obtain ⟨c, e⟩ := Cost.iff_slow (zero_lt_one.trans D.cap_large)
  unfold target Admits
  simp only [price_iff, speed_iff, e]
  hyper_closed

lemma diagonal : ∃ B, ∀ n, D.target n B := by
  refine Hyper.diagonal D.closed (fun s => ?_)
  let st := (D.layers (s.sup id)).2
  exact ⟨st.B, fun _ hn =>
    ⟨fun a => (st.graded a).ok, st.uniform, st.endpt, D.coherent (Finset.le_sup (f := id) hn)⟩⟩

/-- A whole internally-indexed family of muted pulses. -/
theorem compile :
    ∃ Q, Quiet.Grouped Q ∧ ∀ a : Symbol, Ready b (Q a) ∧ (Q a).f 1 = (D.play a).f 1 ∧
      Muted b.R b.W b.ε b.T (Q a) := by
  obtain ⟨B, h⟩ := D.diagonal
  obtain ⟨ok, uniform, endpt, _⟩ := h 0
  refine ⟨_, grouped_perform B ok uniform, fun a =>
    ⟨(ok a).ready, by rw [(ok a).endpoint, endpt, D.gen], muted_of_grades (fun n => ?_)⟩⟩
  exact (((h n).2.2.2 a).inherits (ok a) (Nat.zero_lt_succ _) (D.layers n).2.graded).grade

end Deck

end

section
/-! ## Synthesizing the rotation letters -/

variable [Scale]

open scoped FastVector

section Target

open AsymptoticSynthesis

lemma regular {F : RepresentativeSequence (Token → Motion)} {p : Tag → Travel}
    (h : ∀ t : Tag, Projects (fun i => F i (t.seq i)) (p t)) :
    NearlyInternalOn (fun q : Tag × 𝓡 × AsymptoticVector3 => (p q.1).v q.2.1 q.2.2)
      (univ ×ˢ univ) := by
  refine ⟨fun i q => ((F i q.1).velocity q.2.1 (WithLp.toLp _ q.2.2)).ofLp, ?_⟩
  intro X x _ hx
  have r : Ev i, x.1.seq i = (X i).1 :=
    Hyper.mk_eq.mp ((Hyper.mk_seq x.1).trans (Eq.symm hx.1))
  let y : RepresentativeSequence R3 := fun i => WithLp.toLp _ (X i).2.2
  exact ((h x.1).v.represents (y := y) hx.2.1 hx.2.2).congr (r.mono fun _ h => by rw [h])

lemma rotation {R : 𝓡} (hr : 1 ≤ R) (hu : ‖R‖ ≤ 1) :
    ∃ p : Tag → Travel,
      NearlyInternalOn (fun q : Tag × 𝓡 × AsymptoticVector3 => (p q.1).v q.2.1 q.2.2) (univ ×ˢ univ) ∧
      ∀ t, Request 0 R (p t) ∧ Supported R ((p t).f 1) ∧
        ∀ x, clen x < R / 2 → (p t).f 1 x = t.pose x := by
  obtain ⟨C, _, h⟩ := Motion.rotate
  obtain ⟨r, h₀⟩ := exists_represents R
  let s i := max 1 (r i)
  have hs : Represents s R := max_eq_right hr ▸ Represents.one.max h₀
  choose F m supp bound eq using fun i (t : Token) =>
    h (show 1 ≤ s i from le_max_left ..) t.map t.det
  have g : (fun i => C * s i) ≼ scalePower 0 := by
    have g : s ≼ scalePower 0 := hs.norm_le_exp_iff.mp (by simpa)
    simpa using! (growth_const C).mul_scalePower g
  choose p hp req _ using fun t : Tag =>
    descend (G := fun i => F i (t.seq i)) (b := 0)
      g le_rfl (by simp) hs le_rfl (holds_of_all fun i => ⟨m i _, supp i _, bound i _⟩)
  refine ⟨p, regular hp, fun t => ⟨req t,
    fun _ hx => ((hp t).support hs (holds_of_all fun i => supp i _) 1 hx).1, fun x hx => ?_⟩⟩
  obtain ⟨y, hy⟩ := VRep.exists_rep x
  have hy₀ := hy.clen.lt (hs.div represents_two (by norm_num)) hx
  exact ((hp t).f.represents Represents.one hy).eq
    ((t.rep hy).congr (hy₀.mono fun i h => (eq i _ (mem_closedBall_zero_iff.mpr h.le)).symm))

end Target

/-! ### From rotations to sound pulses -/

variable {b : Room}

lemma rim_outer {x : AsymptoticVector3} (hx : 2 * b.R ≤ clen x) : b.rim x = b.R :=
  min_eq_left (le_trans (by linarith) (le_max_right ..))

lemma rotational {f g} (hm : Move f g) (hs : Supported (4 * b.R) f) {t : Tag}
    (he : ∀ x, clen x < 2 * b.R → f x = t.pose x) : Strong b f g where
  toMove := hm
  compact := hs
  rim x := by
    rcases lt_or_ge (clen x) (2 * b.R) with h | h
    · simp only [Room.rim, he _ h, t.length]
    rw [rim_outer h]
    apply rim_outer
    by_contra! k
    have h' := (t.inv.length (f x)).trans_lt k
    have e := hm.left.injective ((he _ h').trans (t.right _))
    exact h'.not_ge (e.symm ▸ h)

/-- Rotations, as generators. -/
lemma spin [Play.Laws] {T₀ h : ℝ}
    (budget : Play.Budget b.W b.ε T₀ h) :
    ∃ P : Tag → Play, Quiet.Grouped P ∧ ∀ t,
      Quiet.Sound b.W b.ε T₀ (P t) ∧ Strong b ((P t).f 1) ((P t).b 1) ∧
        EqOn ((P t).f 1) t.pose b.safe := by
  have lo : 1 ≤ 4 * b.R := by linarith [b.low]
  have hi : ‖4 * b.R‖ ≤ 1 := by rw [norm_mul, norm_ofNat_col, one_mul]; exact b.high
  obtain ⟨p, np, hp⟩ := rotation lo hi
  obtain ⟨P, f, g⟩ := Play.exists_family budget lo hi Hyper.kSet_univ
    (fun t _ => (hp t).1) np
  refine ⟨P, f, fun t => ?_⟩
  have q := g t trivial
  have e : (P t).f 1 = (p t).f 1 := (q.after (by norm_num)).f
  have k (x) (hx : clen x < 2 * b.R) : (P t).f 1 x = t.pose x := by
    rw [e]
    exact (hp t).2.2 x (by linarith)
  exact ⟨q.sound,
    rotational (Sound.move q.sound 1) (by rw [e]; exact (hp t).2.1) k,
    fun _ hx => k _ (b.small hx)⟩

/-! ### Full alphabet -/

lemma Grouped.ite {P Q : Symbol → Play} (hp : Quiet.Grouped P) (hq : Quiet.Grouped Q)
    {c : Symbol → Prop} [DecidablePred c] (hc : NearlyInternalOn c univ) :
    Quiet.Grouped (fun a => if c a then P a else Q a) := by
  apply Quiet.Grouped.iff.mpr
  rw [Quiet.Grouped.iff] at hp hq
  have ch : NearlyInternalOn (fun x : Symbol × 𝓡 => c x.1) univ :=
    hc.after NearlyInternalOn.id.fst
  have ch' : NearlyInternalOn (fun x : (Symbol × 𝓡) × AsymptoticVector3 => c x.1.1) (univ ×ˢ univ) :=
    ch.after NearlyInternalOn.id.fst
  refine ⟨ch'.split .mv ((hp.f.mono (fun _ h => h.1)).congr ?_)
    ((hq.f.mono (fun _ h => h.1)).congr ?_),
    ch'.split .mv ((hp.b.mono (fun _ h => h.1)).congr ?_)
      ((hq.b.mono (fun _ h => h.1)).congr ?_),
    ch.split .mv ((hp.cmd.mono (fun _ h => h.1)).congr ?_)
      ((hq.cmd.mono (fun _ h => h.1)).congr ?_)⟩
  all_goals intro _ h; simp only [h.2, ↓reduceIte]

def kind (a : Symbol) := ⌜(↧a).1.1⌝
def gi (a : Symbol) := ⌜(↧a).1.2.1⌝
def tag (a : Symbol) := ⌜(↧a).1.2.2⌝
def sign (a : Symbol) := ⌜(↧a).2⌝

variable [Play.Laws]

open Classical in
def signed (L : Symbol → Play) (a : Symbol) :=
  if sign a = Hyper.std true then L a else Quiet.Sound.flip (L a)

lemma signed_ok {T} {L : Symbol → Play} {a} (e : L (rev a) = L a)
    (hs : Quiet.Sound b.W b.ε T (L a) ∧ Strong b ((L a).f 1) ((L a).b 1)) :
    Quiet.Sound b.W b.ε T (signed L a) ∧
    Strong b ((signed L a).f 1) ((signed L a).b 1) ∧
    (signed L (rev a)).f 1 = (signed L a).b 1 := by
  have k : sign (rev a) = Hyper.std true ↔ sign a ≠ Hyper.std true := by
    transfer i; simp [opposite]
  obtain ⟨h, g⟩ := hs
  unfold signed
  rw [e]
  by_cases j : sign a = Hyper.std true
  · rw [ite_eq_left j, ite_eq_right (k.not.mpr (not_not.mpr j))]
    exact ⟨h, g, h.finishFlip⟩
  rw [ite_eq_right j, ite_eq_left (k.mpr j)]
  have z := Sound.strongFlip h g
  refine ⟨Sound.backward h g, z, funext fun x => z.left.injective ?_⟩
  rw [z.right, h.finishFlip, g.left]

/-- Both original pulses and arbitrary rotations (on the shelter)
can be made available in a single alphabet, at width higher than
the room budget; also their inverses. -/
lemma alphabet {T₀ h : ℝ}
    (budget : Play.Budget b.W b.ε T₀ h) (h₁ : 0 < b.T) (h₂ : b.T < T₀)
    {P : Hyper ℕ → Play} (hp : Quiet.Grouped P) (hs : ∀ i, Quiet.Sound b.W b.ε T₀ (P i))
    (hk : ∀ i, Supported b.R ((P i).f 1)) :
    ∃ s : Source b, ∀ i, s.play (guest i) = P i := by
  classical
  obtain ⟨Q, hq, g⟩ := spin budget
  -- First read as if the letter had positive sign.
  let L a := if kind a = Hyper.std true then P (gi a) else Q (tag a)
  have hf : Quiet.Grouped L := Grouped.ite (hp.via (by unfold gi; ni_hyper))
    (hq.via (by unfold tag; ni_hyper))
    (NearlyInternalOn.cut_eq (by unfold kind; ni_hyper) (.const _))
  have he a : L (rev a) = L a := by
    dsimp only [L]
    rw [show kind (rev a) = kind a from by transfer i; rfl,
      show gi (rev a) = gi a from by transfer i; rfl,
      show tag (rev a) = tag a from by transfer i; rfl]
  have m a := signed_ok (T := T₀) (b := b) (he a) (by
    dsimp only [L]
    split
    · exact ⟨hs _, (Sound.move (hs _) _).of_supported (hk _)⟩
    · exact ⟨(g _).1, (g _).2.1⟩)
  refine ⟨{
    play := signed L
    early := T₀
    pos := h₁
    margin := h₂
    family := Grouped.ite hf hf.flip (NearlyInternalOn.cut_eq (by unfold sign; ni_hyper) (.const _))
    sound a := (m a).1
    strong a := (m a).2.1
    reverse a := (m a).2.2
    rotate t := ?_
  }, ?_⟩
  · rw [signed, ite_eq_left (by transfer i; rfl)]
    dsimp only [L]
    rw [ite_eq_right (by transfer i; simp), show tag (turn t) = t by transfer i; rfl]
    exact (g t).2.2
  intro a
  change signed L _ = _
  rw [signed, ite_eq_left (by transfer i; rfl)]
  dsimp only [L]
  rw [ite_eq_left (by transfer i; rfl), show gi (guest a) = a by transfer i; rfl]

end

section
/-!
## Compiling quiet pulses: proof
-/

public theorem quietAPI [Play.API] : API where
  decorate _ {W ε T₀ h T R P} budget h₁ h₂ low high family sound compact := by
    let b : Room := ⟨W, ε, T, R, low, high⟩
    obtain ⟨src, e⟩ := alphabet (b := b) budget h₁ h₂ (Quiet.Grouped.iff.mpr family) sound compact
    obtain ⟨D, rfl⟩ := src.deck
    obtain ⟨Q, hq, g⟩ := D.compile
    refine ⟨fun i => Q (guest i), Quiet.Grouped.iff.mp (hq.via (by ni_hyper)), fun i => ?_⟩
    obtain ⟨ready, endpt, mute⟩ := g (guest i)
    exact ⟨ready.toSound, by rw [endpt, e], mute⟩

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
