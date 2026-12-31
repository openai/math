module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Score
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Drift

/-!
# Performances of words

Part of the quiet-ball lemma (Paper III RX.u). Interpret a word as
a pulse (`perform`, `ready`); specialize the leading-error calculus
of `Drift` to these pulses. Main takeaways: `Blocks.inherits` and
the composition rules for raw leading terms (`Register`).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

section
/-!
## Playing an admissible word

Concatenate calls in normalized time, with the prefix deck explaining
the configuration at every seam. Quantitative regularity via the general
`Play` collars/prefix API.
-/

variable [Scale]
open scoped Hyper

variable {b : Room} {D : Deck b} {w u : Word} {i : Hyper ℕ} {t : 𝓡}

/-- Cut time after `i` calls. -/
def mark (w : Word) (i) := elapsed (w.take i) / elapsed w

lemma mark_zero (w) : mark w 0 = 0 := by rw [mark, Hyper.take_zero, elapsed_nil, zero_div]

lemma Admits.mark_end (h : Admits D w) : mark w w.length = 1 := by
  rw [mark, Hyper.take_length, div_self h.elapsed_pos.ne']

lemma Admits.mark_step (h : Admits D w) (hi : i < w.length) :
    mark w (i + 1) = mark w i + dur (tempo (w.get i)) / elapsed w := by
  have a := h.timed.take (i + 1)
  unfold mark
  rw [Hyper.take_succ hi] at a ⊢
  rw [a.add, elapsed_call, add_div]

namespace Admits

variable (h : Admits D w)

def line : Timeline where
  n := w.length
  t := mark w
  pos := h.pos
  ni := by
    apply NearlyInternalOn.div _ (NearlyInternalOn.const _) (fun _ _ => h.elapsed_pos.ne')
    exact NearlyInternalOn.hcol (by ni_hyper) (fun i _ => (h.timed.take i).moderate)
  step i hi := by
    rw [h.mark_step hi]
    exact lt_add_of_pos_right _ (div_pos (h.timed.entry (Hyper.get_mem hi)) h.elapsed_pos)

lemma duration (hi : i < w.length) :
    h.line.dur i = dur (tempo (w.get i)) / elapsed w := by
  change mark _ _ - mark _ _ = _
  rw [h.mark_step hi]
  abel

lemma speed_fit (hi : i < w.length) :
    ‖(h.line.dur i)⁻¹‖ * b.T ≤ D.early := by
  rw [h.duration hi]; exact h.speed (Hyper.get_mem hi)

private lemma timeline_ext {A B : Timeline} (hn : A.n = B.n) (ht : A.t = B.t) : A = B := by
  cases A; cases B; congr

private lemma shape_span {u v} (e : shape u = shape v) : elapsed u = elapsed v := by
  have a : span u = span v := by
    transfer i [e]
    unfold Score.shape at e
    apply_fun List.map Beat.len at e
    rw [List.map_map, List.map_map] at e
    exact congrArg List.sum e
  exact congrArg Hyper.col a

/-- Words of the same time shape are played on exactly the same timeline.
This helps with the joint NI requirement across all final pulses. -/
lemma same_line (k : Admits D u) (e : shape w = shape u) : h.line = k.line := by
  apply timeline_ext
  · change w.length = u.length
    transfer i [e]
    simpa only [Score.shape, List.length_map] using congrArg List.length e
  change mark w = mark u
  funext j
  have a : shape (w.take j) = shape (u.take j) := by
    transfer i [e]
    rw [Score.shape, Score.shape, List.map_take, List.map_take]
    exact congrArg _ e
  rw [mark, mark, shape_span a, shape_span e]

end Admits

/-- Prefix reduced word. -/
def here (w : Word) (i) := walk (w.take i)

omit [Scale] in
lemma here_zero (w) : here w 0 = 1 := by rw [here, Hyper.take_zero]; transfer i; rfl

omit [Scale] in
lemma here_step (hi : i < w.length) : here w (i + 1) = here w i * tick (tone (w.get i)) := by
  unfold here
  rw [Hyper.take_succ hi, walk_append]
  congr 1
  transfer i
  simp [Score.walk]

/-- Reading the instructions: at each slot get generator pulse
and starting configuration (from reduced word). -/
def bar (D : Deck b) (w : Word) : Quiet.Bar where
  pulse i := D.play (tone (w.get i))
  E i := D.act (here w i)
  B i := D.act (here w i)⁻¹

private lemma row_grouped [Play.Laws] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set X} {F : X → Word} {j : X → Hyper ℕ} (A : Timeline)
    (hf : NearlyInternalOn F S) (hj : NearlyInternalOn j S) (hm : MapsTo j S (Iio A.n))
    (ha : ∀ x ∈ S, Admits D (F x)) :
    Quiet.Grouped (fun x => (bar D (F x)).piece A (j x)) S := by
  have act (p : X → Stop) (hn : NearlyInternalOn p S) (hm : ∀ x ∈ S, rank (p x) ≤ D.roof) :
      NearlyInternalOn (Function.uncurry (fun x => D.act (p x))) (S ×ˢ univ) :=
    D.ni.comp ((hn.comp NearlyInternalOn.id.fst (fun _ h => h.1)).prod NearlyInternalOn.id.snd)
      (fun _ h => ⟨hm _ h.1, trivial⟩)
  have r x hx : rank (here (F x) (j x)) ≤ D.roof := (ha x hx).low.take _
  have g := D.family.via (T := S) (g := fun x => tone ((F x).get (j x))) (by ni_hyper <;> assumption)
  exact Quiet.Bar.grouped_piece (c := fun x => bar D (F x)) hj hm g
    (act _ (by ni_hyper <;> assumption) r)
    (act _ (by ni_hyper <;> assumption) (fun x hx => (rank_inv _).trans_le (r x hx)))

open Classical in
/-- Play this word as a single pulse on [0,1]. -/
def Deck.perform (D : Deck b) (w : Word) : Play :=
  if h : Admits D w then (bar D w).mix h.line else Play.idle

namespace Admits

variable (h : Admits D w)

include h

/-- Compatibility between prefixes and pulses. -/
lemma seam (hi : i < w.length) :
    D.act (here w (i + 1)) = (D.play (tone (w.get i))).f 1 ∘ D.act (here w i) := by
  have r : rank (here w (i + 1)) ≤ D.roof := h.low.take _
  rw [here_step hi] at r ⊢
  rw [D.mul (p := here w i) (h.low.take i) ((rank_tick _).trans_le (D.high 1)) r, D.gen]

lemma perform : D.perform w = (bar D w).mix h.line := dite_eq_left h

variable [Play.Laws]

lemma fits : (bar D w).Fits h.line b.W b.ε D.early b.T 1 where
  sound _ _ := D.sound _
  works _ hi := ⟨D.pos, D.margin.le, h.line.step _ hi, h.speed_fit hi⟩
  start := by simp [bar, here_zero, D.nil]
  space_pos := zero_lt_one
  price i _ := ⟨_, le_rfl, (D.prefix_map (h.low.take i)).play⟩
  edge _ hi := (h.seam hi).symm
  grouped := row_grouped h.line (NearlyInternalOn.const _) NearlyInternalOn.id
    (mapsTo_id _) (fun _ _ => h)

lemma before (ht : t ≤ 0 ∨ ‖t‖ < b.T) : (D.perform w).Rest t id := by
  rw [h.perform]
  apply h.fits.before
  rwa [mem_thicken_Iic D.pos, show h.line.start = 0 from mark_zero _, sub_zero]

lemma after (ht : 1 ≤ t ∨ ‖t - 1‖ < b.T) : (D.perform w).Rest t (D.act (walk w)) := by
  have e : (bar D w).E h.line.n = D.act (walk w) := by
    change D.act (walk (w.take w.length)) = _
    rw [Hyper.take_length]
  rw [h.perform, ← e]
  apply h.fits.after
  rwa [mem_thicken_Ici D.pos, show h.line.stop = 1 from h.mark_end]

lemma endpoint : (D.perform w).f 1 = D.act (walk w) := (h.after (.inl le_rfl)).f

/-- Performance of an admissible word is a legal pulse. -/
lemma ready : Ready b (D.perform w) where
  good := h.perform.symm ▸ h.fits.good
  before _ := h.before
  after _ ht := by rw [h.endpoint]; exact h.after ht
  sealed := by rw [h.endpoint]; exact (D.prefix_map h.low.endpt).sealed

lemma stamp (hi : i < w.length) (ht : t ∈ Icc 0 1) :
    (D.perform w).f (h.line.stamp i t) =
        (D.play (tone (w.get i))).f t ∘ D.act (here w i) ∧
    h.line.dur i • (D.perform w).cmd (h.line.stamp i t) =
        (D.play (tone (w.get i))).cmd t := by
  rw [h.perform]
  exact h.fits.stamp hi ht

end Admits

lemma grouped_perform [Play.Laws] (B : Batch)
    (ha : ∀ a, Admits D (B a)) (hs : ∀ a c, shape (B a) = shape (B c)) :
    Quiet.Grouped (fun a => D.perform (B a)) := by
  let c := guest 0
  let A := (ha c).line
  have eq a : (ha a).line = A := (ha a).same_line (ha c) (hs _ _)
  have e : (fun a => D.perform (B a)) =
      (fun a => Play.splice A ((bar D (B a)).piece A)) := by funext a; rw [(ha a).perform, eq]; rfl
  rw [e]
  refine Play.family_splice A ?_ ?_
  · exact row_grouped A (NearlyInternalOn.happ
      (NearlyInternalOn.const B) NearlyInternalOn.id.fst) NearlyInternalOn.id.snd
      (fun _ h => h.2) (fun _ _ => ha _)
  · intro a _
    rw [← eq a]
    exact fun j hj => (ha a).fits.matched j hj _
      (by rw [sub_self, norm_zero]; exact D.pos)

/-! ### Factorization -/

/-- Fraction of normalized time devoted to a part. -/
def slot (w l : Word) := elapsed l / elapsed w

/-- Performance of `u` embedded in the performance of `w`, at scale `δ`
in raw time, after prefix `l`. Needs only syntactic identity and
admissibility. -/
structure Factor (D : Deck b) (w l : Word) (δ : Tempo) (u : Word) : Prop where
  whole : Admits D w
  part : Admits D u
  split : ∃ r, w = l ++ stretch δ u ++ r

namespace Factor
variable {l : Word} {δ : Tempo} (h : Factor D w l δ u)
include h

lemma left : Timed (l ++ stretch δ u) := by
  obtain ⟨r, e⟩ := h.split
  exact Timed.left (v := r) (e ▸ h.whole.timed)

lemma mod : (len δ).Moderate := h.left.right.tempo_mod h.part

lemma ratio :
    elapsed w * slot w (stretch δ u) = dur δ * elapsed u := by
  rw [slot, mul_div_cancel₀ _ h.whole.elapsed_pos.ne', h.part.timed.stretch h.mod]

private lemma take (hi : i ≤ u.length) :
    w.take (l.length + i) = l ++ stretch δ (u.take i) := by
  obtain ⟨r, e⟩ := h.split
  rw [e]
  transfer j [hi]
  simp [List.take_append, Score.stretch, List.map_take, hi]

private lemma letter (hi : i < u.length) :
    l.length + i < w.length ∧ tone (w.get (l.length + i)) = tone (u.get i) := by
  obtain ⟨r, e⟩ := h.split
  rw [e]
  transfer j [hi]
  simp [Score.stretch, List.getD, hi]
  refine ⟨by omega, ?_⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa)]
  simp [hi]

lemma legal : rank (walk l) ≤ D.roof := by
  have z := h.whole.low.take l.length
  obtain ⟨r, e⟩ := h.split
  have a : w.take l.length = l := by rw [e]; transfer i; simp
  rwa [a] at z

private lemma deck (hi : i ≤ u.length) :
    D.act (here w (l.length + i)) = D.act (here u i) ∘ D.act (walk l) := by
  have z := h.whole.low.take (l.length + i)
  unfold here
  rw [h.take hi, walk_append, walk_stretch] at z ⊢
  exact D.mul h.legal (h.part.low.take _) z

/-- Whole-word cut times inside a factor: an affine transformation
of the factor cut times. -/
private lemma shift (hi : i ≤ u.length) :
    h.whole.line.t (l.length + i) =
      slot w l + slot w (stretch δ u) * h.part.line.t i := by
  have z := h.whole.timed.take (l.length + i)
  change mark _ _ = _ + _ * mark _ _
  unfold mark slot
  rw [h.take hi] at z ⊢
  rw [z.add, (h.part.timed.take _).stretch h.mod, h.part.timed.stretch h.mod, add_div]
  congr 1
  field_simp [h.part.elapsed_pos.ne', h.whole.elapsed_pos.ne']

private lemma ratio_row (hi : i < u.length) :
    h.whole.line.dur (l.length + i) = slot w (stretch δ u) * h.part.line.dur i := by
  rw [Timeline.dur, add_assoc, h.shift (Hyper.hsucc_le hi),
    h.shift hi.le, add_sub_add_left_eq_sub, ← mul_sub]
  rfl

private lemma locate (ht : t ∈ Icc 0 1) :
    ∃ i < u.length, ∃ s ∈ Icc 0 1, t = h.part.line.stamp i s := by
  have z : t ∈ h.part.line.span := by
    change t ∈ Icc (mark u 0) (mark u u.length)
    rwa [mark_zero, h.part.mark_end]
  have hi := h.part.line.idx_lt t
  exact ⟨_, hi, _, h.part.line.phase_mem hi (h.part.line.seg_idx z),
    (h.part.line.stamp_phase hi _).symm⟩

variable [Play.Laws]

/-- A factor plays exactly as its own performance, with the
corresponding prefix and timing: indeed cut times and configurations
match, and the elementary pulse played in each slot is the same. -/
private lemma action (ht : t ∈ Icc 0 1) :
    (D.perform w).f (slot w l + slot w (stretch δ u) * t) =
        (D.perform u).f t ∘ D.act (walk l) ∧
    slot w (stretch δ u) • (D.perform w).cmd (slot w l + slot w (stretch δ u) * t)
        = (D.perform u).cmd t := by
  obtain ⟨i, hi, s, hs, rfl⟩ := h.locate ht
  obtain ⟨hk, letter⟩ := h.letter hi
  have shift : h.whole.line.stamp (l.length + i) s =
      slot w l + slot w (stretch δ u) * h.part.line.stamp i s := by
    unfold Timeline.stamp
    rw [h.shift hi.le, h.ratio_row hi, mul_add, ← add_assoc, mul_assoc]
  rw [← shift]
  obtain ⟨mw, cw⟩ := h.whole.stamp hk hs
  obtain ⟨mu, cu⟩ := h.part.stamp hi hs
  refine ⟨by rw [mw, mu, h.deck hi.le, letter, Function.comp_assoc], ?_⟩
  apply smul_right_injective _ (h.part.line.dur_pos hi).ne'
  beta_reduce
  rw [cu, smul_smul, mul_comm, ← h.ratio_row hi, cw, letter]

lemma cut : (D.perform w).f (slot w l) = D.act (walk l) := by
  have a := (h.action (left_mem_Icc.mpr zero_le_one)).1
  rwa [mul_zero, add_zero, h.part.ready.start, Function.id_comp] at a

lemma cut_inv : (D.perform w).b (slot w l) = D.act (walk l)⁻¹ := by
  have k := Sound.move h.whole.ready.toSound (slot w l)
  rw [h.cut] at k
  exact k.left.eq_rightInverse (D.prefix_map h.legal).right

lemma plays :
    Plays b.R (Icc 0 1) (D.perform w) (D.perform u) (slot w l) (slot w (stretch δ u)) := by
  have pos : 0 < slot w (stretch δ u) := div_pos
    (h.left.right.pos (by rw [length_stretch]; exact h.part.pos))
    h.whole.elapsed_pos
  have lo : 0 ≤ slot w l := div_nonneg h.left.left.nonneg h.whole.timed.nonneg
  have hi : slot w l + slot w (stretch δ u) ≤ 1 := by
    rw [slot, slot, ← add_div, div_le_one h.whole.elapsed_pos, ← h.left.add]
    obtain ⟨r, e⟩ := h.split
    have z := h.whole.timed
    rw [e] at z ⊢
    rw [z.add]
    exact le_add_of_nonneg_right z.right.nonneg
  exact {
    pos := pos
    unit := (norm_mono pos.le ((le_add_of_nonneg_left lo).trans hi)).trans norm_one.le
    cover := fun _ ht => ⟨add_nonneg lo (mul_nonneg pos.le ht.1),
      (add_le_add le_rfl (mul_le_of_le_one_right pos.le ht.2)).trans hi⟩
    seam := by rw [h.cut]; exact (D.prefix_map h.legal).sealed
    map t ht := by rw [h.cut]; exact (h.action ht).1
    cmd t ht := (h.action ht).2 }

end Factor

end

section
/-!
## Additive semantics

Raw (unnormalized time) leading term of drift. It adds by the expected
pullback rule; admissibility is needed only of the whole word and each
word it directly calls. Gives free use of Blocks to preserve grading.
-/

variable [Scale]
open scoped Hyper

variable {b : Room} {D : Deck b} {w u v : Word} {n : ℕ}

/-- Admissible with grade. -/
structure Graded (D : Deck b) (n : ℕ) (w : Word) : Prop where
  ok : Admits D w
  grade : Grade b n (D.perform w)

/-- Indexing abbreviation, so we can write `r.raw w` for raw-time
leading term at fixed order n in fixed listener/input state. -/
structure Register (D : Deck b) (n : ℕ) where
  v : View b

def Register.raw (r : Register D n) (w : Word) (x : AsymptoticVector3) :=
  elapsed w ^ n • r.v.lead (D.perform w) n x

lemma Graded.next (h : Graded D n w)
    (hz : ∀ (r : Register D n), ∀ x ∈ b.safe, r.raw w x = 0) :
    Graded D (n + 1) w :=
  ⟨h.ok, h.grade.next fun v x hx =>
    (smul_eq_zero.mp (hz ⟨v⟩ x hx)).resolve_left (pow_ne_zero _ h.ok.elapsed_pos.ne')⟩

/-- Pullback by the action of reduced word `p`. -/
def Deck.star (D : Deck b) (p : Stop)
    (f : AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) :=
  pull (D.act p) (D.act p⁻¹) x (f (D.act p x))

lemma Deck.star_one (D : Deck b) (f x) : D.star 1 f x = f x := by
  rw [Deck.star, pull, inv_one, D.nil]
  exact dirDerivWithin_id uniqueDiffWithinAt_univ _

lemma Deck.star_turn (D : Deck b) (t : Tag) {x} (hx : x ∈ b.safe) (f) :
    D.star (tick (turn t)) f x = t.pullback f x := by
  have e : EqOn (D.act (tick (turn t))) t.pose b.safe := by rw [D.gen]; exact D.rotate t
  have j := D.prefix_map ((rank_tick (turn t)).trans_le (D.high 1))
  have k : D.act (tick (turn t))⁻¹ =ᶠ[𝓝 (t.pose x)] t.inv.pose := by
    filter_upwards [b.spot.isOpen.mem_nhds (t.safe hx)] with y hy
    apply j.left.injective
    rw [j.right, e (t.inv.safe hy), t.right]
  rw [Deck.star, pull, e hx, dirDerivWithin, fderivWithin_univ, k.fderiv_eq, t.inv.pose.fderiv]
  rfl

/-- Chain of `m` chunks, chunk `i`=`f i` itself realizing
word `q i` at scale `δ i`. -/
structure Suite (D : Deck b) (n : ℕ) (m : Hyper ℕ) (f : BatchN)
    (q : Hyper ℕ → Word) (δ : Hyper ℕ → Tempo) : Prop where
  ok : Admits D (chain m f)
  chunk ⦃i⦄ : i < m → f i = stretch (δ i) (q i)
  graded ⦃i⦄ : i < m → Graded D n (q i)

variable {m i : Hyper ℕ} {f : BatchN} {q : Hyper ℕ → Word} {δ : Hyper ℕ → Tempo}

namespace Suite

lemma plain (ok : Admits D (chain m f)) (hg : ∀ i < m, Graded D n (f i)) :
    Suite D n m f f (fun _ => 1) :=
  ⟨ok, fun _ _ => (stretch_one _).symm, hg⟩

variable (h : Suite D n m f q δ)
include h

lemma poly : m.Poly :=
  h.ok.poly.mono (length_chain fun i hi => by
    rw [h.chunk hi, length_stretch]; exact (h.graded hi).ok.pos)

lemma timed (hi : i ≤ m) : Timed (chain i f) := by
  obtain ⟨_, e⟩ := chain_part hi f
  have z := h.ok.timed
  rw [e] at z
  exact z.left

lemma factor (hi : i < m) : Factor D (chain m f) (chain i f) (δ i) (q i) := by
  refine ⟨h.ok, (h.graded hi).ok, ?_⟩
  rw [← h.chunk hi, ← chain_step]
  exact chain_part (Hyper.hsucc_le hi) _

variable [Play.Laws]

/-- Playing a suite as a whole is like playing the constituent
words, in the sense needed for drift calculation. -/
lemma collage :
    Collage b (D.perform (chain m f)) m (fun i => D.perform (q i))
      (fun i => slot (chain m f) (chain i f))
      (fun i => slot (chain m f) (stretch (δ i) (q i))) where
  toReady := h.ok.ready
  size := h.poly
  ni := by
    refine NearlyInternalOn.div ?_ (NearlyInternalOn.const _) (fun _ _ => h.ok.elapsed_pos.ne')
    exact NearlyInternalOn.hcol (by ni_hyper) (fun _ hi => (h.timed hi).moderate)
  first := by rw [chain_zero, slot, elapsed_nil, zero_div]
  last := div_self h.ok.elapsed_pos.ne'
  step i hi := by
    rw [chain_step, h.chunk hi]
    unfold slot
    rw [(h.factor hi).left.add, add_div]
  plays _ hi := (h.factor hi).plays

lemma inherits (hn : 0 < n) : Graded D n (chain m f) :=
  ⟨h.ok, h.collage.grade hn (fun _ hi => (h.graded hi).grade)⟩

lemma raw (r : Register D n) {x} (hx : x ∈ b.safe) :
    Tally m
      (fun i => dur (δ i) ^ n • D.star (walk (chain i f)) (r.raw (q i)) x)
      (r.raw (chain m f) x) := by
  have a := h.collage.lead r.v (fun _ hi => (h.graded hi).grade) hx
  refine (a.smul _).congr fun i hi => ?_
  have k := h.factor hi
  rw [k.cut, k.cut_inv, smul_smul, ← mul_pow, k.ratio, Deck.star, Register.raw]
  unfold pull dirDerivWithin
  rw [map_smul, smul_smul, mul_pow]

end Suite

variable [Play.Laws]

/-- If a legal word is made of graded blocks, it's graded. -/
lemma Blocks.inherits {B : Batch} (hb : Blocks B w) (hw : Admits D w) (hn : 0 < n)
    (hg : ∀ a, Graded D n (B a)) : Graded D n w := by
  obtain ⟨m, f, rfl, hh⟩ := hb.pieces
  choose a δ h using hh
  exact (show Suite D n m f (fun i => B (a i)) δ from
    ⟨hw, fun _ _ => h _, fun _ _ => hg _⟩).inherits hn

namespace Register

variable (r : Register D n) {x : AsymptoticVector3}

lemma chain (ok : Admits D (chain m f)) (hg : ∀ i < m, Graded D n (f i))
    (hl : ∀ i < m, walk (f i) = 1) (hx : x ∈ b.safe) :
    Tally m (fun i => r.raw (f i) x) (r.raw (chain m f) x) :=
  ((Suite.plain ok hg).raw r hx).congr fun i hi => by
    rw [dur_one, one_pow, one_smul, walk_chain (fun j hj => hl j (hj.trans hi)), D.star_one]

lemma stretch {δ : Tempo} (ok : Admits D (stretch δ w)) (hg : Graded D n w)
    (hx : x ∈ b.safe) :
    r.raw (stretch δ w) x = dur δ ^ n • r.raw w x := by
  obtain ⟨f, h⟩ : ∃ f : BatchN, ∀ i, f i = Quiet.stretch δ w := by
    transfer i; exact ⟨fun _ => _, fun _ => rfl⟩
  have s : Suite D n 1 f (fun _ => w) (fun _ => δ) :=
    ⟨by rwa [chain_one, h], fun _ _ => h _, fun _ _ => hg⟩
  have e := (s.raw r hx).one_term.symm
  rwa [chain_one, h, chain_zero, show walk .nil = 1 by transfer i; rfl, D.star_one] at e

lemma append (ok : Admits D (u ++ v)) (hu : Graded D n u) (hv : Graded D n v)
    (hx : x ∈ b.safe) :
    r.raw (u ++ v) x = r.raw u x + D.star (walk u) (r.raw v) x := by
  obtain ⟨f, e, g⟩ : ∃ f : BatchN, f 0 = u ∧ f 1 = v := by
    transfer i
    exact ⟨fun j => if j = 0 then _ else _, rfl, rfl⟩
  have k : Admits D (Quiet.chain 2 f) := by rwa [chain_two, e, g]
  have h : ∀ i < 2, Graded D n (f i) := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by transfer j [hi]; omega) with rfl | rfl
    · rwa [e]
    · rwa [g]
  have a := ((Suite.plain k h).raw r hx).two_terms.symm
  rwa [dur_one, one_pow, one_smul, one_smul, chain_two, chain_one, chain_zero,
    show walk .nil = 1 by transfer i; rfl, D.star_one, e, g] at a

end Register

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
