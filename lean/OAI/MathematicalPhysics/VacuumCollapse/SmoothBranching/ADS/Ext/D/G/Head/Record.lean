module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Bite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Reading pitches

Rendering facts for `Roll`. Cf. ADS `dann`. We need these for scores made with
*exact* raw integer labels. In that setting all lexical decisions agree. We
assume no ranges or support conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Classical

open Ultra ZoomCalc DSL D.Geo DSL.Geo
open scoped Matrix

section
variable [Zoom]

/-- Exact integer raw label. -/
def Keyed (x : K) (r : Hy ℝ) : Prop := ∃ n : Hy ℤ, Reads x (↑n) ∧ Ev ((n : ℝ) = r)

namespace Keyed

variable {x y : K} {r s : Hy ℝ}

theorem congr (h : Keyed x r) (e : Ev (r = s)) : Keyed x s := by
  obtain ⟨i,hi,a⟩ := h
  exact ⟨i,hi,(a.and e).mono fun g => g.1.trans g.2⟩

theorem eq (h : Keyed x r) (g : Keyed y s) : Ev (x = y ↔ r = s) := by
  obtain ⟨i,hi,a⟩ := h
  obtain ⟨j,hj,b⟩ := g
  have e : Ev (x = y ↔ i = j) := ev_iff.mpr ((ev_const).trans (hi.eq_int_iff hj))
  exact ((a.and b).and e).mono fun ⟨⟨p,q⟩,z⟩ => by
    dsimp only at p q
    rw [z, ← p, ← q, Int.cast_inj]

theorem rd (h : Keyed x r) : Reads x r := by
  obtain ⟨i,hi,a⟩ := h
  exact hi.congr a

theorem cast {i : Hy ℤ} (hi : Reads x (↑i)) : Keyed x (↑i) := ⟨i,hi,Ev.of_forall (by simp)⟩

theorem zero : Keyed 0 0 := by
  refine ⟨0,?_,?_⟩ <;> simp [ev_const]
  exact .zero

theorem ne (h : Keyed x r) (g : Keyed y s) : Ev (x ≠ y ↔ r ≠ s) :=
  (h.eq g).mono fun e => not_congr e

theorem neg (h : Keyed x r) : Keyed (-x) (-r) := by
  obtain ⟨i,hi,a⟩ := h
  exact ⟨-i, by simpa using hi.neg, a.mono fun p => by rw [Int.cast_neg, p]⟩

theorem add (h : Keyed x r) (g : Keyed y s) : Keyed (x+y) (r+s) := by
  obtain ⟨i,hi,a⟩ := h
  obtain ⟨j,hj,b⟩ := g
  exact ⟨i+j, by simpa using hi.add hj, (a.and b).mono fun p => by rw [Int.cast_add, p.1,p.2]⟩

theorem sub (h : Keyed x r) (g : Keyed y s) : Keyed (x-y) (r-s) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

end Keyed
end

/-- Combine finitely many comparisons. -/
private theorem chant {ι : Type} [Finite ι] {p : Hy (ι → Prop)}
    (h : ∀ i, Ev (p i)) : Ev (∀ i, p i) :=
  Filter.eventually_all.mpr h

private theorem selector {ι : Type} [Finite ι] {p : ι → Prop} {q : Hy (ι → Prop)}
    {base : ι} (h : ∀ i, Ev (p i ↔ q i)) : Ev (select p base = select q base) := by
  have g : Ev (∀ i, p i ↔ q i) := chant h
  exact g.mono fun e => by rw [show p = q from funext fun i => propext (e i)]

variable [Zoom]

namespace Label

def Key (k : Label K) (r : Hy (Label ℝ)) : Prop := ∀ i, Keyed (k i) (r i)

namespace Key
variable {k l : Label K} {r s : Hy (Label ℝ)}

theorem zero : Key 0 0 := fun _ => .zero

theorem eq (h : Key k r) (g : Key l s) : Ev (k = l ↔ r = s) := by
  have a : Ev (∀ i, k i = l i ↔ r i = s i) := chant fun i => (h i).eq (g i)
  exact a.mono fun e => by simp only [funext_iff, e]

theorem ne (h : Key k r) : Ev (k ≠ 0 ↔ r ≠ 0) := (h.eq .zero).mono fun e => not_congr e

theorem full (h : Key k r) (i : Fin 24) : Keyed (k.full i) (r.full i) := by
  cases i using Fin.lastCases
  · simp only [Label.full, Fin.snoc_last]; exact .zero
  · simp only [Label.full, Fin.snoc_castSucc]; exact h _

theorem atLast (h : Key k r) (g : Key l s) : Keyed (k.atLast l) (r.atLast s) := by
  have a : Ev (∀ i, k i = k 0 ↔ r i = r 0) := chant fun i => (h i).eq (h 0)
  conv => lhs; rw [Label.atLast]
  split
  · rename_i u
    exact (g 0).neg.congr <| a.mono fun e =>
      (ite_eq_left (fun i => (e i).mp (u i))).symm
  · rename_i u
    exact Keyed.zero.congr <| a.mono fun e =>
      (ite_eq_right (fun y => u (fun i => (e i).mpr (y i)))).symm

theorem fill (h : Key k r) (g : Key l s) (i : Fin 24) :
    Keyed (k.fill l i) (r.fill s i) :=
  (g.full i).add (h.atLast g)

theorem single {x : K} {t : Hy ℝ} (h : Keyed x t) (i : Fin 24) :
    Key (Label.single i x) (Label.single i t) := by
  have a (j : Fin 24) : Keyed (if i = j then x else 0) (if i = j then t else 0) := by
    by_cases e : i = j <;> simp only [e, ite_true, ite_false]
    · exact h
    · exact .zero
  exact fun j => (a j.castSucc).sub (a (Fin.last _))

theorem sings (h : Key k r) (i : Fin 24) : Ev (k.sings i ↔ r.sings i) :=
  (h.ne.and (h.eq (single (h.fill h i) i))).mono fun e => and_congr e.1 e.2

theorem pair (h : Key k r) : Ev (k.pair = r.pair) := by
  have a : Key (half (k 0)) (half (r 0)) := by
    intro i
    by_cases e : i.val < 12 <;> simp only [half, e, ite_true, ite_false]
    · exact h _
    · exact .zero
  exact (h.ne.and (h.eq a)).mono fun e => decide_eq_decide.mpr (and_congr e.1 e.2)

end Key
end Label

variable [Request] [Design] [Forecast] {m : Menu}

namespace Hard

structure Key (d : Hard m K) (r : Hy (Hard m ℝ)) : Prop where
  knot (p) : Label.Key (d.knot p) (r.knot p)
  tick (p) : Label.Key (d.tick p) (r.tick p)

namespace Key

variable {d : Hard m K} {r : Hy (Hard m ℝ)} (h : Key d r)
include h

theorem rd : Reads d r := ⟨fun p i => (h.knot p i).rd, fun p i => (h.tick p i).rd⟩

theorem play : Ev (d.play = r.play) := by
  have a : Ev (∀ p, d.knot p = 0 ↔ r.knot p = 0) := chant fun p => (h.knot p).eq .zero
  refine a.mono fun e => decide_eq_decide.mpr (not_congr ?_)
  rw [funext_iff, funext_iff (f := r.knot)]
  exact forall_congr' e

theorem pool : Ev (d.pool = r.pool) := selector fun p => (h.knot p).ne

theorem label : Label.Key d.label r.label :=
  fun i => (h.knot d.pool i).congr (h.pool.mono fun e => by rw [e])

theorem pin : Ev (d.pin = r.pin) := selector fun i => (h.label i).ne .zero

theorem exc : Ev (d.exc = r.exc) :=
  (h.pool.and h.label.pair).mono fun e => by rw [Hard.exc, Hard.exc, e.1, e.2]

theorem vertex : Ev (d.vertex = r.vertex) := selector h.label.sings

theorem sec : Ev (d.sec = r.sec) :=
  (h.vertex.and (h.label.sings d.vertex)).mono fun e =>
    decide_eq_decide.mpr (e.2.trans (by rw [e.1]))

theorem count : Keyed d.count r.count :=
  (h.label.fill h.label d.vertex).congr (h.vertex.mono fun e => by rw [e]; rfl)

theorem slot : Reads d.slot r.slot := by
  conv => lhs; rw [Hard.slot]
  split
  · rename_i a
    refine ((h.tick d.pool d.pin).rd.div (h.label d.pin).rd (pin_unit a)).congr ?_
    exact ((h.play.and h.pool).and h.pin).mono fun ⟨⟨p,q⟩,i⟩ => by
      rw [Hard.slot, ite_eq_left (by rwa [← p]), q, i]
  · rename_i a
    exact Reads.zero.congr (h.play.mono fun p => (ite_eq_right (by rwa [← p])).symm)

end Key
end Hard

namespace Score

structure Key (s : Score m K) (r : Hy (Score m ℝ)) : Prop where
  hard (j) : Hard.Key (s.hard j) (r.hard j)
  mask (j) : Keyed (s.mask j) (r.mask j)

theorem key_read {f : G.Key m → K} {r : Hy (G.Key m → ℝ)}
    (h : ∀ q, Keyed (f q) (r q)) : Key (read f) (read r) where
  hard j := ⟨fun p i => h (j, .knot p i), fun p i => h (j, .tick p i)⟩
  mask j := h (j, .mask)

theorem key_readDial [E.Size] {f : Fin (dim m) → K} {r : Hy (Fin (dim m) → ℝ)}
    (h : ∀ q, Keyed (f q) (r q)) : Key (readDial f) (readDial r) :=
  key_read fun q => h (dial m (.inl q))

namespace Key
variable {s : Score m K} {r : Hy (Score m ℝ)} (h : Key s r)
include h

theorem rd : Reads s r := fun j => ⟨(h.hard j).rd,(h.mask j).rd⟩

theorem pegs : Ev (s.pegs = r.pegs) := by
  have a : Ev (∀ j, (s.hard j).play = (r.hard j).play) := chant fun j => (h.hard j).play
  exact a.mono fun e => by simp only [Score.pegs, e]

theorem masks : Ev (s.masks = r.masks) := by
  have a : Ev (∀ j, s.mask j ≠ 0 ↔ r.mask j ≠ 0) := chant fun j => (h.mask j).ne .zero
  exact a.mono fun e => by simp only [Score.masks, e]

theorem play : Ev (s.play = r.play) :=
  (h.pegs.and h.masks).mono fun ⟨a,b⟩ => by simp only [Score.play, a,b]

private theorem exceptions : Ev (∀ j, (s.hard j).exc = (r.hard j).exc) :=
  chant fun j => (h.hard j).exc

theorem horns : Ev (s.horns = r.horns) :=
  (h.pegs.and h.exceptions).mono fun ⟨a,b⟩ => by simp only [Score.horns, a,b]

theorem halves : Ev (s.halves = r.halves) :=
  (h.pegs.and h.exceptions).mono fun ⟨a,b⟩ => by simp only [Score.halves, a,b]

theorem pattern : Ev (s.pattern = r.pattern) :=
  (h.pegs.and h.horns).mono fun ⟨a,b⟩ => by simp only [Score.pattern, a,b]

theorem anchor : Ev (s.anchor = r.anchor) :=
  ((h.pegs.and h.horns).and h.masks).mono fun ⟨⟨a,b⟩,c⟩ => by simp only [Score.anchor,a,b,c]

theorem exc : Ev (s.exc = r.exc) :=
  ((h.pattern.and h.anchor).and h.exceptions).mono fun ⟨⟨a,b⟩,c⟩ => by
    simp only [Score.exc, a,b,c]

theorem sec : Ev (s.sec = r.sec) :=
  ((h.pattern.and h.anchor).and (h.hard s.anchor).sec).mono fun ⟨⟨a,b⟩,c⟩ => by
    rw [Score.sec, Score.sec, a,c,b]

theorem driver : Ev (s.driver = r.driver) :=
  (h.masks.and h.anchor).mono fun ⟨a,b⟩ => by simp only [Score.driver, a,b]

end Key
end Score

omit [Zoom] [Request] [Design] [Forecast] in
theorem read_swap {A R : Type} [Reps A R] {a : A} {r s : Hy R}
    (e : Ev (r = s)) (h : Reads a s) : Reads a r :=
  h.congr (e.mono Eq.symm)

/- For rewriting in a reading goal using lexical (eventual) equality. -/

omit [Zoom] [Request] [Design] [Forecast] in
private theorem sync {ι A R : Type} [Reps A R] {a : A} {x : ι} {y : Hy ι}
    (f : Hy (ι → R)) (e : Ev (x = y)) (h : Reads a (f x)) :
    Reads a (f y) :=
  h.congr (e.mono fun h => by rw [h])

namespace Roll
open scoped ZoomCalc.ZRead

/-- Nonvanishing parameters used for reading. -/
structure Whole (b : Roll m K) : Prop where
  pitch_ne : b.pitch ≠ 0
  alpha_ne : b.alpha ≠ 0
  tau_ne : b.tau ≠ 0
  mesh_ne (h) : b.mesh h ≠ 0
  ref_ne (p i) : b.ref p i ≠ 0

theorem Whole.q_ne {b : Roll m K} (w : b.Whole) : b.q ≠ 0 :=
  div_ne_zero w.alpha_ne w.pitch_ne

structure Copy (b : Roll m K) (w : Hy (Roll m ℝ)) : Prop extends Renders b w, Whole b

namespace Copy
variable {b : Roll m K} {w : Hy (Roll m ℝ)} (c : b.Copy w)
include c

theorem wing (h) : (b.wing h).Renders (w.wing h) := (c.spindle h).wing

theorem q : Reads b.q w.q := c.alpha.div c.pitch c.pitch_ne

theorem phys : Reads b.phys w.phys := by
  unfold Roll.phys
  zread [c.n, c.q]
  exact pow_ne_zero _ c.toWhole.q_ne

theorem hard (h) : Reads (b.hard h) (w.hard h) := c.n.mul (c.tier h)

theorem address (h p) : Models (b.address h p) (w.address h p) := by
  unfold Roll.address
  zread [c.pool, c.mesh]; exact c.mesh_ne h

theorem plot (h) : Models (b.plot h) (w.plot h) := by
  unfold Roll.plot
  zread [c.tau, c.mesh]; exact mul_ne_zero c.tau_ne (c.mesh_ne h)

section
variable (h : Hue m) (p : Pool m) (i : Fin 24) {x y : K} {r s : Hy ℝ}
  (hx : Reads x r) (hy : Reads y s)
include hx hy

theorem money :
    Reads (b.money h p x y) (w.money h p r s) := by
  unfold Roll.money
  zread [c.chirp, c.P, c.Q, c.shift, c.plot h, hx, hy]

theorem weight :
    Reads (b.weight h p i x y) (w.weight h p i r s) := by
  unfold Roll.weight
  zread [c.ref, c.repair, hx, hy]

theorem pen :
    Models (b.pen h p i x y) (w.pen h p i r s) := by
  unfold Roll.pen
  zread [c.hard h, c.alpha, c.vel, c.dot h p i, hx, hy,
    c.weight h p i hx hy]
  · exact pow_ne_zero _ c.alpha_ne
  · exact c.alpha_ne

end

theorem packet (h) :
    Models (b.packet h) (w.packet h) := by
  unfold Roll.packet
  zread [(c.spindle h).center]
  intro a _ x ha
  exact (c.wing h).w (Set.mem_univ _) (Reads.zero.pair ha)

theorem vertex (h p i) {x y : K} {r s : Hy ℝ} (hx : Reads x r) (hy : Reads y s) :
    Models (b.vertex h p i x y) (w.vertex h p i r s) := by
  unfold Roll.vertex
  zread [c.packet h, c.pen h p i hx hy]

theorem penMask (h) {x : K} {r : Hy ℝ} (hx : Reads x r) :
    Models (b.penMask h x) (w.penMask h r) := by
  unfold Roll.penMask
  zread [c.soft, c.pitch, c.fix h, hx]

theorem mask (h) : Models (b.mask h) (w.mask h) := by
  intro l r _ hl
  exact c.penMask h ((c.spindle h).center (Set.mem_univ _) hl) (Set.mem_univ _) hl

theorem yawMask (h) : Models (b.yawMask h) (w.yawMask h) := by
  unfold Roll.yawMask arc
  zread [c.angle]
  exact two_ne_zero

theorem listenMask (h) : Models (b.listenMask h) (w.listenMask h) := by
  unfold Roll.listenMask
  zread [c.turn, c.soft, c.pitch, c.yawMask h]

section
variable (h : Hue m) {d : Hard m K} {r : Hy (Hard m ℝ)} (k : d.Key r)
include k

theorem music : Models (b.music h d) (w.music h r) := by
  intro a _ x hx
  unfold Roll.music
  zread [hx]
  intro p _ i _
  exact c.vertex h p i ((k.knot p).full i).rd ((k.tick p).full i).rd (Set.mem_univ _) hx

theorem song : Models (b.song h d) (w.song h r) := by
  intro a _ x hx
  unfold Roll.song
  zread [hx]
  intro p _ i _
  exact c.vertex h p i
    ((k.knot p).fill (k.knot p) i).rd ((k.knot p).fill (k.tick p) i).rd
    (Set.mem_univ _) hx

theorem vote : Reads (b.vote d) (w.vote r) := by
  intro i
  unfold Roll.vote
  exact (k.label.full i).rd.mul (sync (fun p => w.ref p i) k.pool (c.ref _ _))

theorem plane : Models (b.plane d) (w.plane r) := by
  intro g _ x hx
  unfold Roll.plane
  apply sync (fun p => ∑ i ∈ vertexSet p, w.vote r i • ray x (w.vel p i)) k.pool
  unfold ray
  zread [c.vote k, c.vel, hx]
  exact fun _ _ => two_ne_zero

theorem yawHard : Models (b.yawHard h d) (w.yawHard h r) := by
  intro g _ x hx
  unfold Roll.yawHard
  apply read_swap
  · apply (k.pool.and k.exc).mono
    intro i e
    conv_lhs => dsimp only; rw [← e.1, ← e.2]
  · unfold arc
    zread [c.vote k, c.vel, c.tier, c.angle, c.q, hx]

    · exact fun _ => c.toWhole.q_ne
    · exact fun _ => two_ne_zero
    · exact fun _ => two_ne_zero

end

section
variable {s : Score m K} {r : Hy (Score m ℝ)} (k : s.Key r)
include k

theorem pitchNormal : Models (b.pitchNormal s) (w.pitchNormal r) := by
  intro g _ x hx
  unfold Roll.pitchNormal
  apply read_swap
  · apply k.horns.mono
    intro i e
    conv_lhs => dsimp only; rw [← e]
  · zread [hx, fun j => c.yawHard j (k.hard j)]

theorem pitchExc : Models (b.pitchExc s) (w.pitchExc r) := by
  intro g _ x hx
  unfold Roll.pitchExc
  apply read_swap
  · apply k.halves.mono
    intro i e
    unfold Score.halves at e
    conv_lhs => dsimp only; rw [← e]
  · zread [hx, fun j => c.yawHard j (k.hard j)]

theorem listen : Models (b.listen s) (w.listen r) := by
  intro g _ x hx
  unfold Roll.listen
  apply read_swap
  · apply ((k.horns.and k.pegs).and k.anchor).mono
    rintro i ⟨⟨e,p⟩,a⟩
    conv_lhs => dsimp only; rw [← e, ← p, ← a]
  · zread [hx, c.phys, c.q, c.pitchNormal k, c.pitchExc k,
      c.listenMask s.anchor, (k.mask s.anchor).rd]

theorem driver : Reads (b.driver s) (w.driver r) := by
  unfold Roll.driver
  apply read_swap
  · apply (k.anchor.and k.driver).mono
    intro i e
    conv_lhs => rw [← e.1, ← e.2]
  · cases s.driver with
    | none => exact .zero
    | some h =>
      exact (k.mask h).rd.mul (c.listenMask h (Set.mem_univ _) (c.angle _))

theorem beta : Reads (b.beta s) (w.beta r) := by
  unfold Roll.beta
  apply read_swap
  · apply k.pattern.mono
    intro i e
    conv_lhs => rw [← e]
  · cases s.pattern
    · exact c.alpha
    · exact c.pitch
    · exact c.pitch.mul c.root
    · exact c.pitch
    · exact c.pitch

theorem base : Reads (b.base s) (w.base r) := by
  unfold Roll.base
  apply read_swap
  · apply (k.anchor.and k.pattern).mono
    intro i e
    conv_lhs => rw [← e.1, ← e.2]
  · cases s.pattern
    · exact c.hard _
    · exact c.phys
    · exact c.phys.mul c.q
    · exact c.phys.mul c.q
    · exact ((c.turn.mul (k.mask _).rd).mul (c.soft _)).mul (c.pitch.pow 2)

theorem ratio : Reads (b.ratio s) (w.ratio r) := by
  unfold Roll.ratio
  apply read_swap
  · apply ((k.anchor.and k.sec).and
      ((k.hard s.anchor).pool.and (k.hard s.anchor).vertex)).mono
    rintro i ⟨⟨e,q⟩,p,v⟩
    conv_lhs => dsimp only; rw [← e, ← q, ← p, ← v]
  · have z := c.weight s.anchor (s.hard s.anchor).pool (s.hard s.anchor).vertex
      .one (k.hard s.anchor).slot
    zread [z,c.ref]
    exact fun _ => c.ref_ne _ _

theorem model : Models (b.model s) (w.model r) := by
  intro g _ x hx
  unfold Roll.model
  apply read_swap
  · apply (k.anchor.and k.pattern).mono
    intro i e
    conv_lhs => dsimp only; rw [← e.1, ← e.2]
  · cases s.pattern
    · exact c.plane (k.hard s.anchor) (Set.mem_univ _) hx
    · exact c.pitchNormal k (Set.mem_univ _) (c.angle _)
    · dsimp only
      zread [c.pitchNormal k, c.pitchExc k, c.angle]
    · exact c.pitchExc k (Set.mem_univ _) (c.angle _)
    · dsimp only
      zread

end
end Copy

section
variable (w : Roll m ℝ)

def singR (r : Score m ℝ) (red : Bool) (h : Hue m) (a : Coord ℝ) : ℂ :=
  if red then Complex.exp (w.song h (r.hard h) a * Complex.I)
  else Complex.exp (((2 * Real.pi * (r.mask h * w.mask h a.1) : ℝ) : ℂ) * Complex.I)

def voiceR (r : Score m ℝ) (red : Bool) (h : Hue m) (x : Vec ℝ) : ℂ :=
  let t := (w.wing h).chart
  ∑ j, (t.share j x : ℂ) * w.singR r red h (t.back j x)

def toneR (r : Score m ℝ) (red : Bool) (x : Vec ℝ) : ℂ :=
  ∏ h ∈ (if red then r.pegs else r.masks), w.voiceR r red h x

end

omit [Request] [Design] [Forecast] in
theorem prod_cast {ι : Type} (u : Finset ι) {f : ι → KC} {g : Hy (ι → ℂ)}
    (h : ∀ i, Reads (f i) (g i)) :
    Reads (∏ i ∈ u, f i) (∏ i ∈ u, g i) := by
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .one
  | @insert i u ni ih =>
    simp only [Finset.prod_insert ni]
    exact (h i).mul ih

namespace Copy
variable {b : Roll m K} {w : Hy (Roll m ℝ)} (c : b.Copy w)
variable {s : Score m K} {r : Hy (Score m ℝ)} (k : s.Key r)
include c k

theorem sing (red h) : Models (b.sing s red h) (w.singR r red h) := by
  unfold Roll.sing singR
  zread [c.song h (k.hard h), (k.mask h).rd, c.mask h]

theorem voice (red h) : Models (b.voice s red h) (w.voiceR r red h) := by
  unfold Roll.voice chart voiceR
  zread [c.sing k red h, (c.wing h).chart.back, (c.wing h).chart.share]

theorem tone (red) : Models (b.tone s red) (w.toneR r red) := by
  intro x _ a ha
  unfold Roll.tone Score.active toneR
  apply read_swap
  · apply (k.pegs.and k.masks).mono
    intro i e
    conv_lhs => dsimp only; rw [← e.1, ← e.2]
  · exact prod_cast _ fun h => c.voice k red h (Set.mem_univ _) ha

end Copy
end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Head
