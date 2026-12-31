module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Rack.Peak
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Boiler
import OAI.NumberTheory.Langlands.BlochKato.Pump.Rounding
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.ScoreComplete
import Mathlib.Tactic.LinearCombination

/-!
# Raw frame image: the seat

Aside from centering and placement support, the stabilized stage requires
parallelism to a temperature rail. This is preserved by coarsening.
-/

@[expose] public noncomputable section

open OAI.Combinatorics.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

open ArithmeticIntersections.Packet

def rail (p : Place (T.f A)) (t) := (T.C.amb.line p.wires t).val

structure Seat (p : Place (T.f A)) (X : Score2 F.Generic) : Prop where
  mean : X.mean = 0
  holds : Holds p.wires X
  level (t) : pairing X (T.rail p t) + pairing X (T.rail p (-t)) = 0

variable [RackAPI]

lemma seat (p : Place (T.f A)) (x) : T.Seat p (T.C.draw p x) where
  mean := T.C.mean_draw ..
  holds := (T.cv.draw_on p x).2
  level := T.cv.stab.parallel p x

lemma bottom (p : Place (T.f A)) : Holds p.wires (0 : Score2 F.Generic) := by
  rw [← T.cv.draw_zero p]
  exact (T.seat p _).holds

lemma rail_nonpos (p : Place (T.f A)) (X) (t) :
    pairing (T.rail p t) X + pairing (T.rail p (-t)) X ≤ 0 := by
  have reg := (T.cv.draw_on p 0).1
  have d a b : dist (T.rail p a) (T.rail p b) =
      |a-b| * dist (T.rail p 1) 0 := T.cv.amb.dist_line a b reg
  have z : T.rail p 0 = 0 := congrArg Centered.val (T.cv.amb.line_zero reg)
  have e : interp (T.rail p t) (T.rail p (-t)) (1/2) = T.rail p 0 := by
    rw [eq_comm, ← dist_eq_zero]
    apply dist_interp_eq_zero (by norm_num) (by norm_num) <;>
      rw [d, d, show t - -t = 2*t by ring, abs_mul] <;>
      norm_num <;> exact le_of_eq (by ring)
  have w := pairing_interp_ge (T.rail p t) (T.rail p (-t)) X (t := 1/2)
    (by norm_num) (by norm_num)
  rw [e, z, zero_pairing] at w
  linarith

variable {T} {p : Place (T.f A)} {X Y : Score2 F.Generic}

lemma Seat.pull (h : T.Seat p X) :
    ∃ y : State T.Y A, T.C.draw p (T.load y) = X := by
  let x : Centered F.Generic := ⟨X, h.mean⟩
  have hs : Holds p.wires x := by
    constructor <;> intro g hg
    · ext1; exact h.holds.1 g hg
    · ext1; exact h.holds.2 g hg
  obtain ⟨z, e⟩ := T.cv.stab.surj (T.f A) p x hs h.level
  obtain ⟨y, rfl⟩ := T.onto A z
  exact ⟨y, congrArg Centered.val e⟩

variable {f : ℝ → ℝ} {hf : Monotone f}

omit [RackAPI] [Scene F] [Gates F] in
lemma rotate_map {H : Type} [Group H] [MulAction H F.Generic] [RankAction H F.Generic]
    [ActsOnScores H] (g : H)
    (e : Y.toScore = X.map f hf) : (g • Y).toScore = (g • X).map f hf := by
  rw [Score2.toScore_smul, Score2.toScore_smul, Score.smul_eq, e,
    RankMono.mapScore_map, Score.smul_eq]

omit [RackAPI] [Scene F] [Gates F] in
lemma fixes_map {H : Type} [Group H] [MulAction H F.Generic] [RankAction H F.Generic]
    [ActsOnScores H] {g : H} (e : Y.toScore = X.map f hf) (z : g • X = X) :
    g • Y = Y := by
  ext1
  rw [rotate_map g e, z, ← e]

lemma Seat.map (h : T.Seat p X) (e : Y.toScore = X.map f hf) (mean : Y.mean = 0) :
    T.Seat p Y where
  mean := mean
  holds := ⟨fun g hg => fixes_map e (h.holds.1 g hg), fun g hg => fixes_map e (h.holds.2 g hg)⟩
  level t := by
    have m a : (T.rail p a).mean = 0 := (T.C.amb.line p.wires a).mean_zero
    rw [pairing_comm Y, pairing_comm Y, Score2.pairing_eq, Score2.pairing_eq]
    refine parallel_map _ _ _ _ (m _) (m _) ?_ ?_ e
    · intro x
      have w := T.rail_nonpos p (.ind x) t
      rw [Score2.pairing_eq, Score2.pairing_eq] at w
      exact w
    · have w := h.level t
      rw [pairing_comm X, pairing_comm X, Score2.pairing_eq, Score2.pairing_eq] at w
      exact w

lemma remap {r : T.Frame A} {x} (e : Y.toScore = (T.draw r x).map f hf)
    (mean : Y.mean = 0) :
    ∃ y, T.draw r y = Y ∧ ∀ a : Gate A A, push a x = x → push a y = y := by
  have j := rotate_map r.g⁻¹ e
  rw [draw, inv_smul_smul] at j
  have m : (r.g⁻¹ • Y).mean = 0 := by rw [Score2.toScore_smul, Score.mean_smul, mean]
  obtain ⟨y, z⟩ := ((T.seat r.p _).map j m).pull
  have k : T.draw r y = Y := by rw [draw, z, smul_inv_smul]
  refine ⟨y, k, fun a h => T.inj r ?_⟩
  obtain ⟨g, w⟩ := T.turn r r a
  rw [w, k]
  exact fixes_map e (by rw [← w, h])

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Peak recovery into the frame image

The peak holds placement support by rigidity, and interacts
linearly with the rail by opposing tests.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

open ArithmeticIntersections.Packet FinLaw

variable [F.Sound] [RackAPI]

omit [F.Sound] in
lemma rail_cost (p : Place (T.f A)) (t) :
    T.rail p t ∈ T.domain ∧ T.D.fee (T.rail p t) = 0 := by
  have eq : T.rail p t = T.C.draw p (anchor T.C.X _ t) := (T.cv.draw_anchor ..).symm
  have w (i) : T.rail p t ∈ (T.D.g F.free i).dom ∧ T.D.g F.free i (T.rail p t) = 0 := by
    have l : (T.C.free.side i).Law := by
      cases i
      · exact T.cv.free.law.h
      · exact T.cv.free.law.v
    have d := T.cv.free.draw (T.f A) i
    rw [eq, T.g_eq, ← d.eq, (l.anchor ..).2, mul_zero]
    exact ⟨(d.mem ..).mp (l.anchor ..).1, rfl⟩
  refine ⟨⟨(w _).1, (w _).1⟩, ?_⟩
  rw [Deck.fee, (w _).2, (w _).2, add_zero, neg_zero]

lemma match_ge (i d X Y) : pairing X Y ≤ T.D.matchlit i d X Y := by
  rw [Deck.matchlit, pairing, pairing, T.D.view_norm, T.D.view_norm]
  gcongr
  exact T.D.view_dist ..

namespace Cloud

variable {T} {r : T.Frame A} {C : T.Cloud A} {X Y : Score2 F.Generic}

lemma Peak.center (h : C.Peak r X) : X.mean = 0 := by
  have w t : 0 ≤ t * X.mean := by
    let Z : Score2 F.Generic := Score2.addConst 0 t
    have ax (i) := (T.D.fine_zero.fit i).mem
    have p := h.bound Z
      ⟨(T.D.shift_dom ..).mpr (ax _), (T.D.shift_dom ..).mpr (ax _)⟩
    have e : T.D.fee Z = 0 := by
      unfold Z
      rw [Deck.fee, T.D.shift_free _ (ax _), T.D.shift_free _ (ax _)]
      exact T.D.fee_zero
    have m : C.score r Z = C.score r 0 := by
      simp [score, Z, Dart.read, T.match_shift, T.mean]
    rw [gain, e, zero_div, sub_zero, m, C.score_zero,
      pairing_comm, pair_shift, zero_pairing, zero_add] at p
    exact p
  linarith only [w 1, w (-1)]

lemma Peak.rail {p : Place (T.f A)} (h : C.Peak ⟨p, 1⟩ X) (t) :
    pairing X (T.rail p t) + pairing X (T.rail p (-t)) = 0 := by
  have b a : C.score ⟨p, 1⟩ (T.rail p a) ≤ pairing X (T.rail p a) := by
    simpa [gain, (T.rail_cost ..).2] using h.bound _ (T.rail_cost p a).1
  apply le_antisymm
  · rw [pairing_comm X, pairing_comm X]; exact T.rail_nonpos ..
  apply le_trans _ (add_le_add (b t) (b (-t)))
  rw [score, score, ← expect_add]
  apply expect_nonneg
  intro a _
  rw [Dart.read, Dart.read, T.plain]
  apply le_trans _ (add_le_add (T.match_ge ..) (T.match_ge ..))
  rw [pairing_comm (T.rail p t), pairing_comm (T.rail p (-t)), (T.seat p _).level]

lemma Peak.rotate {H : Type} [Group H] [MulAction H F.Generic] [RankAction H F.Generic]
    [ActsOnScores H] (h : C.Peak r X) (r') (g : H)
    (e : ∀ x, T.draw r' x = g • T.draw r x)
    (d : ∀ i b V W, dist (T.D.view i b (g • V)) (T.D.view i b (g • W)) =
      dist (T.D.view i b V) (T.D.view i b W))
    (pot : ∀ i V, F.free.pot i (g • V) = F.free.pot i V)
    (mem : ∀ i V, g • V ∈ (F.free.pot i).dom ↔ V ∈ (F.free.pot i).dom) :
    C.Peak r' (g • X) := by
  have m V : g • V ∈ T.domain ↔ V ∈ T.domain :=
    and_congr (mem _ _) (mem _ _)
  have n (V : Score2 F.Generic) : dist (g • V) 0 = dist V 0 := by
    calc
      _ = dist (g • V) (g • 0) := by rw [Score2.smul_zero]
      _ = _ := Score2.dist_smul ..
  have j V : C.gain r' (g • V) = C.gain r V := by
    simp only [gain, score, Dart.read, e, Deck.matchlit, pairing, T.D.view_norm, d, n, Deck.fee,
      T.g_eq, pot]
  refine ⟨(m X).2 h.mem, by rw [j, h.eq, n], ?_⟩
  intro Y hy
  obtain ⟨V, rfl⟩ : ∃ V, g • V = Y := ⟨_, smul_inv_smul ..⟩
  rw [j, pairing, n, n, Score2.dist_smul]
  exact h.bound V ((m V).1 hy)

omit [F.Sound] [RackAPI] in
lemma Peak.unique (h : C.Peak r X) (h' : C.Peak r Y) : X = Y := by
  have a := h.bound Y h'.mem
  have b := h'.bound X h.mem
  rw [h'.eq, pairing] at a
  rw [h.eq, pairing, dist_comm Y X] at b
  rw [← dist_eq_zero]
  nlinarith only [a, b]

lemma Peak.turn (h : C.Peak r X) (r') (g : Circuit)
    (e : ∀ x, T.draw r' x = g • T.draw r x) :
    C.Peak r' (g • X) :=
  h.rotate r' g e (fun i d => (T.window i d).gate.dist_view g 1)
    (fun _ _ => F.free_circuit ..) (fun _ _ => F.free_circuit_mem ..)

lemma Peak.seat {p : Place (T.f A)} (h : C.Peak ⟨p, 1⟩ X) : T.Seat p X where
  mean := h.center
  holds := by
    constructor
    · intro g hg
      have e x : T.draw ⟨p, 1⟩ x = g • T.draw ⟨p, 1⟩ x := by
        rw [T.plain]; exact ((T.seat p _).holds.1 g hg).symm
      exact (h.rotate _ g e (fun i d => (T.window i d).ren.dist_view g 1)
        (fun _ _ => F.free_sym ..) (fun _ _ => F.free_sym_mem ..)).unique h
    · intro g hg
      have e x : T.draw ⟨p, 1⟩ x = g • T.draw ⟨p, 1⟩ x := by
        rw [T.plain]; exact ((T.seat p _).holds.2 g hg).symm
      exact (h.turn _ g e).unique h
  level := h.rail

lemma Peak.draw (h : C.Peak r X) : ∃ x, T.draw r x = X := by
  have w := h.turn ⟨r.p, 1⟩ r.g⁻¹ (fun x => by rw [T.plain, Rack.draw, inv_smul_smul])
  obtain ⟨x, e⟩ := w.seat.pull
  exact ⟨x, by rw [Rack.draw, e, smul_inv_smul]⟩

end Cloud
end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump

/-!
## Recovery for the Workshop fixture

Round raw peaks through finite steps. Applying peak recovery to the
pressure cloud supplied by a patrol on fine states, we recover
station peak through arbitrarily small slack in the required width.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Section Section.Fam Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {F : Fam B.D} [Scene F] [Gates F]
  {A A' : Lab finiteKit}

namespace Rack

variable (T : Rack F)

lemma fee_bound {Y Z} {k} (hy : Y ∈ T.domain) (hz : T.D.Fit Z k) :
    T.D.fee Z - T.D.fee Y ≤ 2 * k * dist Y Z := by
  rw [dist_comm, Deck.fee, Deck.fee]
  linear_combination (hz false).le hy.1 + (hz true).le hy.2

variable [F.Sound] [RackAPI]

lemma round_at {r : T.Frame A} {x k v} (hx : T.D.Fit (T.draw r x) k)
    (vk : k ≤ v) (hv : 0 < v) (hr : (T.draw r x).InRange (-v) v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ y, T.Fine y v ∧ T.D.Fit (T.draw r y) k ∧ dist x y ≤ ε ∧
      ∀ a : Gate A A, push a x = x → push a y = y := by
  obtain ⟨Y, f, hf, e, m, g, h, d⟩ := round F.basic.rk_top _ (T.mean r x) hv hr he
  obtain ⟨y, rfl, w⟩ := remap e m
  have t := hx.map hf e
  rw [T.dist_draw] at d
  exact ⟨y, (T.fine_iff r).2 ⟨t.mono vk, g, h⟩, t, d, w⟩

variable {T}

lemma Cloud.recover {r} (C : T.Cloud A) (f : Concave (Score2 F.Generic)) (dom : f.dom = T.domain)
    (h : ∀ Y ∈ T.domain, f Y = C.gain r Y) :
    ∃ y, T.draw r y = f.prox 1 0 ∧
    ∀ ε : ℝ, 0 < ε → ∃ a, T.Fine a C.v ∧ Root f (T.draw r a) ε ∧
      ∀ g : Gate A A, push g y = y → push g a = a := by
  have p := C.peak f dom h
  obtain ⟨y, eq⟩ := p.draw
  rw [← eq] at p
  refine ⟨y, eq, fun ε he => ?_⟩
  have v := C.pos
  have t := C.small.1
  let L := C.v + 2*C.v / C.t + C.v
  have m : 0 < L := by unfold L; positivity
  obtain ⟨a, n, b, d, w⟩ := T.round_at p.fit le_rfl v p.range (div_pos he m)
  let X := T.draw r y
  let Z := T.draw r a
  have z := b.dom
  refine ⟨a, n, ⟨dom.symm ▸ z, ?_⟩, w⟩
  have gap : dist Z 0 ^ 2 / 2 - dist X 0 ^ 2 / 2 ≤ C.v * dist X Z := by
    have i : dist Z 0 ≤ C.v := (n.draw r).norm
    have j : dist Z 0 - dist X 0 ≤ dist X Z := by
      rw [dist_comm X Z]
      exact sub_le_iff_le_add.mpr (dist_triangle ..)
    linear_combination mul_le_mul_of_nonneg_left j (dist_nonneg (x:=Z) (y:=0)) +
      mul_le_mul_of_nonneg_right i (dist_nonneg (x:=X) (y:=Z)) +
      sq_nonneg (dist Z 0 - dist X 0) / 2
  have j := T.fee_bound p.mem b
  have i : dist X Z * L ≤ ε := (le_div_iff₀ m).mp (by unfold X Z; rw [T.dist_draw]; exact d)
  rw [slack, f.M_eq zero_lt_one, ← eq, h _ p.mem, h _ z,
    gain, gain, mul_one, dist_comm 0 X, dist_comm 0 Z]
  unfold L at i
  linear_combination i + gap + C.score_lip r X Z + j/C.t

lemma recovers (T : Rack F) : T.boiler.Recovers := by
  intro s A k δ _ z x v r f hv _ hz hx w
  have b (o : Option Bool) : T.Fine (pick z x o) v := by cases o <;> assumption
  let dart (j : k.I × Option Bool) (c : (k.band j.1).Cell) : T.Dart A v := {
    i := (k.band j.1).i
    d := (k.band j.1).d c
    x := push (k.fire j.1 j.2 c) (pick z x j.2)
    fine := T.fine_push _ (b _)
  }
  have t : s (-10) ≤ 1 / 2 := by
    rw [le_div_iff₀ zero_lt_two, ← s.zero]
    exact ((s.cap _).mul s.two).atMost _
  let C : T.Cloud A := {
    v := v
    pos := hv
    p := (k.law δ).bind (fun j => (k.band j.1).p.map (dart j))
    t := s (-10)
    small := ⟨s.pos _, t⟩
  }
  have e Y : C.score r Y = T.boiler.aim r k δ z x Y := by
    simp only [Cloud.score, C, FinLaw.expect_bind, FinLaw.expect_map]
    rfl
  apply C.recover _ w.dom
  intro Y hy
  erw [Cloud.gain, e, w.val _ (w.dom.symm ▸ hy), Deck.fee, neg_div, sub_neg_eq_add]
  exact add_comm ..

end Rack
end OAI.NumberTheory.Langlands.BlochKato.Pump
