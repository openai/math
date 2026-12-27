module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Transverse

/-!
# Propagating grid cells

Strict macro-length, comparator and energy calculus, together with
transversality. As in Ad G, we maintain exact resolved squares,
enlarging the retaining band by a controlled constant at each step.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Cell

open Stitch Obj Roll

variable {ι : Type} {e : Macro ι} {I : Span}

local notation "view" n:arg x:arg => Obj.digits (Roll.full x) (Strip.outer (test e n))

private structure Cell (n : ℕ) (a x y b : e.Roll I (Fin 2)) : Prop where
  edge : x.Edge y
  square : Facet I.width (·.digits (e.test n).outer) a.full x.full y.full b.full

variable {n : ℕ} {u v w a b : e.Roll I (Fin 2)}

private lemma gap (x y : e.Roll I (Fin 2)) : x.full ≤ y.full.shift I.width :=
  y.caps_full.gap x.caps_full

/-- Two neighboring cells. Make the new cell below them. -/
private lemma down (ht : 0 < I.width)
    (p : Cell n (u.low v) u v a) (q : Cell n (v.low w) v w b) :
    Cell (n+20) ((u.low v).low (v.low w)) (u.low v) (v.low w) v := by
  -- New edge from comparing the two old edges.
  refine ⟨p.edge.low_pair q.edge, ?_⟩
  rw [full_low]
  -- Saturation of the new square follows from just one lower bound.
  refine Facet.down (e.full_test _) ht (gap _ _) (gap _ _) ?_
    p.square.right q.square.left

  -- Compare each old edge with a copy of v. Not quite low edges,
  -- but quiet for unit weight; the opposite inequalities on these two
  -- columns mean that the cheap directions are set up for crossing.
  have hv := p.edge.right
  have self : (v.low v).full = v.full := by rw [full_low, inf_idem]

  have cost (i : ι) : ((v.low v).p i).SPD (v.p i) 4 := by
    have h := hv.spd i
    exact (h.from_low h).mono (by norm_num)

  have h := Transverse.crossings (p.edge.quiet_one.low hv.quiet) (hv.quiet.low q.edge.quiet_one)
    (fun i => (cost i).to_low_right _) (fun i => (cost i).to_low_left _) n
  rw [self, d2_self, add_zero, d2_comm (view n v),
    p.square.lo_right (e.full_test _), q.square.lo_left (e.full_test _)] at h
  exact h

/-- Analogous step upwards. -/
private lemma up (ht : 0 < I.width)
    (p : Cell n a u v (u.high v)) (q : Cell n b v w (v.high w)) :
    Cell (n+20) v (u.high v) (v.high w) ((u.high v).high (v.high w)) := by
  refine ⟨p.edge.high_pair q.edge, ?_⟩
  rw [full_high (u.high v) (v.high w)]
  refine Facet.up (e.full_test _) ht (gap _ _) (gap _ _) ?_
    p.square.right_top q.square.left_top

  have hv := p.edge.right
  have self : (v.high v).full = v.full := by rw [full_high, sup_idem]

  have cost (i : ι) : (v.p i).SPD ((v.high v).p i) 4 := by
    have h := hv.spd i
    exact (h.to_high h).mono (by norm_num)

  have h := Transverse.crossings (hv.quiet.high q.edge.quiet_one) (p.edge.quiet_one.high hv.quiet)
    (fun i => (cost i).from_high_left _) (fun i => (cost i).from_high_right _) n
  rw [self, d2_self, zero_add, d2_comm (view n (v.high w)),
    p.square.hi_right (e.full_test _), q.square.hi_left (e.full_test _), d2_comm] at h
  exact h

variable {N : ℤ} {C : ℝ} {P : ℤ → e.Roll I (Fin 2)}
variable (h : PathShape N C P)
variable {i j k l : ℤ}

local notation "W" => weave Roll.low Roll.high P

include h

private lemma cell (hi₀ : -N ≤ i) (hi₁ : i ≤ N)
    (hj₀ : -N ≤ j) (hj₁ : j ≤ N) :
    Cell (resolution N) (W i j) (W i (j+1)) (W (i+1) j) (W (i+1) (j+1)) := by
  have g :
      Cell (2 + 20 * (i+j).natAbs) (W i j) (W i (j+1)) (W (i+1) j) (W (i+1) (j+1)) := by
    refine Stitch.cell (q := fun d => Cell (2 + 20*d)) ?_ ?_ ?_ hi₀ hi₁ hj₀ hj₁
    · intro k kl kh
      refine ⟨h.edge k ⟨kl,kh⟩, ?_⟩
      rw [full_low, full_high]
      exact h.square k ⟨kl,kh⟩
    · rintro d _ _ _ _ _ _ _ rfl rfl p q
      rw [Nat.mul_succ, ← add_assoc]
      exact down h.width p q
    · rintro d _ _ _ _ _ _ _ rfl rfl p q
      rw [Nat.mul_succ, ← add_assoc]
      exact up h.width p q

  exact ⟨g.edge, facet_test (by unfold resolution; omega) g.square⟩

private lemma nodes (hi : i ∈ Set.Icc (-N) N) (hj : j ∈ Set.Icc (-N) N) :
    (W i j).Node :=
  Stitch.all (p := fun _ => Roll.Node)
    (fun k a b => h.nodes k ⟨a,b⟩) (fun p q => ⟨p.low q, p.high q⟩)
    hi.1 (hi.2.trans (le_add_of_nonneg_right zero_le_one))
    hj.1 (hj.2.trans (le_add_of_nonneg_right zero_le_one))

/-- Pair estimates on the whole grid. -/
private lemma pair (hi : i ∈ Set.Icc (-N) N) (hj : j ∈ Set.Icc (-N) N)
    (hk : k ∈ Set.Icc (-N) N) (hl : l ∈ Set.Icc (-N) N) :
    (W i j).Tame (W k l) (C + 100*N + 100) ∧
    (W i j).Tiny (W k l) (C + 100*N + 100) := by
  let good (d : ℕ) (x y : e.Roll I (Fin 2)) := x.Tame y (C + d) ∧ x.Tiny y C
  let d := (i+j-1).natAbs + (k+l-1).natAbs
  rcases hi with ⟨hi₀, hi₁⟩
  rcases hj with ⟨hj₀, hj₁⟩
  rcases hk with ⟨hk₀, hk₁⟩
  rcases hl with ⟨hl₀, hl₁⟩
  have g : good d (W i j) (W k l) := by
    refine Stitch.pair (p := good) ?_ ?_ ?_
      hi₀ (by omega) hj₀ (by omega) hk₀ (by omega) hl₀ (by omega)
    · intro a b i₁ i₂ j₁ j₂
      exact ⟨(h.tame a ⟨i₁,i₂⟩ b ⟨j₁,j₂⟩).mono (by simp),
        h.tiny a ⟨i₁,i₂⟩ b ⟨j₁,j₂⟩⟩
    · intro m x y z p q
      exact ⟨⟨p.1.from_low q.1 (by simp), p.2.from_low y⟩,
        ⟨p.1.from_high q.1 (by simp), p.2.from_high q.2⟩⟩
    · intro m x y z p q
      exact ⟨⟨(p.1.symm.from_low q.1.symm (by simp)).symm, p.2.to_low q.2⟩,
        ⟨(p.1.symm.from_high q.1.symm (by simp)).symm, p.2.to_high y⟩⟩

  have hd : (d : ℝ) ≤ 100*N + 100 := by
    exact_mod_cast (show (d : ℤ) ≤ 100*N + 100 by unfold d; omega)
  exact ⟨g.1.mono (by linarith), g.2.mono (by linarith [Nat.cast_nonneg (α := ℝ) d])⟩

public theorem path_grid :
    ∃ W', Grid N (C + 100 * N + 100) W' ∧ W' 0 1 = P 0 ∧ W' 1 0 = P 1 := by
  have hn : 0 ≤ N := zero_le_one.trans h.range
  have g := facets_to_grid hn (e.full_test (resolution N)) («W» := fun i j => (W i j).full)
    (fun _ _ a b c d => (cell h a b c d).square)

  refine ⟨W, {
    range := h.range, width := h.width
    bound := by linarith [h.bound, Int.cast_nonneg (R := ℝ) hn]
    nodes := fun _ _ => nodes h
    tame := fun _ _ _ _ a b c d => (pair h a b c d).1
    tiny := fun _ _ _ _ a b c d => (pair h a b c d).2
    edge := fun _ _ a b => (cell h a.1 a.2.le b.1 b.2.le).edge
    tiles := g.1
    len := fun _ _ a b => g.2.1 _ _ a.1 a.2 b.1 b.2
    retain := g.2.2
  }, center _ _ _ rfl, center _ _ _ rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Cell
