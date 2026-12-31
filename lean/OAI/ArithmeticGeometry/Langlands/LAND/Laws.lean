module
public import OAI.ArithmeticGeometry.Langlands.LAND.Room
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Further law calculations for a room of labels. -/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands
open scoped Ac
open _root_.MeasureTheory Set

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {m : S.Label X A} {n : S.Label Y B} {p : S.Label Z D}


open Meter
variable [S.Complete] [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace D]
  {R : Room S}

omit [StandardBorelSpace D] in
theorem pair_law_read_left {m' : S.Label X D} {f} (h : m.Sep n) (r : m.Read m' f) :
    (m'.pair n).law = (m.pair n).law.map (Prod.map f id) :=
  ((h.joint.left.trans (r.push _)).prod h.joint.right).law_eq

private theorem cw {μ ν : Measure ((ℝ × ℝ) × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ,
      let f := Prod.map (fun x ↦ a * x.1 + b * x.2) id
      μ.map f = ν.map f) :
    μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  let a := L ((1,0),0)
  let b := L ((0,1),0)
  let f := Prod.map (fun x : ℝ × ℝ ↦ a * x.1 + b * x.2) (@id ℝ)
  let g (p : ℝ × ℝ) := p.1 + L (0,p.2)
  have e : ⇑L = g ∘ f := by
    ext ⟨⟨x,y⟩,z⟩
    change _ = a * x + b * y + L (0,z)
    have q : ((x,y),z) = x • (((1,0),0) : (ℝ × ℝ) × ℝ) + y • ((0,1),0) + (0,z) := by
      ext <;> simp
    rw [q, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm x, mul_comm y]
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    e, ← Measure.map_map hg hf, ← Measure.map_map hg hf]
  rw [show μ.map f = ν.map f from h a b]

/-- A joint law is clear if every linear combination is clear. -/
theorem Room.clear_prod {m : S.Label X (ℝ × ℝ)} (hm : R.Mem m)
    (h : ∀ a b : ℝ, ∃ p, R.Clear p ∧ m.Read p (fun x ↦ a * x.1 + b * x.2)) :
    R.Clear m := by
  refine clear_of_real hm ?_
  intro Y n hn
  refine cw ?_
  intro a b
  obtain ⟨p,hp,r⟩ := h a b
  dsimp only
  rw [← pair_law_read_left (hm.sep hn) r, hp.pair_left hn, r.law_eq,
    ← Measure.map_prod_map _ _ r.measurable measurable_id, Measure.map_id]


theorem pair_law_iso_left (h : m.Sep n) (e : IsoA X Z) :
    ((m.iso e).pair n).law = (m.pair n).law := by
  rw [pair_law_swap (sep_of_iso e h.symm), pair_law_iso h.symm, ← pair_law_swap h.symm]

/-- Evaluate an expression on a joint of three labels. -/
theorem map_triple {E : Type} [MeasurableSpace E]
    (a : m.Sep n) (b : m.Sep p) (c : n.Sep p)
    {F : (A × B) × D → E} (h : Measurable F) :
    ((m.pair n).pair p).law.map F =
    (m.pair (n.pair p)).law.map (fun z ↦ F ((z.1,z.2.1),z.2.2)) := by
  rw [law_assoc a b c]
  exact Measure.map_map h (by fun_prop)

theorem map_triple_rot {E : Type} [MeasurableSpace E]
    (a : m.Sep n) (b : m.Sep p) (c : n.Sep p)
    {F : (A × B) × D → E} (h : Measurable F) :
    ((m.pair n).pair p).law.map F =
    ((p.pair m).pair n).law.map (fun z ↦ F ((z.1.2,z.2),z.1.1)) := by
  rw [pair_law_swap (b.pair_left c a).symm,
    map_triple b.symm c.symm a (by fun_prop)]
  exact Measure.map_map h (by fun_prop)

section Signed
variable {m : S.Label X ℝ} {n : S.Label Y ℝ} {p : S.Label Z ℝ}
  {W : C} {q : S.Label W ℝ} {d : S.Label (X ⊗ₒ Y) ℝ}

/-- The sum in separate positions is a third label, up to wire iso. -/
def SumLaw (m : S.Label X ℝ) (n : S.Label Y ℝ) (q : S.Label W ℝ) : Prop :=
  ∃ e : IsoA W (X ⊗ₒ Y), (m.pair n).Read (q.iso e) (fun x ↦ x.1 + x.2)

/-- Compare evaluating x−y+z by combining first two vs outer two. -/
theorem signed_pos (a : R.Mem m) (b : R.Mem n) (c : R.Mem p) (h : R.Mem q)
    (hd : (m.pair n).Read d (fun x ↦ x.1 - x.2)) (hq : SumLaw p m q) :
    (d.pair p).law.map (fun x ↦ x.1 + x.2) =
    (q.pair n).law.map (fun x ↦ x.1 - x.2) := by
  obtain ⟨e,r⟩ := hq
  rw [pair_law_read_left ((a.pair b).sep c) hd, ← pair_law_iso_left (h.sep b) e,
    pair_law_read_left ((c.pair a).sep b) r]
  rw [Measure.map_map, Measure.map_map, map_triple_rot (a.sep b) (a.sep c) (b.sep c)]
  · congr 1
    ext
    dsimp
    ring
  all_goals fun_prop

theorem signed_neg (a : R.Mem m) (b : R.Mem n) (c : R.Mem p) (h : R.Mem q)
    (hd : (m.pair n).Read d (fun x ↦ x.1 - x.2)) (hq : SumLaw n p q) :
    (d.pair p).law.map (fun x ↦ x.1 - x.2) =
    (m.pair q).law.map (fun x ↦ x.1 - x.2) := by
  obtain ⟨e,r⟩ := hq
  rw [pair_law_read_left ((a.pair b).sep c) hd, ← pair_law_iso (a.sep h) e,
    pair_law_read (a.sep (b.pair c)) r]
  rw [Measure.map_map, Measure.map_map, map_triple (a.sep b) (a.sep c) (b.sep c)]
  · congr 1
    ext
    dsimp
    ring
  all_goals fun_prop
end Signed


/-! ## Marginals of a triple law -/

namespace Room.Mem
variable (a : R.Mem m) (b : R.Mem n) (c : R.Mem p)
include a b

theorem pair_fst :
    (m.pair n).law.map Prod.fst = m.law :=
  (a.sep b).joint.left.law_eq.symm.trans (m.cyl_law b.pos)

theorem pair_snd :
    (m.pair n).law.map Prod.snd = n.law :=
  (a.sep b).joint.right.law_eq.symm.trans (n.lcyl_law a.pos)

include c

theorem triple12 :
    (m.pair (n.pair p)).law.map (fun z ↦ (z.1,z.2.1)) = (m.pair n).law :=
  (map_triple (a.sep b) (a.sep c) (b.sep c) measurable_fst).symm.trans
    ((a.pair b).pair_fst c)

theorem triple13 :
    (m.pair (n.pair p)).law.map (fun z ↦ (z.1,z.2.2)) = (m.pair p).law :=
  (pair_law_read (a.sep (b.pair c)) (b.sep c).joint.right).symm.trans
    (pair_law_lcyl (a.sep c) b.pos)

theorem triple23 :
    (m.pair (n.pair p)).law.map Prod.snd = (n.pair p).law :=
  a.pair_snd (b.pair c)

theorem triple_read {E : Type} [MeasurableSpace E]
    {q : S.Label (X ⊗ₒ Y) E} {f} (h : (m.pair n).Read q f) :
    (m.pair (n.pair p)).law.map (fun z ↦ (f (z.1,z.2.1),z.2.2)) = (q.pair p).law := by
  rw [pair_law_read_left ((a.pair b).sep c) h]
  have := h.measurable
  exact (map_triple (a.sep b) (a.sep c) (b.sep c)
    (show Measurable (Prod.map f id) from by fun_prop)).symm
end Room.Mem
end OAI.ArithmeticGeometry.Langlands.LAND
