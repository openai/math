module

public import OAI.NumberTheory.Langlands.Loose
public import OAI.NumberTheory.Langlands.AR.Maps
public import OAI.NumberTheory.Langlands.AR.Quotients

/-!
# Subobjects and quotients on loose rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ} {R : AR n} {p : Policy}

namespace Segment

variable (s : R.Segment p) {g : R.G} (q : Sq s.g g)

/-- Nested interval flattened to an interval in the same ambient row. -/
@[instance_reducible]
def branch (ok : p.Allows (s.d q.lo) (s.d q.hi)) : R.Segment p :=
  ofSq (s.q.seq q) (by
    rw [Sq.seq_lo, Sq.seq_hi, ← s.d_add_fee, ← s.d_add_fee, s.coe_fee]
    exact ok.add ⟨s.ok.lo, s.ok.lo, s.ok.lo_zero, fun h => s.ok.lo_zero (by simp [h])⟩)

theorem branch_q (ok) : (s.branch q ok).q = s.q.seq q := rfl

theorem branch_d (ok) (V : Sb g) :
    (s.branch q ok).d V + s.d q.lo = s.d (q.pull V) := by
  let t := s.branch q ok
  have h : s.d q.lo + s.fee = (t.fee : EReal) := by
    rw [t.coe_fee, d_add_fee]
    exact congrArg (R.d s.x) (s.q.seq_lo q).symm
  have cancel : Function.Injective (fun x : EReal => x + s.fee) :=
    Function.LeftInverse.injective (g := (fun x : EReal => x - s.fee)) (fun _ => EReal.add_sub_cancel_right)
  apply cancel
  dsimp only
  rw [add_assoc, h, s.d_add_fee]
  exact (t.d_add_fee V).trans (congrArg (R.d s.x) (s.q.seq_pull q V))

theorem top_zero (hp : p = .zero) : s.d ⊤ = 0 := by
  subst p
  exact R.loose_top s.row

end Segment

variable (R p) (x : (R.loose p).C) (U : Sb ((R.loose p).gen x))

theorem loose_sub (hu : (R.loose p).d x U ≠ ⊥) (hu' : p = .zero → (R.loose p).d x U = 0) :
    ∃ (y : (R.loose p).C) (i : Mor y x), (R.loose p).Strict i ∧
      ((R.loose p).gen.map i).Monic ∧ ((R.loose p).gen.map i).range = U ∧
      ∀ {z} (f : Mor z x), ((R.loose p).gen.map f).range ≤ U → ∃ g, g ≫ₐ i = f := by
  let s := x.segment
  let V : Sb s.g := U
  let r := Sq.mono V.incl V.incl_monic
  have rl : r.lo = ⊥ := by simp [r]
  have rh : r.hi = V := by simp [r]
  have ok : p.Allows (s.d r.lo) (s.d r.hi) := by
    rw [rl, s.d_bot, rh]
    exact ⟨by simp, hu, fun _ => rfl, hu'⟩
  let t := s.branch r ok
  let i : Mor t.row x := looseSquare (aid s.x) V.incl (by
    change (s.q.seq r).Square s.q (R.gen.map (aid s.x)) V.incl
    rw [R.gen.map_aid]
    simpa only [Sq.seq_refl] using s.q.square_aid.horiz (Sq.square_mono V.incl V.incl_monic))
  refine ⟨t.row, i, ?_, V.incl_monic, V.range_incl, ?_⟩
  · change s.d V.incl.range + t.d V.incl.ker = t.d ⊤
    rw [V.range_incl, V.incl_monic.ker, t.d_bot, add_zero]
    simpa only [rl, s.d_bot, add_zero, Sq.pull_top, rh] using (s.branch_d r ok ⊤).symm
  · intro z f hf
    let a := (R.outer p).map f
    have ha : z.segment.q.Carries (s.q.seq r) (R.gen.map a) := by
      constructor
      · rw [Sq.seq_lo, rl, Sq.pull_bot]
        exact (square f).carries.lo
      · rw [Sq.seq_hi, rh]
        exact (square f).push_le_iff.mp (by rwa [Mor.push_top])
    refine ⟨looseLift a ha, R.outer_faithful p ?_⟩
    exact Mor.seq_aid a

theorem loose_quot (hu : (R.loose p).d x U ≠ ⊥) (hu' : p ≠ .all → (R.loose p).d x U = 0) :
    ∃ (y : (R.loose p).C) (q : Mor x y), (R.loose p).Strict q ∧
      ((R.loose p).gen.map q).Epic ∧ ((R.loose p).gen.map q).ker = U ∧
      ∀ {z} (f : Mor x z), U ≤ ((R.loose p).gen.map f).ker → ∃ g, q ≫ₐ g = f := by
  let s := x.segment
  let V : Sb s.g := U
  let r := Sq.epi V.proj V.proj_epic
  have rl : r.lo = V := by simp [r]
  have rh : r.hi = ⊤ := by simp [r]
  have ok : p.Allows (s.d r.lo) (s.d r.hi) := by
    rw [rl, rh]
    exact ⟨hu, s.d_top_ne_bot, hu', s.top_zero⟩
  let t := s.branch r ok
  let q : Mor x t.row := looseSquare (aid s.x) V.proj (by
    change s.q.Square (s.q.seq r) (R.gen.map (aid s.x)) V.proj
    rw [R.gen.map_aid]
    simpa only [Sq.seq_refl] using s.q.square_aid.horiz (Sq.square_epi V.proj V.proj_epic))
  refine ⟨t.row, q, ?_, V.proj_epic, V.ker_proj, ?_⟩
  · change t.d V.proj.range + s.d V.proj.ker = s.d ⊤
    rw [V.proj_epic.range, V.ker_proj]
    simpa only [rl, Sq.pull_top, rh] using s.branch_d r ok ⊤
  · intro z f hf
    let a := (R.outer p).map f
    have ha : (s.q.seq r).Carries z.segment.q (R.gen.map a) := by
      constructor
      · rw [Sq.seq_lo, rl]
        exact (square f).push_le_iff.mp (by rwa [Mor.push_le_iff, Mor.pull_bot])
      · rw [Sq.seq_hi, rh, Sq.pull_top]
        exact (square f).carries.hi
    refine ⟨looseLift a ha, R.outer_faithful p ?_⟩
    exact Mor.aid_seq a

theorem loose_hasSubs : (R.loose p).HasSubs := by
  intro x U hu
  obtain ⟨y, i, -, hi⟩ := R.loose_sub p x U (by simp [hu]) (fun _ => hu)
  exact ⟨y, i, hi⟩

theorem loose_hasQuotients : (R.loose p).HasQuotients := by
  intro x U hu
  obtain ⟨y, q, -, hq⟩ := R.loose_quot p x U (by simp [hu]) (fun _ => hu)
  exact ⟨y, q, hq⟩

end OAI.NumberTheory.Langlands.AR
