module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Whistle.Hush
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# A good-place wind criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

namespace Whistle
variable {S : Finset (Place ℚ)} {k c : ℝ} {f : Flint K} {g : Gauge K} {l h H : ℝ}
    (w : Whistle S k c f g l h H)
    {x y : ℕ}

abbrev coast (x y) (v : w.Shore) := insert (w.reef x v) (Curl.cuts x y f g)

lemma left (x y v) : {f.mark x y} ⊆ w.coast x y v :=
  Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert ..))

lemma right (x y v) : {seam y x g.F.flip} ⊆ w.coast x y v :=
  (g.sub x y ∅).trans ((Set.subset_insert ..).trans (w.sub x y v))

lemma guarded (n : x ≠ y) (v) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ {R : Type} [Ring R] {A : Fabric R (Paint K)}, A.Chord →
      A.Guard (w.coast x y v) (mark y (freshPole K v.val r)) := by
  obtain ⟨r,p,a⟩ := guard_fresh n.symm w.sash.flip.nonneg w.sash.flip.compact v.val w.depth_pos.le
  exact ⟨r,p,fun {R} _ {A} ch =>
    (A.covers_subset (Set.insert_subset (Set.mem_insert ..) (w.right x y v))).guard (a ch)⟩

open Fabric

lemma good_note (p : 0 < k) {D : Day K E} {v m}
    (meet :
      (((D.ferry y x g.F.flip g.δ c (g.fee S y) (w.right x y v)).op m).comp
        ((D.ferry x y f.e c 0 (f.fee S k x) (w.left x y v)).op m)).Matches
      (w.note v • (D.ascend y 0 g.δ (w.coast x y v)).op m)) :
    w.OnNote p D x y v m := by
  let t := (D.lamp y (w.coast x y v)).op m
  let put : ((D.bulb y 0).F m).Op ((D.bulb y g.δ).F m) (w.coast x y v) 0 →+
      (D.base.F m).Op ((D.bulb y g.δ).F m) (w.coast x y v) 0 :=
    ⟨⟨fun r => r.putR t, Op.zero_putR t⟩, fun _ _ => Op.add_putR ..⟩
  have eq := ((meet.putRight t).symm.pay_eq (w.nn p x y)).symm
  rw [Op.comp_putR] at eq
  change _ = Op.payAdd (w.nn p x y) (put _) at eq
  rw [map_zsmul,map_zsmul,Op.payAdd_apply] at eq
  unfold OnNote
  conv_rhs => rw [Op.cut,Op.restrict_pay,← Op.cut.eq_def (h:=w.sub x y v),Day.cut_beam]
  have lam {I J} (s : I ⊆ J) : ((D.lamp y I).op m).cut s = (D.lamp y J).op m := by
    simp only [Day.lamp, Warp.CoOp.cut_op,Op.cut_cut]
  simp only [Curl.op,Op.cut_comp,Flint.ignite,Day.ferry,Gauge.arrow,lam,
    Warp.CoOp.cut_op, Warp.CoOp.putR_op,Op.cut_putR,Op.cut_cut]
  exact eq

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
lemma drift {u : FinPlace ℚ} (n : u.toPlace ∉ S)
    (h' : u.toPlace ∈ shore (gap f l h)) :
    ∃ j : ℕ, w.note ⟨_,h'⟩ = u.q ^ j ∧
      ∀ z t, f.e z ≠ 0 → g.F t ≠ 0 →
        |z.1.toAdd - t.1.toAdd - j * u.toPlace.period| ≤ 1 := by
  obtain ⟨j,gap_,s⟩ := noteAt_finite h' n
  refine ⟨j,s,?_⟩
  intro z t a b
  obtain ⟨_,_⟩ := f.sash.span z a
  obtain ⟨_,_⟩ := w.sash.span t b
  unfold gap at gap_
  obtain ⟨_,_⟩ := abs_le.mp gap_
  rw [abs_le]
  constructor <;> linarith [w.f_span,w.g_span]

end Whistle

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
