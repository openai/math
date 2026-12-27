module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Resonator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Gap
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

private def pairDiff (f : X ⟶ Z) (g : Y ⟶ Z) : X ⊞ Y ⟶ Z :=
  biprod.fst ≫ f - biprod.snd ≫ g

open FM in
private lemma pairDiff_image (f : X ⟶ Z) (g : Y ⟶ Z) :
    (kernelSubobject (pairDiff f g)).push biprod.fst = (imageSubobject g).pull f := by
  apply FM.ext_iff.mpr
  simp [pairDiff]
  intro x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨_, (sub_eq_zero.mp h).symm⟩
  · rintro ⟨y,h⟩
    exact ⟨biPair x y, by simp [h]⟩

open FM in
private lemma pairDiff_inj (f : X ⟶ Z) (g : Y ⟶ Z) [Mono g] :
    kernelSubobject (pairDiff f g) ⊓ kernelSubobject biprod.fst = ⊥ := by
  apply le_bot_iff.mp
  apply FM.le_iff.mpr
  simp [pairDiff, sub_eq_zero]
  intro x h k
  refine biprod_ext (by simpa) (injective_ap g ?_)
  rw [← h,k,map_zero,map_zero,map_zero]


variable {S : A.C}

private lemma sat_pull_pair [Bundle S] (f : X ⟶ Z) (g : Y ⟶ Z) (e : Z ⟶ S) :
    sat (pullCut (pairDiff f g) (pullCut e ⊥)) =
      kernelSubobject (pairDiff (f ≫ e) (g ≫ e)) := by
  rw [← pullCut_comp, (rational_bot S).sat_pull, sat_bot, Subobject.pull_bot]
  rw [pairDiff, Preadditive.sub_comp, Category.assoc, Category.assoc]
  rfl

/-- Two evaluation graph, projected onto its first coordinate.
Its lattice is the integral relation, without saturation after projection. -/
lemma stitch [Shifts A] [H.Good A] {T : Tape A} [T.Good]
    [Neutral X] [Neutral Z] {s : Cut Z} (hs : T.Core F s)
    (f g : X ⟶ Z) [Bundle S] (e : Z ⟶ S) (he : pullCut e ⊥ = s)
    [Mono (g ≫ e)] :
    ∃ P : T.Shuttle F X, P.Paired ∧
      ∀ y : TimeAxis, ∀ (W : A.C) [Bundle W] (j : Z ⟶ W), pullCut j ⊥ = T.tr y s →
        P.thread y = (imageSubobject (g ≫ j)).pull (f ≫ j) := by
  have r : Rational s := he ▸ (rational_bot _).pull e
  have inj : pullCut (pairDiff f g) s ⊓ pullCut biprod.fst ⊥ = ⊥ := by
    rw [pullCut_bot, ← (r.pull (pairDiff f g)).liftCut_sat, ← he, sat_pull_pair,
      ← liftCut_inf, pairDiff_inj, liftCut_bot]
  refine ⟨⟨_, inferInstance, _, _, hs.pull _, r.pull _, inj⟩, ⟨Iso.refl _, Category.id_comp _⟩,
    fun y W _ j hj => ?_⟩
  change (sat (T.tr y (pullCut (pairDiff f g) s))).push biprod.fst = _
  rw [hs.tr_pull, ← hj, sat_pull_pair, pairDiff_image]

private lemma full (f : X ⟶ S) [Mono f] (m : mass S = mass X) :
    liftCut (imageSubobject f) = ⊤ := by
  apply eq_of_le_of_size_eq le_top
  rw [← Subobject.push_top, liftCut_push, liftCut_top, size_pushCut_mono,
    size_cut_top, size_cut_top, m]

private lemma free [Neutral X] (f : X ⟶ S) [Mono f] : subdeg (imageSubobject f) = 0 := by
  rw [imageSubobject_mono, subdeg_mk, deg_eq_zero]

variable [Neutral X] [Bundle S]

-- Cokernel loss = reduction length minus image length = length of kernel.
private lemma losses (d : Depth A) (f : X ⟶ S) (m : mass S = mass X) :
    d.gap ⊤ (imageSubobject f) =
      mass X * d.cost - dgap (imageSubobject f) (d.down S) ∧
    d.gap ⊤ (imageSubobject f) =
      dgap ((d.down S).pull f) (d.down X) := by
  have h : d.gap ⊤ (imageSubobject f) =
      mass X * d.cost - dgap (imageSubobject f) (d.down S) := by
    rw [d.gap_eq, top_inf_eq, sup_comm, subdeg_top, dgap, d.subdeg_down, m]
    ring
  refine ⟨h, ?_⟩
  have le : d.down X ≤ (d.down S).pull f := by
    rw [← Subobject.push_le_iff_le_pull, ← d.onSub_top, ← d.onSub_top, ← d.onSub_push]
    exact d.onSub_mono le_top
  rw [h, ← Subobject.push_top, dgap_push, dgap_of_le le_top, dgap_of_le le,
    subdeg_top, d.subdeg_down]
  ring

/-- If each evaluation is small on its assigned reduction, the projected
lattice is close to the corresponding shift at the **second** place. -/
lemma pair_near {d v : Depth A} (hd : d.Coprm v) (hv : v.cost = d.cost)
    {b : ℝ} (hb : 0 ≤ b)
    (m : mass S = mass X)
    (cost : deg S ≤ mass X * d.cost + b)
    (f g : X ⟶ S) [Mono f] [Mono g]
    (hf : dgap (imageSubobject f) (d.down S) ≤ b)
    (hg : dgap (imageSubobject g) (v.down S) ≤ b) :
    DNear ((imageSubobject g).pull f) (v.down X) (4*b) := by
  -- How much can be lost at v? Both losses come out of a single budget.
  have k : GapLE ((v.down S).pull f) (v.down X) (2*b) := by
    refine ⟨by rw [v.liftCut_down]; exact le_top, ?_⟩
    have p := (d+v).gap_le ⊤ _ (le_top.trans_eq (full f m).symm)
    rw [hd.gap_add, top_sup_eq, subdeg_top, free, (losses d f m).1,
      (losses v f m).2] at p
    linarith only [hf, p, cost]
  -- Projection modulo v: second image plus first kernel.
  have u : GapLE (imageSubobject g) (v.down S) b :=
    ⟨by rw [v.liftCut_down]; exact le_top, hg⟩
  have p := (u.pull f).trans k
  refine ⟨p.weaken (by linarith only [hb]), ⟨?_, ?_⟩⟩
  · rw [liftCut_pull, full g m, pullCut_top]
    exact le_top
  -- Cost of the projected lattice does not exceed slot degree.
  have pr := dgap_pull_le f ((le_top (a := liftCut ⊤)).trans_eq (full g m).symm)
  rw [Subobject.pull_top, dgap_of_le le_top, dgap_of_le le_top,
    subdeg_top, subdeg_top, free, deg_eq_zero (X := X)] at pr
  have t := subdeg_sub (v.down X) ((imageSubobject g).pull f)
  rw [v.subdeg_down, deg_eq_zero, hv] at t
  linarith only [p.le, cost, t, pr]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
