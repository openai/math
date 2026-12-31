module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Matches

/-!
# Fork criterion for lunge turning
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)} {S : Finset (Place ℚ)}
  {k : ℝ} {x y : ℕ} {a c : ℝ} {d : Paint K}

namespace Lunge
variable {J : Set (Paint K)}
variable (t : Lunge L S k x y c J d) (g : Gauge K) (G : Seam K)

abbrev fork : Set (Paint K) := {t.f.mark x t.z, seam x y g.F}

lemma sub_l : {seam x t.z t.f.e} ⊆ t.fork g := by
  exact Set.singleton_subset_iff.mpr (Set.mem_insert ..)

lemma sub_r : {seam y x g.F.flip} ⊆ t.fork g := by
  change ({seam y x (turn g.F)} : Set _) ⊆ _
  rw [seam_turn]
  simp [fork]

lemma tree {l h b} (n : x ≠ y) (r : g.F.Sash l h b) :
    LoomTree (shortRoad K) {t.z,x,y} (t.fork g) := by
  exact (LoomTree.edge n r.nonneg r.compact r.flip.compact).insert_seam
    (Finset.mem_insert_self x _) (by simp [t.ne.symm,t.out])
    t.f.sash.nonneg t.f.sash.compact t.f.sash.flip.compact

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]

lemma roof {l h b l' h' b'} (n : x ≠ y) (r : g.F.Sash l h b) (s : G.Sash l' h' b')
    (tri : Triad t.f.e g.F G) {R : Type} [Ring R] {A : Fabric R (Paint K)} (w : A.Weft) :
    A.Covers {seam y t.z G.flip} (t.fork g) := by
  apply Fabric.Covers.ofGuards
  rintro _ rfl _
  change A.Guard _ (seam y t.z (turn G))
  rw [seam_turn]

  exact w.triangle t.ne n t.out t.f.sash.nonneg r.nonneg s.nonneg
    t.f.sash.compact r.compact s.compact tri

end Lunge

namespace Veer
open Fabric
variable {J N : Set (Paint K)} {t : Lunge L S k x y c J d} {g : Gauge K} {G : Seam K}
variable (v : Veer t g G N)

include v in
lemma fork_sub : t.fork g ⊆ N :=
  Set.insert_subset (v.lf rfl)
    (Set.singleton_subset_iff.mpr (v.l (Set.mem_insert ..)))

lemma turn (D : Day K E)
    (meet : ∀ m, ∃ cover,
      (((D.ferry y x g.F.flip g.δ c (g.fee S y) (t.sub_r g)).op m).comp
        ((D.ferry x t.z t.f.e c t.a (t.f.fee S k x) (t.sub_l g)).op m)).Matches
      (((D.staff.move y t.z G.flip g.δ 0 t.a 0 (g.fee S y)).op m).restrict cover)) :
    v.Turn D := by
  intro m
  obtain ⟨_,h⟩ := meet m
  have w := h.cut v.fork_sub
  rw [Op.cut_comp] at w
  simpa only [Day.ferry,Warp.CoOp.cut_op,Op.cut,Op.restrict_restrict]
    using (w.symm.pay_eq v.fee).symm

end Veer

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
