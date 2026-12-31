module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Yard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Interpolation yields yard
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith} {V T : R.Bundle}


variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma plus {f g : Profile G} (d : Disjoint f g) :
    (f ⊔ g).mass = f.mass + g.mass := by
  simpa [show f ⊓ g = 0 from d.eq_bot] using Profile.mass_sup_add_mass_inf f g

private lemma many {ι : Type} [Fintype ι] (b : ι → Box L)
    (p : Pairwise (fun i j => Apart (b i) (b j))) :
    (Finset.univ.sup (fun i => (b i).profile (G := G))).mass = ∑ i, (b i).mass :=
  disjoint_sup_sum_induction (p := fun (f : Profile G) m => f.mass = m)
    (fun _ _ _ _ ne => Box.disjoint_profile _ _ (p ne))
    (by change (0 : Profile G).mass = _; simp)
    (fun _ _ _ _ d ha hb => by rw [plus d, ha, hb])
    (fun _ _ => Box.mass_profile _)

private lemma cap {k : KernelSource R G} (h : k.RankLaws)
    {f : Profile G} {w : ℝ} (a : f.mass ≤ w) :
    slack (k.ker w f) = k.mult * f.mass := by
  rw [slack, h.rk_ker_of_le a, h.source.rank (f.mass_nonneg.trans a)]
  ring

lemma yardOfSource [R.Coherent] {S : Scalar R}
    {l : t.Label G} (ht : t.Valid) (hu : ∀ p, p ∈ t.uses)
    (hl : l.Valid) (h : l.source.RankLaws)
    (has : ∀ {w}, 0 ≤ w → ∀ f, S.Has (l.kernel w f)) :
    Yard S t := by
  have gate_eq {w} (hw : 0 ≤ w) (a : Box L) :
      gate t w a = l.source.ker w a.profile := (hl.kernel_profile ht hw a).symm
  refine ⟨ht, hu, ?_, ?_, ?_⟩
  · intro w hw a
    rw [gate_eq hw]
    exact has hw _
  · intro w b hb
    rw [gate_eq (b.mass_pos.le.trans hb), cap h (by rwa [b.mass_profile]), b.mass_profile]
  intro w ι _ a b p g m
  let q := Finset.univ.sup (fun i => (b i).profile (G := G))
  have mq : q.mass = ∑ i, (b i).mass := many b p
  have mw : q.mass ≤ w := mq.trans_le (by rw [← m]; exact le_add_of_nonneg_left a.mass_pos.le)
  have hw := q.mass_nonneg.trans mw
  have d : Disjoint a.profile q :=
    Finset.disjoint_sup_right.mpr fun i _ => a.disjoint_profile _ (g i)
  have me : (a.profile ⊔ q).mass = w := by rw [plus d, mq, a.mass_profile, m]
  have uq : joint (fun i => gate t w (b i)) = l.source.ker w q := by
    simp_rw [gate_eq hw]
    exact ((hl.kernel_laws ht hw).finset_sup Finset.univ _).symm
  rw [uq, gate_eq hw]
  dsimp only
  rw [cap h mw, mq, ← h.ker_inf me.le, show a.profile ⊓ q = 0 from d.eq_bot,
    h.ker_zero hw, ← h.ker_sup hw, h.ker_bot hw me.ge]
  exact ⟨rfl, rfl, rfl⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
