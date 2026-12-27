module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-!
# Passage to the limit in slot calculations

The total cost criterion `Decay` is stable under taking additional
slots. For a cut `p` and subcuts `qₜ`, take as working model with
additional cuts `ps`:

    KSlot R (p :: ps) ≅ KSlot (KSlot R ps) [p] .

If we have decay for the fringe `cₜ = p − qₜ`, then at each twist
the cone of comparison to `qₜ` in this model tends to zero in total
length (`comparison`: using a mapping cone on the shrink in this
model, with `amount_cone_right` and the explicit slot LES identifying
its amount with that of the fringe).
Thus a twist transition which would be zero on cohomology in the
truncated setting already has zero rank on cohomology (e.g., a
guard, or identity on cohomology that should vanish). Indeed the
kernel constraint from comparing to the truncation costs at most
this amount; see `rank_zero`.

`seam_rank` specializes to smooth edge truncations (`core`),
`seam_exact` does exactness via identity and faithful length. In
`seam_rank`, the hypothesis is actual vanishing after truncation,
and we don't assume faithful length; one can use length in a larger
category and faithfulness only somewhere smaller.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open _root_.CochainComplex CochainComplex
open scoped ENNReal

public section
noncomputable section
namespace BSD.P3.Selvage
open SharedCat P2
open scoped SharedCat.Cut
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {L : Len C ℝ≥0∞} {R : ChDiagram T C} {κ : Type*} {l : Filter κ}
variable {p : Cut T} {c q : κ → Cut T}

lemma Decay.total (h : Decay L R c l) (ps : List (Cut T)) (d : T) :
    Tendsto (fun t => amount L ((KSlot R (c t :: ps)).obj (d + (c t).val))) l (𝓝 0) := by
  induction ps generalizing d with
  | nil => exact h d
  | cons a ps ih =>
    have lim := (ih d).add (ih (d-a.val))
    rw [zero_add] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) ?_
    intro t
    refine (amount_iso L (((Slot.perm (.swap ..)).app R).app _)).le.trans
      ((amount_les₃ L (Slot.consLES ..)).trans ?_)
    rw [add_sub_right_comm]

lemma Decay.slot (h : Decay L R c l) (ps : List (Cut T)) :
    Decay L (KSlot R ps) c l :=
  fun d => (h.total ps d).congr (fun _ =>
    amount_iso L ((Slot.appendIso [_] ps R).app _))

lemma Decay.comparison (h : Decay L R c l) (he : ∀ t, c t + q t = p) (d : T) :
    Tendsto (fun t => amount L (mappingCone ((Slot.shrink R (Slot.le_r _ _ _ (he t))).app d)))
      l (𝓝 0) := by
  refine (h (d-p.val)).congr (fun t => ?_)
  rw [amount_cone_right L (Slot.addLES _ _ _ R (he t) d)]
  congr 2
  rw [← Slot.sub_add_eq _ _ _ (he t) d, sub_add_cancel]

lemma rank_map_iso (L : Len C ℝ≥0∞) {J : Type*} [Category* J] {F G : J ⥤ C}
    (i : F ≅ G) {a b} (f : a ⟶ b) : L.rk (F.map f) = L.rk (G.map f) := by
  rw [← L.rk_comp_mono (F.map f) (i.hom.app _), i.hom.naturality, L.rk_epi_comp]

private lemma rank_le {J : Type*} [Category* J] {F G : J ⥤ C}
    (i : F ⟶ G) {a b} {f : a ⟶ b} (z : G.map f = 0) :
    L.rk (F.map f) ≤ L (kernel (i.app b)) := by
  have h : F.map f ≫ i.app b = 0 := by rw [i.naturality, z, comp_zero]
  rw [← kernel.lift_ι _ _ h, L.rk_comp_mono]
  exact L.rk_le_len_target _

lemma Decay.rank_zero [l.NeBot] (h : Decay L R c l) (he : ∀ t, c t + q t = p)
    {ps : List (Cut T)} {d e : T} {f : d ⟶ e} {n : ℤ}
    (z : ∀ t, (cohom (KSlot R (q t :: ps)) n).map f = 0) :
    L.rk ((cohom (KSlot R (p :: ps)) n).map f) = 0 := by
  let i (a : Cut T) :
      cohom (KSlot R (a :: ps)) n ≅ cohom (KSlot (KSlot R ps) [a]) n :=
    Functor.isoWhiskerRight (Slot.appendIso [a] ps R) _
  rw [rank_map_iso L (i p)]
  refine le_antisymm (ge_of_tendsto' ((h.slot ps).comparison he e) ?_) zero_le
  intro t
  apply le_trans _ (ker_le_amount L _ n)
  let r : cohom (KSlot (KSlot R ps) [p]) n ⟶ cohom (KSlot (KSlot R ps) [q t]) n :=
    Functor.whiskerRight (Slot.shrink _ (Slot.le_r _ _ _ (he t))) _
  apply rank_le r
  rw [← cancel_epi ((i (q t)).hom.app d), ← (i (q t)).hom.naturality,
    z, zero_comp, comp_zero]

variable {I P : Type*} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
variable {i j : I} {s : Cut Seam}
variable {R' : ChDiagram (Twist I P Seam) C} {ps : List (Cut (Twist I P Seam))}
variable {d e : Twist I P Seam} {f : d ⟶ e} {n : ℤ}

lemma Decay.seam_rank
    (h : Decay L R' (fun t => seamCut i j (fringe s t)) atTop)
    (z : ∀ t, (cohom (KSlot R' (seamCut i j (core s t) :: ps)) n).map f = 0) :
    L.rk ((cohom (KSlot R' (seamCut i j s :: ps)) n).map f) = 0 := by
  apply h.rank_zero _ z
  intro t
  exact Eq.trans (Subtype.ext (Twist.pair_add ..).symm)
    (congrArg (seamCut i j) (fringe_core s t))

lemma Decay.seam_exact [LengthInf C]
    (h : Decay (LengthInf.std C) R' (fun t => seamCut i j (fringe s t)) atTop)
    (z : ∀ t, ((KSlot R' (seamCut i j (core s t) :: ps)).obj d).ExactAt n) :
    ((KSlot R' (seamCut i j s :: ps)).obj d).ExactAt n := by
  have w := h.seam_rank (ps := ps) (f := 𝟙 d) (n := n)
    (fun t => (z t).isZero_homology.eq_of_src ..)
  rw [CategoryTheory.Functor.map_id, Len.rk_id] at w
  exact (HomologicalComplex.exactAt_iff_isZero_homology ..).mpr (LengthInf.faithful w)

end BSD.P3.Selvage

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
