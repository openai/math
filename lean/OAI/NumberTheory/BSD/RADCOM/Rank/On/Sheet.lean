module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Bounds
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs

/-!
# Interval valuations on sheets

Every complete cut interval of a strict local length has `IsRankOn`.
The sup/inf instances on cuts work here too.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Set Filter OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {U V : C.Cut}

theorem Charge.isValOn (q : C.Charge) (h : U ≤ V) (hm : MonotoneOn q (Icc U V)) :
    IsValOn U V q :=
  ⟨h,hm,fun _ _ => q.val ..⟩

theorem Cut.isRankOn [C.Length] [C.Complete] (h : U ≤ V) : IsRankOn U V len :=
  .of_metric (.ofLen h) (.ofCC ..)
    (fun x _ y _ => (d1_eq_sub x y).symm) (isComplete_Icc U V)

namespace LocLen

variable {ℓ : C.LocLen}

theorem Local.isValOn (h : ℓ.Local V) (hle : U ≤ V) : IsValOn U V ℓ :=
  ⟨hle,
    fun _ _ _ hy hxy => ℓ.mono (h.of_le hy.2) hxy,
    fun hx hy => ℓ.val (h.of_le hx.2) (h.of_le hy.2)⟩

theorem dist_dom (x y : ℓ.Dom) : dist x y = rankDist ℓ x.val y.val :=
  d1_eq_sub x y

variable [ℓ.Strict]

theorem Local.isStrictOn (h : ℓ.Local V) (hle : U ≤ V) : IsStrictOn U V ℓ :=
  ⟨h.isValOn hle, fun _ _ _ hy hxy => Strict.strict (h.of_le hy.2) hxy⟩

theorem CompleteOn.isLUB_sSup (h : ℓ.CompleteOn V)
    {s : Set C.Cut} (hs : s ⊆ Iic V) :
    IsLUB s (sSup s) := by
  apply Classical.epsilon_spec
  let v : ℓ.Dom := ⟨V,h.isLocal⟩
  have : Fact (ℓ.CompleteOn v.val) := ⟨h⟩
  let mk (x : C.Cut) (hx : x ≤ V) : Iic v :=
    ⟨⟨x,h.isLocal.of_le hx⟩, hx⟩
  let f (x : s) := mk x.val (hs x.prop)
  refine ⟨(iSup f).val.val, fun x hx => le_iSup f ⟨x,hx⟩, ?_⟩
  intro y hy
  refine le_trans ?_ (inf_le_left (b := V))
  change iSup f ≤ mk (y ⊓ V) inf_le_right
  exact iSup_le (fun x => le_inf (hy x.prop) (hs x.prop))

theorem CompleteOn.rank (h : ℓ.CompleteOn V) : IsRankOn ⊥ V ℓ where
  toIsStrictOn := h.isLocal.isStrictOn bot_le
  lub _ hs := h.isLUB_sSup fun _ hx => (hs hx).2
  glb {s} hn hs := by
    apply Classical.epsilon_spec
    obtain ⟨x,hx⟩ := hn
    exact ⟨_, isLUB_lowerBounds.mp (h.isLUB_sSup
      (fun _ hy => (hy hx).trans (hs hx).2))⟩
  complete {f} hf hc := by
    let g (n) : ℓ.Dom := ⟨f n,h.isLocal.of_le (hf n).2⟩
    have hg : CauchySeq g := by
      rw [Metric.cauchySeq_iff]
      simp only [dist_dom]
      exact hc
    obtain ⟨x,hx,hlim⟩ := h.complete _ hg
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall (fun n => (hf n).2))))
    have ht := tendsto_iff_dist_tendsto_zero.mp (show Tendsto g atTop _ from hlim)
    simp only [dist_dom] at ht
    exact ⟨x.val,⟨bot_le,hx⟩,ht⟩

end LocLen
end OAI.NumberTheory.BSD.RADCOM.Sheet
