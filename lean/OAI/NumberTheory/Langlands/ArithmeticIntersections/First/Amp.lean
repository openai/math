module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Reel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Calibrated
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.AlbumHeight

/-!
# Amplification of slots

Reduction to a single local refinement test.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed _root_.NumberField Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Roller M.toEngine} {F K : GField}

/-- Compatibility of local images on extending coefficients, at
a suitable place. -/
def Roller.Amplifies {G : Engine o T} (R : Roller G) : Prop :=
  ∀ ⦃F K : GField⦄ (h : F ≤ K),
    ∃ n p, ∃ (i : K ≤ T.K n) (v : AbovePrime (T.K n) p),
      ∀ (a : 𝓞 K) ⦃m U f s t⦄, f.Step → s ≤ t →
        (((G.win n v.1).map (reel h a m U)).seg s t).push (R.image i v m U (refineSlot h f) s t) ≤
          R.image (h.trans i) v m U f s t

namespace Machine.Calibrated

variable (cal : M.Calibrated R) (amp : R.Amplifies)
include cal amp

lemma reel_slot (h : F ≤ K) (c : Comb h) (m : o.Axes) (W : o.Width)
    {f : Profile F.G} (hf : f.Step) :
    ((c.reels m W).map M.gen).up (M.slot F m W f) = M.slot K m W (refineSlot h f) := by
  obtain ⟨n,p,i,v,hv⟩ := amp h
  let g := refineSlot h f
  have hg : g.Step := Album.step_refine hf
  obtain ⟨U,hw,hf',hg'⟩ :=
    ((far_ge (o := o) W.w).and ((far_active p f).and (far_active p g))).exists
  have hp : (c.reels m U).Pairs (c.reels m W) (rad F m U W 0) (rad K m U W 0) :=
    fun j => by rw [Comb.reels_proj,Comb.reels_proj,reel_rad]
  rw [← (cal.route hf).zoom hw, ← (cal.route hg).zoom hw, ← (hp.map M.gen).push]
  refine congrArg _ (eq_of_le_of_rk_ge (Series.le_up.mpr ?_) ?_).symm
  · intro j
    rw [Series.proj_map, Comb.reels_proj]
    refine M.detect_send v.1 _ (cal.finite hg) (cal.finite hf) (fun s t st => ?_)
    rw [cal.sp_active i v hg hg' st, cal.sp_active (h.trans i) v hf hf' st]
    exact hv _ hf st
  refine le_of_eq ?_
  rw [RankHom.rk_apply,Series.scale,cal.rank hf hf',cal.rank hg hg']
  simp only [Axes.r,g,refineSlot_mass,← c.card]
  push_cast
  ring

lemma amplify : M.Amp := by
  intro F K h
  obtain ⟨c⟩ := nonempty_comb h
  refine ⟨⟨c.I,c.card,c.reels,?_,cal.reel_slot amp h c _ _⟩⟩
  intro m l U V A _ i
  rw [Comb.reels_proj,Comb.reels_proj,reel_row]

end Machine.Calibrated
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
