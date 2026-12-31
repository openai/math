module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Verification of local calculus over zooms

Here we supply `Cal.ZoomTheory`. Local calculus is part of the arc
calculus. We include local smooth division: when a function vanishes
on a coordinate hyperplane, take its slope through that plane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal

set_option autoImplicit false

section

open ZoomCalc Filter

section

variable [ArcTheory] [Zoom]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {x : ι → K}

omit [DecidableEq ι] in
private theorem evPos {f : (ι → K) → K} (hf : HolAt f x) (hn : 0 < f x) :
    ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p, hp⟩ := exists_low hn.ne'
  filter_upwards [hf.contAtZ.tendsto.eventually (eventually_high_nhdsZ p)] with y hy
  have e := hy.abs_lt hp
  rw [abs_of_pos hn, abs_lt] at e
  exact sub_pos.mp (by linarith)

omit [DecidableEq ι] in
private theorem holRt [ElemTheory] {f : (ι → K) → K} (hf : HolAt f x) (hn : f x ≠ 0) :
    HolAt (fun y => rt (f y)) x := by
  have ha : HolAt (fun y => |f y|) x := by
    rcases hn.lt_or_gt with h | h
    · exact hf.neg.congr ((evPos hf.neg (neg_pos.mpr h)).mono fun _ he =>
        (abs_of_neg (neg_pos.mp he)).symm)
    · exact hf.congr ((evPos hf h).mono fun _ he => (abs_of_pos he).symm)
  obtain ⟨p, hp⟩ := exists_low (abs_pos.mpr hn).ne'
  exact HolAt.comp (g := K.sqrt) ⟨_, hol_sqrt hp⟩ ha

private theorem cityK [ElemTheory] : City K where
  hood_self := of_eventually_nhdsZ
  hood_hood := eventually_eventually_nhdsZ
  nice_proj := HolAt.id.apply
  D_proj {ι} _ _ {x} i j := by
    rw [D_zoom, (HolAt.id (x := x)).difZ_apply j, difZ_id, Pi.single_apply]
    simp only [eq_comm]
  tendsto_hood h := (niceV_zoom.mp h).contAtZ.tendsto
  eventually_pos h := evPos h
  rt_nonneg _ := K.sqrt_nonneg _
  rt_sq _ := K.sq_sqrt (abs_nonneg _)
  nice_rt := holRt

private theorem difSum {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
    {f : (ι → K) → E} (hf : HolAt f x) (v) :
    difZ f x v = ∑ i, v i • D i f x := by
  simp only [D_zoom, ← hf.difZ_dir_smul, ← hf.difZ_dir_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

variable (E : Type) [Field E] [Algebra K E] [Prices E] [Arcs E] [Cart E]

private theorem lawsK [PriceOne E] [PriceMul E] [PriceInv E] : Laws K E where
  congr := HolAt.congr
  D_congr _ h _ := difZ_congr h _
  eventually := HolAt.eventually
  eventually_ne h hn := by
    obtain ⟨_, hp⟩ := exists_low hn
    exact ((contAtZ_iff_limZ.mp (HolAt.contAtZ h)).eventually_low hp).mono fun _ hy => hy.ne_zero
  nice_const := HolAt.const
  D_const _ a := difZ_const a _ _
  add := HolAt.add
  mul := HolAt.mul
  D_add h g _ := HolAt.difZ_add h g _
  D_mul h g _ := HolAt.difZ_mul h g _
  inv := HolAt.inv
  diff h _ := HolAt.holAt_difZ_const h _
  D_comm h _ _ := HolAt.difZ_comm h _ _
  comp hf hg := HolAt.comp hf (niceV_zoom.mp hg)
  D_comp hf hg i := by
    have h := niceV_zoom.mp hg
    rw [D_zoom, HolAt.difZ_comp hf h, difSum hf]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← h.difZ_apply]
    rfl
  nice_map hf := HolAt.linear hf (Algebra.linearMap K E)
  D_map hf _ := HolAt.difZ_linear hf (Algebra.linearMap K E) _

private theorem factorK : Factor K E where
  factor {ι} _ _ {x f i} hf hx hz := by
    let v : ι → K := Pi.single i 1
    let r (y : ι → K) := y - y i • v
    have hr : HolAt r x :=
      HolAt.id.sub ((HolAt.id.apply i).smul (HolAt.const v))
    have rx : r x = x := by simp [r, hx]
    refine ⟨fun y => slopeZ f (r y) v (y i), ?_, ?_⟩
    · apply HolAt.comp (g := fun z => slopeZ f z.1 z.2.1 z.2.2) _
        (hr.pair ((HolAt.const v).pair (HolAt.id.apply i)))
      rw [rx, hx]
      exact HolAt.holAt_slopeZ hf v
    · have ht := hr.contAtZ.tendsto
      rw [rx] at ht
      refine (ht.eventually hz).mono fun y hy => ?_
      dsimp only
      rw [smul_slopeZ, hy (by simp [r, v])]
      simp [r]

end

public theorem zoomProvider [ArcTheory] [ElemTheory] : ZoomTheory where
  city := cityK
  laws := lawsK _
  factor := factorK _
  lawsC := lawsK _
  factorC := factorK _
  difZ_eq_sum_D h := difSum h
  D_pi h _ j := ((niceV_zoom.mp h).difZ_apply j _).symm

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Cal.zoomProvider

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal
