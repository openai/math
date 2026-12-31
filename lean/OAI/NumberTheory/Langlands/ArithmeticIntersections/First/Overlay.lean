module
import OAI.NumberTheory.Langlands.AR.Maps

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Run

/-!
# Vertical overlay

Insert the vertical kernel *before* specializing. Taking join
after specialization instead can leave a strict defect.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open OrdFrame Mixed Filter

variable {o : OrdFrame} {p : Nat.Primes} {F : GField}

def overlay (ι : F →+* Cp p) (f : Profile F.G) (t : ℝ) : Header p F :=
  ⟨ι,f,ticks p t,t⟩

lemma overlay_good (ι : F →+* Cp p) {f : Profile F.G} (hf : f.Step) {t : ℝ} (ht : 0 ≤ t) :
    (overlay ι f t).Good o :=
  ⟨hf,ht,o.trend_ticks p ht⟩

namespace Disk
variable [Fire] [BoxBranchAPI] {L : Disk o p}
    {ι : F →+* Cp p} {f : Profile F.G} {t : ℝ}
    (e : L.Works (overlay ι f t))
    (m : Axes o) {U V : Width o} {a b : ℝ} (hab : a ≤ b)

local notation "X" => overlay ι f t
local notation "Y" => bar ι f
local notation "Z" => vertical ι t
local notation "q" => Finsupp.single p t

include e hab

private lemma vertical_le :
    L.entry Z m U a b ≤ L.entry X m U a b := by
  have ez : L.Works Z := ⟨e.ready,vertical_good _ e.good.nonneg⟩
  refine ez.dominate m U e hab (.of_forall fun i u _ => ?_)
  rw [vertical,upright_I]
  exact slice_anti (dvd_mul_right ..) le_rfl

private lemma at_exact (hx : (X).Exact U (b-a))
    (hy : (Y).Exact U (b-a)) (hz : (Z).Exact U (b-a)) :
    ((L.seg a b).map (rad F m U U q)).push (L.entry X m U a b) = L.entry Y m U a b := by
  have ey : L.Works Y := ⟨e.ready,bar_good e.good.step⟩
  have ez : L.Works Z := ⟨e.ready,vertical_good _ e.good.nonneg⟩
  refine eq_of_le_of_rk_ge
    ((weightBar ..).sends (Divides.refl _) (ey.tag m hy hab) (e.tag m hx hab) ?_) ?_
  · refine .of_forall fun i u _ z h k => ?_
    have hk := h k
    simp only [Header.I, bar,slotIdeal,Pi.zero_apply,pow_zero,one_mul] at hk
    simp only [weightBar,LinearMap.smul_apply, LinearMap.id_coe,id_eq,Pi.smul_apply,
      factor_single]
    rw [nsmul_eq_mul,Nat.cast_pow]
    exact boxPair_mul_mem ((p.val : AinfOrder p F) ^ ticks p t i) hk
  · let φ := (L.seg a b).map (rad F m U U q)
    let x := L.entry X m U a b
    have h : rk (φ.push x) + rk (x ⊓ φ.ker) = rk x := (len _).sb_push_add φ x
    unfold x φ at h
    have ht : 0 ≤ t := e.good.nonneg
    rw [e.rad_meet ι m hab hx q (by simpa) (by simpa), Finsupp.single_eq_same,
      inf_eq_right.mpr (vertical_le e m hab)] at h
    apply le_of_eq
    rw [← eq_sub_iff_add_eq] at h
    rw [h]
    rw [show rk (L.entry X m U a b) = _ from e.fit m hx hab,
      show rk (L.entry Y m U a b) = _ from ey.fit m hy hab,
      show rk (L.entry Z m U a b) = _ from ez.fit m hz hab]
    rw [vertical,upright_size,bar_size,Header.size,overlay]
    dsimp only
    ring

lemma pull_overlay (hop : Hop U.w V.w q) :
    ((L.seg a b).map (rad F m U V q)).pull (L.entry Y m V a b) =
      L.entry X m U a b := by
  have ey : L.Works Y := ⟨e.ready,bar_good e.good.step⟩
  have ez : L.Works Z := ⟨e.ready,vertical_good _ e.good.nonneg⟩
  have ha := sub_nonneg.mpr hab
  obtain ⟨W,hx,hy,hz,hW⟩ := ((e.good.larger ha).and ((ey.good.larger ha).and
    ((ez.good.larger ha).and (larger_tendsto.eventually (eventually_ge_atTop V.w))))).exists
  have h : ((L.seg a b).map (rad F m U V q)).push (L.entry X m U a b) =
      L.entry Y m V a b := by
    refine (e.op_lift (factor_fits F m hop.nn (by linarith [hop.sub_degree])) hab hx hW).trans ?_
    erw [at_exact e m hab hx hy hz]
    exact ey.send m _ hy hab
  rw [← h,Mor.pull_push, ← vertical_ker ι e.ready m hab hop]
  exact sup_eq_left.mpr (vertical_le e m hab)

end Disk

namespace Plate
variable [Fire] [BoxBranchAPI] [ReadTheory]
  {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] [N.Grouped] [B.R.Grouping] [B.R.GroupingEval]
  (P : Plate N T C) (full : P.machine.Full)
  {n : ℕ} (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
  (m : o.Axes) {W : o.Width} {f : Profile F.G} {a b t : ℝ}
include full

lemma overlay_strip (hf : f.Step) (ht : 0 ≤ t) (hw : f.mass + t ≤ W.w) (hab : a ≤ b) :
    P.machine.sp n v.1
      (P.machine.slot F m W f ⊔ P.machine.index F m W (Finsupp.single p t)) a b =
      (P.console.disk v).entry (overlay (through T h v) f t) m W a b := by
  let V := o.width (W.w-t)
  have hv : V.w = W.w-t := width_w (by linarith [f.mass_nonneg])
  have hp : Hop W.w V.w (Finsupp.single p t) :=
    ⟨Finsupp.single_nonneg.mpr ht,V.nonneg,by rw [Finsupp.degree_single,hv]⟩
  rw [← P.machine.rad_ker hp, ← Mor.pull_push,full.rad_slot hp hf]
  refine ((P.machine.flat n).sp_pull (P.machine.epic_rad hp) _ _ _ _).trans ?_
  change Mor.pull _ (P.machine.sp n v.1 (P.machine.slot F m V f) a b) = _
  rw [P.strip full h v hf (by linarith) hab]
  exact Disk.pull_overlay ⟨P.run trivial v,overlay_good _ hf ht⟩ m hab hp

end Plate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
