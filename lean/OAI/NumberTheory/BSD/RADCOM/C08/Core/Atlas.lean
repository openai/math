module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Internal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Observation
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeExist

/-!
# Local lattice atlas construction

Package limits of untyped cuts local to a specified top cut via
surjective rank cone. Apply at each germ to cuts on reduced bundles,
using scaled length valuation at evaluations. Projection along shorter
duration induces contraction of these lattices.
-/

set_option maxHeartbeats 60000

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rotor
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

section Abstract
variable {ι : Type 1} {C : Sheet}
variable (u : Ultrafilter ι) (ℓ : ι → C.LocLen) (d : ι → ℝ)

/-- Interface for limits at one scale with the same underlying cuts and
lengths, within a top cut. -/
structure Chart where
  top : ι → C.Cut
  Lat : Type 1
  [rank : RankLat Lat]
  lim : (ι → C.Cut) → Lat
  tendsto_len {x} : x ≤ top →
    Tendsto (fun i => ℓ i (x i) / d i) u.toFilter (𝓝 (len (lim x)))
  surj (X : Lat) : ∃ x ≤ top, lim x = X
  lim_top : lim top = ⊤
  lim_inf {x y} : x ≤ top → y ≤ top → lim (x ⊓ y) = lim x ⊓ lim y
  lim_sup {x y} : x ≤ top → y ≤ top → lim (x ⊔ y) = lim x ⊔ lim y

attribute [instance] Chart.rank

lemma exists_chart [FreeUl u] (hd : ∀ i, 0 < d i) (T : ι → C.Cut)
    (hl : ∀ i, (ℓ i).Local (T i)) (r : ℝ) (hr : ∀ i, ℓ i (T i) / d i ≤ r) :
    ∃ c : Chart u ℓ d, c.top = T := by
  let t i : (ℓ i).Dom := ⟨T i, hl i⟩
  let L i : Type 1 := Set.Iic (t i)
  have hn : ∀ᶠ i in u.toFilter, 0 ≤ (d i)⁻¹ :=
    .of_forall fun i => (inv_pos.mpr (hd i)).le
  have hb : Tendsto (fun i => (d i)⁻¹ * len (⊥ : L i)) u.toFilter (𝓝 0) := by
    refine tendsto_const_nhds.congr (fun i => ?_)
    change 0 = (d i)⁻¹ * ℓ i ⊥
    rw [(ℓ i).zero, mul_zero]
  obtain ⟨M, _, c, onto⟩ := RankCone.exists_surjective (L := L) (r := fun i => (d i)⁻¹) hn hb
    ⟨r, .of_forall fun i => by rw [← div_eq_inv_mul]; exact hr i⟩
  let val (z : ∀ i, L i) (i) : C.Cut := (z i).val.val
  have hval (z) : val z ≤ T := fun i => (z i).prop
  have ext : Function.Injective val :=
    fun _ _ e => funext fun i => Subtype.ext (LocLen.Dom.ext (congrFun e i))
  let clip (x : ι → C.Cut) (i) : L i := ⟨⟨x i ⊓ T i, (hl i).inf_right⟩,
    show x i ⊓ T i ≤ T i from inf_le_right⟩
  have e {x} (le : x ≤ T) : val (clip x) = x :=
    funext fun i => inf_of_le_left (le i)
  refine ⟨{
    top := T
    Lat := M
    lim := fun x => c.lim (clip x)
    tendsto_len := by
      intro x hx
      refine (c.tendsto_len (clip x)).congr fun i => ?_
      rw [div_eq_inv_mul, ← congrFun (e hx) i]
      rfl
    surj := by
      intro X
      obtain ⟨z, rfl⟩ := onto X
      exact ⟨val z, hval z, congrArg _ (ext (e (hval z)))⟩
    lim_top := by
      rw [show clip T = ⊤ from ext (e le_rfl)]
      exact c.lim_top
    lim_inf := by
      intro x y hx hy
      refine Eq.trans (congrArg c.lim (ext ?_)) (c.lim_inf (clip x) (clip y))
      exact (e (inf_le_left.trans hx)).trans (congrArg₂ (· ⊓ ·) (e hx).symm (e hy).symm)
    lim_sup := by
      intro x y hx hy
      refine Eq.trans (congrArg c.lim (ext ?_)) (c.lim_sup (clip x) (clip y))
      exact (e (sup_le hx hy)).trans (congrArg₂ (· ⊔ ·) (e hx).symm (e hy).symm)
  }, rfl⟩

namespace Chart
variable {u ℓ d} (c : Chart u ℓ d) {x y : ι → C.Cut}

lemma mono (hy : y ≤ c.top) (h : x ≤ y) : c.lim x ≤ c.lim y :=
  inf_eq_left.mp ((c.lim_inf (h.trans hy) hy).symm.trans
    (congrArg _ (inf_of_le_left h)))

lemma tendsto_gap (hx : x ≤ c.top) (hy : y ≤ c.top) :
    Tendsto (fun i => (ℓ i).gap (x i) (y i) / d i) u.toFilter (𝓝 (gap (c.lim x) (c.lim y))) := by
  rw [gap_eq, ← c.lim_inf hx hy]
  refine ((c.tendsto_len hx).sub (c.tendsto_len (inf_le_left.trans hx))).congr fun i => ?_
  rw [← sub_div]
  rfl

def repr (X : c.Lat) : ι → C.Cut := (c.surj X).choose

lemma repr_le (X) : c.repr X ≤ c.top := (c.surj X).choose_spec.1

lemma lim_repr (X) : c.lim (c.repr X) = X := (c.surj X).choose_spec.2

variable (c' : Chart u ℓ d) (f : ι → C.Arr)

/-- Action by arrows descends to limits if it respects the framespace. -/
def map (X : c.Lat) : c'.Lat :=
  c'.lim (fun i => (f i).map (c.repr X i))

structure Fits : Prop where
  local_source (i) : (ℓ i).Local (c.top i)
  space (i) : (f i).map (c.top i) ≤ c'.top i
  pos (i) : 0 < d i

namespace Fits
variable {c c' f} (h : c.Fits c' f)
include h

lemma map_le (hx : x ≤ c.top) : (fun i => (f i).map (x i)) ≤ c'.top :=
  fun i => ((f i).map_mono (hx i)).trans (h.space i)

lemma gap_lim_map (hx : x ≤ c.top) (hy : y ≤ c.top) :
    gap (c'.lim fun i => (f i).map (x i)) (c'.lim fun i => (f i).map (y i)) ≤
      gap (c.lim x) (c.lim y) :=
  le_of_tendsto_of_tendsto' (c'.tendsto_gap (h.map_le hx) (h.map_le hy))
    (c.tendsto_gap hx hy) fun i =>
      div_le_div_of_nonneg_right
        ((ℓ i).gap_map_le _ ((h.local_source i).of_le (hx i)) _) (h.pos i).le

lemma gap_map (X Y) : gap (c.map c' f X) (c.map c' f Y) ≤ gap X Y := by
  have t := h.gap_lim_map (c.repr_le X) (c.repr_le Y)
  rwa [c.lim_repr, c.lim_repr] at t

lemma map_lim (hx : x ≤ c.top) :
    c.map c' f (c.lim x) = c'.lim fun i => (f i).map (x i) := by
  apply le_antisymm
  · refine le_of_gap ((h.gap_lim_map (c.repr_le _) hx).trans_eq ?_)
    rw [c.lim_repr, gap_self]
  · refine le_of_gap ((h.gap_lim_map hx (c.repr_le _)).trans_eq ?_)
    rw [c.lim_repr, gap_self]

lemma map_sup (X Y) :
    c.map c' f (X ⊔ Y) = c.map c' f X ⊔ c.map c' f Y := by
  obtain ⟨x, hx, rfl⟩ := c.surj X
  obtain ⟨y, hy, rfl⟩ := c.surj Y
  rw [← c.lim_sup hx hy, h.map_lim (sup_le hx hy), h.map_lim hx, h.map_lim hy,
    ← c'.lim_sup (h.map_le hx) (h.map_le hy)]
  exact congrArg _ (funext fun i => (f i).map_sup (x i) (y i))

end Fits
end Chart
end Abstract

variable {W : Coh} {G : QGroup} {R : Rotor W G}

abbrev WindowChart (g : R.rotation.Germ) :=
  Chart g.u (fun i => R.eval i.2.1 i.2.2) (fun i => pWeight i.2.1)

lemma window_chart [W.Strict] [R.Law] (g : R.rotation.Germ) (b : ℝ) (A : W.C.Ob) :
    ∃ c : WindowChart g, 0 < b → W.Bundle A →
      c.top = fun i => (R.strip i.2.1 b A).full := by
  let : FreeUl g.u := ⟨_, tendsto_nat_floor_atTop.comp g.time⟩
  by_cases h : 0 < b ∧ W.Bundle A
  · obtain ⟨c, hc⟩ := exists_chart g.u (fun i => R.eval i.2.1 i.2.2)
      (fun i => pWeight i.2.1) (fun _ => pWeight_pos _)
      (fun i => (R.strip i.2.1 b A).full) (fun _ => R.strip_local _ h.1 _ _)
      _ (fun _ => (R.scaled_strip _ h.1 _ h.2).le)
    exact ⟨c, fun _ _ => hc⟩
  obtain ⟨c, -⟩ := exists_chart g.u (fun i => R.eval i.2.1 i.2.2)
    (fun i => pWeight i.2.1) (fun _ => pWeight_pos _)
    (fun _ => ⊥) (fun _ => LocLen.local_bot _) 0 (fun _ => by simp)
  exact ⟨c, fun hb a => (h ⟨hb,a⟩).elim⟩

lemma construct [W.Strict] [R.Law] : Nonempty R.Atlas := by
  choose c hc using window_chart (R := R)
  let cut (b : ℝ) (A) (x : ℝ → W.G.Cut) (i : ℝ × R.base.Site) :=
    R.spec i.2.1 b A (x i.1)
  let downFn (L b : ℝ) (A) (i : ℝ × R.base.Site) :=
    R.down i.2.1 L b A
  have le (g) {b A x} (hb : 0 < b) (hx : W.VisibleSeq A x) :
      cut b A x ≤ (c g b A).top := by
    rw [hc _ _ _ hb hx.bundle]
    exact fun _ => R.spec_le _ hb (hx _)
  have fit (g) {b L A} (hb : 0 < b) (h : b ≤ L) (a : W.Bundle A) :
      (c g L A).Fits (c g b A) (downFn L b A) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => pWeight_pos _⟩
    · rw [hc _ _ _ (hb.trans_le h) a]
      exact R.strip_local _ (hb.trans_le h) _ _
    · simp only [hc g b A hb a]
      rw [← (R.down_on i.2.1 hb h A).tgt]
      exact Arr.map_le_full ..
  refine ⟨{
    Lat g b A := (c g b A).Lat
    pin g b A x := (c g b A).lim (cut b A x)
    shorter {g L A} b := (c g L A).map (c g b A) (downFn L b A)
    pin_mono := ?_
    pin_full := ?_
    len_pin := ?_
    gap_pin := ?_
    shorter_pin := ?_
    gap_shorter := fun hb h a => (fit _ hb h a).gap_map
    shorter_sup := fun hb h a => (fit _ hb h a).map_sup
    relay_iff := ?_
  }⟩
  · intro g b A x y hb hx hy h
    exact (c g b A).mono (le g hb hy)
      fun _ => R.spec_mono _ hb (hx _) (hy _) (h _)
  · intro g b A hb a
    refine Eq.trans (congrArg (c g b A).lim ?_) (c g b A).lim_top
    rw [hc _ _ _ hb a]
    exact funext fun _ => R.spec_full _ hb a
  · intro g b A x hb hx
    apply tendsto_nhds_unique ((c g b A).tendsto_len (le g hb hx))
    refine (((hx.tendsto_ulen g.U).comp g.tendsto_U).const_mul b).congr fun _ => ?_
    exact (R.scaled_spec _ hb _ (hx _)).symm
  · intro g b A x y hb hx hy
    exact tendsto_nhds_unique ((c g b A).tendsto_gap (le g hb hx) (le g hb hy))
      (R.tendsto_dropObs hb g hx hy)
  · intro g b L A x hb h hx
    rw [(fit g hb h hx.bundle).map_lim (le g (hb.trans_le h) hx)]
    exact congrArg (c g b A).lim (funext fun _ => R.down_spec _ hb h (hx _))
  · intro g b L A x y x' y' hb h hx hy hx' hy'
    have hL := hb.trans_le h
    have src := inf_le_left (b := cut L A y) |>.trans (le g hL hx)
    have tgt := inf_le_left (b := cut b A y') |>.trans (le g hb hx')
    have ok := fit g hb h hx.bundle
    have t := (c g b A).tendsto_gap (ok.map_le src) tgt
    rw [← (c g L A).lim_inf (le g hL hx) (le g hL hy),
      ← (c g b A).lim_inf (le g hb hx') (le g hb hy'), ok.map_lim src,
      ← gap_eq_zero]
    exact ⟨tendsto_nhds_unique t, fun e => t.trans (le_of_eq (congrArg _ e))⟩

public theorem atlas_task : C08.CoreTasks.Atlas :=
  fun _ _ _ _ _ => construct

end OAI.NumberTheory.BSD.RADCOM.Rotor
