module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good.GoodWalk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Touch


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H

set_option autoImplicit false
open Tape.K10.Far
variable {A : Arith} {X Y : A.C}

namespace H.Depth

variable (d : Depth A) {U V : Cut X}

/-- Specialization extended by continuity on visible cuts. -/
def sp (U : Cut X) :=
  (𝓝[{u | Rational u}] U).limUnder d.spec

def fee (U V : Cut X) := dirDist (d.sp U) (d.sp V)
def excess (U V : Cut X) := dirDist U V * d.cost - d.fee U V

variable [Shifts A] [Good A] [Bundle X]

lemma lim_spec (h : Visible U) :
    Tendsto d.spec (𝓝[{u | Rational u}] U) (𝓝 (d.sp U)) := by
  let := Good.walk A
  let := torsion_complete (d.red X)
  have := mem_closure_iff_nhdsWithin_neBot.mp h
  apply Cauchy.le_nhds_lim
  refine Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩
  have hl : LipschitzOnWith ⟨d.cost,d.cost_nonneg⟩ d.spec {u : Cut X | Rational u} :=
    LipschitzOnWith.of_dist_le_mul fun _ hu _ hv => d.dist_spec_le hu hv
  intro ε hε
  obtain ⟨δ,H,D⟩ := Metric.uniformContinuousOn_iff.mp hl.uniformContinuousOn ε hε
  refine ⟨d.spec '' ({u | Rational u} ∩ Metric.ball U (δ/2)), image_mem_map
    (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (half_pos H))), ?_⟩
  rintro _ ⟨x,⟨rx,hx⟩,rfl⟩ _ ⟨y,⟨ry,hy⟩,rfl⟩
  exact D x rx y ry ((dist_triangle_right ..).trans_lt
    ((add_lt_add hx hy).trans_eq (add_halves _)))

lemma lim_sp {ι : Type*} {u : ι → Cut X} {l : Filter ι}
    (h : Visible U) (r : ∀ i, Rational (u i)) (t : Tendsto u l (𝓝 U)) :
    Tendsto (fun i => d.spec (u i)) l (𝓝 (d.sp U)) :=
  (d.lim_spec h).comp (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall r⟩)

lemma sp_eq (h : Rational U) : d.sp U = d.spec U :=
  tendsto_nhds_unique (d.lim_sp (l := pure ()) h.visible (fun _ => h) tendsto_const_nhds)
    tendsto_const_nhds

lemma lim_fee {ι : Type*} {u v : ι → Cut X} {l : Filter ι}
    (hu : Visible U) (ru : ∀ i, Rational (u i)) (tu : Tendsto u l (𝓝 U))
    (hv : Visible V) (rv : ∀ i, Rational (v i)) (tv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => dirDist (d.spec (u i)) (d.spec (v i))) l (𝓝 (d.fee U V)) :=
  binary_tendsto dirDist continuous_dirDist (d.lim_sp hu ru tu) (d.lim_sp hv rv tv)

lemma fee_le (hu : Visible U) (hv : Visible V) :
    d.fee U V ≤ dirDist U V * d.cost := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨v,rv,tv⟩ := hv.approx
  exact le_of_tendsto_of_tendsto' (d.lim_fee hu ru tu hv rv tv)
    ((binary_tendsto dirDist continuous_dirDist tu tv).mul_const _)
    (fun _ => d.dirDist_spec_le (ru _) (rv _))

lemma excess_nonneg (hu : Visible U) (hv : Visible V) :
    0 ≤ d.excess U V :=
  sub_nonneg.mpr (d.fee_le hu hv)

lemma sp_mono (hu : Visible U) (hv : Visible V) (h : U ≤ V) : d.sp U ≤ d.sp V := by
  rw [← dirDist_eq_zero]
  refine le_antisymm ((d.fee_le hu hv).trans_eq ?_) (dirDist_nonneg ..)
  rw [dirDist_eq_zero.mpr h, zero_mul]

lemma dist_sp_le (hu : Visible U) (hv : Visible V) :
    dist (d.sp U) (d.sp V) ≤ dist U V * d.cost := by
  rw [dist_eq_dirDist_add, dist_eq_dirDist_add, add_mul]
  exact add_le_add (d.fee_le hu hv) (d.fee_le hv hu)

lemma size_sp (hu : Visible U) : size (d.sp U) = size U * d.cost := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  refine tendsto_nhds_unique ((continuous_size.tendsto _).comp (d.lim_sp hu ru tu))
    ((((continuous_size.tendsto _).comp tu).mul_const _).congr' ?_)
  exact Eventually.of_forall fun _ => (d.size_spec (ru _)).symm

lemma sp_top : d.sp (⊤ : Cut X) = ⊤ := by rw [sp_eq _ (rational_top _), spec_top]

lemma project_sp {d e : Depth A} (h : e ≤ d) (hu : Visible U) :
    (d.sp U).push (proj h X) = e.sp U := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  refine tendsto_nhds_unique
    (((Torsion.continuous_push _).tendsto _).comp (d.lim_sp hu ru tu))
    ((e.lim_sp hu ru tu).congr' (Eventually.of_forall fun i => ?_))
  rw [Function.comp_apply, spec, spec, ← Subobject.push_comp, π_proj]

lemma fee_mono {d e : Depth A} (h : d ≤ e) (hu : Visible U) (hv : Visible V) :
    d.fee U V ≤ e.fee U V := by
  rw [fee, ← project_sp h hu, ← project_sp h hv]
  exact Torsion.dirDist_push_le ..

lemma excess_eq (hu : Visible U) (V : Cut X) :
    d.excess U V = size (d.sp U ⊓ d.sp V) - size (U ⊓ V) * d.cost := by
  unfold excess fee dirDist
  rw [d.size_sp hu]
  ring

lemma excess_inf (hu : Visible U) (hv : Visible V) :
    d.excess U V = dirDist (d.sp U ⊓ d.sp V) (d.sp (U ⊓ V)) := by
  have hi := hu.inf hv
  rw [excess_eq _ hu, dirDist, inf_eq_right.mpr (le_inf
    (d.sp_mono hi hu inf_le_left) (d.sp_mono hi hv inf_le_right)), size_sp _ hi]

lemma excess_sup (hu : Visible U) (hv : Visible V) :
    d.excess U V = dirDist (d.sp (U ⊔ V)) (d.sp U ⊔ d.sp V) := by
  have hi := hu.sup hv
  rw [dirDist, inf_eq_right.mpr (sup_le
    (d.sp_mono hu hi le_sup_left) (d.sp_mono hv hi le_sup_right)), size_sp _ hi,
    excess, fee, dirDist_eq_size_sup_sub, dirDist_eq_size_sup_sub, size_sp _ hv]
  ring

lemma excess_mono {d e : Depth A} (h : d ≤ e) (hu : Visible U) (hv : Visible V) :
    d.excess U V ≤ e.excess U V := by
  rw [d.excess_sup hu hv, e.excess_sup hu hv, ← project_sp h (hu.sup hv),
    ← project_sp h hu, ← project_sp h hv, ← Subobject.push_sup]
  exact Torsion.dirDist_push_le ..

lemma excess_le (hu : Rational U) (hv : Rational V) :
    d.excess U V ≤ cutDeg (U ⊔ V) + cutDeg (U ⊓ V) - cutDeg U - cutDeg V := by
  rw [excess_eq _ hu.visible, sp_eq _ hu, sp_eq _ hv]
  exact d.intersection_loss hu hv

lemma fee_sum (hu : Visible U) (hv : Visible V) {ι : Type*} {s : Finset ι} {D : ι → Depth A}
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    (∑ i ∈ s, D i).fee U V = ∑ i ∈ s, (D i).fee U V := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨v,rv,tv⟩ := hv.approx
  exact tendsto_nhds_unique (lim_fee _ hu ru tu hv rv tv)
    ((tendsto_finsetSum s fun i _ => (D i).lim_fee hu ru tu hv rv tv).congr'
      (Eventually.of_forall fun _ => (gap_sum _ _ h).symm))

lemma excess_sum (hu : Visible U) (hv : Visible V) {ι : Type*} {s : Finset ι} {D : ι → Depth A}
    (h : (s : Set ι).Pairwise (fun i j => (D i).Coprm (D j))) :
    (∑ i ∈ s, D i).excess U V = ∑ i ∈ s, (D i).excess U V := by
  unfold excess
  rw [cost_sum, fee_sum hu hv h, Finset.mul_sum, Finset.sum_sub_distrib]

variable [Bundle Y]

lemma fee_push (f : X ⟶ Y) [Mono f] (hs : Saturated (imageSubobject f))
    (hu : Visible U) (hv : Visible V) :
    d.fee (pushCut f U) (pushCut f V) = d.fee U V := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨v,rv,tv⟩ := hv.approx
  refine tendsto_nhds_unique (d.lim_fee (hu.push f) (fun _ => (ru _).push f)
    (((continuous_pushCut f).tendsto _).comp tu) (hv.push f) (fun _ => (rv _).push f)
    (((continuous_pushCut f).tendsto _).comp tv)) ((d.lim_fee hu ru tu hv rv tv).congr' ?_)
  exact Eventually.of_forall fun _ => (spec_dir_push d f hs (ru _) (rv _)).symm

lemma fee_pull (f : Y ⟶ X) [Epi f] (hu : Visible U) (hv : Visible V) :
    d.fee (pullCut f U) (pullCut f V) = d.fee U V := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨v,rv,tv⟩ := hv.approx
  refine tendsto_nhds_unique (d.lim_fee (hu.pull f) (fun _ => (ru _).pull f)
    (((continuous_pullCut f).tendsto _).comp tu) (hv.pull f) (fun _ => (rv _).pull f)
    (((continuous_pullCut f).tendsto _).comp tv)) ((d.lim_fee hu ru tu hv rv tv).congr' ?_)
  exact Eventually.of_forall fun _ => (spec_dir_pull d f (ru _) (rv _)).symm

lemma fee_box_left (hu : Visible U) (hv : Visible V) {S : Cut Y} (hs : Visible S) :
    d.fee (box U S) (box V S) = d.fee U V * (mass Y - size S) := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨v,rv,tv⟩ := hv.approx
  obtain ⟨s,rs,ts⟩ := hs.approx
  refine tendsto_nhds_unique (d.lim_fee (hu.box hs) (fun _ => box_rat (ru _) (rs _))
    (box_tendsto tu ts) (hv.box hs) (fun _ => box_rat (rv _) (rs _)) (box_tendsto tv ts))
    (((d.lim_fee hu ru tu hv rv tv).mul
      (tendsto_const_nhds.sub ((continuous_size.tendsto _).comp ts))).congr' ?_)
  exact Eventually.of_forall fun _ => (spec_dir_box_left d (ru _) (rv _) (rs _)).symm

lemma fee_box_right (hu : Visible U) {S T : Cut Y} (hs : Visible S) (ht : Visible T) :
    d.fee (box U S) (box U T) = (mass X - size U) * d.fee S T := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨s,rs,ts⟩ := hs.approx
  obtain ⟨t,rt,tt⟩ := ht.approx
  refine tendsto_nhds_unique (d.lim_fee (hu.box hs) (fun _ => box_rat (ru _) (rs _))
    (box_tendsto tu ts) (hu.box ht) (fun _ => box_rat (ru _) (rt _)) (box_tendsto tu tt))
    (((tendsto_const_nhds.sub ((continuous_size.tendsto _).comp tu)).mul
      (d.lim_fee hs rs ts ht rt tt)).congr' ?_)
  exact Eventually.of_forall fun _ => (spec_dir_box_right d (ru _) (rs _) (rt _)).symm

end H.Depth

namespace Tape.K10.Far

/-! Compatibility of boxed tests with true interpolation.
Rational calculation. -/

section
open Depth
variable {d e : Depth A} {U V P : Cut X}

/-- Spill at two depths d (long) and e (short). -/
def spec_runoff (h : e ≤ d) (U V P : Cut X) :=
  dirDist ((d.spec U ⊓ d.spec V).push (proj h X)) (e.spec P)

lemma spec_runoff_pull (h : e ≤ d) (f : Y ⟶ X) [Epi f]
    (hu : Rational U) (hv : Rational V) (hp : Rational P) :
    spec_runoff h (pullCut f U) (pullCut f V) (pullCut f P) = spec_runoff h U V P := by
  rw [spec_runoff, Torsion.dirDist_push, ← d.spec_pull_epi _ hu,
    ← d.spec_pull_epi _ hv, ← e.spec_pull_epi _ hp,
    ← Subobject.pull_inf, ← Subobject.pull_comp, ← proj_naturality,
    Subobject.pull_comp, Torsion.dirDist_pull_epi, spec_runoff, Torsion.dirDist_push]

lemma inf_tensor_top [Torsion X] (S T : Subobject X) (Y : A.C) [Bundle Y] :
    (S ⊓ T).tensor (⊤ : Subobject Y) = S.tensor ⊤ ⊓ T.tensor ⊤ := by
  refine eq_of_le_of_size_eq (le_inf
    (Subobject.tensor_mono inf_le_left le_rfl)
    (Subobject.tensor_mono inf_le_right le_rfl)) ?_
  rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup _ _).symm, ← Subobject.sup_tensor]
  simp_rw [size_tensor_top, ← add_mul, ← sub_mul]
  rw [← size_inf_add_size_sup, add_sub_cancel_right]

lemma spec_runoff_cyl (h : e ≤ d) (hu : Rational U) (hv : Rational V) (hp : Rational P)
    (Y : A.C) [Bundle Y] :
    spec_runoff h (U ⊗ₖ (⊤ : Cut Y)) (V ⊗ₖ ⊤) (P ⊗ₖ ⊤) = spec_runoff h U V P * mass Y := by
  have eq : proj h _ ≫ (e.redLeft X Y).hom =
      (d.redLeft X Y).hom ≫ ((proj h X) ▷ Y) := by
    rw [← cancel_epi (d.π _), π_proj_assoc, π_redLeft_hom, π_redLeft_hom_assoc,
      ← comp_whiskerRight, π_proj]
  rw [spec_runoff, ← Torsion.dirDist_push_mono (e.redLeft ..).hom,
    ← Subobject.push_comp, eq, Subobject.push_comp, Subobject.push_inf,
    d.redLeft_spec hu, d.redLeft_spec hv, ← inf_tensor_top, e.redLeft_spec hp,
    Subobject.push_tensor_whiskerRight, dirDist_tensor_top, spec_runoff]

lemma box_proj' {B : Cut Y} (hb : Rational B) (U : Cut X) :
    pullCut (X ◁ (sat B).proj) (U ⊗ₖ ⊤) = box U B := by
  rw [← id_tensorHom, pullCut_tensor, pullCut_tensor_bot,
      pullCut_proj_bot, hb.liftCut_sat, pullCut_id, pullCut_id, pullCut_top,
      bot_tensorCut, bot_sup_eq, sup_comm]

lemma spec_runoff_box (h : e ≤ d) (hu : Rational U) (hv : Rational V) (hp : Rational P)
    {B : Cut Y} (hb : Rational B) :
    spec_runoff h (box U B) (box V B) (box P B) = spec_runoff h U V P * (mass Y - size B) := by
  have := hb.saturated.bundle
  simp_rw [← box_proj' hb]
  rw [spec_runoff_pull _ _ (hu.tensor (rational_top _)) (hv.tensor (rational_top _))
    (hp.tensor (rational_top _)), spec_runoff_cyl h hu hv hp, mass_quot, hb.mass_sat]

end


open Depth

variable {d e : Depth A} {U V P : Cut X}

def runoff (h : e ≤ d) (U V P : Cut X) :=
  dirDist ((d.sp U ⊓ d.sp V).push (proj h X)) (e.sp P)

variable [Shifts A] [H.Good A] [Bundle X]

lemma runoff_lim (h : e ≤ d) {u v p : ℕ → Cut X}
    (hu : Visible U) (ru : ∀ n, Rational (u n)) (tu : Tendsto u atTop (𝓝 U))
    (hv : Visible V) (rv : ∀ n, Rational (v n)) (tv : Tendsto v atTop (𝓝 V))
    (hp : Visible P) (rp : ∀ n, Rational (p n)) (tp : Tendsto p atTop (𝓝 P)) :
    Tendsto (fun n => spec_runoff h (u n) (v n) (p n)) atTop (𝓝 (runoff h U V P)) :=
  binary_tendsto dirDist continuous_dirDist
    (((Torsion.continuous_push _).tendsto _).comp
      (binary_tendsto (· ⊓ ·) (by fun_prop) (d.lim_sp hu ru tu) (d.lim_sp hv rv tv)))
    (e.lim_sp hp rp tp)

lemma runoff_box [Bundle Y] (h : e ≤ d)
    (hu : Visible U) (hv : Visible V) (hp : Visible P) {B : Cut Y} (hb : Visible B) :
    runoff h (box U B) (box V B) (box P B) = runoff h U V P * (mass Y - size B) := by
  obtain ⟨u,ru,tu⟩ := hu.approx
  obtain ⟨v,rv,tv⟩ := hv.approx
  obtain ⟨p,rp,tp⟩ := hp.approx
  obtain ⟨b,rb,tb⟩ := hb.approx
  refine tendsto_nhds_unique (runoff_lim h
    (hu.box hb) (fun _ => box_rat (ru _) (rb _)) (box_tendsto tu tb)
    (hv.box hb) (fun _ => box_rat (rv _) (rb _)) (box_tendsto tv tb)
    (hp.box hb) (fun _ => box_rat (rp _) (rb _)) (box_tendsto tp tb))
    (((runoff_lim h hu ru tu hv rv tv hp rp tp).mul
      (tendsto_const_nhds.sub ((continuous_size.tendsto _).comp tb))).congr' ?_)
  exact Eventually.of_forall fun _ => (spec_runoff_box h (ru _) (rv _) (rp _) (rb _)).symm

end Tape.K10.Far
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
