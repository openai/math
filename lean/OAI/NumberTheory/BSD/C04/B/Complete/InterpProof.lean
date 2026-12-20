module

public import OAI.NumberTheory.BSD.C04.B.Complete.Interp
public import OAI.NumberTheory.BSD.C04.B.Complete.JetLocal
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PlaceSpec
import OAI.NumberTheory.BSD.C03.Lit.Regional
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Horizontal packet contact and interpolation: proof of InterpAPI

Translate the finite approximation estimates to literal coordinate
identities through the required duration. For interpolation the
factor of cost `z L` can be chosen as the corresponding power of
a single scalar of log-norm `-L` in the field, available as a local
parameter of a point difference.

At the spot, we identify a shorter-duration projection kernel via
the scalar action. Dually this gives the required interpolation of
the initial segment of the jet packet.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter Real Stage Obj

namespace OAI.NumberTheory.BSD.Horiz

namespace Interp

open Lit Lit.Space

variable {E : Geo} {w : ℚ} {p : Nat.Primes} {F : Amb} [NumberField F]
  (v : Spot F (some p)) {P : Pt}

private lemma finite : ∃ e : ℂ ≃+* Cp p, v.world = .fin e := by
  have h := v.base_world
  generalize v.world = x at *
  cases x with
  | inf => simp at h
  | @fin q e =>
    have : q = p := Option.some.inj h
    subst q; exact ⟨e,rfl⟩

private lemma sep (good : E.Good p) {Q : Pt} {L : ℝ} (hL : 0 < L)
    (h : contact E v.world P Q = L) :
    E.rho v.world (P - Q) = exp (-L) := by
  rcases eq_or_ne P Q with rfl|hne
  · rw [contact_self] at h; exact (hL.ne h).elim
  obtain ⟨e,he⟩ := finite v
  rw [← h, he, rho_eq_exp e good hne]

private lemma exists_scale (good : E.Good p) {Q : Pt} (hP : P ∈ Defined E F)
    (hQ : Q ∈ Defined E F) {L : ℝ} (hL : 0 < L)
    (h : contact E v.world P Q = L) :
    ∃ r ∈ F, v.extAbs r = exp (-L) := by
  obtain ⟨hx,hy⟩ := mem_defined.mp ((Defined E F).sub_mem hP hQ)
  refine ⟨E.param (P - Q), F.div_mem hx hy, ?_⟩
  have hr := sep v good hL h
  obtain ⟨e,he⟩ := finite v
  unfold Spot.extAbs
  rw [he] at hr ⊢
  exact (E.v_param _ (hr.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hL)))).trans hr

private lemma eventually_pow {u : ℝ} (hu : 0 ≤ u) (L : ℝ)
    {s : ℝ} (hs : u * L < s) :
    ∀ᶠ D in dlarge, exp L ^ powerNat u D ≤ radius D s := by
  filter_upwards [((tendsto_powerNat_div hu).mul_const L).eventually
    (gt_mem_nhds hs)] with D hD
  rw [le_radius_iff (pow_pos (exp_pos _) _), log_pow, log_exp, mul_div_right_comm]
  exact hD.le

private lemma power_cost {u L : ℝ} (hu : 0 ≤ u) {r : ℂ} (hr : r ∈ F)
    (h : v.extAbs r = exp L) :
    (Mat.scalar .unit (power r u)).localCost v (u * L) := by
  rw [Mat.localCost.scalar_unit_iff]
  refine ⟨Eventually.of_forall fun _ => pow_mem hr _, fun ε hε => ?_⟩
  simp_rw [power, map_pow, h]
  exact eventually_pow hu L (lt_add_of_pos_right _ hε)

private lemma cost_zero {X Y : Space} {A : X.Mat Y} (h : ∀ D i j, A D i j ∈ F)
    (hv : ∀ D i j, v.extAbs (A D i j) ≤ 1) :
    A.localCost v 0 :=
  ⟨Eventually.of_forall h, Mat.localBound.of_radius (Eventually.of_forall fun D i j => by
    rw [radius_zero]; exact hv D i j)⟩

section

variable [AG.JetMatAPI]

private lemma jet_cost (hP : P ∈ Defined E F) (w : ℚ) (d : ℝ) :
    (jet E w F P p d).localCost v 0 := by
  apply cost_zero v
  · exact fun _ _ _ => AG.jetMat_mem hP _ p _ _
  · obtain ⟨e,he⟩ := finite v
    rw [Spot.extAbs, he]
    exact fun _ _ _ => AG.jetMat_fin hP _ p e _ _

omit [AG.JetMatAPI] in
private lemma depth_le (w : ℚ) (d : ℝ) (D : ℕ+) :
    powerNat (min d w) D ≤ powerNat w D :=
  powerNat_mono (min_le_right ..) D

variable [AG.JetLocalAPI]

private lemma touch (w : ℚ) (good : E.Good p) {Q : Pt}
    (hP : P ∈ Defined E F) (hQ : Q ∈ Defined E F)
    {L : ℝ} (hL : 0 < L) (h : contact E v.world P Q = L)
    (d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : (unarySpace (min (d+δ) w)).Mat (unarySpace (min d w)),
      A.localCost v 0 ∧
      (jet E w F P p d - A * jet E w F Q p (d+δ)).localCost v (-(δ*L)) := by
  obtain ⟨e,he⟩ := finite v
  let B : (unarySpace (min (d+δ) w)).Mat (unarySpace w) :=
    ⟨fun D => AG.jetCols E _ F Q p (depth_le w _ D)⟩
  have hB : B.localCost v 0 := by
    refine cost_zero v (fun D => AG.jetCols_mem hQ _ p (depth_le w _ D)) ?_
    rw [Spot.extAbs, he]
    exact fun D => AG.jetCols_fin hQ _ e (depth_le w _ D)
  have hp := jet_cost v hP w d
  have ha := hp.mul_zero_left hB
  refine ⟨_, ha, (hp.sub (ha.mul_zero_left (jet_cost v hQ w _))).over, ?_⟩
  apply Mat.localBound.of_radius
  refine Eventually.of_forall fun D i j => ?_
  let hd := depth_le w d D
  let hδ' := depth_le w (d+δ) D
  let A := AG.jetRows E _ F P p hd
  rw [Spot.extAbs, he]
  change ‖e ((A - A * AG.jetCols E _ F Q p hδ' * AG.jetRows E _ F Q p hδ') i j)‖ ≤ _
  rcases le_total (w : ℝ) (d+δ) with hl|hl
  · rw [AG.sub_mul_jetRows hQ, Finset.sum_eq_zero, map_zero, norm_zero]
    · exact radius_nonneg ..
    · intro k hk
      rw [Finset.mem_filter, min_eq_right hl] at hk
      exact (k.isLt.not_ge hk.2).elim
  refine (AG.jetRows_contact good e hP hQ _ hd hδ' i j).trans ?_
  have hr := sep v good hL h
  rw [he] at hr
  have hdw : d ≤ w := (le_add_of_nonneg_right hδ.le).trans hl
  have hd0 : 0 ≤ d := by
    by_contra! h
    have h' : powerNat (min d w) D = 0 :=
      powerNat_eq_zero ((min_le_left ..).trans h.le) D
    exact (Nat.zero_le i.val).not_gt (i.isLt.trans_eq h')
  rw [hr, min_eq_left hl, min_eq_left hdw, ← exp_nat_mul, radius, exp_le_exp,
    mul_neg, mul_neg, neg_le_neg_iff, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hL.le
  have := (powerNat_mono (le_add_of_nonneg_right (a := d) hδ.le) D).trans
    (Nat.le_add_right _ 1)
  rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
  linarith only [powerNat_le hd0 D, lt_powerNat_add_one (d+δ) D]

private lemma combine (good : E.Good p) {m : ℕ} (hm : 0 < m)
    (Q : Fin m → Pt) (hP : P ∈ Defined E F) (hQ : ∀ i, Q i ∈ Defined E F)
    {L : ℝ} (hL : 0 < L) (hpq : ∀ i, contact E v.world P (Q i) = L)
    (hqq : Pairwise fun i j => contact E v.world (Q i) (Q j) = L)
    {z d : ℝ} (hz : 0 < z) (hd : 0 < d) (hzw : z ≤ w) (hdw : d ≤ w) :
    ∃ (s : ℕ+ → ℂ) (A : Fin m → (unarySpace (min d w)).Mat (unarySpace (min z w))),
      (∀ D, s D ≠ 0) ∧
      (Mat.scalar .unit s).localCost v (-(z*L)) ∧
      (Mat.scalar .unit s⁻¹).localCost v (z*L) ∧
      (∀ i, (A i).localCost v 0) ∧
      (s • jet E w F P p z - ∑ i, A i * jet E w F (Q i) p d).localCost v (-(m*d*L)) := by
  obtain ⟨r,hr,hv⟩ := exists_scale v good hP (hQ ⟨0,hm⟩) hL (hpq _)
  obtain ⟨e,he⟩ := finite v
  have hp (i) := sep v good hL (hpq i)
  have hq : Pairwise fun i j => E.rho v.world (Q i - Q j) = exp (-L) :=
    fun _ _ h => sep v good hL (hqq h)
  rw [he] at hp hq
  have er : ‖e r‖ = exp (-L) := by rw [← hv, Spot.extAbs, he]; rfl
  let s := power r z
  have hs (D) : ‖e (s D)‖ ≤ exp (-L) ^ powerNat (min z w) D := by
    unfold s
    rw [min_eq_left hzw, power, map_pow, norm_pow, er]
  let b D := r ^ (m * powerNat (min d w) D)
  have hb (D) : ‖e (b D)‖ = exp (-L) ^ (m * powerNat (min d w) D) := by
    rw [map_pow, norm_pow, er]
  choose a am av ax using (fun D => AG.JetLocalAPI.interp good e hP Q hQ (exp_pos _)
    (exp_lt_one_iff.mpr (neg_neg_of_pos hL)) hp hq _
    (depth_le w z D) (depth_le w d D) (a := s D) (b := b D)
    (pow_mem hr _) (hs D) (pow_mem hr _) (hb D).ge)
  let A (i : Fin m) : (unarySpace (min d w)).Mat (unarySpace (min z w)) :=
    ⟨fun D => a D i⟩
  have ha (i) : (A i).localCost v 0 := by
    refine cost_zero v (fun D => am D i) ?_
    rw [Spot.extAbs, he]
    exact fun D => av D i
  have hc : (Mat.scalar .unit s).localCost v (-(z*L)) := by
    rw [← mul_neg]; exact power_cost v hz.le hr hv
  refine ⟨s, A, fun _ => pow_ne_zero _ (v.extAbs.pos_iff.mp (hv.symm ▸ exp_pos _)),
    hc, ?_, ha, ?_, ?_⟩
  · rw [show s⁻¹ = power r⁻¹ z from funext fun _ => (inv_pow ..).symm]
    exact power_cost v hz.le (F.inv_mem hr) (by rw [map_inv₀, hv, exp_neg, inv_inv])
  · exact ((jet_cost v hP w z).smul hc).over.sub
      (Mat.localCost.sum (fun i _ => (ha i).mul_zero_left (jet_cost v (hQ i) w d))).over
  · intro ε hε
    have hs' : d * (m * (-L)) < -(m*d*L) + ε := by
      rw [← mul_assoc, mul_comm d, mul_neg]; exact lt_add_of_pos_right _ hε
    filter_upwards [eventually_pow hd.le _ hs'] with D hD i j
    rw [Mat.sub_apply, Mat.sum_apply, Spot.extAbs, he]
    refine (ax D i j).trans ?_
    rw [hb D, pow_mul, min_eq_left hdw, ← exp_nat_mul]
    exact hD

end

section
open OrderDual

variable {A : AC}

private lemma lift_dsp {s t : ℝ} (v : A.BarePlace) (hst : s ≤ t)
    (B : A.Bundle) {ι : Type} [Fintype ι] (X : B.DCut) (Y : ι → B.DCut)
    (h : (Finset.univ.inf fun i => v.sp t B (ofDual (Y i))) ≤
      (v.shorter hst B.obj).comap (v.sp s B (ofDual X))) :
    v.dsp t B X ⊓ (v.shorterL hst B.obj).drange ≤
      Finset.univ.sup fun i => v.dsp t B (Y i) := by
  rw [← v.dmap_shorterL_dsp, ← ofDual_le_ofDual, Finset.ofDual_sup]
  have hh := (v.wrapR t B).monotone h
  rw [map_finset_inf, ← v.comap_shorterL_wrapR] at hh
  exact hh

variable [A.Tensor] [AC.Coord.LocalAPI] (c : A.Coord ⊤) [c.HasPlaces]
  {R : Region ⊤} {t : ℝ} {X Y Z' : Space}

private lemma ker_of_factor {f : X.Mat Y} {g : X.Mat Z'} {a : Y.Mat Z'}
    (hXY : X.grade = Y.grade) (hYZ : Y.grade = Z'.grade)
    (hf : f.LocalCost R 0) (hg : g.LocalCost R 0) (ha : a.LocalCost R 0)
    (herr : (g - a * f).LocalCost R (-t)) :
    (c.lmap R t f).ker ≤ (c.lmap R t g).ker := by
  rw [c.lmap_congr (hXY.trans hYZ) hg herr, c.lmap_mul _ hYZ hXY ha hf, Hom.ker_comp]
  exact Hom.ker_le_comap ..

private lemma ker_of_sum {ι : Type} [Fintype ι]
    {f : ι → X.Mat Y} {g : X.Mat Z'} {a : ι → Y.Mat Z'}
    (hXY : X.grade = Y.grade) (hYZ : Y.grade = Z'.grade)
    (hf : ∀ i, (f i).LocalCost R 0) (hg : g.LocalCost R 0)
    (ha : ∀ i, (a i).LocalCost R 0)
    (herr : (g - ∑ i, a i * f i).LocalCost R (-t)) :
    (Finset.univ.inf fun i => (c.lmap R t (f i)).ker) ≤ (c.lmap R t g).ker := by
  classical
  rw [c.lmap_congr (hXY.trans hYZ) hg herr]
  intro x hx
  have hzero (i) : c.lmap R t (f i) x = 0 := Hom.mem_ker.mp
    ((Finset.inf_le (f := fun i => (c.lmap R t (f i)).ker) (Finset.mem_univ i)) hx)
  have hall (i) := (ha i).mul_zero_left (hf i)
  suffices ∀ s : Finset ι, c.lmap R t (∑ i ∈ s, a i * f i) x = 0 from Hom.mem_ker.mpr (this _)
  intro s
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, c.lmap_zero _ _ (hXY.trans hYZ), Hom.zero_apply]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,
      c.lmap_add _ (hXY.trans hYZ) (hall i) (.sum (fun j _ => hall j)),
      Hom.add_apply, ih, add_zero, c.lmap_mul _ hYZ hXY (ha i) (hf i),
      Hom.comp_apply, hzero, map_zero]

private lemma shorter_comap {g : X.Mat Z'} (hXZ : X.grade = Z'.grade)
    (hg : g.LocalCost R 0) {d u : ℝ} (hd : 0 ≤ d) (hdt : d ≤ t)
    {s : ℕ+ → ℂ} (hn : ∀ D, s D ≠ 0)
    (hs : (Mat.scalar .unit s).LocalCost R (-d))
    (hi : (Mat.scalar .unit s⁻¹).LocalCost R d)
    (hu : u = t - d) (hut : u ≤ t) :
    ((c.here R).shorter hut (c.obj X).obj).comap (c.lmap R u g).ker =
      (c.lmap R t (s • g)).ker := by
  subst u
  rw [← Hom.ker_comp, ← c.shorter_lmap hut hXZ hg, ← Mat.scalar_mul,
    c.lmap_mul _ rfl hXZ ((hs.mono (neg_nonpos.mpr hd)).scalar) hg,
    Hom.ker_comp, Hom.ker_comp, c.ker_lmap_scalar _ hd hdt (Eventually.of_forall hn) hs hi]

end

end Interp

open Interp Lit

public theorem InterpAPI.proof [AG.JetMatAPI] [AG.JetLocalAPI]
    [AC.Coord.LocalAPI] [PktPlaceAPI] : InterpAPI where
  pkt_contact := by
    intro _ _ c _ _ w hw _ good _ _ v _ _ hP hQ _ hL h d _ hδ
    obtain ⟨A,ha,herr⟩ := touch v w good hP hQ hL h d hδ
    apply OrderDual.ofDual_le_ofDual.mp
    rw [AC.BarePlace.ofDual_dsp, AC.BarePlace.ofDual_dsp]
    apply OrderIso.monotone
    have hR := v.region_le_rat (Ω := ⊤) le_top
    unfold AC.Coord.loc
    rw [sp_pkt c hw hP hR, sp_pkt c hw hQ hR]
    exact ker_of_factor c (by rfl) (by rfl) (jet_localCost hw hQ hR _) (jet_localCost hw hP hR _)
      (ha.region le_top) (herr.region le_top)
  pkt_interp := by
    intro _ _ c _ _ _ hw _ good _ _ v _ m Q hP hQ L hL hpq hqq z D e hz he hzw hew hlt hD hst
    have hm : 0 < m := by
      have : 0 < (m : ℝ) := pos_of_mul_pos_left ((hz.trans hlt).trans hD) he.le
      exact_mod_cast this
    obtain ⟨s,A,hn,hs,hi,ha,herr⟩ := combine v good hm Q hP hQ hL hpq hqq hz he hzw hew
    have hR := v.region_le_rat (Ω := ⊤) le_top
    apply lift_dsp _ hst
    unfold AC.Coord.loc
    rw [sp_pkt c hw hP hR]
    simp_rw [fun i => sp_pkt c hw (hQ i) hR]
    unfold Z
    have hp := jet_localCost hw hP hR z
    have hz0 := mul_nonneg hz.le hL.le
    rw [shorter_comap c (by rfl) hp hz0 (mul_le_mul_of_nonneg_right hlt.le hL.le) hn
      (hs.region le_top) (hi.region le_top) (sub_mul D z L) hst]
    exact ker_of_sum c (by rfl) (by rfl) (fun i => jet_localCost hw (hQ i) hR e)
      ((hp.smul (hs.region le_top)).mono (by rw [add_zero]; exact neg_nonpos.mpr hz0))
      (fun i => (ha i).region le_top)
      ((herr.region le_top).mono (neg_le_neg (mul_le_mul_of_nonneg_right hD.le hL.le)))

end OAI.NumberTheory.BSD.Horiz
