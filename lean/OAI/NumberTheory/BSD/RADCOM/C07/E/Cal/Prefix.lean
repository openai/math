module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.SplitDP
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Lattice
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.C07.B.LegalAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Sheet Cones Filter Topology

section
variable {T : Tower} {C : Sheet} {X : HMat ℕ → C.Cut}

-- Repeating a private lemma in C06.Frame.Flat.
lemma flat_limit [C.Length] [C.Ranked] {P : Pen T C} {x : ℕ → HMat ℕ → C.Cut}
    (hx : ∀ n, P.FlatCut (x n))
    (hl : ∀ ⦃w⦄, w ∈ P.dom → Tendsto (fun n => x n w) atTop (𝓝 (X w))) :
    P.FlatCut X := by
  have hm (f : C.Arr) {w} (hw : w ∈ P.dom) :
      Tendsto (fun n => f.map (x n w)) atTop (𝓝 (f.map (X w))) :=
    f.continuous_map.continuousAt.tendsto.comp (hl hw)
  have hc (f : C.Arr) {w} (hw : w ∈ P.dom) :
      Tendsto (fun n => f.comap (x n w)) atTop (𝓝 (f.comap (X w))) :=
    f.continuous_comap.continuousAt.tendsto.comp (hl hw)
  refine { le := fun hu => le_of_tendsto' (hl hu) (fun n => (hx n).le hu)
           action := fun hu hv hs => le_of_tendsto_of_tendsto' (hm _ hu) (hl hv)
             (fun n => (hx n).action hu hv hs)
           detect := ?_, generate := ?_ }
  · intro w d s t hu hv hd hp
    unfold Pen.Detect
    exact le_of_tendsto_of_tendsto'
      ((hc (P.map w (w+d) s) hv).inf_nhds (hc (P.map w (w+d) t) hv))
      (hl hu) (fun n => (hx n).detect hu hv hd hp)
  · intro w d s t hu hv hw hd hp
    unfold Pen.Generate
    exact le_of_tendsto_of_tendsto' (hl hw)
      ((hm (P.map (w+d) (w+d+d) s) hv).sup_nhds (hm (P.map (w+d) (w+d+d) t) hv))
      (fun n => (hx n).generate hu hv hw hd hp)
end

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {P : GoodSet}
  [W.RRegular P] {G : QGroup} {v : PhaseV T W P G} {z : Finset ℕ} {c : ℝ}

variable (v z c) in
/-- Input laws for the profile calibration proof. -/
structure PrefixInputs : Prop where
  disj : Disjoint v.y z
  joint : v.JointLaw v.y z
  pec : v.PECLaw v.y z c
  mask : v.MaskLaw v.y z c
  phase {A : HMat ℕ} : A.DP v.y → (v.phase A).KernelLaw

namespace PrefixInputs

variable {B S : Box} {w : ℝ} {f g : Profile G} {U : Set (Z G)}

/-- `Box.induction_rectangle` formatted for our uses. -/
lemma by_rect {Q : Profile G → Prop} (hf : f ≤ B.profile)
    (rect : ∀ {S : Box} {U}, S ≤ B → S.band = B.band →
      MeasurableSet U → Q (S.profile.piece U))
    (sup : ∀ {r s : Profile G}, r ≤ B.profile → s ≤ B.profile → Disjoint r s →
      Q r → Q s → Q (r ⊔ s))
    (lim : ∀ g : ℕ → Profile G, Monotone g → (∀ n, g n ≤ f) →
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) → (∀ n, Q (g n)) → Q f) :
    Q f := by
  refine B.induction_rectangle f hf ?_ (fun hr hs => sup (hr.trans hf) (hs.trans hf)) lim
  intro x U h0 hx hu hs _
  have e : Profile.step U x = (B.band.box x).profile.piece U := by
    ext t
    by_cases h : t ∈ U
    · rw [Profile.step_apply_of_mem hu (B.isBounded_strip.subset hs) h0 h,
        Profile.piece_apply_of_mem _ hu h, (B.band.box x).profile_of_mem (hs h),
        Band.h_box_of_nonneg _ h0]
    · rw [Profile.step_apply_of_notMem h, Profile.piece_apply_of_notMem _ h]
  exact e.symm ▸ rect (Box.band_box_le hx) rfl hu

lemma box_valid {s : Finset ℕ} (hs : S ≤ B) : (Event.box S).Valid B s := by
  rintro _ rfl
  exact hs

variable (h : PrefixInputs v z c) {A : HMat ℕ}

local notation "F" => Pen.gen (v.slot z B w)
local notation "K" => v.preKer z B w
local notation "Law" => v.PrefixLaw v.y z B w

include h

lemma slot_iff : A ∈ (F).dom ↔ A.PD (v.y ∪ z) :=
  (h.joint.slot_pd B w).mem_iff

private lemma dp_subset : Pen.dpDom (v.y ∪ z) ⊆ (F).dom :=
  fun _ hd => h.slot_iff.mpr (HMat.DP.toPD hd)

private lemma ex : (F).Ex := (h.joint.slot_pd B w).ex.gen

variable [Pen.Laws] [T.Laws]

/-- Identify a candidate from samples on positive diagonal widths. -/
private lemma from_dp {X} (flat : (F).FlatCut X)
    (dp : ∀ {A C : HMat ℕ}, A.DP v.y → C.DP z →
      X (A+C) = (v.phase A).slotKer B w f * (W.η.ob (W.horiz T.E C)).full) :
    Law f ∧ Set.EqOn (K f) X (F).dom := by
  have e : Set.EqOn (K f) X (F).dom := by
    unfold preKer VMark.ker
    refine flat.toLexCut.closeCut_eq h.ex.toDomain h.ex.toAct h.dp_subset
      (Pen.dp_cofinal _) ?_
    intro D hd
    obtain ⟨A,C,ha,hc,rfl⟩ := HMat.DP.split hd h.disj
    rw [splitDP_add _ h.disj ha hc, dp ha hc]
  exact ⟨⟨flat.congr e.symm, fun ha hc =>
    (e (h.dp_subset (ha.add_union hc))).trans (dp ha hc)⟩, e⟩

lemma anti_aux (lf : Law f) (lg : Law g) (hle : f ≤ g) (ha : A ∈ (F).dom) :
    K g A ≤ K f A := by
  refine lg.flat.toStable.le_cofinal lf.flat.toLexCut h.ex.toDomain
    h.dp_subset (Pen.dp_cofinal _) ?_ _ ha
  intro D hd
  obtain ⟨A',C,ha',hc,rfl⟩ := HMat.DP.split hd h.disj
  rw [lf.dp ha' hc, lg.dp ha' hc]
  exact mul_le_mul' ((h.phase ha').slotKer_anti B w hle) le_rfl

/-! ### Rectangle -/

lemma piece {p : Pairing T.E.dyadic} (hp : p.Valid v.y z) (hsig : p.Signed)
    (hs : S ≤ B) (hu : MeasurableSet U) :
    Law (S.profile.piece U) ∧ Set.EqOn (K (S.profile.piece U))
      (v.maskedKer z B w p (Event.box S) U) (F).dom := by
  apply h.from_dp
  · have ht : (Event.box S).tail (v.y ∪ z) B p = (v.slot z B w).dom := by
      rw [(h.joint.slot_pd B w).dom]
      unfold Event.tail
      rw [show (Event.box S).Legal B p = fun _ => True from
        funext fun _ => eq_true Event.legal_box, Pen.dpHull_true]
    have flat := ((h.mask.masked hp hsig (box_valid hs) hu).pec w).flat
    rw [ht] at flat
    exact flat
  · intro A C ha hc
    have e : S.profile.piece U = S.profile ⊓ B.profile.piece U := by
      ext x
      rw [Profile.inf_apply]
      by_cases hx : x ∈ U
      · rw [Profile.piece_apply_of_mem _ hu hx, Profile.piece_apply_of_mem _ hu hx,
          min_eq_left (Box.profile_mono hs x)]
      · rw [Profile.piece_apply_of_notMem _ hx, Profile.piece_apply_of_notMem _ hx,
          min_eq_right (Profile.nonneg _ _)]
    rw [maskedKer, Pi.sup_apply, (h.pec.events hp hsig).box hs (ha.add_union hc).toPD,
      VMark.gres, VMark.res, h.pec.rf_dp ha hc, Table.res_right, W.η.arr_mulT, W.η.arr_idT,
      Arr.ker_mul_id, h.mask.dp_ker ha hc hu,
      e, (h.phase ha).slotKer_inf, (h.phase ha).slotKer_subbox hs,
      (h.phase ha).slotKer_proj _ _ hu, Cut.sup_mul_cut]
    rfl

/-! ### Union on disjoint supports -/

private lemma has_mask (lf : Law f) (hf : f ≤ B.profile)
    (hu : MeasurableSet U) (hs : f.support ⊆ U) (ha : A ∈ (F).dom) :
    (v.mask z B w U A).ker ≤ K f A := by
  refine (h.mask.flat hu B w).toStable.le_cofinal lf.flat.toLexCut h.ex.toDomain
    h.dp_subset (Pen.dp_cofinal _) ?_ _ ha
  intro D hd
  obtain ⟨A',C,ha',hc,rfl⟩ := HMat.DP.split hd h.disj
  rw [lf.dp ha' hc, h.mask.dp_ker ha' hc hu, ← phase_proj, ← (h.phase ha').slotKer_proj _ _ hu]
  refine mul_le_mul' ((h.phase ha').slotKer_anti B w ?_) le_rfl
  intro x
  rcases le_or_gt (f x) 0 with h0 | h0
  · exact h0.trans (Profile.nonneg _ _)
  rw [Profile.piece_apply_of_mem _ hu (hs (f.mem_support.mpr h0))]
  exact hf x

lemma sides (lf : Law f) (lg : Law g) (hf : f ≤ B.profile) (hg : g ≤ B.profile)
    (d : Disjoint f g) (ha : A ∈ (F).dom) :
    let p := v.mask z B w f.support A
    p.Proj ((F).obj A) ∧ p.ker ≤ K f A ∧ p.im ≤ K g A := by
  have hm := f.measurableSet_support
  have hp := h.mask.proj hm (h.slot_iff.mp ha) B w
  refine ⟨hp, h.has_mask lf hf hm Set.Subset.rfl ha, ?_⟩
  have hi := h.has_mask lg hg hm.compl
    (fun _ hg' => Set.disjoint_right.mp ((Profile.disjoint_iff_support_disjoint _ _).mp d) hg') ha
  rwa [h.mask.compl hm (h.slot_iff.mp ha), ← hp.src, ← Arr.rest, hp.ker_rest] at hi

lemma span (lf : Law f) (lg : Law g) (hf : f ≤ B.profile) (hg : g ≤ B.profile)
    (d : Disjoint f g) (ha : A ∈ (F).dom) : K f A ⊔ K g A = (F).full A := by
  obtain ⟨p,k,i⟩ := h.sides lf lg hf hg d ha
  exact le_antisymm (sup_le (lf.flat.le ha) (lg.flat.le ha))
    (p.sup.ge.trans (sup_le (i.trans le_sup_right) (k.trans le_sup_left)))

lemma union (lf : Law f) (lg : Law g) (hf : f ≤ B.profile) (hg : g ≤ B.profile)
    (d : Disjoint f g) :
    Law (f ⊔ g) ∧ Set.EqOn (K (f ⊔ g)) (K f ⊓ K g) (F).dom := by
  apply h.from_dp
  · exact lf.flat.inf_of_sup lg.flat h.ex.toLex (h.ex.flatCut_full.toLexCut.congr
      (fun _ ha => (h.span lf lg hf hg d ha).symm))
  · intro A C ha hc
    rw [Pi.inf_apply, lf.dp ha hc, lg.dp ha hc, (h.phase ha).slotKer_sup,
      Cut.inf_mul_cut ((h.phase ha).host_slotKer B w f).le
        ((h.phase ha).host_slotKer B w g).le le_rfl]

/-! ### Increasing limit -/

lemma limit (hf : f ≤ B.profile) {g : ℕ → Profile G} (hm : Monotone g)
    (hg : ∀ n, g n ≤ f) (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (l : ∀ n, Law (g n)) :
    Law f ∧ ∀ A ∈ (F).dom, Tendsto (fun n => K (g n) A) atTop (𝓝 (K f A)) := by
  let X := fun A => ⨅ n, K (g n) A
  have lim (A) (ha : A ∈ (F).dom) : Tendsto (fun n => K (g n) A) atTop (𝓝 (X A)) :=
    tendsto_atTop_ciInf (fun i j hij => h.anti_aux (l i) (l j) (hm hij) ha) (by bddDefault)
  suffices Law f ∧ Set.EqOn (K f) X (F).dom from
    ⟨this.1, fun A ha => this.2 ha ▸ lim A ha⟩
  refine h.from_dp (flat_limit (fun n => (l n).flat) lim) ?_
  intro A C ha hc
  apply tendsto_nhds_unique (lim _ (h.dp_subset (ha.add_union hc)))
  simp_rw [fun n => (l n).dp ha hc]
  apply Tendsto.mul _ tendsto_const_nhds
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [(h.phase ha).dist_slotKer, inf_eq_left.mpr hf,
    fun n => inf_eq_left.mpr ((hg n).trans hf)]
  simpa using (((v.phase A).intensity.tendsto_δ hm hg ht).const_mul (v.phase A).fam.ρ)

/-! ### Conclusion -/

lemma law (hf : f ≤ B.profile) : Law f := by
  apply by_rect hf
  · intro S U hs _ hu
    have hp : (Pairing.same (Λ := T.E.dyadic) ∅ id).Valid v.y z :=
      ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ _ h => h⟩
    exact (h.piece hp (fun _ _ => SignedTag.id) hs hu).1
  · exact fun hr hs d lr ls => (h.union lr ls hr hs d).1
  · exact fun _ hm hg ht l => (h.limit hf hm hg ht l).1

lemma anti (hle : f ≤ g) (hg : g ≤ B.profile) (ha : A ∈ (F).dom) :
    K g A ≤ K f A :=
  h.anti_aux (h.law (hle.trans hg)) (h.law hg) hle ha

end PrefixInputs

end OAI.NumberTheory.BSD.RADCOM.PhaseV
