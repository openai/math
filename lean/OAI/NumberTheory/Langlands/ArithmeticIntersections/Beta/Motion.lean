module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Contact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.NumberTheory.Langlands.Study.StudyLine
public import OAI.NumberTheory.Langlands.Study.StudyWitt
public import OAI.ArithmeticGeometry.Langlands.TeichCp
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hit
import OAI.NumberTheory.Langlands.Study.StudyWittBasic
import OAI.NumberTheory.Langlands.Witt.PrimitiveResidue

/-!
# The chamber as motion parameter

We use the numerical contact test to compare with hits in beta motion.
Also verify that our use of the contact test agrees with the untilt
and association description.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open ArithmeticGeometry.Langlands
open Mixed

variable (p : ℕ) [Fact p.Prime]

def anchor (k : ℤ) : AinfC p := tag p ⟨beta p k, beta_mem ..⟩

abbrev ev (k : ℤ) := Ainf.thetaIterate p (Cp p) (-k)

lemma ev_anchor (k) : ev p k (anchor p k) = 0 := by
  ext
  rw [anchor, theta_tag]
  dsimp only
  rw [← F_beta_zero, F_neg, sharp_beta_zero, sub_self]
  rfl

lemma ev_teich (k) (z : unitBall (C p)) :
    (ev p k (WittVector.teichmuller p z) : Cp p) = (F p (-k) z).sharp := by
  have h := theta_tag p (-k) z
  simpa [tag] using h

lemma ev_surj (k) : Function.Surjective (ev p k) := by
  intro y
  obtain ⟨z, hz⟩ := exists_sharp y.val
  have hu : F p k z ∈ unitBall (C p) := by
    rw [mem_unitBall, norm_F, ← Tilt.norm_sharp, hz]
    exact Real.rpow_le_one (norm_nonneg _) y.property (zpow_pos (p_pos _) _).le
  refine ⟨WittVector.teichmuller p ⟨_,hu⟩, Subtype.ext ?_⟩
  rw [ev_teich, F_neg, hz]

lemma ev_norm_teich (k) (z : unitBall (C p)) :
    ‖ev p k (WittVector.teichmuller p z)‖ = ‖z‖ ^ ((p : ℝ)^k)⁻¹ := by
  change ‖(ev p k (WittVector.teichmuller p z) : Cp p)‖ = _
  rw [ev_teich, Tilt.norm_sharp, norm_F, zpow_neg]
  rfl

lemma ev_norm_bracket (k) (d : ℚ) (hd : 0 ≤ d) :
    ‖ev p k (boxBracket p d)‖ = pRad p (d / (p : ℝ)^k) := by
  rw [boxBracket_eq, ev_norm_teich]
  rw [show ‖boxTilt p d‖ = ‖(boxTilt p d).val‖ from rfl, boxTilt_val p hd,
    Tilt.norm_scale, pRad, pRad, ← Real.rpow_mul (p_pos p).le, neg_mul, div_eq_mul_inv]

variable [BoxBranchAPI]
open AinfOrder NumberField

lemma ev_eq_zero (k) (x) :
    ev p k x = 0 ↔ anchor p k ∣ x := by
  constructor
  · intro hx
    let : Unique (ℚ →+* Cp p) := ⟨⟨algebraMap _ _⟩, fun _ ↦ Subsingleton.elim ..⟩
    let i := algebraMap (AinfC p) (AinfOrder p ℚ)
    have ha := BoxBranchAPI.product p ℚ (-k)
    rw [neg_neg, Fintype.prod_unique] at ha
    have hb : i (anchor p k) ∣ i x := by
      have eq : anchor p k = p - boxBracket p ((p : ℚ)^k) := by
        rw [boxBracket_eq, anchor, tag,
            show boxTilt p _ = ⟨beta p k, beta_mem ..⟩ from Subtype.ext
              (boxTilt_val p (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).le)]
      rw [eq, map_sub, map_natCast]
      refine dvd_trans ha.dvd' (((BoxBranchAPI.branch _ _).dvd _).mpr ?_)
      rw [eval_left, hx]; rfl
    let g : 𝓞 ℚ →+* AinfC p := (algebraMap ℤ _).comp Rat.ringOfIntegersEquiv.toRingHom
    simpa [i] using map_dvd (AinfOrder.lift (RingHom.id _) g) hb
  · intro h; simpa [ev_anchor] using map_dvd (ev p k) h

variable {p}

def Stone.anchorAt (s : Stone p) (k : ℤ) : AinfC p :=
  tag p ⟨s.fleck k, (s.fleck_lt k).le⟩

/-- Changing root system does not change the anchor ideal in the contact definition. -/
lemma Stone.associated (s : Stone p) (k) :
    Associated (anchor p k) (s.anchorAt k) := by
  have hd : anchor p k ∣ s.anchorAt k := by
    apply (ev_eq_zero ..).mp
    ext
    rw [Stone.anchorAt, theta_tag]
    dsimp only
    rw [Stone.fleck, F_neg, s.2, sub_self]
    rfl
  obtain ⟨u,hu⟩ := hd
  have h : IsUnit u := by
    apply Witt.Primitive.isUnit_right (x := anchor p k)
    · rw [← hu]
      exact Witt.primitive_sub_teichmuller
        (show ‖(⟨_, (s.fleck_lt k).le⟩ : unitBall (C p))‖ < 1 from s.fleck_lt k)
    · exact (Witt.primitive_sub_teichmuller
        (show ‖(⟨beta p k, beta_mem ..⟩ : unitBall (C p))‖ < 1 from
          (norm_beta _ _).trans_lt (rad_lt ..))).1
  exact ⟨h.unit, hu.symm⟩

lemma Hit.assoc {k} {z : C p} (hz : ‖z‖ < 1) {d} (hd : 0 < d)
    (h : Hit p k d z) :
    ∃ u : (AinfC p)ˣ, boxBracket p d ∣ tag p ⟨z,hz.le⟩ - anchor p k * u := by
  let x := tag p ⟨z,hz.le⟩
  let t := boxBracket p d
  let e := ev p k
  have ht : 0 < ‖(e t).val‖ := (ev_norm_bracket p k d hd.le).symm ▸ pRad_pos ..
  have hv : (e x).val / (e t).val ∈ unitBall (Cp p) := by
    rw [mem_unitBall, norm_div]
    exact (div_le_one ht).mpr (h.choose_spec.trans_eq (ev_norm_bracket _ _ _ hd.le).symm)
  obtain ⟨b,hb⟩ := ev_surj p k ⟨_,hv⟩
  have : e (x - b*t) = 0 := by
    rw [map_sub, map_mul, hb, sub_eq_zero]
    exact Subtype.ext (div_mul_cancel₀ _ (norm_pos_iff.mp ht)).symm
  obtain ⟨a,ha⟩ := (ev_eq_zero ..).mp this
  have hu : IsUnit a := by
    apply Witt.Primitive.isUnit_right (x := anchor p k)
    · rw [← ha]
      apply Witt.primitive_of_residue_eq_p
      have htilt : ‖boxTilt p d‖ < 1 := by
        change ‖(boxTilt p d).val‖ < 1
        rw [boxTilt_val p hd.le, Tilt.norm_scale, ← pRad_zero p]
        exact pRad_strictAnti p (by exact_mod_cast hd)
      have hz' : ‖(⟨z,hz.le⟩ : unitBall (C p))‖ < 1 := hz
      unfold x t
      rw [tag, map_sub, map_sub, map_natCast, WittVector.map_teichmuller,
        unitBall.residue_eq_zero.mpr hz', map_mul, boxBracket_eq, WittVector.map_teichmuller,
        unitBall.residue_eq_zero.mpr htilt, WittVector.teichmuller_zero, mul_zero, sub_zero, sub_zero]
    · exact (Witt.primitive_sub_teichmuller
        (show ‖(⟨beta p k, beta_mem ..⟩ : unitBall (C p))‖ < 1 from
          (norm_beta _ _).trans_lt (rad_lt ..))).1
  refine ⟨hu.unit, ?_⟩
  change t ∣ x - anchor p k * a
  rw [← ha, sub_sub_cancel]
  exact dvd_mul_left _ _

variable {a : Params p}
open BLine Filter Topology

section
omit [BoxBranchAPI]

lemma Params.loose_lt (a : Params p) : a.loose < 1 :=
  ((pRad_strictAnti p) (half_pos (Rat.cast_pos.mpr a.d_pos))).trans_eq (pRad_zero p)

lemma thick {z : C p} (hz : ‖z‖ < a.loose) : Thick (a.d/2) (cpTeich z) :=
  thick_cpTeich (half_pos a.d_pos).le (by push_cast; exact hz.le)

lemma root {z : C p} (hz : ‖z‖ < a.loose) : IsRoot (cpTeich z) :=
  (thick hz).isRoot (half_pos a.d_pos)

variable [IsAlgClosed (C p)] (D : Chamber a)

lemma Chamber.cn_pad {δ x} (hx : x ∈ D.pad δ) : ∀ᶠ z in x.cn, ‖z‖ < a.loose := by
  filter_upwards [((continuous_eval (0 : C p)).continuousAt.tendsto.comp (tendsto_pt_cn x)).eventually
    (gt_mem_nhds (D.pad_bounds hx).1)] with z hz
  simpa [pt_apply] using hz

lemma Chamber.loose_pad {δ z} (hz : pt z ∈ D.pad δ) : ‖z‖ < a.loose := by
  simpa [pt_apply] using (D.pad_bounds hz).1

lemma Chamber.reg_pad (δ) :
    (Study.line (C p)).WRegOn (D.pad δ) cpTeich := by
  apply Study.line_regOn_id.cpTeich (by simp)
  intro x hx
  filter_upwards [D.cn_pad hx] with z hz using (hz.trans a.loose_lt).le

end

variable {F : GField} {r : Request F} {ι : F →+* Cp p}

lemma Hit.hits {k z d} (h : Hit p k d z) {g : F.G} (hyr : IsRoot (cpTeich z))
    (hr : r.Return ι k g) (hv : r.Local ι) (hp : r.π = p) :
    r.Hits ι k g (cpTeich z) d := by
  obtain ⟨hz,he⟩ := h
  rw [hr.hits_iff hv hyr, Request.error, hp, zpow_neg, mul_comm, ← div_eq_mul_inv,
    cpTeich_eq hz]
  rw [tag, map_sub, map_natCast] at he
  simpa using he

lemma Chamber.returns_of_motion (D : Chamber a)
    {X : Type*} {Y : AinfC p → ℝ → X} {path : ℤ → ℝ → X}
    {g : ℤ → F.G} (hr : ∀ k, a.Allowed k → r.Return ι k (g k))
    (hv : r.Local ι) (hp : r.π = p) (hc : 100 * a.b * Real.log p ≤ r.rate p)
    (hY : ∀ y, IsRoot y → ∀ k, a.Allowed k → ∀ d, 0 < d → r.Hits ι k (g k) y d →
      ∀ t ∈ Set.Ico 0 (r.rate p * d), Y y t = path k t) :
    D.Returns (fun z ↦ Y (cpTeich z)) path := by
  apply D.returns_of_contact hc
  intro z hz k hk d hd hit
  exact hY _ (root hz) _ hk d hd (hit.hits (root hz) (hr _ hk) hv hp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
