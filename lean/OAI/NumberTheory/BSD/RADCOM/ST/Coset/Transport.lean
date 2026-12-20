module

public import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Form
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Approx

/-!
# Joint coset splitting constrains crossings
-/

namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset
open Sheet Sheet.Arr PhaseRF MeasureTheory Set
open scoped symmDiff

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}

private lemma Integral.loc_cross {m : Set (Z G)} (i : Integral F m) (h : F.Valid)
    {p} (hp : p ∈ S) {d} (hd : 0 ≤ d) {B A} (hc : Box.Cross p d B A) (w : ℝ) :
    F.loc p d A w m ⊚ F.fam.cross p d B A w =
      F.fam.cross p d B A w ⊚ F.loc p d B w m := by
  obtain ⟨f,hf,e⟩ := i
  have l C : F.loc p d C w m = (W.place p).redArr d (f (.slot C w)) := by
    rw [loc, ← e]
    have b := h.rf.bundle_S C w
    exact ((W.place p).specializes_arr hd b b (hf.on _)).shadow
  rw [l, l]
  exact h.rf.cross_nat hp hd hc h.rf hf w

variable [EvalTheory] [LocalTheory]
  {R : Rotation (W.evalBase S) G} (h : F.Seeded R)
  {p} (hp : p ∈ S) (ω : (W.place p).Ev)
include h

private lemma symmDiff_zero (A : Box) {m : Set (Z G)}
    (hm : MeasurableSet m) (i : Integral F m) :
    F.intensity.m (A.profile.piece (((· * R.α ⟨⟨p,hp⟩,ω⟩) ⁻¹' m) ∆ m)) = 0 := by
  let B : Box := ⟨(A.translate (logPrime p)).band, A.h+1,
    add_nonneg A.h_nonneg zero_le_one⟩
  have hn : A.translate (↑(1 : ℤ) * logPrime p) ≤ B := by
    rw [Int.cast_one, one_mul]
    exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  have hd' : 0 < B.h - A.h := by simp [B]
  let d := logPrime p * min A.nuLo B.nuLo * (B.h - A.h)
  have hd : 0 < d :=
    mul_pos (mul_pos (logPrime_pos p) (lt_min A.nuLo_pos B.nuLo_pos)) hd'
  have hc : Box.Cross p d B A := Box.Cross.of_translate 1 hn le_rfl
  let α := R.α ⟨⟨p,hp⟩,ω⟩
  let t := (· * α) ⁻¹' m
  have ht : MeasurableSet t := (continuous_id.mul continuous_const).measurable hm
  have e : (· * α⁻¹) ⁻¹' t = m := by ext; simp [t]
  have h0 := h.transport.loc_cross hp hd.le ω hc hn 0 ht
  rwₒ [zpow_one, e, ← i.loc_cross h.toValid hp hd.le hc,
    ← sub_comp] at h0
  have L := h.local hp hd.le
  rwₒ [LocLen.arr, (h.rf.epi_cross hp hd.le hc 0).im_comp, (L.masks A 0).im_sub ht hm,
    ← LocLen.arr, L.len_eval ω A 0 (ht.symmDiff hm), h.len_proj A 0 (ht.symmDiff hm)] at h0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hd.ne')).resolve_left h.ρ_pos.ne'

/-- For an observer whose events split integrally, there is a point at
which every crossing step leaves the observation unchanged. -/
public theorem witness {X : Type*} [TopologicalSpace X] [T2Space X]
    {c : Z G → X} (hc : Continuous c)
    (split : ∀ U, IsOpen U → Integral F (c ⁻¹' U)) :
    ∃ z, ∀ x, c z = c (z * R.α x) := by
  let A : Box := ⟨default, 1, zero_le_one⟩
  let μ := factorMeasure F.intensity id A.profile
  have formula {m} (hm : MeasurableSet m) : μ.real m = F.intensity.m (A.profile.piece m) :=
    factor_real F.intensity measurable_id A.profile hm
  have pos : 0 < μ.real univ := by
    rw [formula .univ,
      show A.profile.piece univ = (A.profile : Profile G) by
        ext; rw [Profile.piece_apply _ .univ, indicator_of_mem (mem_univ _)],
      F.intensity.m_profile]
    exact A.mass_pos.mpr zero_lt_one
  obtain ⟨z,hz⟩ := Measure.nonempty_support (μ := μ) (by rintro e; simp [e] at pos)
  refine ⟨z, ?_⟩
  rintro ⟨⟨q,hq⟩,η⟩
  let α := R.α ⟨⟨q,hq⟩,η⟩
  by_contra ne
  obtain ⟨U,V,hu,hv,u,v,d⟩ := t2_separation ne
  let m := c ⁻¹' U
  let t := (· * α) ⁻¹' m
  have hm := hu.preimage hc
  have ht : MeasurableSet t :=
    (continuous_id.mul continuous_const).measurable hm.measurableSet
  have nil : μ (t ∆ m) = 0 := by
    rw [← measureReal_eq_zero_iff, formula (ht.symmDiff hm.measurableSet)]
    exact symmDiff_zero h hq η A hm.measurableSet (split U hu)
  refine ((Measure.mem_support_iff_forall z).mp hz (t ∆ m) ?_).ne' nil
  have hv' : IsOpen {x | c (x * α) ∈ V} :=
    hv.preimage (hc.comp (continuous_id.mul continuous_const))
  refine Filter.mem_of_superset ((hm.inter hv').mem_nhds ⟨u,v⟩) ?_
  rintro y ⟨yu,yv⟩
  exact mem_symmDiff.mpr (.inr ⟨yu, fun hy => disjoint_left.mp d hy yv⟩)

end OAI.NumberTheory.BSD.RADCOM.ST.Coset
