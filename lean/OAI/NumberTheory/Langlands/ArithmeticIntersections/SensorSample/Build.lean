module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.API
public import OAI.NumberTheory.Langlands.PNT.PicardNet.Picard
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Pair

/-!
# Installing the sensor samples

We make two choices of lattice coordinates:

* normally `b(z) / V(z)` relative to the standard lattice,
  using witness `v(z)`, a prime near z,
* for comparison at z + displacement, use that same prime of z;
  hence compare the lattice to one of a fixed transversal shape.

The net theorem allows the archimedean error `b` to tend to 1.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField Sensors _root_.Filter Topology
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] {Good : FinPlace F → Prop}

local notation "Pic" => Additive (PicZero F)
local notation "σ" => mixedEmbedding F
local notation "D" => Module.finrank ℚ F

private lemma net [PNT.PicardNet] (hg : ∀ᶠ w in degreeOne F, Good w)
    {U : Set (Z F)} (hu : U ∈ 𝓝 0) :
    ∀ᶠ z in horizon F, ∃ w, Good w ∧ z.1 ≤ Real.log w.q ∧ Δ w - z ∈ U := by
  rw [nhds_prod_eq] at hu
  obtain ⟨S,hs,T,ht,hu⟩ := mem_prod_iff.mp hu
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  let P (s : Set Pic) := ∀ᶠ z in horizon F, z.2 ∈ s →
    ∃ w, Good w ∧ z.1 ≤ Real.log w.q ∧ Δ w - z ∈ U
  suffices P Set.univ from this.mono fun _ h => h (Set.mem_univ _)
  refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
  · simp [P]
  · exact fun _ _ h ih => ih.mono fun _ hz hz' => hz (h hz')
  · exact fun _ _ i j => (i.and j).mono fun _ h hz => hz.elim h.1 h.2
  intro c _
  have hv : ∀ᶠ p : Pic × Pic in 𝓝 (c,c), p.1 - p.2 ∈ T :=
    (continuous_fst.sub continuous_snd).continuousAt.eventually (by simpa)
  rw [nhds_prod_eq] at hv
  obtain ⟨A,hA,B,hB,h⟩ := mem_prod_iff.mp hv
  refine ⟨B,mem_nhdsWithin_of_mem_nhds hB,?_⟩
  obtain ⟨V,hv',ho,hc⟩ := mem_nhds_iff.mp hA
  have hit := PNT.PicardNet.eventually (F := F) (U := V) ho ⟨_,hc⟩ hg hb
  filter_upwards [fst_high.eventually hit] with z hz hb
  obtain ⟨w,hw,_,⟨hl,hr⟩,hp⟩ := hz
  change a < 0 at ha
  change z.1 + 0 < _ at hl
  rw [add_zero] at hl
  refine ⟨w,hw,hl.le,hu ⟨hs ?_, @h ((Δ w).2,z.2) ⟨hv' hp,hb⟩⟩⟩
  change Real.log w.q - z.1 ∈ Set.Ioo a b
  constructor <;> linarith

private structure Setup (F : Type) [Field F] [NumberField F] (Good : FinPlace F → Prop)
    extends SectionData F, Family F (Idx F) where
  good z : Good (v z) ∧ z.1 ≤ Real.log (v z).q
  cop z z' : IsCoprime (base z').val (v z).asIdeal
  b : Z F → Arch F
  tends : Tendsto b (horizon F) (𝓝 1)
  error z : place (b z) = Δ (v z) - z
  ideal z : (t z).I = (base z).val
  x z y : (t z).x y = coord 1 ((b z / V z).val * mixedEmbedding F y)

private lemma setup [PNT.PicardNet] (hg : ∀ᶠ w in degreeOne F, Good w) :
    Nonempty (Setup F Good) := by
  obtain ⟨s⟩ := sectionData (F := F)
  let P (z : Z F) (u : Arch F) := ∃ w,
    (Good w ∧ z.1 ≤ Real.log w.q) ∧
    (∀ z' : Z F, IsCoprime (base z').val w.asIdeal) ∧ place u = Δ w - z
  have hl : ∀ U ∈ 𝓝 (1 : Arch F), ∀ᶠ z in horizon F, ∃ u ∈ U, P z u := by
    intro U hU
    have hv := open_place.image_mem_nhds hU
    rw [place_one] at hv
    have hc := (eventually_all_finite s.finite).mpr fun I _ =>
      coprime_high I.val (nonZeroDivisors.ne_zero I.property)
    filter_upwards [net hg hv, fst_high.eventually hc] with z hz hc
    obtain ⟨w,g,hq,u,hu,he⟩ := hz
    exact ⟨u,hu,w,⟨g,hq⟩,fun z' => hc _ ⟨z',rfl⟩ w hq,he⟩
  have h (z) : ∃ u, P z u := by
    have ht : Tendsto (fun r : ℝ => z + (r,0)) atTop (horizon F) :=
      tendsto_comap_iff.mpr (tendsto_atTop_add_const_left _ z.1 tendsto_id)
    obtain ⟨r,hr,u,_,w,⟨g,hq⟩,hc,he⟩ :=
      ((eventually_ge_atTop 0).and (ht.eventually (hl _ univ_mem))).exists
    obtain ⟨a,ha,-⟩ := scalar_shift (F := F) (-r)
    rw [neg_neg] at ha
    refine ⟨u*a,w,⟨g,(le_add_of_nonneg_right hr).trans hq⟩,hc,?_⟩
    rw [place_mul, ha, he, ← sub_sub, sub_add_cancel]
  obtain ⟨b,hb,tends⟩ := select_tendsto (tendsto_nat_floor_atTop.comp fst_high) h hl

  choose v good cop error using hb
  have e (z) : -z + Δ (v z) = cl 1 (b z) := by
    rw [add_comm, ← sub_eq_add_neg, ← error]
    rfl
  choose t ideal x using fun z => frame_from_class (cop z z) s (e z)
  exact ⟨{ s with v, t, good, cop, b, tends, error, ideal, x }⟩

namespace Setup

variable (s : Setup F Good)

/-- Coordinate estimate for the near and step comparisons,
when the parameters are related by the indicated errors. -/
private lemma compare {z z' : Z F} {u : Arch F} {a : Fˣ} {N ε : ℝ}
    (hv : mixedUnit F a * (s.V z * u) = s.V z')
    (he : ∀ x, ‖coord (1 : FI F) x‖ ≤ N →
      ‖coord 1 ((s.b z' / s.b z / u).val * x) - coord 1 x‖ ≤ ε)
    (y y' : 𝓞 F) (hy : ‖(s.t z).x y‖ ≤ N) (heq : (y' : F) = a.val * y) :
    ‖(s.t z').x y' - (s.t z).x y‖ ≤ ε := by
  have h : s.b z' / s.V z' * mixedUnit F a = s.b z' / s.b z / u * (s.b z / s.V z) := by
    rw [← hv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [s.x] at hy
  rw [s.x, s.x, heq, map_mul σ, ← mul_assoc]
  change ‖coord 1 (((s.b z' / s.V z') * mixedUnit F a).val * _) - _‖ ≤ ε
  rw [h, Units.val_mul, mul_assoc]
  exact he _ hy

private lemma height (N : ℝ) :
    ∃ C, ∀ᶠ z in horizon F, ∀ y, ‖(s.t z).x y‖ ≤ N →
      house (y : F) ≤ Real.exp (z.1 / D + C) := by
  have hc : Continuous (fun a : Arch F => ‖(a⁻¹).val‖) := by fun_prop
  obtain ⟨B,hB⟩ := ((hc.tendsto _).comp s.tends).isBoundedUnder_le
  obtain ⟨C,hC⟩ := coord_height (F := F) (s.C * B) N
  use C
  rw [eventually_map] at hB
  filter_upwards [hB] with z hz y hy
  rw [s.x] at hy
  refine hC _ _ ?_ _ hy
  rw [inv_div, div_eq_mul_inv, Units.val_mul, ← mul_assoc]
  exact (norm_mul_le ..).trans (mul_le_mul (s.upper z) hz (norm_nonneg _)
    ((norm_nonneg _).trans (s.upper z)))

private lemma small (y : 𝓞 F) :
    Tendsto (fun z => (s.t z).x y) (horizon F) (𝓝 0) := by
  simp_rw [s.x, div_eq_mul_inv, Units.val_mul]
  have ht := (((Units.continuous_val.tendsto _).comp s.tends).mul s.lower).mul_const
    (σ y)
  have h := ((coord 1).continuous.tendsto _).comp ht
  rw [mul_zero, zero_mul, map_zero] at h
  exact h

private lemma near (N ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (0 : Z F), ∀ᶠ z in horizon F, ∀ p ∈ U,
      (s.t z).I = (s.t (z+p)).I ∧
      ∃ u : (𝓞 F)ˣ, ∀ y, ‖(s.t z).x y‖ ≤ N →
        ‖(s.t (z+p)).x (u * y) - (s.t z).x y‖ ≤ ε := by
  let f (q : Arch F × Arch F × Arch F) := q.1 / q.2.1 / q.2.2
  have hf : Tendsto f (𝓝 (1,1,1)) (𝓝 1) := by
    simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto (1,1,1)
  have he := hf.eventually (through_near N hε)
  rw [nhds_prod_eq, nhds_prod_eq] at he
  obtain ⟨A,hA,T,hT,he⟩ := mem_prod_iff.mp he
  obtain ⟨B,hB,V,hV,h⟩ := mem_prod_iff.mp hT
  have hp := open_place.image_mem_nhds hV
  rw [place_one, ← neg_zero (G := Z F)] at hp
  have h0 : {p : Z F | -1 ≤ p.1} ∈ 𝓝 0 :=
    continuous_fst.continuousAt (le_mem_nhds (by simp))
  refine ⟨_,inter_mem h0 (continuous_neg.continuousAt hp), ?_⟩
  have ha : ∀ᶠ z in horizon F, s.b z ∈ A := s.tends.eventually hA
  filter_upwards [s.tends.eventually hB, near_high ha] with z hb ha
  rintro p ⟨hl,u,hu,eh⟩
  have hi : base (z+p) = base z := by
    simpa only [eh, sub_neg_eq_add] using base_shift z u
  have e : cl (idealFI (base z)) (s.V (z+p)) = cl (idealFI (base z)) (s.V z * u) := by
    rw [place_add, s.class_eq, ← hi, s.class_eq, eh, neg_add]
  obtain ⟨a,hI,hv⟩ := cl_eq e
  obtain ⟨v,hv'⟩ := unit_of_principal (a := a) (by simpa using hI)
  refine ⟨by rw [s.ideal,s.ideal,hi], v, fun y hy => ?_⟩
  refine s.compare hv ?_ _ _ hy ?_
  · exact @he (s.b (z+p),s.b z,u) ⟨ha p hl,h ⟨hb,hu⟩⟩
  · rw [← hv']; rfl

private lemma normal : Normal s.toFamily Good := by
  refine {
    finite := ?_
    nonzero := fun z => by rw [s.ideal]; exact nonZeroDivisors.ne_zero (base z).property
    good := .of_forall s.good
    gap := ?_
    height := s.height
    small := s.small
    near := s.near
    step := ?_
  }
  · simp_rw [s.ideal]; exact s.finite.image _ |>.subset (by rintro _ ⟨z,rfl⟩; exact ⟨_,⟨z,rfl⟩,rfl⟩)
  · have ht := (continuous_place.tendsto _).comp s.tends
    simp only [place_one, Function.comp_def, s.error] at ht
    exact (continuous_fst.tendsto _).comp ht
  intro w n N ε hε
  have ht := (s.tends.comp (shift_high (n • Δ w))).div' s.tends
  rw [div_one] at ht
  filter_upwards [ht.eventually (through_near N hε)] with z he
  let z' := z + n • Δ w
  have e : cl (w.asFractionalIdeal ^ n * idealFI (base z')) (s.V z') =
      cl (idealFI (base z)) (s.V z) := by
    conv_lhs => rw [← one_mul (s.V z'), cl_mul]
    rw [s.class_eq, s.class_eq]
    change shape _ + -(z + n • Δ w) = _
    rw [shape_pow, shape_prime]
    abel
  obtain ⟨a,hI,hv⟩ := cl_eq e
  refine ⟨a.val,?_,s.compare (a := a) (u := 1) (by rw [mul_one]; exact hv)
    (by rw [div_one]; exact he)⟩
  rw [s.ideal, s.ideal, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_pow,
    ← w.asFractionalIdeal_val, ← coe_toPrincipalIdeal]
  exact congrArg Units.val hI

private lemma split {γ : Pic} (hγ : γ ≠ 0) : s.toFamily.Split γ := by
  obtain ⟨x,J,A,hx,he,hR⟩ := transversal_displacement hγ
  refine ⟨_,hR,fun U hU => ?_⟩
  have ho : IsOpenMap (cl J) := by
    have h : cl J = (shape J + ·) ∘ place := funext fun m => cl_split J m
    rw [h]
    exact (isOpenMap_add_left _).comp open_place
  have hv := ho.image_mem_nhds
    ((through_continuous J).continuousAt (interior_mem_nhds.mpr hU))
  rw [he] at hv
  have hf : Continuous (fun y : Pic => -((0,y) : Z F)) := by fun_prop
  obtain ⟨k,⟨B,hB,hp⟩,hk⟩ :=
    ((hx.frequently ((hf.tendsto x).eventually hv)).and_eventually
      (eventually_gt_atTop 0)).exists
  let p : Z F := (0,k • γ)
  have ht := (tendsto_const_nhds (x := B) |>.mul s.tends).div' (s.tends.comp (shift_high p))
  rw [mul_one, div_one] at ht
  have ht' := ((through_continuous J).tendsto _).comp ht
  refine ⟨k,hk,?_⟩
  filter_upwards [ht'.eventually (mem_interior_iff_mem_nhds.mp hB)] with z hz
  have e : -(z+p) + Δ (s.v z) = cl J (B * s.b z) := by
    change cl J B = -p at hp
    rw [place_add, s.error, hp]
    abel
  obtain ⟨T,hi,hy⟩ := frame_from_class (s.cop z (z+p)) s.toSectionData e
  refine ⟨T, through J (B * s.b z / s.b (z+p)), hz, (s.ideal _).trans hi.symm, fun y => ?_⟩
  change T.x y = through J _ ((s.t (z+p)).x y)
  rw [hy, s.x, through_coord, ← mul_assoc, ← Units.val_mul, div_mul_div_cancel]

end Setup

public theorem haveSensorSamples_of_net [PNT.PicardNet] : HaveSensorSamples where
  obtain_system := by
    intro F _ _ _ good h γ hγ
    obtain ⟨s⟩ := setup h
    have := idx_nonempty (F := F)
    exact s.normal.system (s.split hγ)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
