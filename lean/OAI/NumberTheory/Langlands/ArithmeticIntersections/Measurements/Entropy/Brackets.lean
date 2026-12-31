module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Tag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Easel
import OAI.ArithmeticGeometry.Langlands.AinfPhysicalLetter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ring
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Spectral tag varnish gives untruncated divisibility

Checking the meaning of infinite depth on an order-m branch,
for the packet comparison results. Also type (single indicator
projections). Thus exact spectral criteria.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

open ArithmeticGeometry.Langlands

variable {lens : Unit} [Observer lens]
namespace Glass


open NumberField Filter Film

-- All brackets small modulo t. This reduces through one t at a time.
private lemma chiseling {R A : Type*} [CommRing R] [NormedCommRing A] [NormOneClass A]
    {t z : R} (rt : IsLeftRegular t) (f : R →+* A)
    (ki : ∀ x, f x = 0 ↔ t ∣ x) (rz : IsRegular (f z)) (hz : ‖f z‖ < 1)
    (hb : ∀ x, ‖f x‖ ≤ 1)
    (m : ℕ) (x : R) (hx : ∀ n : ℕ, x ∈ boxPair (t ^ m) (z ^ n)) : t ^ m ∣ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ',mem_boxPair] at hx
    have hft := (ki t).mpr (dvd_refl _)
    have hfx : f x = 0 := by
      refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz) fun n => ?_)
      obtain ⟨a,b,rfl⟩ := hx n
      simp only [map_add,map_mul,hft,zero_mul,mul_zero,zero_add,map_pow]
      refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right (hb b)
        (norm_nonneg _)).trans ?_)
      rw [one_mul]; exact norm_pow_le ..
    obtain ⟨y,rfl⟩ := (ki _).mp hfx
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih y fun n => ?_)
    obtain ⟨a,b,e⟩ := hx n
    rw [← e,map_add,map_mul,map_mul,hft,zero_mul,mul_zero,zero_add,map_mul,map_pow] at hfx
    obtain ⟨c,rfl⟩ := (ki b).mp ((rz.pow n).2 (hfx.trans (zero_mul _).symm))
    refine mem_boxPair.mpr ⟨a,c,rt ?_⟩
    dsimp only
    rw [← e]
    ring

-- Hence all brackets small modulo β
private lemma carving {R : Type*} {O : Type} [CommRing R] [CommRing O] (e : Frame O)
    {t z : R} (rt : IsLeftRegular t)
    {β : Cup R O} (fac : β ∣ sap O t)
    (sep : ∀ x, (∀ n : ℕ, x ∈ boxPair t (z ^ n)) → t ∣ x)
    (x : Cup R O) (hx : ∀ n : ℕ, x ∈ boxPair β (sap O (z ^ n))) : β ∣ x := by
  obtain ⟨d,hd⟩ := fac
  have rd : IsLeftRegular d := IsLeftRegular.of_mul (a := β) (hd ▸ Cup.sap_regular e rt)
  suffices sap O t ∣ d*x by
    obtain ⟨y,hy⟩ := this
    refine ⟨y,rd ?_⟩
    dsimp only
    rw [hy,hd]; ring
  rw [Cup.dvd_iff e]
  refine fun i => sep _ fun n => ?_
  obtain ⟨a,b,h⟩ := mem_boxPair.mp (hx n)
  have E : d*x = sap O t * a + sap O (z^n) * (d*b) := by rw [hd,← h]; ring
  rw [E,map_add,Cup.part_sap_mul,Cup.part_sap_mul]
  exact mem_boxPair.mpr ⟨Cup.part e i a,Cup.part e i (d*b), by rw [mul_comm _ t,mul_comm _ (z^n)]⟩


attribute [local instance 1] digitQp
variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
  {K : Type} [Field K] [NumberField K]

local notation "W" => DigitRing p A

private lemma scalar_sep :
    let z := boxScale p W 1
    let t := algebraMap (AinfC p) W (p - boxBracket p 1)
    IsLeftRegular t ∧ ∀ m : ℕ, ∀ x, (∀ n : ℕ, x ∈ boxPair (t^m) (z^n)) → t^m ∣ x := by
  intro z t
  have G := (box_theta_generator p).map_algebra (A := A)
  let f : W →+* A := DigitRing.theta
  have ki (x : W) : f x = 0 ↔ t ∣ x :=
    Subtype.ext_iff.symm.trans (G.theta_eq_zero x)
  have fz : f z = p := by
    have h := (ki t).mpr (dvd_refl _)
    unfold t at h
    rw [map_sub,map_natCast,map_sub,map_natCast,sub_eq_zero] at h
    exact h.symm
  have rt : IsLeftRegular t := G.regular.1
  rw [← map_natCast (algebraMap ℚ_[p] A)] at fz
  refine ⟨rt, chiseling rt f ki ?_ ?_ ?_⟩
  · rw [fz]
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact ((isUnit_iff_ne_zero.mpr hp).map _).isRegular
  · rw [fz,norm_algebraMap']; exact Padic.norm_p_lt_one
  · exact fun x => (Ainf.theta p A x).2

lemma varnish.iff_dvd [BoxBranchAPI] (e : Frame (𝓞 K))
    (σ : K →+* Cp p) (m : ℕ) (x : Cup W (𝓞 K)) :
    x ∈ varnish σ m ↔ (blend W (AinfOrder.branch p σ 0)) ^ m ∣ x := by
  let b := p - boxBracket p 1
  have h : AinfOrder.branch p σ 0 ∣ algebraMap _ _ b := by
    rw [(BoxBranchAPI.branch σ 0).dvd,AinfOrder.eval_left,Ainf.thetaIterate_zero,
      ((box_theta_generator p).theta_eq_zero b).mpr (dvd_refl _)]
    rfl
  have d := map_dvd (blend W) h
  rw [blend_left] at d
  obtain ⟨rt,sep⟩ := scalar_sep (p := p) (A := A)
  rw [varnish.pair]
  constructor
  · intro hx
    refine carving e (rt.pow m) (by rw [map_pow]; exact pow_dvd_pow_of_dvd d m) (sep m) x ?_
    intro n
    specialize hx (n*1)
    dsimp only at hx
    rw [boxScale,blend_left,boxBracket_nat_mul p n zero_le_one,map_pow] at hx
    exact hx
  · rintro ⟨y,rfl⟩ r
    exact mem_boxPair.mpr ⟨y,0,by ring⟩

end Glass

namespace Desk.View

open Thin NumberField Glass DigitRing
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {w : View V} {s : Raster V L}

local notation "S" => w.spectrum s

theorem tag_iff [BoxBranchAPI] [ProfileAPI] {P : Palette} (o : Pole)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (m : ℕ) {y : L → 𝓞 P.F}
    (hy : w.Home s (info y)) (e : Film.Frame (𝓞 P.F)) :
    w.Tag s P o a b m y ↔
      blend _ (AinfOrder.branch w.p (w.emb P) 0) ^ m ∣ (cuts S 0 V.ap e).proj
        (Zoom.band o.axis ⟨a,ha.ne'⟩ ⟨b,hb.ne'⟩)
        (paint S 0 (Set.rangeFactorization y) Subtype.val) := by
  rw [← varnish.iff_dvd e,paint_tag]
  simp only [Zoom.mem_band,o.inner_axis]
  constructor
  · intro h q hq
    exact ENNReal.eq_top_of_forall_nnreal_le fun d => by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (h.deep ⟨ha.trans hq.1,hq⟩ (d:ℝ)).bound
  · intro h
    exact ⟨hy,fun q hq _ => ⟨hy,le_top.trans_eq (h q hq.2).symm⟩⟩


variable [ProfileAPI] [DigitLaws]

variable {X : Type} [Finite X] {x : L → X} {o : Pole} {C : Cone}

section Wall
omit [Finite L] [Nonempty L] [VerticalSystem]
variable {p' : ℕ} [Fact p'.Prime] {N : Type} {holds : Book N → Set L → Prop} (S' : Spectrum p' holds)

omit [ProfileAPI] in
private lemma separate {z : DigitRing p' (S'.A 0)}
    (hz : ∀ k, DigitRing.depth k z = ∞) : z = 0 := by
  -- as in Glass/Easel
  refine ghost_ext fun i => ?_
  rw [map_zero]
  refine eq_zero_of_grade fun r => ?_
  let p : ℕ := p'
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k,hk⟩ := exists_nat_gt (r / Real.log p)
  show Grade (theta ((phi ^ i) z)) r
  refine grade_theta k ((div_lt_iff₀ (Real.log_pos hp)).mp hk).le ?_
  have : 0 < ENNReal.ofReal ((p' : ℝ)^i) :=
    ENNReal.ofReal_pos.mpr (zpow_pos (zero_lt_one.trans hp) _)
  rw [depth_phi_zpow,hz,ENNReal.mul_top this.ne']; exact le_top

/-- Outside the closed cone (its two inequalities). -/
def Outside (o : Pole) (C : Cone) (d : Cell Plane) :=
  ∀ q ∈ d, ∃ j, 0 < ⟪(C.edge j).vec o,q⟫


variable {I : Type} (apt : Apt N) (walls : I → Plane)

def Off (d : Cell Plane) :=
  ∀ q ∈ d, ∃ j, 0 < ⟪walls j,q⟫

local notation "D" => Spectrum.cutData S' 0 apt

theorem walls_vanish (hx : Bits holds (0,0) x)
    (h : (∀ j, ∀ r : ℝ, 0 ≤ r → Bits holds (apt.atTime 0 (r • walls j)) x)) (i : X) (d : Cell Plane)
    (hd : Off walls d) :
    (S'.digitCuts 0 apt).proj d (S'.weigh 0 x i) = 0 := by
  refine separate S' fun k => top_unique <| (D).le_depth_proj_of_forall fun q hq => ?_
  obtain ⟨j,hj⟩ := hd q hq
  let v := walls j
  suffices S'.profile apt 0 x
    (Reading.digit k (({i} : Set X).indicator 1)) q = ∞ by
    rw [S'.profile_digit,S'.evalDigit_indicator hx] at this
    exact this.ge
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  let u := (r : ℝ) / ⟪v,q⟫
  have k' := S'.profile_site hx (h j u (div_nonneg r.coe_nonneg hj.le))
    (Reading.valid_digit k (({i} : Set X).indicator 1)) q
  unfold u v at k'
  rw [real_inner_smul_left,div_mul_cancel₀ _ hj.ne',ENNReal.ofReal_coe_nnreal] at k'
  exact k'

theorem walls_iff (o : Pole) (hx : Bits holds (0,0) x) :
    (∀ j, ∀ r : ℝ, 0 ≤ r → Bits holds (apt.atTime 0 (r • walls j)) x) ↔
      ∀ (i : X) (d : Cell Plane), Off walls d →
        (∃ M : ℝ, ∀ q ∈ d, |o.v q| < M) →
        (S'.digitCuts 0 apt).proj d (S'.weigh 0 x i) = 0 := by
  refine ⟨fun h i d hd _ => walls_vanish S' apt walls hx h i d hd,fun h j r hr => ?_⟩
  rw [S'.bits_iff hx]
  intro i q
  rw [S'.profile_digit,real_inner_smul_left]
  rcases lt_or_ge 0 ⟪walls j,q⟫ with g | g
  swap
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr g)]
    exact bot_le
  obtain ⟨M,hM⟩ := exists_gt |o.v q|
  have op : IsOpen ({q | 0 < ⟪walls j,q⟫} ∩ {q | |o.v q| < M}) :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_id')).inter
      (isOpen_lt o.continuous_v.abs continuous_const)
  obtain ⟨d,hq,dsub⟩ := Cell.exists_mem_subset (op.mem_nhds (x := q) ⟨g,hM⟩)
  refine le_top.trans_eq ((D).digitProfile_top_of_proj_zero 1 ?_ hq).symm
  let := Fintype.ofFinite X
  rw [Spectrum.evalDigit_apply,finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(D).digitProj_smul,h j d (fun _ k => ⟨_,(dsub k).1⟩) ⟨M,fun _ k => (dsub k).2⟩, smul_zero]

end Wall

theorem Typed.vanish (h : w.Typed s o C (info x)) (i : X) (d : Cell Plane)
    (hd : Outside o C d) :
    ((S).digitCuts 0 V.ap).proj d ((S).weigh 0 x i) = 0 := by
  refine walls_vanish S V.ap (fun j => (C.edge j).vec o) h.home.held ?_ i d hd
  intro j r hr; rw [atZero]; exact (h j r hr).held

theorem typed_iff (o : Pole) (C : Cone) (hx : w.Home s (info x)) :
    w.Typed s o C (info x) ↔
      ∀ (i : X) (d : Cell Plane), Outside o C d →
        (∃ M : ℝ, ∀ q ∈ d, |o.v q| < M) →
        ((S).digitCuts 0 V.ap).proj d ((S).weigh 0 x i) = 0 := by
  refine Iff.trans ?_ (walls_iff S V.ap (fun j => (C.edge j).vec o) o hx.held)
  refine forall_congr' (fun j => forall₂_congr fun r _ => ?_)
  rw [atZero,w.sees_iff]

end Desk.View


namespace Glass

open NumberField Film

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {K F : Type} [Field K] [Field F]
  {N L X : Type} [Finite X] {holds : Book N → Set L → Prop} (S : Spectrum p holds)

private theorem transfer [NumberField K] [NumberField F] [BoxBranchAPI]
    (f : K →+* F) (τ : F →+* Cp p) (e : Frame (𝓞 K)) (e' : Frame (𝓞 F))
    (a t m d) (x : L → X) (y : X → 𝓞 K)
    (h : blend _ (AinfOrder.branch p (τ.comp f) 0) ^ m ∣ (cuts S t a e).proj d (paint S t x y)) :
    blend _ (AinfOrder.branch p τ 0) ^ m ∣ (cuts S t a e').proj d
      (paint S t x (RingOfIntegers.mapRingHom f ∘ y)) := by
  let W := DigitRing p (S.A t)
  let g := RingOfIntegers.mapRingHom f
  let c := Cup.lift (sap (𝓞 F)) ((oil W).comp g)
  have he : c.comp (blend W) = (blend W).comp (AinfOrder.map p f).toRingHom := by
    apply AinfOrder.hom_ext
    · intro; simp [c]
    · intro; simp [c,g]
  have k : (AinfOrder.eval p τ 0).comp (AinfOrder.map p f).toRingHom =
      AinfOrder.eval p (τ.comp f) 0 := by
    apply AinfOrder.hom_ext
    · intro; simp [AinfOrder.eval_left]
    · intro; simp [AinfOrder.eval_right]
  have hd : AinfOrder.branch p τ 0 ∣
      (AinfOrder.map p f).toRingHom (AinfOrder.branch p (τ.comp f) 0) := by
    rw [(BoxBranchAPI.branch τ 0).dvd,← RingHom.comp_apply,k,
      ← (BoxBranchAPI.branch (τ.comp f) 0).dvd]
  have hb : c ((cuts S t a e).proj d (paint S t x y)) =
      (cuts S t a e').proj d (paint S t x (RingOfIntegers.mapRingHom f ∘ y)) := by
    let := Fintype.ofFinite X
    simp [paint_cut,finsum_eq_sum_of_fintype,c,g,W]
  rw [← hb]
  apply dvd_trans _ (map_dvd c h)
  rw [map_pow,← RingHom.comp_apply, he]
  exact pow_dvd_pow_of_dvd (map_dvd _ hd) _

theorem transport [NumberField K] [BoxBranchAPI]
    (f : K ≃+* K) (τ : K →+* Cp p) (e : Frame (𝓞 K))
    (a t m d) (x : L → X) (y : X → 𝓞 K) :
    blend _ (AinfOrder.branch p (τ.comp f.toRingHom) 0) ^ m ∣
        (cuts S t a e).proj d (paint S t x y) ↔
    blend _ (AinfOrder.branch p τ 0) ^ m ∣
        (cuts S t a e).proj d (paint S t x (RingOfIntegers.mapRingHom f.toRingHom ∘ y)) := by
  refine ⟨fun h => transfer (h := h) .., fun h => ?_⟩
  have hy : RingOfIntegers.mapRingHom f.symm.toRingHom ∘
      (RingOfIntegers.mapRingHom f.toRingHom ∘ y) = y :=
    funext fun _ => Subtype.ext (f.symm_apply_apply _)
  have he : (τ.comp f.toRingHom).comp f.symm.toRingHom = τ :=
    RingHom.ext fun _ => congrArg τ (f.apply_symm_apply _)
  rw [← hy]
  exact transfer (e := e) (h := by rwa [he]) ..

end Glass

namespace Desk.View

open NumberField Glass Film Filter Thin

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {w : View V} {s : Raster V L}

/-- Embedding before color action. -/
def baseEmb (w : View V) (P : Palette) : P.F →+* Cp w.p :=
  w.emb {P with color := .refl}

local notation "S" => w.spectrum s

/-- Packet tag iff untruncated divisibility for Witt evaluation of
the **color-applied values**, at the base embedding. -/
theorem tag_base [BoxBranchAPI] [ProfileAPI] {P : Palette} (o : Pole)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (m : ℕ) {y : L → 𝓞 P.F}
    (hy : w.Home s (info y)) (e : Frame (𝓞 P.F)) :
    w.Tag s P o a b m y ↔
      blend _ (AinfOrder.branch w.p (w.baseEmb P) 0) ^ m ∣ (cuts S 0 V.ap e).proj
        (Zoom.band o.axis ⟨a,ha.ne'⟩ ⟨b,hb.ne'⟩)
        (paint S 0 (Set.rangeFactorization y)
          (RingOfIntegers.mapRingHom P.color.toRingEquiv.toRingHom ∘ Subtype.val)) := by
  have h : w.emb P = (w.baseEmb P).comp P.color.toRingEquiv.toRingHom := by
    obtain ⟨σ,h,k⟩ := ((w.emb_eventually P).and (w.emb_eventually {P with color := .refl})).exists
    unfold baseEmb
    rw [← h,← k]
    rfl
  rw [← transport, tag_iff o a b ha hb m hy e,h]

end Desk.View
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
