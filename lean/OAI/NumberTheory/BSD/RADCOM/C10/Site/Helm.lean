module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Clamp
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Tone
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Var.EndpointIn
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.OfSky
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Spread
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Site.SmoothModel
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Driving a variation on a permanent-kernel interval
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Isle MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {s : Kit} {C : Type} [Fintype C]

namespace Stage
variable {Ω : Samples} {D : Type} {a : C → D}
variable (S : Stage s Ω a)

theorem h_of_flat [s.Law] [s.FirstVar] {Z} (hZ : Z ∈ S.dom) (T : S.Tpl)
    (ht : ∀ᶠ W in 𝓝 Z, S.ρ W T = S.ρ Z T) (x) : S.h Z x T = 0 := by
  apply le_antisymm (S.h_nonpos hZ x T)
  by_contra! hn
  obtain ⟨r,hr,hr0⟩ := exists_between hn
  have h := S.slope_upper hZ T (fun _ : Unit => x) (r := r) (by simpa)
  simp only [Fintype.sum_unique] at h
  have he : Tendsto (fun t : ℝ => Z + t • x.cov) (𝓝[>] 0) (𝓝 Z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun t : ℝ => Z + t • x.cov) by fun_prop).tendsto 0
  obtain ⟨t, h1,h2,h3⟩ := (h.and ((he.eventually ht).and self_mem_nhdsWithin)).exists
  rw [h2, sub_self] at h1
  exact not_lt.mpr h1 (mul_neg_of_pos_of_neg h3 hr0)

end Stage

namespace EndAt
variable {Ω : Samples} {D : Type} {a : C → D} {S : Stage s Ω a}
variable [s.Law] [s.FirstVar]
variable {K T : S.Tpl} {Z M} (e : EndAt S K T Z M) (hZ : Z ∈ S.dom)
include e hZ
omit [Fintype C] in

theorem M_nonneg : 0 ≤ M := by
  rw [HMat.nonneg_iff]
  intro x
  have := S.h_nonpos hZ x K
  rwa [e.hK, neg_nonpos] at this

omit [Fintype C] in
theorem cap (hle : K ≤ T) (x) {r error : ℝ} (hr : 0 ≤ r)
    (h : ∀ t : ℝ, 0 ≤ t → S.F Z x K t t - S.F Z x K t r ≤ error) :
    M.quad x ≤ S.mass K T Z * r + error := by
  rw [← neg_neg (M.quad x), ← e.hK x]
  refine le_of_tendsto (S.tendsto_F hZ x K) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (sub_le_iff_le_add'.mp (h t ht)).trans (add_le_add_left ?_ _)
  have hv := S.F_le_neg_h hZ x T ht hr
  rw [e.hT, neg_zero] at hv
  have hh := S.F_sub_le hZ x K T ht hr
  rw [sup_eq_right.mpr hle] at hh
  unfold Stage.mass
  linarith only [hh,hv]

theorem M_bound (hle : K ≤ T) : M ≤ (S.mass K T Z * (s.a : ℝ)) • 1 := by
  rw [HMat.le_iff]
  intro x
  rw [HMat.smul_quad, HMat.one_quad, mul_assoc, ← add_zero (_ * (_ * _))]
  exact e.cap hZ hle x (by positivity) (fun _ ht => sub_nonpos.mpr (e.sat x ht ht))

end EndAt

namespace Isle

variable {Y : s.N.Ob}

abbrev Air.showAt (n : Air) (C : Type) [Fintype C] (Y : s.N.Ob) :=
  Stage.mk (n.geo.word (.refl C)) (.raw Y)

theorem Air.dom (n : Air) (Y : s.N.Ob) (Z : HMat C) :
    Z ∈ (n.showAt C Y).dom ↔ base C + Z ∈ region C := by
  change (P C).Legal ((n.geo.word (.refl C)).X +
    Z.push (n.geo.word (.refl C)).B) ↔ (P C).Legal (X _)
  rw [n.all_B, X_add, X, sub_self, HMat.zero_push, add_zero]

theorem Air.point (n : Air) (Z : HMat C) (ω) :
    (n.geo.word (.refl C)).cov Z ω = X (base C + Z + n.chord ω) :=
  n.all_cov Z ω

theorem dry_chord (ω : dry.Ω.power C) : dry.chord ω = 0 :=
  HMat.diag_zero

theorem dry_point (Z : HMat C) (ω) :
    (dry.geo.word (.refl C)).cov Z ω = X (base C + Z) := by
  rw [dry.point, dry_chord, add_zero]

end Isle
namespace Term

variable {Y : s.N.Ob} (T : Term s (P C) Y)
def steady : Prop :=
  ∀ {S U}, S ∈ region C → U ∈ region C → T.rk (X S) = T.rk (X U)

def rise (S : HMat C) := T.rk (X S)

def swell (η : ℝ) (S : HMat C) := T.leak η (X S)

theorem dry_rank (Z) : (dry.showAt C Y).ρ Z T = T.rise (base C + Z) := by
  change (∫ ω, T.rk ((dry.geo.word (.refl C)).cov Z ω) ∂(dry.Ω.power C).μ) / 1 = _
  simp [dry_point, rise]

theorem dry_mass (Z η) :
    (dry.showAt C Y).mass (T.erode η) T Z = T.swell η (base C + Z) := by
  rw [Stage.mass, dry_rank, dry_rank]
  rfl

variable [s.Law]

theorem spread_F (n : Air) {Z} (h : base C + Z ∈ region C)
    (x) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    Spread (n.Ω.power C) 1 ((n.showAt C Y).F Z x T t r)
      (fun ω => T.F (X (base C + Z + n.chord ω)) (B C * x) t r) := by
  simp only [← n.point, ← n.all_B]
  exact (n.showAt C Y).spread_F ((n.dom _ _).mpr h) x T ht hr

theorem dry_F {Z} (h : base C + Z ∈ region C)
    (x) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (dry.showAt C Y).F Z x T t r = T.F (X (base C + Z)) (B C * x) t r :=
  Spread.congr zero_lt_one (T.spread_F dry h x ht hr) (.const_one _)
    (fun ω => by rw [dry_chord,add_zero])

theorem spread_mass (n : Air) {Z} (h : base C + Z ∈ region C) (η) :
    Spread (n.Ω.power C) 1 ((n.showAt C Y).mass (T.erode η) T Z)
      (fun ω => T.swell η (base C + Z + n.chord ω)) := by
  have hz := (n.dom Y Z).mpr h
  simp only [swell, ← n.point]
  exact ((n.showAt C Y).spread_ρ hz T).sub ((n.showAt C Y).spread_ρ hz (T.erode η))

theorem tone_mass (n : Air) {Z} (h : base C + Z ∈ region C) (η) :
    (n.showAt C Y).mass (T.erode η) T Z =
      n.tone (T.swell η) 1 (base C + Z) := by
  simpa [Air.tone] using (T.spread_mass n h η).eq

theorem rise_lip : LocallyLipschitzOn (region C) T.rise := by
  refine LipAt.locallyLipschitzOn fun S h => ?_
  have hg := ((dry.showAt C Y).locallyLipschitzOn_ρ T).lipAt
    ((dry.showAt C Y).isOpen_dom.mem_nhds
      ((dry.dom Y (S - base C)).mpr (by simpa using h)))
  refine (hg.comp_of_eq (LipAt.id.sub (LipAt.const (base C))) rfl).congr ?_
  exact .of_forall (fun W => by simp [dry_rank])

theorem swell_lip (η) : LocallyLipschitzOn (region C) (T.swell η) :=
  T.rise_lip.sub (T.erode η).rise_lip

variable {T} (ht : T.steady)
include ht

omit [s.Law] in
theorem steady.rank (n : Air) {Z} (hz : Z ∈ (n.showAt C Y).dom) :
    (n.showAt C Y).ρ Z T = T.rk (X (base C)) := by
  change (∫ ω, T.rk ((n.geo.word (.refl C)).cov Z ω) ∂(n.Ω.power C).μ) / 1 = _
  simp_rw [n.point]
  simp_rw [ht (n.plus_mem ((n.dom Y Z).mp hz) _) (mem_region le_rfl)]
  simp

omit [s.Law] in
theorem steady.flat (n : Air) {Z} (hz : Z ∈ (n.showAt C Y).dom) :
    ∀ᶠ W in 𝓝 Z, (n.showAt C Y).ρ W T = (n.showAt C Y).ρ Z T :=
  ((n.showAt C Y).isOpen_dom.eventually_mem hz).mono fun _ hw =>
    (ht.rank n hw).trans (ht.rank n hz).symm

variable [s.FirstVar]

theorem steady.F_zero {S} (h : S ∈ region C) (x : QCol C) {t r : ℝ} (ht' : 0 ≤ t) (hr : 0 ≤ r) :
    T.F (X S) (B C * x) t r = 0 := by
  let D := dry.showAt C Y
  have hr' : base C + (S - base C) ∈ region C := by simpa using h
  have hz := (dry.dom Y _).mpr hr'
  have he := D.F_le_neg_h hz x T ht' hr
  rw [D.h_of_flat hz T (ht.flat dry hz), neg_zero] at he
  have e : D.F (S - base C) x T t r = 0 :=
    le_antisymm he (D.F_nonneg hz x T ht' hr)
  rwa [dry_F T hr' x ht' hr, add_sub_cancel] at e

end Term

namespace Isle

theorem P_inv {S} (h : S ∈ region C) :
    (1 + (X S).pull (P C).mat)⁻¹ = S⁻¹.pull (R C) := by
  rw [P_pull]
  apply HMat.ext
  rw [HMat.mat_inv]
  exact QMat.inv_eq_of_mul_eq_one (by hmat [(region_pd h).mul_inv, R_mul C, Radj_mul C])

theorem P_drop {S} (h : S ∈ region C) (x : QCol C) :
    (P C).drop (X S) (B C * x) = S⁻¹.quad x := by
  rw [Pins.drop, P_inv h, ← QMat.mul_assoc, P_B]
  hmat [R_mul C]

theorem P_drop_le {S} (h : S ∈ region C) (x : QCol C) :
    (P C).drop (X S) (B C * x) ≤ ‖x‖ ^ 2 := by
  rw [P_drop h, ← HMat.one_quad]
  have he : (1 : HMat C)⁻¹ = 1 := HMat.ext
    (QMat.inv_eq_of_mul_eq_one (one_mul (1 : QMat C C)))
  exact HMat.le_iff.mp (by simpa only [he] using HMat.posDef_one.inv_anti (one_le h)) x

variable {Y : s.N.Ob}

def Air.helm (n : Air) (T : Term s (P C) Y) (η : ℝ) (Z : HMat C) : HMat C :=
  Classical.epsilon fun M => EndAt (n.showAt C Y) (T.erode η) T Z M

variable (n : Air) [s.Law] [s.FirstVar] [s.OfSky] [s.Calib]
  {T : Term s (P C) Y} {η : ℝ} (ht : T.steady) (hp : 0 < η) (hl : η ≤ 1)
include ht hp hl

theorem Air.atHelm {Z} (hz : Z ∈ (n.showAt C Y).dom) :
    EndAt (n.showAt C Y) (T.erode η) T Z (n.helm T η Z) := by
  let D := n.showAt C Y
  obtain ⟨Q,hQ⟩ : ∃ Q, D.Slope Z (T.erode η) Q :=
    D.slope_ker hz T (ht.flat n hz) _ _ (s.src_pinProject ..)
  apply Classical.epsilon_spec
  refine ⟨-Q, ?_, D.h_of_flat hz T (ht.flat n hz), fun x => ?_, ?_, ?_⟩
  · rw [ht.rank n hz, ht.rank n D.zero_mem_dom]
  · rw [hQ.quad, HMat.neg_quad, neg_neg]
  · intro x t r ht' hr
    have h := (n.dom _ _).mp hz
    apply Spread.le zero_lt_one ((T.erode η).spread_F n h x ht' hr)
      ((T.erode η).spread_F n h x ht' (by positivity))
    intro ω
    have hs := n.plus_mem h ω
    exact T.F_erode_clamp hp hl hs ht' (by positivity) hr
      (fun _ hu => ht.F_zero hs x ht' hu)
      (mul_le_mul_of_nonneg_left (P_drop_le hs x) (by positivity))
  · intro V hV
    rw [inner_neg_left]
    refine ((hQ.deriv hV).const_sub (D.ρ Z T)).congr_of_eventuallyEq ?_ ?_
    · have he : Tendsto (fun t : ℝ => Z + t • V) (𝓝[≥] 0) (𝓝 Z) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds
        simpa using (show Continuous (fun t : ℝ => Z + t • V) by fun_prop).tendsto 0
      filter_upwards [he.eventually (ht.flat n hz)] with t e
      rw [Stage.mass,e]
    · rw [Stage.mass, zero_smul, add_zero]

omit ht hp hl [s.FirstVar] [s.OfSky] [s.Calib] in
theorem Noise.deriv_mass (n : Noise) (T : Term s (P C) Y) (η) {Z}
    (hz : Z ∈ (n.showAt C Y).dom) (i : C) :
    HasDerivAt (fun t : ℝ => (n.showAt C Y).mass (T.erode η) T (Z + t • axis i))
      (n.tone (T.swell η) (n.first i) (base C + Z)) 0 := by
  have hg := (n.dom _ _).mp hz
  refine (n.deriv (T.swell_lip η) hg i).congr_of_eventuallyEq ?_
  have he : Tendsto (fun t : ℝ => base C + (Z + t • axis i)) (𝓝 0) (𝓝 (base C + Z)) := by
    simpa using (show Continuous (fun t : ℝ => base C + (Z + t • axis i)) by fun_prop).tendsto 0
  filter_upwards [he.eventually (isOpen_region.eventually_mem hg)] with t h
  rw [T.tone_mass n.toAir h, add_assoc]

theorem Noise.helm_diag (n : Noise) {Z} (hz : Z ∈ (n.showAt C Y).dom) (i : C) :
    (n.helm T η Z).diagonal i =
      n.tone (T.swell η) (n.first i) (base C + Z) := by
  rw [← dot_axis]
  have h := (n.atHelm ht hp hl hz).deriv (Y := axis i) (QMat.cov_nonneg _)
  exact (uniqueDiffWithinAt_Ici _).eq_deriv _ h
    (n.deriv_mass T η hz i).hasDerivWithinAt

theorem Noise.profile (n : Noise) :
    EndpointIn (n.showAt C Y) (T.erode η) T (n.helm T η) := by
  let D := n.showAt C Y
  have hd := D.isOpen_dom.eventually_mem D.zero_mem_dom
  refine ⟨T.erode_le η, hd.mono (fun _ hz => n.atHelm ht hp hl hz), ?_⟩
  simp only [HMat.tr_fintype]
  apply LipAt.sum
  intro i _
  have hh := (n.tone_lip (T.swell_lip η) (n.int_first i)).lipAt
    (isOpen_region.mem_nhds ((n.dom _ _).mp D.zero_mem_dom))
  refine (hh.comp_of_eq ((LipAt.const (base C)).add LipAt.id) rfl).congr ?_
  exact hd.mono fun _ hz => (n.helm_diag ht hp hl hz i).symm

end Isle
end OAI.NumberTheory.BSD.RADCOM.C10
