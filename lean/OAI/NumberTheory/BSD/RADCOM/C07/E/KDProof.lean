module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.KD
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
import OAI.NumberTheory.BSD.RADCOM.ST.Sigma
import OAI.NumberTheory.BSD.RADCOM.ST.QGroupOrder
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Rank
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C07.E.Frequency
import OAI.NumberTheory.BSD.RADCOM.C07.E.FrequencyCross
import OAI.NumberTheory.BSD.RADCOM.C07.E.SpecIntertwine
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Degree rigidity via trivial phase

Compare kernel degrees on two weak RFs by computing both from
a single universal price.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Set

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF} {p : Nat.Primes} {d : ℝ}

theorem PeriodRF.specializable_freq (h : F.PeriodRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    (B w s) :
    (W.place p).Specializable d (F.S B w) (F.S B w) ((F.freq B w).proj s) := by
  refine (W.extended p).specializable_of_generateFrom hd (h.bundle_S ..)
    _ Label.gen_Ioi ?_ s
  rintro _ ⟨t,rfl⟩
  rw [h.freq_proj_Ioi]
  exact (h.specializes_freqTail hp hd B w t).specializable

local notation "σ" B:arg w:arg s:arg =>
  Coh.Place.shadow (W.place p) d (F.S B w) (F.S B w) (Label.proj (Table.freq F B w) s)

theorem WeakRF.cross_freq (h : F.WeakRF P) (hp : p ∈ P) (hd : 0 ≤ d)
    {B A : Box} (hc : Box.Cross p d B A) {n : ℤ}
    (hn : A.translate (n * logPrime p) ≤ B) (w) {s : Set ℝ} (hs : MeasurableSet s) :
    σ A w s ⊚ F.cross p d B A w =
      F.cross p d B A w ⊚ σ B w ((fun t : ℝ => t - n * logPrime p) ⁻¹' s) := by
  have m := measurable_id' (α := ℝ) |>.sub_const (n * logPrime p)
  rw [← Label.proj_map _ m hs]
  refine ((W.extended p).specIntertwines_of_generateFrom hd
    (h.bundle_S ..) (h.bundle_S ..) _ _ (by wt) Label.gen_Ioi ?_ s).eq
  rintro _ ⟨t,rfl⟩
  rw [Label.proj_map _ m measurableSet_Ioi,
    show (fun x : ℝ => x - n * logPrime p) ⁻¹' Ioi t = Ioi (t + n * logPrime p)
      from Set.ext fun _ => by simp only [mem_preimage, mem_Ioi, lt_sub_iff_add_lt],
    h.freq_proj_Ioi, h.freq_proj_Ioi]
  exact .mk' (by wt) (h.specializes_freqTail hp hd ..)
    (h.specializes_freqTail hp hd ..) (h.cross_freqTail hp hd hc hn w t)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table


namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open MeasureTheory Set OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
  {G : QGroup} [Subsingleton G]

def trivialPhase (F : W.C.RF) (P : GoodSet) (G : QGroup) : PhaseRF W P G where
  fam := F
  intensity := Intensity.haar G
  proj B w m := (F.freq B w).proj (Z.tau ⁻¹' m)
  proj_on _ _ _ := Label.on_proj ..

theorem WeakRF.trivial_valid (h : F.WeakRF P) (pos : 0 < F.ρ) :
    (F.trivialPhase P G).Valid where
  ρ_pos := pos
  proj_univ B w := (F.freq B w).proj_univ
  proj_compl _ _ _ hm := Label.proj_compl _ (hm.preimage Z.continuous_tau.measurable)
  proj_inter _ _ _ _ hm hn := Label.proj_inter _
    (hm.preimage Z.continuous_tau.measurable) (hn.preimage Z.continuous_tau.measurable)
  proj_res B A w _ _ := ((h.freq_res B A w).comm _).symm
  proj_rad B p u v _ _ := ((h.freq_rad B p u v).comm _).symm
  rf := h
  specializable hp hd _ _ _ _ := h.specializable_freq hp hd ..
  len_proj B w m hm := by
    classical
    have ht := hm.preimage Z.continuous_tau.measurable
    have hc : MeasurableSet B.carrier := measurableSet_Ioo
    dsimp only [trivialPhase]
    rw [Label.len_proj _ ht, h.freq_law, Intensity.m_haar,
      measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (mul_nonneg pos.le B.h_nonneg),
      measureReal_restrict_apply ht,
      ← (kappa_time (G := G)).measureReal_preimage (ht.inter hc).nullMeasurableSet]
    have he : Z.t ⁻¹' (Z.tau ⁻¹' m) = m := Set.ext fun z => by
      rw [mem_preimage, mem_preimage, Z.ext (Z.tau_t _) (Subsingleton.elim _ z.g)]
    rw [preimage_inter, he, ← Band.strip, Profile.mass]
    have hf : (B.profile (G := G)).toFun = B.strip.indicator (fun _ => B.h) :=
      funext B.profile_apply
    simp_rw [Profile.piece_apply _ hm, hf]
    rw [indicator_indicator, integral_indicator_const _ (hm.inter B.measurableSet_strip), smul_eq_mul]
    ring

theorem WeakRF.trivial_transport [EvalTheory] (h : F.WeakRF P)
    (R : Rotation (W.evalBase P) G) :
    (F.trivialPhase P G).Transport R where
  loc_cross := by
    intro p d hp hd ω B A hc n hn w m hm
    dsimp only [PhaseRF.loc,trivialPhase]
    have e (t : ℝ) :
        Z.tau (t - n * logPrime p) = Z.tau t * (R.α ⟨⟨p,hp⟩,ω⟩ ^ n)⁻¹ := by
      refine Z.ext ?_ (Subsingleton.elim ..)
      have pow (x : Z G) : (x ^ n).t = n * x.t := by
        let f : Z G →* Multiplicative ℝ := ⟨⟨fun y => .ofAdd y.t, rfl⟩,fun _ _ => rfl⟩
        rw [← zsmul_eq_mul]
        exact congrArg Multiplicative.toAdd (map_zpow f x n)
      simp [Rotation.α, sub_eq_add_neg, pow]
    have em : (fun t : ℝ => t - n * logPrime p) ⁻¹' Z.tau ⁻¹' m =
        Z.tau ⁻¹' (· * (R.α ⟨⟨p,hp⟩,ω⟩ ^ n)⁻¹) ⁻¹' m :=
      Set.ext fun _ => by simp only [mem_preimage,e]
    rw [h.cross_freq hp hd hc hn w (hm.preimage Z.continuous_tau.measurable),
      em, Arr.sub_self_zero, LocLen.arr, Ob.im_zero, LocLen.zero]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.Valid

open Set

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} {F : PhaseRF W S G}
  [KernelTheory]

lemma box_bound (h : F.Valid) : ∃ C : ℝ, 0 < C ∧ ∀ B : Box,
    F.charge B 0 B.profile ≤ ↑(C * B.nuLo * B.h^2 : ℝ) := by
  obtain ⟨K,hK,b⟩ := h.rf.bound_pos
  refine ⟨2*K, by positivity, fun B => ?_⟩
  have := h.ρ_pos
  rw [h.k.charge_box, EReal.coe_le_coe_iff, div_le_iff₀ h.ρ_pos]
  apply (b B 0).trans
  rw [zero_add]
  calc
    _ ≤ F.fam.ρ * (2 * B.nuLo * B.mass) * (K * B.allowance) := by
      have := B.allowance_nonneg
      gcongr
      exact B.vol_le_two_mul
    _ = 2 * K * B.nuLo * B.h * F.fam.ρ * (B.ell * B.allowance) := by
      unfold Box.mass
      ring
    _ ≤ 2 * K * B.nuLo * B.h * F.fam.ρ * B.h := by
      gcongr
      exact B.ell_mul_allowance_le
    _ = _ := by ring

lemma separates_of_subsingleton [Subsingleton G] (h : F.Valid) : F.Separates := by
  intro E U _ _ e
  obtain ⟨C,hC,b⟩ := h.box_bound
  refine .of_forall fun _ => ⟨C,hC, fun B _ => ?_⟩
  rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · obtain rfl := subset_empty_iff.mp e
    rw [Box.sector_empty]
    refine ⟨0, lowerSemicontinuous_const, le_rfl, le_rfl, ?_⟩
    dsimp only
    rw [h.k.charge_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity
  · obtain rfl : U = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [Box.sector_univ]
    exact ⟨_, B.lsc_profile, B.sector_le_profile _, le_rfl, b B⟩

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.Valid

namespace OAI.NumberTheory.BSD.RADCOM.Coh

section
open Sheet

variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

private lemma small (h : F.WeakRF P) (hz : F.ρ = 0) (B : Box) (w : ℝ) :
    W.deg (F.T w) (F.evalKer B w) = 0 := by
  have t : W.η.ob (F.T w) = 0 := by
    rw [(h.bundle_T w).eq_zero (by rw [Tor, h.rank_T, hz, zero_mul]), Map.ob_zero]
  have le : F.evalKer B w ≤ (W.η.ob (F.T w)).full := by
    rw [← (h.valid.eval B w).src, ← Map.src_arr]
    exact Arr.ker_le_full _
  rw [t, Ob.full_zero] at le
  rw [le_bot_iff.mp le, (h.bundle_T w).deg_bot]

variable [EvalTheory] [PhaseRF.KernelTheory] [ST.UpgradeService] [C08.PhasePriceTheory]

private lemma formula [W.Scaled] [W.TorComplete] (h : F.WeakRF P)
    (R : Rotation (W.evalBase P) ⊥) (B : Box) (w : ℝ) :
    W.deg (F.T w) (F.evalKer B w) =
      - (R.rotor.price.cost w B.profile).toReal * F.ρ := by
  rcases F.ρ_nonneg.eq_or_lt with hz | pos
  · rw [small h hz.symm, ← hz, mul_zero]
  have v : (F.trivialPhase P ⊥).Valid := h.trivial_valid pos
  have s : (F.trivialPhase P ⊥).Seeded R :=
    ⟨v, h.trivial_transport R, v.separates_of_subsingleton⟩
  have t := ST.UpgradeService.prefull s R.haar_subsingleton
  rw [← t.h_eq_price w B.lsc_profile,
    v.k.h_eq (v.k.reg_ker (v.k.regular_box B) w), EReal.toReal_coe,
    v.k.ker_box, neg_mul]
  change _ = - (- W.deg (F.T w) (F.evalKer B w) / F.ρ * F.ρ)
  rw [div_mul_cancel₀ _ pos.ne', neg_neg]

end

public theorem kdTheory
    [EvalTheory] [PhaseRF.KernelTheory] [ST.UpgradeService] [C08.PhasePriceTheory] : KDTheory where
  kd W _ _ _ P := by
    let R : Rotation (W.evalBase P) ⊥ := ⟨fun _ _ => 1, fun _ => measurable_const⟩
    constructor
    intro F G f g B w
    rw [formula f R, formula g R, mul_right_comm]

end OAI.NumberTheory.BSD.RADCOM.Coh
