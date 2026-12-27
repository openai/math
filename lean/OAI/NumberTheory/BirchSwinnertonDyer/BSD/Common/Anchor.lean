module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Jet.Integral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Corridor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IntArc.DivisionPeriod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Hodge CategoryTheory Module Filter Topology
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes}
local notation "J" => Jet p 2

namespace GS
variable {K : Base p} {Y : GS K} [Y.IsSemiAV] {l : Dual K Y.Lie}
local notation "D" => Y.jetReading K l
variable {a : Y.pts (Jet p 2)} {H : ℕ → Y.pts (Jet p 2)}

lemma anchored_theta (hH : H ∈ Y.bddFamiliesOver J ℕ) (ht : (D).Tower p a H) :
    Jet.θ ((D).anchored p a H) = 0 :=
  tendsto_nhds_unique
    ((Jet.continuous_θ p).continuousAt.tendsto.comp ((D).tendsto_anchored p hH ht))
    (tendsto_const_nhds.congr (fun _ => (Y.theta_jetDelta K l _).symm))

lemma anchored_shift (hH : H ∈ Y.bddFamiliesOver J ℕ) (ht : (D).Tower p a H)
    (g : GalAbs K) (ha : Y.mapPts (K.actJet g) a = a) (v : Tate p (Y.pts (Cp p)))
    (hv : ∀ n, Y.mapPts (K.actCp g) (Y.thetaPt K (H n)) - Y.thetaPt K (H n) = v n) :
    K.iota g • (D).anchored p a H - (D).anchored p a H = (D).division p v := by
  let f := Y.mapPts (K.actJet g)
  have e x : (D).π (f x) = Y.mapPts (K.actCp g) ((D).π x) := Y.thetaPt_galois K g x
  have ht' : (D).Tower p (f a) (f ∘ H) :=
    ⟨by rw [Function.comp_apply,e,e,ht.start], fun n => by
      simp only [Function.comp_apply,e]
      rw [← map_nsmul,ht.step]⟩
  have ev n : (D).π ((f ∘ H) n) - (D).π (H n) = v n := by
    rw [Function.comp_apply,e]
    exact hv n
  have he := (D).anchored_naturality p (D) f _ (K.iota g • ·)
    (continuous_const_smul _) e (Y.jetDelta_galois K l g) (Y.bdd_jet_galois K g) hH ht
  rw [← he,
    (D).anchored_sub p (Y.jet_hasLifts K l)
      (Y.bdd_jet_galois K g H hH) ht' hH ht v ev,show f a = a from ha,sub_self,(D).zero,add_zero]

end GS

namespace GroupModel

variable {K : Base p}
  {Y : GS K} (M : GroupModel (LocalInt K) Y)

local notation "O" => CpInt p
local notation "Λ" => Jet.integral K

def onJet : M.scheme.pts Λ →+ Y.pts J :=
  M.through (Λ).subtype rfl

lemma theta_jet (x) :
    Y.thetaPt K (M.onJet x) =
      M.onCp (M.scheme.mapPts (Jet.intTheta K) x) :=
  M.through_map (Λ).subtype rfl (algebraMap O (Cp p)) rfl (Jet.intTheta K) (Jet.θ.restrictScalars K) rfl x

lemma galois_jet (g : GalAbs K) (x) :
    Y.mapPts (K.actJet g) (M.onJet x) =
      M.onJet (M.scheme.mapPts (Jet.actIntegral K g) x) := by
  exact M.through_map (Λ).subtype rfl (Λ).subtype rfl (Jet.actIntegral K g) (K.actJet g) rfl x

lemma bdd_jet [M.scheme.FiniteType] {ι : Type} (x : ι → M.scheme.pts Λ) :
    (fun i => M.onJet (x i)) ∈ Y.bddFamiliesOver _ _ :=
  M.through_bdd _ _ ⟨_,fun a => a.prop.1⟩ _

open GS GS.IntArc
variable [Y.IsSemiAV] [M.scheme.IsSmooth]

def anchor (x : M.scheme.Lie) (u : Λ) : Y.pts J :=
  M.onJet (M.scheme.expPath p x u)

local notation "Ω" => PadicAlgCl p

omit [Y.IsSemiAV] in
lemma theta_anchor (x : M.scheme.Lie) (u : Λ) :
    Y.thetaPt K (M.anchor x u) =
      M.onCp (M.scheme.expPath p x (Jet.intTheta K u)) := by
  rw [anchor,theta_jet,map_expPath]

lemma delta_anchor {x z} (h : M.lie (p.val ^ 2 • x) = z)
    (l : Dual K Y.Lie) (v u : Λ) (he : Jet.intTheta K v = Jet.intTheta K u) :
    Y.jetDelta K l (M.anchor x v - M.anchor x u) =
      algebraMap _ _ (l z) * (v.val - u.val) := by
  let m : RingHom.ker (Jet.intTheta K) := ⟨v-u,by rw [RingHom.mem_ker,map_sub,he,sub_self]⟩
  have hm : m.val.val ∈ Jet.tangentIdeal p :=
    congrArg Subtype.val ((RingHom.mem_ker ..).mp m.prop)
  have he' : M.anchor x v - M.anchor x u =
      Y.infinitesimal (Jet.tangentIdeal_sq p) ⟨_,hm⟩ z := by
    rw [anchor,anchor,← map_sub, ← expPath_sub]
    change M.onJet (M.scheme.expPath p x m.val) = _
    rw [expPath_infinitesimal _ _ _ (Jet.intTheta_sq _)]
    rw [← h]
    exact M.through_infinitesimal _ _ _ _ m hm _
  rw [he']
  exact Y.jetDelta_infinitesimal K l _ _ (by rw [← he',map_sub,theta_anchor,theta_anchor,he,sub_self])

lemma zeta_fixed (F : Base p) (n : ℕ) :
    ∀ᶠ g in 𝓝 1, F.iota g (zeta p n) = zeta p n := by
  have t : Tendsto F.iota (𝓝 1) (𝓝 1) := by
    simpa [ContinuousAt] using F.iota.continuous.continuousAt (x := 1)
  exact t.eventually (gal_eventually_one (zeta p n))

public lemma cpZeta_fixed (F : Base p) (n : ℕ) :
    ∀ᶠ g in 𝓝 1, F.actCpInt g (cpZeta p n) = cpZeta p n := by
  filter_upwards [zeta_fixed F n] with g hg
  apply Subtype.ext
  change F.iota g • algebraMap _ (Cp p) (zeta p n) = _
  rw [Cp.smul_algebraMap,hg]
  rfl

lemma shrink (w : J) (F : Base p) :
    ∃ n : ℕ, n ≠ 0 ∧ n • w ∈ Jet.integral F := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one).mul_const ‖w‖).eventually
      (gt_mem_nhds (by simp : (0 : ℝ) * ‖w‖ < 1)) |>.exists
  have he : ‖p.val ^ k • w‖ ≤ 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul,Nat.cast_pow,norm_pow]
    exact le_of_lt hk
  exact ⟨_,pow_ne_zero _ p.prop.ne_zero, he.trans (Jet.cap_one _),
    (Jet.norm_θ_le _).trans he⟩

lemma correction {x z} (h : M.lie (p.val ^ 2 • x) = z)
    (l : Dual K Y.Lie) (j : ℕ) (u : Λ) (hu : Jet.intTheta K u = cpZeta p j)
    (y : Y.pts Ω)
    (hy : Y.extend Ω (Cp p) y = M.onCp (M.scheme.expPath p x (cpZeta p j))) :
    Y.jetDelta K l (Y.extend Ω J y - M.anchor x u) =
      algebraMap _ _ (l z) * (algebraMap _ _ (zeta p j) - u.val) := by
  obtain ⟨n,hn,hm⟩ := shrink (algebraMap _ _ (zeta p j)) K
  let v : Λ := ⟨_,hm⟩
  have hv : Jet.intTheta K v = n • cpZeta p j := by
    apply Subtype.ext
    change Jet.θ (n • algebraMap _ J _) = n • _
    rw [map_nsmul,Jet.θ.commutes]
    rfl
  have he : M.anchor x v = Y.extend Ω J (n • y) := by
    refine Y.eq_center K ?_ ?_
    · rw [theta_anchor,hv,map_nsmul,hy,exp_many,map_nsmul]
    · filter_upwards [zeta_fixed K j] with g hg
      have hh : Jet.actIntegral K g v = v := by
        apply Subtype.ext
        change K.iota g • (n • algebraMap _ J _) = _
        rw [smul_comm,Jet.smul_omega,hg]
      rw [anchor,galois_jet,map_expPath,hh]
  have hh := M.delta_anchor h l v (n • u) (by rw [map_nsmul,hv,hu])
  have hh' : Y.thetaPt K (Y.extend Ω J y - M.anchor x u) = 0 := by
    rw [map_sub,Y.thetaPt_center,hy,theta_anchor,hu,sub_self]
  apply smul_right_injective _ (show (n : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hn)
  simp only [Nat.cast_smul_eq_nsmul]
  refine ((Y.jetReading K l).nsmul hh' n).symm.trans ?_
  rw [he,map_nsmul,anchor,exp_many,map_nsmul, ← smul_sub] at hh
  rw [← mul_smul_comm, smul_sub n (algebraMap _ J _)]
  exact hh

variable [M.scheme.FiniteType]

public lemma eta_exists {x z} (h : M.lie (p.val ^ 2 • x) = z)
    (a : ℕ → M.scheme.IntArc K)
    (ha : ∀ n, (a n).m 0 = M.scheme.expPath p x (cpZeta p n))
    (l : Dual K Y.Lie) :
    ∃ η : ℕ → J, Jet.RootVaries η ∧ Jet.θ (η 0) = -algebraMap _ _ (l z) ∧
      ∀ n, ∀ᶠ g in 𝓝 1, ∀ t, (a n).Shift g t →
        K.iota g • η n - η n =
          (Y.jetReading K l).division p (Tate.map M.onCp t) := by
  choose u hu using fun n => Jet.intTheta_surjective K (cpZeta p n)
  have hs : Function.Surjective (M.scheme.mapPts (Jet.intTheta K)) :=
    M.scheme.surjective_map_nilpotent _ _ (Jet.intTheta_surjective K) ⟨2,Jet.intTheta_sq K⟩
  choose b hb using fun n k => hs ((a n).m k)
  let H n k := M.onJet (b n k)
  have fixy n : ∀ᶠ g in 𝓝 1, Y.mapPts (K.actCp g) (M.onCp ((a n).m 0)) =
      M.onCp ((a n).m 0) := by
    filter_upwards [cpZeta_fixed K n] with g hg
    rw [← galois_cp,ha,map_expPath,hg]
  choose y hy using fun n => Y.exists_center K _ (fixy n)
  let A n := Y.extend Ω J (y n)
  let D := Y.jetReading K l
  have hH n : H n ∈ Y.bddFamiliesOver _ _ := M.bdd_jet _
  have hp n k : Y.thetaPt K (H n k) = M.onCp ((a n).m k) := by simp only [H,theta_jet,hb]
  have ht n : D.Tower p (A n) (H n) := by
    constructor
    · change Y.thetaPt K _ = Y.thetaPt K (Y.extend Ω J _)
      rw [hp,Y.thetaPt_center,hy]
    · intro k
      change p.val • Y.thetaPt K _ = Y.thetaPt K _
      rw [hp,hp, ← map_nsmul, (a n).step]
  have hz n : Jet.θ (D.anchored p (A n) (H n)) = 0 := anchored_theta (hH _) (ht _)
  let w : J := algebraMap _ _ (l z)
  let e n : J := algebraMap _ _ (zeta p n)
  let η n := D.anchored p (A n) (H n) - w * e n
  have hr n : Jet.θ (η n) = -(algebraMap _ _ (l z) * algebraMap _ _ (zeta p n)) := by
    rw [map_sub,hz,map_mul,zero_sub,show Jet.θ w = algebraMap _ _ (l z) from
      (Jet.θ.restrictScalars K).commutes _, show Jet.θ (e n) = _ from Jet.θ.commutes _]
  have hr0 : Jet.θ (η 0) = -algebraMap _ _ (l z) := by simp [hr]
  refine ⟨η, ⟨?_, fun n => by rw [hr0,hr,mul_neg,mul_comm]⟩, hr0, fun n => ?_⟩
  · obtain ⟨C,hC⟩ := D.family_error p (H := H) (M.bdd_jet (Function.uncurry b)) ht
      (fun _ => 0) (u := fun n => M.anchor x (u n)) (M.bdd_jet _) (by
        intro n
        change Y.thetaPt K _ = Y.thetaPt K _
        rw [theta_anchor,hu,hp,ha])
    refine ⟨C + ‖w‖ * Jet.cap K, fun n => ?_⟩
    have he : D.δ (A n - M.anchor x (u n)) = w * (e n - (u n).val) :=
      M.correction h l n _ (hu n) _ ((hy n).trans (congrArg _ (ha n)))
    rw [show ‖η n‖ = dist _ (w * e n) from (dist_eq_norm (D.anchored _ _ _) _).symm]
    refine (dist_triangle _ (D.δ (A n - M.anchor x (u n))) _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]
      simpa using hC n
    · rw [he,dist_comm,dist_eq_norm,mul_sub,sub_sub_cancel]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (u n).prop.1 (norm_nonneg _))
  · filter_upwards [fixy n, zeta_fixed K n] with g hg he
    intro t ht'
    have hw : K.iota g • w = w := by
      exact (K.actJet _).commutes _
    have he' : K.iota g • e n = e n := by unfold e; rw [Jet.smul_omega, he]
    rw [smul_sub,smul_mul',hw,he',sub_sub_sub_cancel_right]
    refine anchored_shift (hH n) (ht n) _ (Y.fixed_center _ _ _ (by rwa [hy])) _ (fun k => ?_)
    rw [hp, ← galois_cp,ht' k,map_add,add_sub_cancel_left]
    rfl

end GroupModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
