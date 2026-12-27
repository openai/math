module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Phase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Crystal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.API

/-!
Assembling factorization and recovery results on packets.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec BSDSpec.Track
open BSDSpec.P5 (initial right)
open FiniteGrowth

variable {P f g v b : ℂ → ℝ} {z : ℂ} {L : ℂ → ℂ}

lemma profile_parts (h : Profile f v b) : Atomic v ∧ regular v = v ∧ residue v = b := by
  have hs z := P4.Spec.central_iff.mp (h.1 z)
  exact ⟨fun z _ => (hs z).1, funext fun z => (hs z).2.2, funext fun z => (hs z).2.1⟩

lemma initial_id (h : Atomic f) (k : Atomic g) (he : AEOn f g initial) :
    f =ᵐ[volume] g :=
  aeOn_univ.mp (h.identity k isOpen_univ isPreconnected_univ open_initial
    ⟨1,mem_univ _,by norm_num [initial]⟩ he)

lemma identify (h : Profile f v b)
    (g c) (hs : Ports.Sparks g c) (he : g =ᵐ[volume.restrict initial] f) :
    g =ᵐ[volume] v ∧ c = b ∧
      ∀ z t, Ports.Central g z (c z) t → t = v z := by
  obtain ⟨hg,rfl⟩ := P4.Spec.sparks_iff.mp hs
  obtain ⟨hv,en,rfl⟩ := profile_parts h
  have e := initial_id hg hv (he.trans (AEOn.of_eqOn open_initial h.2.symm))
  refine ⟨e,hg.residue_eq e,fun z t ht => ?_⟩
  rw [← (P4.Spec.central_iff.mp ht).2.2,hg.regular_eq e,en]

lemma profile_unique {w c} (h : Profile f v b) (k : Profile f w c) :
    v = w ∧ b = c := by
  obtain ⟨hv,en,rfl⟩ := profile_parts h
  obtain ⟨hw,em,rfl⟩ := profile_parts k
  have e := initial_id hv hw (AEOn.of_eqOn open_initial (h.2.trans k.2.symm))
  exact ⟨by rw [← en,hv.regular_eq e,em],hv.residue_eq e⟩

structure Sound (f P : ℂ → ℝ) (L : ℂ → ℂ) : Prop where
  full : Full P
  init : AEOn P f initial
  analytic : AnalyticOnNhd ℂ L initial
  match_re : EqOn f (fun z => (L z).re) initial
  decay : Decay L

lemma Sound.faint (h : Sound f P L) : Faint P L :=
  ⟨h.analytic,h.init.trans (AEOn.of_eqOn open_initial h.match_re),h.decay⟩

lemma Sound.profile (h : Sound f P L) :
    Profile f (regular P) (residue P) := by
  refine ⟨fun z => P4.Spec.central_iff.mpr ?_, fun z hz =>
    (h.faint.initial hz).2.trans (h.match_re hz).symm⟩
  have hz := h.full.atomic.at_point z
  obtain ⟨ha,hb,hv⟩ := hz.congr_all hz.germ_regular
  exact ⟨ha,hb.symm,hv.symm⟩

lemma Sound.facts (h : Sound f P L) (p : Profile f v b) : Facts v b := by
  obtain ⟨rfl,rfl⟩ := profile_unique p h.profile
  have k := of_full h.full
  have c := h.faint.calm
  exact {
    geometry := geometry h.full c
    slope := fun _ => k.slope c
    powers := fun n _ => k.powers (k.radial c) n
    recovery := recovery h.full h.faint
    dlog := fun _ hl hm _ hz => Q_eq_logDeriv (hl.1 _ hz) (hl.2 _ hz)
      (represents_of_unit k.atomic (unit_initial hl hm hz)).germ
    germ := germ_iff k.atomic
    travel := fun _ _ => k.travel
    phase := fun _ hl hm hp _ hr _ => k.phase hl hm hp hr
  }

lemma Sound.add {R N} (h : Sound f P L) (k : Sound g R N) :
    Sound (f+g) (P+R) (L+N) := by
  refine ⟨h.full.add k.full,h.init.add k.init,h.analytic.add k.analytic,
    fun _ hz => congrArg₂ _ (h.match_re hz) (k.match_re hz),fun σ hs => ?_⟩
  obtain ⟨A,ha,hA⟩ := h.decay σ hs
  obtain ⟨B,hb,hB⟩ := k.decay σ hs
  refine ⟨A+B, by positivity, fun z hz => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA z hz) (hB z hz))

lemma Sound.smul (h : Sound f P L) (r : ℝ) :
    Sound (r • f) (r • P) (r • L) := by
  have e : r • L = fun z => (r : ℂ) * L z := by ext; simp [Complex.real_smul]
  rw [e]
  refine ⟨h.full.smul _, h.init.const_smul _, analyticOnNhd_const.mul h.analytic,
    fun z hz => ?_, fun σ hs => ?_⟩
  · simp [h.match_re hz]
  · obtain ⟨A,ha,hA⟩ := h.decay σ hs
    refine ⟨(|r|+1)*A,by positivity,fun z hz => ?_⟩
    rw [norm_mul,Complex.norm_real,norm_eq_abs,mul_assoc]
    gcongr
    · linarith
    exact hA z hz

lemma Sound.zero : Sound 0 0 0 := by
  obtain ⟨_,h,_⟩ := Seed.split
  exact ⟨by simpa using h.smul 0,EventuallyEq.rfl,analyticOnNhd_const,fun _ _ => rfl,
    fun _ _ => ⟨1,by simp,by intros; simp; positivity⟩⟩

def songs : Submodule ℝ (ℂ → ℝ) where
  carrier := {f | ∃ P L, Sound f P L}
  zero_mem' := ⟨_,_,Sound.zero⟩
  add_mem' := fun ⟨_,_,h⟩ ⟨_,_,k⟩ => ⟨_,_,h.add k⟩
  smul_mem' := fun _ _ ⟨_,_,h⟩ => ⟨_,_,h.smul _⟩

lemma sound_exists {fL} (hs : Seed fL) (ha : AnalyticOnNhd ℂ L initial)
    (hd : Decay L) (he : EqOn (fun z => Complex.exp (L z)) fL initial) :
    ∃ P, Sound (logModulus fL) P L := by
  obtain ⟨_,h,hm⟩ := hs
  refine ⟨_,h,hm,ha,fun z hz => ?_,hd⟩
  rw [logModulus,← he hz,Complex.norm_exp,log_exp]

def farther : Submodule ℝ (ℂ → ℝ) where
  carrier := {f | ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L right ∧ EqOn (fun z => (L z).re) f initial}
  zero_mem' := ⟨fun _ => 0,analyticOnNhd_const,fun _ _ => rfl⟩
  add_mem' := fun ⟨_,h,h'⟩ ⟨_,k,k'⟩ =>
    ⟨_,h.add k,fun _ hz => congrArg₂ _ (h' hz) (k' hz)⟩
  smul_mem' := fun r _ ⟨L,h,h'⟩ =>
    ⟨fun z => (r:ℂ) * L z, analyticOnNhd_const.mul h,fun _ hz => by simp [h' hz]⟩

lemma profile_right (p : Profile f v b) (ha : AnalyticOnNhd ℂ L right)
    (he : EqOn (fun z => (L z).re) f initial) (hz : z ∈ right) :
    b z = 0 ∧ (L z).re = v z ∧ deriv L z = dLog v b z := by
  obtain ⟨hv,ev,rfl⟩ := profile_parts p
  have ho : IsOpen right := isOpen_lt continuous_const Complex.continuous_re
  have he : AEOn v (fun z => (L z).re) right := by
    apply (hv.mono (subset_univ _)).identity _ ho
      (convex_halfSpace_re_gt _).isPreconnected open_initial
      (show (right ∩ initial).Nonempty from ⟨1,by norm_num [right,initial]⟩)
      (AEOn.of_eqOn open_initial (p.2.trans he.symm))
    exact fun w hw => (AtomicAt.of_harmonic_eq (ha w hw).harmonicAt_re EventuallyEq.rfl).1
  have hh := (ha z hz).harmonicAt_re
  have hg := he.germ ho hz
  obtain ⟨_,e,e'⟩ := AtomicAt.of_harmonic_eq hh hg
  rw [ev] at e'
  refine ⟨e,e'.symm,?_⟩
  rw [show dLog v (residue v) = Q v from congrArg (dLog · (residue v)) ev.symm,
    Q_of_harmonic hh hg,twPartial_eq_deriv (ha z hz).differentiableAt.hasDerivAt]

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
