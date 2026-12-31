module

public import OAI.NumberTheory.Langlands.AEB.API
public import OAI.NumberTheory.Langlands.MGL.ArchAPI
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.AutVolume
import OAI.NumberTheory.Langlands.AEB.Rapid.Density
import OAI.NumberTheory.Langlands.AEB.Rapid.Passing
import OAI.NumberTheory.Langlands.AEB.Rapid.Pairing
import OAI.NumberTheory.Langlands.AutLevel

/-!
# Obtaining square-integrable smoothings via mirabolic rapid decay

An application of `HaveArchDecay`: a convenient (not necessarily unitary) Hilbert
representation parametrizes smoothings (the envelope construction).
Smooth vectors then give rapidly decaying smoothings; here we only need
boundedness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Rapid

open _root_.MeasureTheory Filter Topology MGL
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

/-- Properties of our smoothing family used to get an L² member. -/
structure Family (π : HilbRep G) (T : π →ₗ[ℂ] G → ℂ) : Prop where
  equiv (v g x) : T v (g * x) = T (π.ρ x v) g
  joint : Continuous (fun y : π × G => T y.1 y.2)
  rational (v γ g) : T v (rat γ * g) = T v g
  split_inv (v t g) : T v (split n F t * g) = T v g
  cusp (v) : IsCuspidal (T v)
  growth : ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ v g, ‖T v g‖ ≤ C * ‖v‖ * height g ^ d

namespace Family

variable {π : HilbRep (MGL n (Adele F))}
variable {T : π →ₗ[ℂ] MGL n (Adele F) → ℂ} (h : Family π T)
include h

lemma packet {m : ℕ} (hm : 0 < m) :
    ArchPacket π m (ContinuousMonoidHom.id _) (fun (_ : Unit) v => T (π.aVal v)) where
  add _ _ _ := by rw [map_add, map_add]
  smul _ _ _ := by rw [map_smul, map_smul]
  equiv _ _ _ _ := by rw [π.aVal_aρ, h.equiv]; rfl
  rational _ _ := h.rational _
  continuous _ := h.joint.comp
    ((π.aVal.continuous.comp continuous_fst.subtype_val).prodMk continuous_snd)
  level := ⟨m, hm, fun _ _ hv _ _ hk => by rw [h.equiv, (π.mem_aLevel.mp hv) _ hk]⟩
  growth := by
    obtain ⟨d, C, cp, hc⟩ := h.growth
    refine ⟨d, fun S hs => ?_⟩
    obtain ⟨B, hb⟩ := (hs.image (π.aVal.continuous.comp continuous_subtype_val).norm).bddAbove
    refine ⟨C * max B 1, by positivity, fun _ v hv g => (hc _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_max_of_le_left (hb ⟨v, hv, rfl⟩)) cp.le) (pow_nonneg (height_pos _).le _)

lemma finite (K : Subgroup (ArchGL n F)) {v : π} (hv : π.arch.KFinite K v) :
    KFinite K (T v) := by
  have h' : ((π.arch.res K).cyclic v).FG := hv
  apply (h'.map T).of_le
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (π.arch.res K).ρ_mem_cyclic k v, funext fun g => (h.equiv _ g (ofArch k.val)).symm⟩

variable [NeZero n] [HaveArchDecay F]

lemma bounded (v : π.ASmooth) : ∃ C, 0 < C ∧ ∀ g, ‖T (π.aVal v) g‖ ≤ C := by
  obtain ⟨m, hm, hv⟩ := π.exists_level v
  obtain ⟨C, cp, hc⟩ := HaveArchDecay.rapid (NeZero.pos n) (h.packet hm)
    (fun _ v _ => h.cusp _) 0 (isCompact_singleton (x := (⟨v, hv⟩ : π.aLevel m)))
  refine ⟨C, cp, fun g => ?_⟩
  simpa only [centered_apply, h.split_inv, pow_zero, mul_one] using
    hc () _ rfl (centered g) (detNorm_centered g)

variable [HasFiniteVolume] [HaveAutoApprox]

lemma select (K : Subgroup (ArchGL n F)) [CompactSpace K]
    (ne : ∃ v, T v 1 ≠ 0) :
    ∃ v, Entry (T v) ∧ KFinite K (T v) ∧ IsAutoL2 (T v) ∧ T v ≠ 0 := by
  have ho : IsOpen {v | T v 1 ≠ 0} :=
    isOpen_ne_fun (h.joint.comp (continuous_id.prodMk continuous_const)) continuous_const
  obtain ⟨_, nz, v, hv, rfl⟩ := (dense π K).inter_open_nonempty _ ho ne
  obtain ⟨C, cp, hc⟩ := h.bounded v
  have cont : Continuous (T (π.aVal v)) :=
    h.joint.comp (continuous_const.prodMk continuous_id)
  have entry : Entry (T (π.aVal v)) := {
    continuous := cont
    rational := h.rational _
    cusp := h.cusp _
    level := by
      have lev : ∀ᶠ k : FinGL n F in 𝓝 1, π.ρ k.val (π.aVal v) = π.aVal v := v.property
      filter_upwards [lev] with k hk
      exact funext fun g => (h.equiv _ g k.val).trans (by rw [hk])
    growth := ⟨0, C, cp, by simpa using hc⟩
    split_inv := h.split_inv _
  }
  refine ⟨_, entry, h.finite K hv, ⟨cont, entry.rational, entry.split_inv, ?_⟩,
    fun eq => nz (congrFun eq 1)⟩
  exact .of_bound cont.aestronglyMeasurable C (.of_forall hc)

end Family

lemma tune_invariant {f : G → ℂ} {d : ℕ} (E : Envelope (adelHaar n F) f (cost d))
    (v : Lp ℂ 2 (adelHaar n F)) {x : G} (hx : ∀ g, f (x * g) = f g) (g : G) :
    E.tune v (x * g) = E.tune v g := by
  simp_rw [E.value, mul_assoc, hx]

local instance : (adelHaar n F).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _

variable [HaveUnipotentDHaar F]

lemma Envelope.family {f : G → ℂ} {d : ℕ} (E : Envelope (adelHaar n F) f (cost d))
    (hf : Entry f) :
    Family (E.w.regular (adelHaar n F)) E.tune where
  equiv := E.equiv
  joint := E.joint continuous_snd continuous_fst
  rational v γ := tune_invariant E v (hf.rational γ)
  split_inv v t := tune_invariant E v (hf.split_inv t)
  cusp := E.cusp hf
  growth := ⟨d, E.growth⟩

variable [NeZero n] [HaveArchDecay F] [HasFiniteVolume] [HaveAutoApprox] [CuspDecay]

lemma Envelope.smoothing {f : G → ℂ} {d : ℕ} (E : Envelope (adelHaar n F) f (cost d))
    (hf : Entry f) (ne : f ≠ 0) (K : Subgroup (ArchGL n F)) [CompactSpace K] :
    Nonempty (Smoothing K f) := by
  obtain ⟨v, h, kf, l2, nz⟩ := (E.family hf).select K (E.detect ne)
  exact ⟨⟨E.tune v, h, kf, l2, nz, E.op v, E.op_zero v, E.natural v, E.represents hf v⟩⟩

public theorem bridge
    (hs : ∃ d : ℕ, Summable (fun γ : MGL n F => (height (rat γ) ^ d)⁻¹)) :
    HaveBridge n F where
  sub hf hf' := sub_entry hf hf'
  integrable π _ r _ hf := integrable_pair π r hf
  continuous π _ r _ hf _ hm := by
    obtain ⟨L, h⟩ := at_level π r hf hm
    simp_rw [← h]
    exact L.continuous
  pair_right π hc r _ hf := shift π r hf hc
  pair_D π hc r _ hf ha X hd := derivative π r hf X hc ha hd
  smooth {K} hK {f} hf hne := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨d, C, cp, hc⟩ := hf.growth
    obtain ⟨w, hw⟩ := budget hs (cost d)
    let E : Envelope (adelHaar n F) f (cost d) := ⟨hf.continuous, C, cp, hc, w, hw⟩
    exact E.smoothing hf hne K

end OAI.NumberTheory.Langlands.AEB.Rapid
