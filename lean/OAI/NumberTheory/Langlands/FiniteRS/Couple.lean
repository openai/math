module

public import OAI.NumberTheory.Langlands.FiniteRS.Tiny
public import OAI.NumberTheory.Langlands.FiniteRS.Pair
public import OAI.NumberTheory.Langlands.FiniteRS.Project
import OAI.NumberTheory.Langlands.SmRep.DualBasic

/-! # The paired coefficient -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ} {ψ : AddCharacter K}

open RepresentationTheory.Langlands.Mirabolic
variable {k : ℕ}

omit [LocalFld K] [IsUltrametricDist K] in
lemma wave_of_mem {σ : SmRep (MGL m K)} {V} (hV : V ∈ Whittaker ψ σ) : Wave ψ V :=
  ⟨Whittaker_isWhittaker hV,
    ((Whittaker_right_lc hV).eventually_eq 1).mono fun g hg x => by simpa using congrFun hg x⟩

omit [LocalFld K] [IsUltrametricDist K] in
lemma Wave.translate {V : MGL m K → ℂ} (h : Wave ψ V) (g) : Wave ψ (fun x => V (x*g)) := by
  refine ⟨fun u x => by rw [mul_assoc,h.wh], ?_⟩
  have t : Tendsto (fun k => k*g) (𝓝 1) (𝓝 g) := by
    simpa using (show Continuous (fun k => k*g) by fun_prop).tendsto 1
  filter_upwards [t.eventually (h.translate_lc.eventually_eq g)] with k hk x
  rw [mul_assoc]; exact congrFun hk x

variable {σ τ : SmRep (MGL (k+1) K)}
  {L : wh ψ σ} {M : wh ψ⁻¹ τ} {v : σ} {w : τ}


lemma Layer.support (h : Layer L v) : HasSupport (chop (whFn L v)) := by
  obtain ⟨j,hj,f,rfl⟩ := h
  rw [show chop (whFn L (j f)) = _ from funext (hj.eval_wh f)]
  exact eval_compact f

lemma Layer.mirab (h : Layer L v) (g : mirab (k+1) K) : Layer L (σ.ρ g.val v) := by
  obtain ⟨j,hj,f,rfl⟩ := h
  rw [← mirab_decomp g,σ.ρ_mul, ← hj.equiv]
  obtain ⟨f',e,_⟩ := hj.column (lastCol g.val) ((Test ψ k).ρ (mirabProj g) f)
  exact ⟨j,hj,f',e⟩

variable [MeasurableSpace K] [BorelSpace K]

def link (ψ : AddCharacter K) (V Z : MGL (k+1) K → ℂ) (g : MGL (k+1) K) :=
  ∫ h, V (ul 1 h * g⁻¹) * Z (ul 1 h) ∂dQ ψ

structure Couple (ψ : AddCharacter K) (V Z : MGL (k+1) K → ℂ) : Prop where
  left : Wave ψ V
  right : Wave ψ⁻¹ Z
  left_one : V 1 = 1
  right_one : Z 1 = 1
  support : HasSupport (chop V)
  int (x : MGL (k+1) K) : Integrable (fun h => V (ul 1 h * x) * Z (ul 1 h)) (dQ ψ)
  transit (u : unip (k+1) K) (g : MGL (k+1) K) :
    link ψ V Z (u.val⁻¹*g) =
      ∫ h, V (ul 1 h * u.val) * Z (ul 1 h * g) ∂dQ ψ


lemma couple [Analysis] (hs : Generic ψ σ) (ht : Generic ψ⁻¹ τ) (he : σ.IsIso τ.dual)
    (hL : L ≠ 0) (hM : M ≠ 0) (hv : Layer L v) (hw : Layer M w)
    (hv1 : whFn L v 1 = 1) (hw1 : whFn M w 1 = 1) :
    Couple ψ (whFn L v) (whFn M w) := by
  obtain ⟨e⟩ := he
  obtain ⟨c,hc,f⟩ := EmbeddingTheory.formula hs.char hs.small ht.small hL hM (dQ_isQ ψ)
    e.toHom.pairing (fun p _ => e.toHom.pairing_invariant p) (fun v h =>
      e.injective (τ.dual_ext (fun w => by rw [map_zero,map_zero]; exact h w)))
  refine ⟨wave_of_mem (whFn_mem _ _),wave_of_mem (whFn_mem _ _),hv1,hw1,hv.support,?_,?_⟩
  · intro x
    have hi := (f (σ.ρ x v) w (.inr hw)).1
    rw [whFn_ρ] at hi
    exact hi
  · intro u g
    have h : Layer L (σ.ρ u.val v) := hv.mirab ⟨_,unip_le_mirab u.property⟩
    have E := (e.toHom.pairing_invariant g (σ.ρ ((u.val⁻¹*g)⁻¹) v) w).symm
    rw [← σ.ρ_mul,show g * (u.val⁻¹*g)⁻¹ = u.val by group,
      (f _ _ (.inr hw)).2,(f _ _ (.inl h)).2] at E
    simp only [whFn_ρ] at E
    exact mul_left_cancel₀ hc E


namespace Couple
omit [IsUltrametricDist K]

variable {V Z : MGL (k+1) K → ℂ}

lemma link_lc (c : Couple ψ V Z) : IsLocallyConstant (link ψ V Z) :=
  (c.left.translate_lc.comp_continuous continuous_inv).comp
    (fun F => ∫ h, F (ul 1 h) * Z (ul 1 h) ∂dQ ψ)

lemma link_congr (c : Couple ψ V Z) {g g'} (e : ∀ x, Z (x*g) = Z (x*g')) :
    link ψ V Z g = link ψ V Z g' := by
  have h := c.transit 1
  simp only [OneMemClass.coe_one,inv_one,one_mul] at h
  rw [h,h]
  simp_rw [e]

lemma link_one (ψ : AddCharacter K) (V Z : MGL (k+1) K → ℂ) :
    link ψ V Z 1 = ∫ h, V (ul 1 h) * Z (ul 1 h) ∂dQ ψ := by simp [link]

lemma link_fix (c : Couple ψ V Z) {t} (e : ∀ x, Z (x*t) = Z x) (g) :
    link ψ V Z g = ∫ h, V (ul 1 h * t * g⁻¹) * Z (ul 1 h) ∂dQ ψ := by
  have : link ψ V Z g = link ψ V Z (g*t⁻¹) :=
    c.link_congr fun x => by simpa [mul_assoc] using e (x*(g*t⁻¹))
  rw [this,link,mul_inv_rev,inv_inv]
  simp_rw [mul_assoc]


lemma via_unip (c : Couple ψ V Z) (u : unip k K) (h : MGL k K) (x : MGL (k+1) K) :
    V (ul 1 (u.val*h) * x) * Z (ul 1 (u.val*h)) = V (ul 1 h * x) * Z (ul 1 h) := by
  have hu : ul 1 u.val ∈ unip (k+1) K := (embedUL_mem_unip ..).mpr u.property
  rw [map_mul,mul_assoc,c.left.wh.eq hu,c.right.wh.eq hu]
  rw [mul_mul_mul_comm]
  simp

lemma link_nonzero (c : Couple ψ V Z) {P : MGL k K → Prop} (t : Tiny (chop Z) P)
    (p : ∀ h, P h → V (ul 1 h) = 1) : link ψ V Z 1 ≠ 0 := by
  rw [link_one]
  have e (u : unip k K) (h : MGL k K) :
      V (ul 1 (u.val*h)) * Z (ul 1 (u.val*h)) = V (ul 1 h) * Z (ul 1 h) := by
    simpa using c.via_unip u h 1
  have hp : 0 < (∫ h, V (ul 1 h) * Z (ul 1 h) ∂dQ ψ).re := by
    refine (dQ_measure ψ).integral_re_pos ((c.left.cont.mul c.right.cont).comp continuous_ul)
      (fun _ hu => e ⟨_,hu⟩) (by simpa using c.int 1) ?_ (x:=1)
      (by simp [c.left_one,c.right_one])
    intro h
    by_cases he : Z (ul 1 h) = 0
    · simp [he]

    · obtain ⟨u,h,hh,ez : Z (ul 1 h) = 1,rfl⟩ := t h he
      rw [e,p h hh,ez]; simp
  intro hz
  simp [hz] at hp

end Couple

lemma choose_couple [Analysis] (hs : Generic ψ σ) (ht : Generic ψ⁻¹ τ) (he : σ.IsIso τ.dual) :
    ∃ V ∈ Whittaker ψ σ, V 1 = 1 ∧
      ∀ P : MGL k K → Prop, (∀ᶠ h in 𝓝 1, P h) →
        ∃ Z ∈ Whittaker ψ⁻¹ τ, Couple ψ V Z ∧ Tiny (chop Z) P := by
  obtain ⟨L,hL⟩ := hs.exists_wh
  obtain ⟨M,hM⟩ := ht.exists_wh
  obtain ⟨v,hv,v1,_⟩ := tiny_lift hs.char hL (Eventually.of_forall fun _ => True.intro)
  refine ⟨_,whFn_mem L v,v1,fun P hp => ?_⟩
  obtain ⟨w,hw,w1,t⟩ := tiny_lift ht.char hM hp
  exact ⟨_,whFn_mem M w,couple hs ht he hL hM hv hw v1 w1,t⟩

end OAI.NumberTheory.Langlands.FiniteRS
