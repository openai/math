module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KummerPolar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.CompletionLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular

/-!
# Dimension squeeze

For a de Rham Tate module, the image of the exponential (BK, with
the fixed-lift sign of `bkExp`) contains a copy of Lie via Kummer.
Thus if tangent has dimension at most Lie dimension, the exponential
is injective and that Kummer image is its whole range. We deduce
the vanishing of crystalline fixed vectors.

This still works after finite extension. We conclude existence
of a Lie chart. In particular, K-linearity (not just ℚp-linearity)
follows from actually reading the polar part of the pole primitive.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CRep Module Hodge Function
open scoped TensorProduct BSD.ModuleTop

variable {p : Nat.Primes} {K : Base p}

lemma Hodge.noCrisFixed_of_exp {V : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    (h : Injective (bkExp K V)) (h0 : ∀ v, (∀ g, V.ρ g v = v) → v = 0) :
    NoCrisFixed K V := by
  intro d hd
  have hp : Periods.phi p V d.val = d.val := congrArg D.val hd
  have ht : Tangent.mk K V (Cris.toDR K V d) = 0 := by
    rw [← neg_eq_zero, ← map_neg]
    apply h
    rw [map_zero, ← map_zero (H1.mk (M := V)), bkExp_mk_eq_iff]
    refine ⟨d.val, ⟨d.property.2,fun g => ?_⟩,hp,?_⟩
    · rw [d.property.1, sub_self]
      exact (map_zero _).symm
    · rw [D.val_neg]
      exact show d.val + -d.val ∈ _ from by rw [add_neg_cancel]; exact Submodule.zero_mem _
  rw [Tangent.mk_eq_zero, DR.mem_fil] at ht
  obtain ⟨v,hv⟩ := Periods.rational_be ((Periods.mem_be K V _).mpr ⟨d.property.2,hp⟩) ht
  have hz : v = 0 := h0 v (by
    intro g
    apply Periods.pure_injective p _
    rw [← Periods.gal_pure, hv, d.property.1])
  exact D.ext (by rw [← hv,hz,map_zero,D.val_zero])

private lemma fill_dim {k M N P : Type*} [Field k]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module.Finite k N]
    [AddCommGroup P] [Module k P]
    (f : M →ₗ[k] P) (g : N →ₗ[k] P)
    (hf : Injective f) (hd : finrank k N ≤ finrank k M)
    (hr : ∀ x, f x ∈ g.range) :
    Injective g ∧ ∃ e : M ≃ₗ[k] N, ∀ x, g (e x) = f x := by
  obtain ⟨t,ht⟩ := projective_lifting_property g.rangeRestrict (f.codRestrict _ hr)
    (LinearMap.range_eq_top.mp g.range_rangeRestrict)
  have he (x) : g (t x) = f x := congrArg Subtype.val (LinearMap.congr_fun ht x)
  have hi : Injective t := fun x y h => hf (by rw [← he, ← he,h])
  have hs : Surjective t := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((LinearMap.finrank_le_finrank_of_injective hi).antisymm hd)).mp hi
  refine ⟨?_, .ofBijective t ⟨hi,hs⟩,he⟩
  intro x y h
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  rw [he,he] at h
  rw [hf h]

namespace GS

variable (K : Base p) (Y : GS K) [Y.IsSemiAV]

local notation "V" => Y.VpRep p

private lemma kummer_lie :
    ∃ f : Y.Lie →ₗ[ℚ_[p]] (V).H1, Injective f ∧
      ∀ y, f (Y.padicLog y) = (Y.tpToVp K).H1 (Y.kummer p y.val) := by
  let f := (Y.completionLog_invertsP p).lift ((Y.tpToVp K).H1.comp
    ((Y.kummerCompletion p).comp (PadicCompletion.map p Y.bounded.subtype)))
  have hf (y) : f (Y.padicLog y) = (Y.tpToVp K).H1 (Y.kummer p y.val) := by
    rw [← Y.completionLog_of p]
    unfold f
    rw [InvertsP.lift_eq,LinearMap.comp_apply,LinearMap.comp_apply,
      PadicCompletion.map_of,kummerCompletion_of]
    rfl
  refine ⟨f,(injective_iff_map_eq_zero f).mpr ?_,hf⟩
  intro x hx
  obtain ⟨n,y,hy⟩ := (Y.eventually_exists_padicLog p (K.norm_p) x).exists
  have hh := hf y
  rw [hy,map_nsmul,hx,smul_zero] at hh
  obtain ⟨z,hz⟩ := Y.exists_isKummer p y.val
  rw [Y.kummer_eq_mk p _ _ hz,SHom.H1_mk] at hh
  obtain ⟨w,hw⟩ := (H1.mk_eq_zero_iff _).mp hh.symm
  have hw' := hz.padicLog_eq_zero K.norm_p w fun g => by
    have := Z1.ext_iff.mp hw g
    exact this.symm
  rw [hy, ← Nat.cast_smul_eq_nsmul K] at hw'
  exact (smul_eq_zero.mp hw').resolve_left (by simp [p.prop.ne_zero])

lemma dim_step (h : IsDR K V)
    (hd : finrank K (Tangent K V) ≤ finrank K Y.Lie) :
    NoCrisFixed K V ∧
    ∃ J : Y.Lie ≃ₗ[ℚ_[p]] Tangent K V, Y.Fits K J := by
  obtain ⟨f,hi,hf⟩ := kummer_lie K Y
  have : Module.Finite K (DR K V) := D.drFinite
  have : Module.Finite K (Tangent K V) := .of_surjective _ (Tangent.mk_surjective K V)
  have : Module.Finite ℚ_[p] (Tangent K V) := .trans K _
  have : Module.Finite ℚ_[p] Y.Lie := .trans K _
  obtain ⟨he,J,hJ⟩ := fill_dim f (bkExp K V) hi (by
    rw [← finrank_mul_finrank ℚ_[p] K, ← finrank_mul_finrank ℚ_[p] K Y.Lie]
    exact Nat.mul_le_mul_left _ hd) (fun x => by
      obtain ⟨n,y,hy⟩ := (Y.eventually_exists_padicLog p K.norm_p x).exists
      apply (Submodule.smul_mem_iff _ (InvertsP.p_pow_ne_zero p n)).mp
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← hy,hf]
      exact Y.kummer_mem_range K h y)
  refine ⟨noCrisFixed_of_exp he (fun v hv => ?_), J, fun y _ hc =>
    (Y.bkExp_kummer_iff K _ hc _).mp ((hJ _).trans (hf y))⟩
  exact congrArg Subtype.val ((Y.subsingleton_vpInv_loc p (F := K)
    (AlgHom.id _ _)).allEq ⟨v,fun _ => hv _⟩ 0)

public theorem chart_of_dim (h : IsDR K V)
    (hd : finrank K (Tangent K V) ≤ finrank K Y.Lie) :
    NoCrisFixed K V ∧ ∃ F, Y.IsLieChart K F := by
  obtain ⟨hn,J,hJ⟩ := Y.dim_step K h hd
  apply Y.with_model
  intro L _ _ M _ _ _ _ ht
  let Z := Y.bc (algebraMap K L)
  obtain ⟨h',hd'⟩ := Y.transport_dim K L h hd
  obtain ⟨hn',J',hJ'⟩ := Z.dim_step L h' hd'
  let G' : Z.Lie →ₗ[L] Tangent L (Z.VpRep p) := {
    J'.toLinearMap with
    map_smul' := M.chart_scaling hn' (J := J'.toLinearMap.toAddMonoidHom) hJ' ht }
  let G : Y.Lie ≃ₗ[K] Tangent K V := {
    J with
    map_smul' := Y.scale_via K L hn' J.toLinearMap.toAddMonoidHom hJ G' hJ' }
  exact ⟨hn,G.symm,hJ⟩

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
