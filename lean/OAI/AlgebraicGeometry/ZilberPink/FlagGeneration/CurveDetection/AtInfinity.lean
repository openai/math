module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberTopology
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Convergence near infinity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter _root_.Topology

def distant : Filter ℂ := map Inv.inv (𝓝[≠] 0)

instance : distant.NeBot := by unfold distant; infer_instance

lemma inv_distant : Tendsto Inv.inv distant (𝓝 0) := by
  rw [distant,tendsto_map'_iff, inv_comp_inv]
  exact tendsto_id.mono_left nhdsWithin_le_nhds

lemma distant_ne : ∀ᶠ z in distant, z ≠ 0 :=
  eventually_map.mpr (eventually_mem_nhdsWithin.mono fun _ h => inv_ne_zero h)

variable {S : Hall} {I : Type} {l : Filter I}
  {s : I → S.Pt} {p : S.Pt} {z : I → ℂ}
  (hs : Tendsto s l (𝓝 p)) (hz : Tendsto z l distant)

open Polynomial

include hs hz

lemma ev_distant (f : Polynomial S.A) (m : f.Monic) :
    Tendsto (fun i => ev (s i) (z i) f / (z i)^f.natDegree) l (𝓝 1) := by
  have e : ev p 0 f.reverse = 1 := by
    rw [ev_apply, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_reverse,m.leadingCoeff,map_one]
  rw [← e]
  have h : Tendsto (fun i => (s i, (z i)⁻¹)) l (𝓝 (p,0)) :=
    hs.prodMk_nhds (inv_distant.comp hz)
  refine (((continuous_ev (S := S) f.reverse).tendsto _).comp h).congr' ?_
  filter_upwards [hz.eventually distant_ne] with i hi
  rw [Function.comp_apply,ev_apply,ev_apply, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map,
    eq_div_iff (pow_ne_zero _ hi)]
  let := invertibleOfNonzero hi
  simpa only [invOf_eq_inv] using eval₂_reverse_mul_pow (s i).toRingHom (z i) f

lemma ne_ev_distant (f : Polynomial S.A) (m : f.Monic) :
    ∀ᶠ i in l, ev (s i) (z i) f ≠ 0 :=
  ((ev_distant hs hz f m).eventually_ne one_ne_zero).mono
    fun i h e => h (by rw [e,zero_div])

lemma z_div_ev_distant (f : Polynomial S.A) (m : f.Monic) (d : 2 ≤ f.natDegree) :
    Tendsto (fun i => z i / ev (s i) (z i) f) l (𝓝 0) := by
  obtain ⟨n,e⟩ : ∃ n, f.natDegree = n + 2 := ⟨_,(Nat.sub_add_cancel d).symm⟩
  have h : Tendsto (fun i => (z i)⁻¹ ^ (n+1)) l (𝓝 0) := by
    simpa using (inv_distant.comp hz).pow (n+1)
  have g := h.div (ev_distant hs hz f m) one_ne_zero
  rw [zero_div] at g
  refine g.congr' ?_
  filter_upwards [hz.eventually distant_ne] with i hi
  rw [Pi.div_apply,e,div_div_eq_mul_div,pow_succ (z i) (n+1),← mul_assoc,
    ← mul_pow,inv_mul_cancel₀ hi,one_pow,one_mul]

omit hs hz

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {P : Plain E ι} (B : P.Strip)

def far (p : P.H.Pt) : Filter B.total.H.Pt :=
  comap (fun t => (B.base.pt t,t B.z)) (𝓝 p ×ˢ distant)

lemma tendsto_far {p} {t : I → B.total.H.Pt} :
    Tendsto t l (far B p) ↔
      Tendsto (fun i => B.base.pt (t i)) l (𝓝 p) ∧
        Tendsto (fun i => t i B.z) l distant := by
  rw [far,tendsto_comap_iff]
  exact tendsto_prod_iff'

lemma far_base (p) : Tendsto B.base.pt (far B p) (𝓝 p) := ((tendsto_far B).mp tendsto_id).1

lemma far_z (p) : Tendsto (fun t => t B.z) (far B p) distant := ((tendsto_far B).mp tendsto_id).2

lemma uniform_far (mon : B.poly.Monic) {K : Set P.H.Pt} (hK : IsCompact K)
    {p : B.total.H.Pt → Prop} (h : ∀ s ∈ K, ∀ᶠ t in far B s, p t) :
    ∀ᶠ w in distant, ∀ s ∈ K, ∃ hw : B.Good s w, p (B.make s w hw) := by
  have all : ∀ᶠ v : P.H.Pt × ℂ in 𝓝ˢ K ×ˢ distant, ∃ hv, p (B.make v.1 v.2 hv) := by
    refine hK.mem_nhdsSet_prod_of_forall fun s hs => ?_
    obtain ⟨U,hU,hp⟩ := h s hs
    filter_upwards [hU, ne_ev_distant tendsto_fst tendsto_snd B.poly mon] with v hv good
    exact ⟨good,hp (by
      change (B.base.pt (B.make _ _ good),_) ∈ U
      rw [B.make_base _ _ good, B.make_z _ _ good]; exact hv)⟩
  obtain ⟨S,hS,T,hT,e⟩ := mem_prod_iff.mp all
  exact mem_of_superset hT fun w hw s hs => e (a := (s,w)) ⟨subset_of_mem_nhdsSet hS hs,hw⟩
