module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Sap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Knot.Knot

/-!
# Filling a trivial monodromy cusp

Extend a finite étale algebra across zero when monodromy around
zero is trivial, by taking elements regular on the analytic branches.
Finiteness by trace, étaleness by reducedness of the central fiber.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open _root_.Topology Topology Filter Plate

namespace Bark
namespace Filling

def Calm (f : ℂ → ℂ) : Prop := ∃ c, Tendsto f (𝓝[≠] 0) (𝓝 c)

lemma calm_of_mul (f : ℂ → ℂ) (hf : MeromorphicAt f 0)
    (h : Tendsto (fun w => w*f w) (𝓝[≠] 0) (𝓝 0)) : Calm f := by
  have e := (tendsto_zero_iff_meromorphicOrderAt_pos ((MeromorphicAt.id 0).mul hf)).mp h
  change 0 < meromorphicOrderAt (id * f) 0 at e
  rw [meromorphicOrderAt_mul (MeromorphicAt.id _) hf, meromorphicOrderAt_id] at e
  apply tendsto_nhds_of_meromorphicOrderAt_nonneg hf
  generalize meromorphicOrderAt f 0 = d at *
  induction d with
  | top => exact le_top
  | coe d =>
    have : 0 < 1 + d := WithTop.coe_lt_coe.mp e
    exact WithTop.coe_le_coe.mpr (by omega)

variable {B : Latch} (t : Tip B.U)

def sample (w : ℂ) := (t.mark (qlog w)).proj
def glimpse (w : ℂ) := B.minus.atPoint (sample t w)

lemma sample_eq : (fun w => (sample t w : ℂ)) =ᶠ[𝓝[≠] 0] id := by
  filter_upwards [qlog_tendsto.eventually (high_im t.floor), self_mem_nhdsWithin]
    with w h hne using (t.proj_mark h).trans (qexp_qlog hne)

lemma glimpse_z : (fun w => glimpse t w B.minus.z) =ᶠ[𝓝[≠] 0] id := by
  simpa only [glimpse, Strip.atPoint_z] using sample_eq t

lemma glimpse_delete (a : B.A) :
    Tendsto (fun w => glimpse t w (B.delete a)) (𝓝[≠] 0) (𝓝 (B.σ (B.center a))) := by
  have e : Tendsto (fun w => B.incl (sample t w)) (𝓝[≠] 0) (𝓝 B.zero) := by
    rw [tendsto_subtype_rng]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (sample_eq t).symm
  rw [← RingHom.comp_apply B.σ B.center, ← B.atPoint_zero]
  refine ((B.plus.continuous_atPoint_apply a).continuousAt.tendsto.comp e).congr fun w => ?_
  exact DFunLike.congr_fun (B.atPoint_delete _).symm a

lemma of_calm (r : B.R) (h : Calm (fun w => glimpse t w r)) : ∃ a, B.delete a = r := by
  obtain ⟨n,a,ha⟩ := B.delete_surj r
  induction n generalizing a with
  | zero => exact ⟨a,by simpa using ha.symm⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := h
    have h0 : B.σ (B.center a) = 0 := by
      refine tendsto_nhds_unique (glimpse_delete t a) ?_
      have hz := (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (glimpse_z t).symm
      simpa [← ha] using hc.mul (hz.pow (n+1))
    obtain ⟨b,rfl⟩ := (B.center_eq_zero_iff a).mp ((map_eq_zero B.σ).mp h0)
    rw [pow_succ, ← mul_assoc, map_mul, B.delete_z,mul_comm B.minus.z] at ha
    exact ih b (mul_right_cancel₀ B.minus.z_ne ha)

variable (X : Bark B.R)

local instance : Algebra B.A B.R := B.delete.toAlgebra
local instance : Algebra B.A X.S := (X.A.comp B.delete).toAlgebra
local instance : IsScalarTower B.A B.R X.S := .of_algebraMap_eq fun _ => rfl

lemma sap_algebra (x) (w) (a : B.A) :
    X.sap t x w (algebraMap B.A X.S a) = glimpse t w (B.delete a) :=
  X.rustle_A ..

lemma sap_smul (x) (w) (a : B.A) (s) :
    X.sap t x w (a • s) = glimpse t w (B.delete a) * X.sap t x w s := by
  rw [Algebra.smul_def,map_mul,sap_algebra]

lemma sap_calm (a : B.A) (x) :
    Calm (fun w => X.sap t x w (algebraMap B.A X.S a)) := by
  simp_rw [sap_algebra]
  exact ⟨_,glimpse_delete ..⟩

def P : Subalgebra B.A X.S where
  carrier := {s | ∀ x, Calm (fun w => X.sap t x w s)}
  add_mem' {s s'} h h' x := by
    simp_rw [map_add]
    exact ⟨_,(h x).choose_spec.add (h' x).choose_spec⟩
  mul_mem' {s s'} h h' x := by
    simp_rw [map_mul]
    exact ⟨_,(h x).choose_spec.mul (h' x).choose_spec⟩
  algebraMap_mem' := sap_calm t X

lemma p_clear (hf : X.fan t = 1) (s) : ∃ n : ℕ, B.plus.z ^ n • s ∈ P t X := by
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun x => clears (X.sap_meromorphic t hf x s)).exists
  use n
  intro x
  refine ⟨_,((hn x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [glimpse_z t] with w hw
  rw [sap_smul,map_pow,B.delete_z,map_pow,hw]
  simp

lemma p_trace {I : Type*} [Fintype I] (d : Module.Basis I B.R X.S) (s) (hs : s ∈ P t X) :
    ∃ a, B.delete a = X.traceFn d s := by
  apply of_calm t
  have h w : glimpse t w (X.traceFn d s) = ∑ x, X.sap t x w s := by
    rw [X.trace_eval]
    symm
    exact Fintype.sum_equiv (X.sway (t.mark (qlog w)).q) _ _ (fun _ => rfl)
  simp_rw [h]
  exact ⟨_, tendsto_finsetSum _ (fun x _ => (hs x).choose_spec)⟩

lemma p_red (hf : X.fan t = 1) (s) (hs : s ∈ P t X) (n : ℕ)
    (h : ∃ r ∈ P t X, B.plus.z • r = s ^ n) :
    ∃ r ∈ P t X, B.plus.z • r = s := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨r,er⟩ : ∃ r : X.S, B.plus.z • r = s := by
    have hu : IsUnit (algebraMap B.A X.S B.plus.z) := by
      change IsUnit (X.A (B.delete _))
      rw [B.delete_z]; exact B.unit_z.map _
    simp only [Algebra.smul_def]
    obtain ⟨u,hu⟩ := hu
    exact ⟨↑(u⁻¹) * s, by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]⟩
  refine ⟨r,fun x => ?_,er⟩
  obtain ⟨c,hc⟩ := hs x
  obtain ⟨d,hd⟩ := ha x
  have e0 : c ^ n = 0 := by
    refine Eq.trans (tendsto_nhds_unique (hc.pow n) ?_) (zero_mul d)
    refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul hd).congr' ?_
    filter_upwards [glimpse_z t] with w hw
    rw [← map_pow, ← e, sap_smul, B.delete_z, hw]
  rw [eq_zero_of_pow_eq_zero e0] at hc
  refine calm_of_mul _ (X.sap_meromorphic t hf x r) (hc.congr' ?_)
  filter_upwards [glimpse_z t] with w hw
  rw [← er,sap_smul,B.delete_z,hw]
  rfl

public theorem fill (hf : X.fan t = 1) :
    ∃ (Y : Bark B.A) (p : Push B.delete Y X),
      ∀ s : X.S, ∃ (n : ℕ) (r : Y.S), p.j r = X.z ^ n * s := by
  have : IsLocalization.Away B.plus.z B.R := B.delete_loc
  let d := Module.finBasis B.R X.S
  have hc : Function.Surjective B.center := fun a => ⟨_,B.center_C a⟩
  obtain ⟨push,_,_⟩ := Knot.fill B.plus.z B.R (P t X) B.delete_injective (p_clear t X hf)
    (X.traceFn d) (p_trace t X d) (X.zero_of_all_trace d)
    B.center hc B.center_eq_zero_iff (p_red t X hf)
  refine ⟨{S := P t X},
    ⟨_,((Common.RingPushout.iff_algebra _ _ _ _).mpr push).flip⟩,
    fun s => ?_⟩
  obtain ⟨n,h⟩ := p_clear t X hf s
  refine ⟨n, ⟨_,h⟩, ?_⟩
  change X.A (B.delete (B.plus.z ^ n)) * s = _
  rw [map_pow, B.delete_z, map_pow]

end Filling
end Bark

open CategoryTheory

public theorem fillSpec_tree : FillSpec := by
  intro B t E he h
  obtain ⟨X,⟨e⟩⟩ := Bark.exists_iso he
  have hf : X.fan t = 1 := by
    apply Equiv.ext
    intro x
    obtain ⟨y,rfl⟩ := (Web.isoApp e _).surjective x
    have h₁ := (B.spin t t.turn).naturality e.hom he X.rep y
    rw [h] at h₁
    exact h₁.symm
  obtain ⟨Y,p,-⟩ := Bark.Filling.fill t X hf
  exact ⟨_,Y.rep,⟨p.iso.symm ≪≫ e.symm⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
