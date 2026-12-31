module

public import OAI.NumberTheory.Langlands.Fock.Weight
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Fock weight for sequences

First take a pointwise ultralimit, then apply weight. This way we can work
with finite convolution categories and apply the trick later; in particular
monoidal coherence work can be done with finitary generators only.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open Filter Topology

variable {I : Type} (l : Filter I) [l.NeBot]

private theorem raw_limit :
    ∃ L : (I → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → L f = x := by
  let S : Submodule ℝ (I → ℝ) := {
    carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
    zero_mem' := ⟨0, tendsto_const_nhds⟩
    add_mem' := by
      rintro f g ⟨_,hf⟩ ⟨_,hg⟩
      exact ⟨_,hf.add hg⟩
    smul_mem' := by
      rintro r f ⟨_,hf⟩
      exact ⟨_,hf.const_mul r⟩
  }
  have lim (f : S) : ∃ x, Tendsto f.val l (𝓝 x) := f.property
  choose v hv using lim
  let M : S →ₗ[ℝ] ℝ := {
    toFun := v
    map_add' := fun f g => tendsto_nhds_unique (hv (f+g)) ((hv f).add (hv g))
    map_smul' := fun r f => tendsto_nhds_unique (hv (r • f)) ((hv f).const_mul r)
  }
  obtain ⟨L,h⟩ := M.exists_extend
  refine ⟨L, fun f x hf => ?_⟩
  let g : S := ⟨f, x, hf⟩
  exact (LinearMap.congr_fun h g).trans (tendsto_nhds_unique (hv g) hf)

/-- A total linear choice of real limit. -/
public def rawLimit : (I → ℝ) →ₗ[ℝ] ℝ := (raw_limit l).choose

public theorem rawLimit_eq {f : I → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) :
    rawLimit l f = x :=
  (raw_limit l).choose_spec f x h

public abbrev Table := ℕ → Grade → ℝ

/-- Uniformly moderate. -/
@[expose] public def Decent (f : Table) : Prop :=
  ∃ g : Grade → ℝ, Moderate g ∧ ∀ n u, |f n u| ≤ g u

variable {f g : Table}

namespace Decent
public section

lemma bounded (r : ℝ) (h : ∀ n u, |f n u| ≤ r) : Decent f :=
  ⟨_, Moderate.const r, h⟩

lemma of_abs_le (hg : Decent g) (h : ∀ n u, |f n u| ≤ g n u) : Decent f :=
  let ⟨_,m,k⟩ := hg
  ⟨_,m,fun n u => (h n u).trans ((le_abs_self _).trans (k n u))⟩

lemma of_le (hg : Decent g) (p : ∀ n u, 0 ≤ f n u) (h : ∀ n u, f n u ≤ g n u) : Decent f :=
  hg.of_abs_le (fun n u => by rw [abs_of_nonneg (p _ _)]; exact h n u)

lemma zero : Decent (fun _ _ => 0) := bounded 0 (by simp)

lemma add (hf : Decent f) (hg : Decent g) : Decent (fun n u => f n u + g n u) :=
  let ⟨_,a,b⟩ := hf
  let ⟨_,c,d⟩ := hg
  ⟨_, a.add c, fun n u => (abs_add_le ..).trans (add_le_add (b n u) (d n u))⟩

lemma const_mul (hf : Decent f) (r : ℝ) : Decent (fun n u => r * f n u) := by
  obtain ⟨_,a,b⟩ := hf
  refine ⟨_, a.const_mul |r|, fun n u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b n u) (abs_nonneg _)

lemma neg (hf : Decent f) : Decent (-f) := by
  change Decent (fun n u => -f n u)
  simpa only [neg_one_mul] using hf.const_mul (-1)

lemma conv (hf : Decent f) (hg : Decent g) :
    Decent (fun n => conv (f n) (g n)) := by
  obtain ⟨_,a,b⟩ := hf
  obtain ⟨_,c,d⟩ := hg
  refine ⟨_, a.conv c, fun n u => ?_⟩
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  exact mul_le_mul (b _ _) (d _ _) (abs_nonneg _) ((abs_nonneg _).trans (b n _))

end
end Decent

def ultraf : Ultrafilter ℕ := Ultrafilter.of atTop

def profile : Table →ₗ[ℝ] (Grade → ℝ) where
  toFun f u := rawLimit ultraf (fun n => f n u)
  map_add' f g := funext (fun u => map_add (rawLimit (ultraf : Filter ℕ))
    (fun n => f n u) (fun n => g n u))
  map_smul' a f := funext (fun u => map_smul (rawLimit (ultraf : Filter ℕ)) a (fun n => f n u))

theorem at_profile (hf : Decent f) (u : Grade) :
    Tendsto (fun n => f n u) ultraf (𝓝 (profile f u)) := by
  obtain ⟨g,_,b⟩ := hf
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc (-g u) (g u))
    (ultraf.map (fun n => f n u))
    (le_principal_iff.mpr (show ∀ᶠ n in (ultraf : Filter ℕ), f n u ∈ Set.Icc _ _ from
      Eventually.of_forall (fun n => abs_le.mp (b n u))))
  change Tendsto (fun n => f n u) ultraf (𝓝 x) at hx
  have e : profile f u = x := rawLimit_eq _ hx
  rw [e]
  exact hx

theorem mod_profile (hf : Decent f) : Moderate (profile f) := by
  obtain ⟨_,m,b⟩ := id hf
  exact m.of_abs_le (fun u =>
    le_of_tendsto ((at_profile hf u).abs) (Eventually.of_forall (fun n => b ..)))

public def weightSeq : Table →ₗ[ℝ] ℝ := weight.comp profile

namespace weightSeq
public section

theorem mono (hf : Decent f) (hg : Decent g) (h : ∀ n u, f n u ≤ g n u) :
    weightSeq f ≤ weightSeq g :=
  weight.mono (mod_profile hf) (mod_profile hg)
    (fun u => le_of_tendsto_of_tendsto' (at_profile hf u) (at_profile hg u) (h · u))

theorem nonneg (hf : Decent f) (h : ∀ n u, 0 ≤ f n u) : 0 ≤ weightSeq f := by
  rw [← map_zero weightSeq]
  exact mono .zero hf h

theorem abs_mono (hg : Decent g) (h : ∀ n u, |f n u| ≤ g n u) :
    |weightSeq f| ≤ weightSeq g :=
  weight.abs_mono (mod_profile hg)
    (fun u => le_of_tendsto_of_tendsto' (at_profile (hg.of_abs_le h) u).abs
      (at_profile hg u) (h · u))

theorem convolution (hf : Decent f) (hg : Decent g) :
    weightSeq (fun n => conv (f n) (g n)) = weightSeq f * weightSeq g := by
  have e : profile (fun n => conv (f n) (g n)) = conv (profile f) (profile g) := by
    funext u
    refine rawLimit_eq _ (f := fun n => conv (f n) (g n) u) ?_
    exact tendsto_finsetSum _ (fun i _ => (at_profile hf i.l).mul (at_profile hg i.r))
  change weight (profile _) = _
  rw [e]
  exact weight.convolution (mod_profile hf) (mod_profile hg)

private theorem eventually_eq (r : ℝ) (u : Grade) (h : ∀ᶠ n in atTop, f n u = r) :
    profile f u = r := by
  exact rawLimit_eq _ (f := fun n => f n u)
    (tendsto_const_nhds.congr' ((h.filter_mono (Ultrafilter.of_le atTop)).mono
      (fun _ e => e.symm)))

theorem vacuum (r : ℝ) (h : ∀ n, f n ∅ = r)
    (k : ∀ u, u ≠ ∅ → ∀ n, f n u = 0) : weightSeq f = r :=
  (weight.vacuum (f := profile f)
    (fun u hu => eventually_eq _ _ (.of_forall (k u hu)))).trans
      (eventually_eq _ _ (.of_forall h))

theorem pulse {J : Type} {e : J ↪ Grade} (he : weight.Pulse e)
    (r : ℝ) (h : ∀ j, ∀ᶠ n in atTop, f n (e j) = r)
    (k : ∀ u, u ∉ Set.range e → ∀ n, f n u = 0) :
    weightSeq f = r :=
  he (profile f) r (fun _ => eventually_eq _ _ (h _))
    (fun u hu => eventually_eq _ _ (.of_forall (k u hu)))

theorem add (f g : Table) :
    weightSeq (fun n u => f n u + g n u) = weightSeq f + weightSeq g :=
  map_add _ f g

theorem const_mul (r : ℝ) (f : Table) :
    weightSeq (fun n u => r * f n u) = r * weightSeq f :=
  map_smul weightSeq r f

end
end weightSeq
end OAI.NumberTheory.Langlands.Fock
