module

public import OAI.NumberTheory.Langlands.Subtotal
public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.Cyc.Patch

/-!
# Cyclotomic levels at a donor
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Donor

open ArithmeticGeometry

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable (d : Donor K)

def chi : K →ₜ* ℤ_[d.p]ˣ := (Langlands.cyclo ℚ d.p).comp (GalCompact.gal K)

def chip (n : ℕ) : K →* (ZMod ((d.p:ℕ)^n))ˣ :=
  (Cyc.trunc d.p n).comp d.chi.toMonoidHom

def good : Subgroup K :=
  (Subgroup.normalClosure {x | (1,x) ∈ d.ω.stab}).topologicalClosure

instance : d.good.Normal := Subgroup.is_normal_topologicalClosure _

instance good_closed : IsClosed (d.good : Set K) := isClosed_closure

lemma mem_good {x : K} (hx : (1,x) ∈ d.ω.stab) : x ∈ d.good :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hx)

lemma good_le {H : Subgroup K} [H.Normal] (hc : IsClosed (H : Set K))
    (h : ∀ x, (1,x) ∈ d.ω.stab → x ∈ H) : d.good ≤ H :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal h) hc

lemma good_le_subtotal {S : Finset Nat.Primes} (hp : d.p ∉ S) :
    d.good ≤ subtotal K S :=
  d.good_le subtotal_closed (fun _ => mem_subtotal hp d.ω)

def joined : Subgroup K := d.good ⊓ d.chi.toMonoidHom.ker

def rung (n : ℕ) : Subgroup K := d.good ⊓ (d.chip n).ker

instance : d.joined.Normal := by unfold joined; infer_instance

instance (n) : (d.rung n).Normal := by unfold rung; infer_instance

instance joined_closed : IsClosed (d.joined : Set K) :=
  d.good_closed.inter (isClosed_eq d.chi.continuous continuous_const)

instance rung_closed (n) : IsClosed (d.rung n : Set K) := by
  have hc : IsClosed {a : ℤ_[d.p] | PadicInt.toZModPow n a = 1} := by
    conv =>
      arg 1
      arg 1
      ext a
      rw [← map_one (PadicInt.toZModPow n (p := d.p)), ← sub_eq_zero,
        ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have h : ((d.chip n).ker : Set K) =
      (Units.val ∘ d.chi) ⁻¹' {a : ℤ_[d.p] | PadicInt.toZModPow n a = 1} := by
    ext
    exact Units.ext_iff
  refine d.good_closed.inter ?_
  change IsClosed ((d.chip n).ker : Set K)
  rw [h]
  exact hc.preimage (Units.continuous_val.comp d.chi.continuous)

@[simp] lemma rung_zero : d.rung 0 = d.good := by
  have : Subsingleton (ZMod ((d.p:ℕ)^0)) := by rw [pow_zero]; infer_instance
  exact inf_eq_left.mpr (fun _ _ => Units.ext (Subsingleton.elim _ _))

lemma rung_good (n) : d.rung n ≤ d.good := inf_le_left

lemma rung_anti : Antitone d.rung := by
  intro m n h x hx
  refine ⟨hx.1, ?_⟩
  change Cyc.trunc d.p m (d.chi x) = 1
  rw [← map_one (Cyc.trunc d.p m)]
  exact Cyc.trunc_mono (by rw [map_one]; exact hx.2) h

lemma joined_good : d.joined ≤ d.good := inf_le_left

lemma joined_rung (n) : d.joined ≤ d.rung n :=
  fun _ hx => ⟨hx.1, (congrArg (Cyc.trunc d.p n) hx.2).trans (map_one _)⟩

lemma joined_eq : d.joined = ⨅ n, d.rung n := by
  refine le_antisymm (le_iInf d.joined_rung) ?_
  intro x hx
  rw [Subgroup.mem_iInf] at hx
  refine ⟨(hx 0).1, Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)⟩
  change PadicInt.toZModPow n (d.chi x).val = PadicInt.toZModPow n 1
  rw [map_one]
  exact congrArg Units.val (hx n).2

end OAI.NumberTheory.Langlands.Donor
