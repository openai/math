module

public import OAI.NumberTheory.Langlands.Cyc.Contact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Approx
import OAI.NumberTheory.Langlands.Cyc.Eroot

/-!
# Polynomial regularity on a disk

Using the roots system at shifted points, convenient for retrieving
on-disk split primitives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cyc

open Filter Topology ArithmeticShtukas Gauss

variable {p : ℕ} [Fact p.Prime] {Z : Type*}

local notation "A" => AinfC p
local notation "ι" => algebraMap A (FrameC p)

lemma match_of_sub {u v : A} {d : ℝ} {m : ℕ}
    (h : u - v ∈ ideal p d ⊔ Ideal.span {(p : A) ^ m}) :
    Match d m (ι u) v := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hy
  refine ⟨a, ?_⟩
  have hc : (Fr.ideal p d).comap ι = ideal p d := Witt.Frame.comap_ideal _
  rwa [← map_sub, sub_add_eq_sub_sub, ← hxy, add_sub_cancel_right,
    ← Ideal.mem_comap, hc]

lemma Disk.eventually_match {z : K p} (h : Disk z) (n : ℕ) (d : ℝ) (m : ℕ) :
    ∀ᶠ y in 𝓝 z,
      Match d m (ι (E (Cyc.step (-(n : ℤ)) y))) (E (Cyc.step (-(n : ℤ)) z)) := by
  filter_upwards [eventually_Eroot h n d m,
    continuous_norm.continuousAt.eventually (gt_mem_nhds h.norm_lt)] with y h' hy
  rw [(show Disk y from hy).E_step, h.E_step]
  exact match_of_sub h'

variable {x : Z → K p}

/-- Roots system on an arbitrary disk family. -/
abbrev roots (x : Z → K p) (n : ℕ) (z : Z) : A :=
  E (step (-(n : ℤ)) (x z))

lemma roots_spec (h : ∀ z, Disk (x z)) : Root (roots x) where
  pow n z := by
    rw [roots, roots, (h z).E_step, (h z).E_step]
    exact Eroot_pow ..
  frob n z := by
    rw [roots, roots, (h z).E_step, (h z).E_step]
    exact Eroot_frob ..

lemma regular_B {r : ℝ} (hr : r < 1) (hx : ∀ z, ‖x z‖ ≤ r) :
    Gauss.Regular (roots x) (fun z => ι (B (x z))) := by
  refine fun d => ⟨0, fun m => ?_⟩
  obtain ⟨P, hP⟩ := approx_B (p := p) r hr d m
  refine ⟨m, P, fun z => ?_⟩
  have hz : Disk (x z) := (hx z).trans_lt hr
  rw [pow_zero, one_mul, roots, hz.E_step]
  exact match_of_sub (hP _ (hx z))

lemma regular_teich_sub (h : ∀ z, Disk (x z)) (a : O p) :
    Gauss.Regular (roots x)
      (fun z => ι (WittVector.teichmuller p (clip (x z) - a))) := by
  refine fun d => ⟨0, fun m => ?_⟩
  obtain ⟨P, hP⟩ := approx_teich_sub a m
  refine ⟨m, P, fun z => ?_⟩
  rw [pow_zero, one_mul, roots, (h z).E_step]
  exact match_of_sub (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr (hP _)))

end OAI.NumberTheory.Langlands.Cyc
