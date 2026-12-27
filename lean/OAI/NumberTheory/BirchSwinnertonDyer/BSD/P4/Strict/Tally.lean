module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.NoEscape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# Evaluating ν

Peel off degree one in the parity total definition of ν.
In particular we get an explicit three-term formula in amplitude 1–3.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict

open _root_.CategoryTheory CategoryTheory Limits SharedCat Parity P3.Vol Probe

section
variable {B : Probe} {X Y : ℤ → B.RAb}

/-- Removing just degree one. -/
structure Peel (X Y : ℤ → B.RAb) where
  map : ∀ i, X i ⟶ Y i
  iso (i : ℤ) (hi : i ≠ 1) : IsIso (map i)
  one : IsZero (Y 1)

namespace Peel

variable (d : Peel X Y) [B.Saturated]

private lemma epi (i : ZMod 2) : Epi (tot.map d.map i) := by
  apply tot.epi_map
  intro n
  obtain rfl | h := eq_or_ne n 1
  · exact d.one.epi _
  · have := d.iso n h; infer_instance

omit [B.Saturated] in
private lemma away {i : ZMod 2} {Z : B.RAb} (x : Z ⟶ tot X i) (hx : x ≫ tot.map d.map i = 0)
    (n : ℤ) (hn : (n : ZMod 2) = i) (hne : n ≠ 1) :
    x ≫ tot.π X n hn = 0 := by
  have := d.iso n hne
  rw [← cancel_mono (d.map n), Category.assoc, ← tot.map_π, ← Category.assoc,
    hx, zero_comp, zero_comp]

lemma even : IsIso (tot.map d.map 0) := by
  have : Mono (tot.map d.map 0) :=
    Preadditive.mono_of_cancel_zero _ fun x hx => tot.ext fun n hn =>
      (d.away x hx n hn (by rintro rfl; contradiction)).trans (zero_comp ..).symm
  have := d.epi 0
  exact isIso_of_mono_of_epi _

lemma ses : IsSES (tot.ι X 1 (by simp)) (tot.map d.map 1) := by
  let f := tot.map d.map 1
  refine ⟨⟨?_, ?_⟩, mono_of_mono_fac (tot.ι_π ..), d.epi _⟩
  · rw [tot.ι_map, d.one.eq_of_tgt (d.map 1) 0, zero_comp]
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  have eq : kernel.ι f = (kernel.ι f ≫ tot.π X 1 (by simp)) ≫ tot.ι X 1 (by simp) := by
    refine tot.ext fun n hn => ?_
    rw [Category.assoc]
    obtain rfl | h := eq_or_ne n 1
    · rw [tot.ι_π, Category.comp_id]
    · rw [d.away _ (kernel.condition f) n hn h, tot.ι_π_ne _ h.symm, comp_zero]
  change kernel.ι f ≫ cokernel.π (tot.ι X (i := 1) 1 (by simp)) = 0
  rw [eq, Category.assoc, cokernel.condition, comp_zero]

end Peel

variable [B.Saturated] {p : ℕ} {W : B.RAb}

local notation "Q" => Frac.functor (some p)

/-- Index in terms of any identification of the cokernel (mono case). -/
lemma index_ses {U V Z : B.RAb} {f : U ⟶ V} {g : V ⟶ Z}
    (e : IsSES f g) (hf : Comparable ((Q).map f)) :
    index ((Q).map f) = Z.entropy.toReal := by
  have := e.mono
  let j : cokernel f ≅ Z := (cokernelIsCokernel f).coconePointUniqueUpToIso e.isCokernel
  rw [index_map hf, RAb.entropy_iso j,
    RAb.entropy_eq_zero.mpr (isZero_kernel_of_mono f), ENNReal.toReal_zero, sub_zero]

end

variable {B : Probe.{0}} {X Y : ℤ → B.RAb} [B.Saturated] {p : ℕ} {W : B.RAb}

local notation "Q" => Frac.functor (some p)

@[expose] def alt (X : ℤ → B.RAb) : ℝ :=
  (tot X 0).entropy.toReal - (tot X 1).entropy.toReal

lemma Peel.bill (d : Peel X Y) (hw : Adm p W)
    {b : (Q).obj W ⟶ (Q).obj (X 1)} (h : Based X b) :
    nu X b = index b - alt Y := by
  have h₁ := h.sums.member 1
  have hc : Comparable ((Q).map (tot.ι X 1 (i := 1) (by simp))) :=
    ⟨h₁, h.sums 1, h.isIso_ι⟩
  have := d.even
  rw [nu, Parity.odd, index_comp (show Comparable b from ⟨hw, h₁, h.isIso⟩) hc, index_ses d.ses hc,
    RAb.entropy_iso (asIso (tot.map d.map 0)), alt]
  abel

open scoped ZeroObject

private def erase (X : ℤ → B.RAb) (i : ℤ) := if i = 1 then 0 else X i

private def trim (X : ℤ → B.RAb) : Peel X (erase X) where
  map i := if h : i = 1 then 0 else eqToHom (by simp [erase, h])
  iso i hi := by rw [_root_.dite_eq_right hi]; infer_instance
  one := by simpa [erase] using isZero_zero B.RAb

section
variable (hs : ∀ i, i < 1 ∨ 3 < i → IsZero (X i))
include hs

private def factor123 (k : ℤ) (j : ZMod 2) (hk : k = 2 ∨ k = 3)
    (e : (k : ZMod 2) = j) : tot (erase X) j ≅ X k := by
  have := tot.isIso_π (X := erase X) k e fun i hi h => by
    obtain rfl | h₁ := eq_or_ne i 1
    · exact (trim X).one
    rw [erase, _root_.ite_eq_right h₁]
    apply hs
    by_contra hn
    subst j
    rcases hk with rfl | rfl
    · obtain rfl : i = 3 := by omega
      contradiction
    · obtain rfl : i = 2 := by omega
      contradiction
  rw [← show erase X k = X k by rw [erase, _root_.ite_eq_right (by omega)]]
  exact asIso (tot.π (erase X) k e)

variable {b : (Frac.functor (some p)).obj W ⟶ (Frac.functor (some p)).obj (X 1)}

lemma nu123 (hw : Adm p W) (hb : Based X b) :
    nu X b = index b - (X 2).entropy.toReal + (X 3).entropy.toReal := by
  rw [(trim X).bill hw hb, alt,
    RAb.entropy_iso (factor123 hs 2 0 (.inl rfl) (by decide)),
    RAb.entropy_iso (factor123 hs 3 1 (.inr rfl) (by decide))]
  abel

end

local notation "q" => CategoryTheory.Functor.map Q

/-- Total comparison when the source has finite rational support. -/
lemma comparable_total {f : ∀ n, X n ⟶ Y n}
    (s : Finset ℤ) (hs : ∀ n ∉ s, IsZero ((Q).obj (X n)))
    (hx : Sums p X) (hy : Sums p Y)
    (hf : ∀ n, IsIso (q (f n))) (i : ZMod 2) :
    Comparable (q (tot.map f i)) := by
  let g (n : ℤ) : (Q).obj (tot Y i) ⟶ (Q).obj (tot X i) :=
    if e : (n : ZMod 2) = i then
      q (tot.π Y n e) ≫ inv (q (f n)) ≫ q (tot.ι X n e)
    else 0
  have h (n : ℤ) (e : (n : ZMod 2) = i) :
      (∑ m ∈ s, g m) ≫ q (tot.π X n e) = q (tot.π Y n e) ≫ inv (q (f n)) := by
    by_cases hn : n ∈ s
    · rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem n hn]
      · simp [g, e, ← Functor.map_comp]
      · intro m _ hne
        dsimp only [g]
        split
        · simp [← Functor.map_comp, tot.ι_π_ne _ hne]
        · simp
    · exact (hs n hn).eq_of_tgt ..
  refine ⟨hx i, hy i, ∑ m ∈ s, g m, ?_, ?_⟩
  · refine hx.ext fun n e => ?_
    rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp, tot.map_π,
      Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · refine hy.ext fun n e => ?_
    rw [Category.assoc, ← Functor.map_comp, tot.map_π, Functor.map_comp,
      ← Category.assoc, h, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
