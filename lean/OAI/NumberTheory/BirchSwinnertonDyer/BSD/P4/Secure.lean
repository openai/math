module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Span
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Law
import OAI.NumberTheory.BirchSwinnertonDyer.Sandwich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small

/-!
# Summability bookkeeping

* Tracing stabilization through power isogenies.
* Propagating Steel (stabilization with vanishing rational tail),
  Grade, across comparisons.
* Recovering admissibility in the truncated comparison from
  the rational bound and reduction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Probe P3.Vol Filter Parity
open scoped ENNReal

variable {B : Probe.{0}} {p : ℕ}

local notation "Q" => Frac.functor (some p)
local notation "𝒬" => CategoryTheory.Functor.obj Q
local notation:max "H" X:max => (fun i => homology X i)

namespace Strict

/-- A preliminary bound toward grading. -/
structure Steel (p : ℕ) (X : ℤ → B.RAb) : Prop where
  moored : ∀ i, Moored p (X i)
  tail : ∀ᶠ i in cofinite, IsZero (Frac.obj (some p) (X i))

variable {X Y : ℤ → B.RAb}

lemma Steel.grade (h : Grade p X) : Steel p X :=
  ⟨fun i => (h.braced i).moored, h.tail⟩

lemma steel_iff {f : ∀ i, X i ⟶ Y i} (h : ∀ i, PowerIso p (f i)) :
    Steel p X ↔ Steel p Y := by
  have := fun i => (h i).rational
  constructor
  · intro hx
    refine ⟨fun i => ?_, hx.tail.mono fun i z => z.of_epi ((Q).map (f i))⟩
    obtain ⟨n, w, -, e⟩ := h i
    exact (hx.moored i).retract _ _ e
  · intro hy
    refine ⟨fun i => ?_, hy.tail.mono fun i z => z.of_mono ((Q).map (f i))⟩
    obtain ⟨n, w, e, -⟩ := h i
    exact (hy.moored i).retract _ _ e

end Strict

namespace Parity
variable {X Y : ℤ → B.RAb}

private def debt (p : ℕ) (A : B.RAb) : ℝ≥0∞ :=
  (kernel (Frac.ι (some p) A)).entropy

private lemma debt_eq {A : B.RAb} (h : IsZero (𝒬 A)) :
    debt p A = A.entropy :=
  have := kernel.ι_of_zero ((IsZero.eq_of_tgt h) (Frac.ι (some p) A) 0)
  RAb.entropy_iso (asIso (kernel.ι _))

variable [B.Saturated]

private lemma spotted (b : ∀ i, Braced p (X i)) (w : ℤ → ℝ≥0∞)
    (hw : ∑' i, w i ≠ ⊤)
    (h : ∀ᶠ i in cofinite, IsZero (𝒬 (X i)) ∧ (X i).entropy = w i) :
    Grade p X := by
  refine ⟨b, h.mono (fun _ hi => hi.1), ?_⟩
  change ∑' i, debt p (X i) ≠ ⊤
  have e : ∀ᶠ i in cofinite, debt p (X i) = w i :=
    h.mono (fun i hi => (debt_eq hi.1).trans hi.2)
  let s := (mem_cofinite.mp e).toFinset
  rw [← ENNReal.sum_add_tsum_compl s, ENNReal.add_ne_top, ENNReal.sum_ne_top]
  refine ⟨fun i _ => (b i).adm.finite_kernel_ι, ?_⟩
  rw [tsum_congr (show ∀ i : ↥((s : Set ℤ)ᶜ), debt p (X i) = w i from
    fun i => by simpa [s] using i.prop)]
  exact ne_top_of_le_ne_top hw (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)

lemma Grade.bounded (b : ∀ i, Braced p (X i))
    (h : ∀ᶠ i in cofinite, IsZero (X i)) :
    Grade p X :=
  spotted b (fun _ => 0) (by simp)
    (h.mono fun _ hi => ⟨(Q).map_isZero hi, RAb.entropy_eq_zero.mpr hi⟩)

lemma Grade.of_tail (hx : Grade p X) (b : ∀ i, Braced p (Y i))
    (h : ∀ᶠ i in cofinite, Nonempty (X i ≅ Y i)) :
    Grade p Y := by
  apply spotted b (fun i => debt p (X i)) hx.summable
  filter_upwards [h, hx.tail] with i hi hz
  obtain ⟨e⟩ := hi
  exact ⟨hz.of_iso ((Q).mapIso e.symm), ((debt_eq hz).trans (RAb.entropy_iso e)).symm⟩

lemma Grade.iso (hx : Grade p X) (e : ∀ i, X i ≅ Y i) :
    Grade p Y :=
  hx.of_tail (fun i => (hx.braced i).iso (e i)) (Eventually.of_forall fun i => ⟨e i⟩)


end Parity

namespace Strict.Socket

variable [B.Saturated]

/-! The reduction property in a triangle. -/

omit [B.Saturated] in
private lemma thin {X Y Z : B.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : ExactPair f g) (hx : LCFinite X) (hz : LCFinite Z) : LCFinite Y :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx, hz⟩) (elen_le_of_exact e.exact)

private lemma small_mod {X : CochainComplex B.RAb ℤ}
    (b : ∀ i, Braced p (H X i)) (i : ℤ) :
    LCFinite (H (mappingCone (p • 𝟙 X)) i) := by
  have c j : Comparable ((Q).map (homologyMap (p • 𝟙 X) j)) := by
    refine ⟨(b j).adm, (b j).adm, PowerIso.rational ?_⟩
    change PowerIso p ((homologyFunctor _ _ j).map _)
    exact PowerIso.map _ ⟨1, 𝟙 _, by simp, by simp⟩
  let l := mappingCone.les (p • 𝟙 X)
  exact (one_step (l.exact₂ i) (l.exact₃ i) (l.exact₁ i) (c _) (c _)).1


private lemma braced_middle {X Y Z : CochainComplex B.RAb ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (e : IsSES f g) (hx : ∀ i, Braced p (H X i)) (hz : ∀ i, Braced p (H Z i)) (i : ℤ)
    (m : Moored p (H Y i)) (h : Adic.Complete p (H Y i)) :
    Braced p (H Y i) := by
  have ses := ses_cones (p • 𝟙 X) (p • 𝟙 Y) (p • 𝟙 Z) (by simp) (by simp) e e
  have b := thin (ses.exact₂ i) (small_mod hx i) (small_mod hz i)
  refine ⟨PCompact.of_red h ?_, m⟩
  have ex := (mappingCone.les (p • 𝟙 Y)).exact₂ i
  change ExactPair ((homologyFunctor _ _ i).map _) _ at ex
  rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] at ex
  have : Mono (cokernel.desc _ _ ex.zero) :=
    (ShortComplex.exact_iff_mono_cokernel_desc _).mp ex.exact
  exact @LCFinite.of_mono _ _ _ b _ this

/-- Grading of the filling once the global complex is graded. -/
lemma filling (S : Socket B.RAb)
    (hc : ∀ᶠ i in cofinite, IsZero (H S.C i))
    (hk : Grade p (H S.K)) (hf : ∀ i, Braced p (H S.F i)) :
    Grade p (H S.F) := by
  apply hk.of_tail hf
  filter_upwards [hc, (AddGroup.addRight_bijective (1 : ℤ)).injective.tendsto_cofinite.eventually hc]
    with i h₁ h₂
  have := S.ses.les.isIso_g i h₁ h₂
  exact ⟨asIso (homologyMap S.kf i)⟩

namespace Span
variable {S : Socket B.RAb} {N : B.RAb} {n : N ⟶ H S.P 1} {g : H S.F 1 ⟶ N}
  (h : S.Span p n g) [Mono n]
include h

omit [B.Saturated] in
lemma steel (hs : Grade p (H (S.sat n).K)) : Steel p (H S.K) :=
  (steel_iff h.leftK).mp ((steel_iff h.rightK).mpr (.grade hs))

variable [Mono g]

private lemma complete (hk : Grade p (H S.K)) (hs : Grade p (H (S.sat n).K)) (i : ℤ) :
    Adic.Complete p (H S.trunc.K i) := by
  rcases le_or_gt i 2 with hi | hi
  · have := S.leftCone.les.mono_f i ((S.F.truncGE 2).isZero_of_isGE 2 _)
    obtain ⟨m, w, -, e⟩ := h.leftK i
    exact (hk.braced i).pc.complete.of_sandwich_map _ _ _ e
  · have := h.rightCone.les.mono_f i
      (exactAt_single_obj _ _ _ _ (by omega)).isZero_homology
    obtain ⟨m, w, -, e⟩ := h.rightK i
    exact (hs.braced i).pc.complete.of_sandwich_map _ _ _ e


omit [Mono g] [Mono n] [B.Saturated] in
lemma bounded (hc : ∀ᶠ i in cofinite, IsZero (H S.C i)) :
    ∀ᶠ i in cofinite, IsZero (H S.trunc.K i) := by
  filter_upwards [hc, eventually_cofinite_ne 1] with i hc hi
  exact (S.trunc.ses.exact₂ i).isZero_iff.mpr
    ⟨hc.eq_of_src .., (h.outside_trunc i hi).eq_of_tgt ..⟩


omit h [Mono n] [Mono g] in
private lemma zero {X : B.RAb} (z : IsZero X) : Braced p X :=
  ⟨⟨Adic.complete_of_killed 0 (z.eq_of_src ..),
    fun _ => (LCFinite.of_isZero z).of_epi (Adic.mk _ _)⟩,
    Moored.of_killed (n := 0) (z.eq_of_src ..)⟩

lemma grade_trunc (c : Grade p (H S.C)) (hc : ∀ᶠ i in cofinite, IsZero (H S.C i))
    (hk : Grade p (H S.K)) (hs : Grade p (H (S.sat n).K)) (hf : Grade p (H S.F)) :
    Grade p (H S.trunc.K) := by
  have b := (steel_iff h.rightK).mpr (.grade hs)
  refine Grade.bounded (fun i => braced_middle S.trunc.ses c.braced ?_ i
    (b.moored i) (h.complete hk hs i)) (h.bounded hc)
  intro i
  obtain rfl | hi := eq_or_ne i 1
  · exact (hf.braced 1).iso (asIso (homologyMap S.left.F 1)).symm
  · exact zero (h.outside_trunc i hi)

end Span
end Strict.Socket
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
