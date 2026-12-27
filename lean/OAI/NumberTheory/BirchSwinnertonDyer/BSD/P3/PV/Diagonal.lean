module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Parity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Blocks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Paired Dyad
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound Det P4.Fold

variable {𝕜 : Type} [RCLike 𝕜]
variable {R : ℤ → Ban 𝕜 S} (p : ∀ j, R j ⟶ R j) (X : Pair (Ban 𝕜 S) (ZMod 2))

def burden := ∑' j, (D (p j)).abs

def imprint := ∑' j, (-1)^(j+1) * (D (p j)).toReal

/-- Folded pivot diagram, up to isomorphism. -/
def AcrossParity := ∀ i, ∃ e : X.R i ≅ parity R i, ∀ j : Slice i,
  X.blocks.p i ≫ e.hom ≫ Ban.bπ _ j = e.hom ≫ Ban.bπ _ j ≫ p j

structure Diagonal : Prop where
  across : AcrossParity p X
  nuclear (i : ZMod 2) : Pivot (X.blocks.p i)

lemma parity_sum (y : ℤ → ℝ≥0∞) :
    ∑' j, y j = ∑ i : ZMod 2, ∑' j : Slice i, y j := by
  rw [← (Equiv.sigmaFiberEquiv (fun j : ℤ => (j : ZMod 2))).tsum_eq, ENNReal.tsum_sigma',
    tsum_fintype]
  rfl

variable {p X}

lemma AcrossParity.product (h : AcrossParity p X) (i : ZMod 2) :
    ∃ F : parity R i ⟶ parity R i,
      (∀ j : Slice i, F ≫ Ban.bπ _ j = Ban.bπ _ j ≫ p j) ∧
      (Pivot (X.blocks.p i) ↔ Pivot F) ∧
      (Pivot F → D F = D (X.blocks.p i)) := by
  obtain ⟨e,he⟩ := h i
  refine ⟨e.inv ≫ X.blocks.p i ≫ e.hom,fun j => ?_,⟨fun v => v.conjugate _,fun v => ?_⟩,
    fun v => ?_⟩
  · rw [Category.assoc,Category.assoc,he,Iso.inv_hom_id_assoc]
  · simpa using v.conjugate e.symm
  · simpa using (D_conjugate v e.symm).symm

def CoJoint (p : ∀ j, R j ⟶ R j) := ∃ q : Growth, ∀ s : ℝ, 0 ≤ s →
  ∑' j, ocost (p j - 𝟙 _) (-s) ≤ ENNReal.ofReal (q s)

lemma AcrossParity.diagonal (h : AcrossParity p X) (g : CoJoint p) :
    Diagonal p X := by
  obtain ⟨q,hq⟩ := g
  refine ⟨h,fun i => ?_⟩
  obtain ⟨F,he,hp,-⟩ := h.product i
  refine hp.mpr ((pivot_bpi_iff (f := fun j : Slice i => p j) he).mpr ⟨q,fun s hs =>
    le_trans ?_ (hq s hs)⟩)
  rw [parity_sum (fun j => ocost (p j - 𝟙 _) (-s))]
  exact Finset.single_le_sum (f := fun i => ∑' j : Slice i, ocost (p j - 𝟙 _) (-s))
    (fun _ _ => zero_le) (Finset.mem_univ i)

namespace Diagonal

variable (h : Diagonal p X)
include h

lemma product (i : ZMod 2) :
    ∃ F : parity R i ⟶ parity R i,
      (∀ j : Slice i, F ≫ Ban.bπ _ j = Ban.bπ _ j ≫ p j) ∧
      Pivot F ∧ D F = D (X.blocks.p i) := by
  obtain ⟨F,he,hp,hl⟩ := h.across.product i
  have hp := hp.mp (h.nuclear i)
  exact ⟨F,he,hp,hl hp⟩

lemma pivot (j : ℤ) : Pivot (p j) := by
  obtain ⟨_,he,hp,-⟩ := h.product j
  exact hp.bpi_block (f := fun k : Slice j => p k) he ⟨j,rfl⟩

lemma logs (i : ZMod 2) :
    HasSum (fun j : Slice i => D (p j)) (D (X.blocks.p i)) := by
  obtain ⟨_,he,hp,hl⟩ := h.product i
  rw [← hl]
  exact hasSum_D_bpi he hp

lemma joint : CoJoint p := by
  have per (i : ZMod 2) : ∃ q : Growth, ∀ s : ℝ, 0 ≤ s →
      ∑' j : Slice i, ocost (p j - 𝟙 _) (-s) ≤ ENNReal.ofReal (q s) := by
    obtain ⟨_,he,hp,-⟩ := h.product i
    exact (pivot_bpi_iff he).mp hp
  choose q hq using per
  refine ⟨q 0 + q 1, fun s hs => ?_⟩
  rw [parity_sum,show Finset.univ = ({0,1} : Finset (ZMod 2)) by decide]
  simpa [ENNReal.ofReal_add (Growth.nonneg ..) (Growth.nonneg ..)] using
    add_le_add (hq 0 s hs) (hq 1 s hs)

lemma positive : ∑' j, (D (p j)).toENNReal < ∞ := by
  obtain ⟨q,hq⟩ := h.joint
  refine (tsum_D_pos_le h.pivot (M := ENNReal.ofReal (smooth q 0))
    (fun s hs => (hq s hs).trans ?_)).trans_lt (by finiteness)
  rw [← ENNReal.ofReal_mul (by positivity)]
  simpa using ENNReal.ofReal_le_ofReal (smooth_spec q le_rfl hs)

end Diagonal

private lemma identity (x : EReal) (hx : x ≠ ⊤) :
    x = (x.toENNReal : EReal) + x.toENNReal + -↑x.abs := by
  induction x with
  | top => exact (hx rfl).elim
  | bot => simp
  | coe x =>
    simp
    norm_cast
    rw [abs_eq_max_neg]
    grind

private lemma fin_test {ι : Type} (u : ι → EReal) (hu : ∀ j, u j ≠ ⊤)
    {x : EReal} (hs : HasSum u x) (hp : ∑' j, (u j).toENNReal < ∞) :
    x ≠ ⊥ ↔ ∑' j, (u j).abs < ∞ := by
  have fin (s : Finset ι) :
      ∑ j ∈ s, u j = (↑(∑ j ∈ s, (u j).toENNReal) : EReal) +
        ↑(∑ j ∈ s, (u j).toENNReal) + -↑(∑ j ∈ s, (u j).abs) := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert j s h ih =>
      rw [Finset.sum_insert h,Finset.sum_insert h,Finset.sum_insert h,
        EReal.coe_ennreal_add,EReal.coe_ennreal_add,ih,EReal.neg_add]
      · nth_rw 1 [identity _ (hu j)]
        rw [show ∀ a b : EReal, a - b = a + -b from fun _ _ => rfl]
        ac_rfl
      · simp
      · simp
  let p := ∑' j, (u j).toENNReal
  have hp2 : p+p ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hp,hp⟩).ne
  have hx : x = (↑(p+p) : EReal) + -↑(∑' j, (u j).abs) := by
    have ht := ENNReal.summable (f := fun j => (u j).toENNReal) |>.hasSum
    have hp' := EReal.tendsto_coe_ennreal.mpr (Tendsto.add ht ht)
    have hn := EReal.tendsto_coe_ennreal.mpr (ENNReal.summable (f := fun j => (u j).abs)).hasSum
    refine tendsto_nhds_unique hs (Tendsto.congr ?_ (Tendsto.comp
      (EReal.continuousAt_add (p := (↑(p+p),-↑(∑' j, (u j).abs))) ?_ ?_).tendsto (hp'.prodMk_nhds hn.neg)))
    · simp [fin]
    · simp [-EReal.coe_ennreal_add,hp2]
    · simp
  rw [hx]
  simp [lt_top_iff_ne_top]

namespace Diagonal
variable (h : Diagonal p X)
include h

theorem regular_iff :
    (∀ i, IsIso (X.blocks.p i)) ↔ burden p < ∞ := by
  have hp := h.positive
  rw [parity_sum, ENNReal.sum_lt_top] at hp
  rw [burden,parity_sum, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, true_implies, ← D_ne_bot_iff]
  exact forall_congr' fun i =>
    fin_test (fun j : Slice i => D (p j)) (fun _ => D_ne_top _) (h.logs i)
      (hp i (Finset.mem_univ _))

theorem formula (hr : burden p < ∞) :
    imprint p = (D (X.blocks.p 1)).toReal - (D (X.blocks.p 0)).toReal := by
  have hs : Summable (fun j => (D (p j)).toReal) := Summable.of_norm
    (tsum_enorm_ne_top_iff_summable_norm.mp (ne_top_of_le_ne_top hr.ne
      (ENNReal.tsum_le_tsum fun _ => Jensen.enorm_toReal_le _)))
  have fin (j : ℤ) : D (p j) ≠ ⊥ := by
    have v : (D (p j)).abs ≤ burden p :=
      ENNReal.le_tsum (f := fun i => (D (p i)).abs) j
    intro e
    exact hr.not_ge (by simpa [e] using v)
  have log (i : ZMod 2) :
      D (X.blocks.p i) = ↑(∑' j : Slice i, (D (p j)).toReal) := by
    obtain ⟨_,he,hp,hl⟩ := h.product i
    rw [← hl]
    exact D_bpi he hp (fun j => fin _) (hs.subtype _)
  rw [log 0, log 1, EReal.toReal_coe,EReal.toReal_coe]
  unfold Slice
  rw [show (fun n : ℤ ↦ (n : ZMod 2) = 1) = Odd from funext fun _ ↦
        propext ZMod.intCast_eq_one_iff_odd,
      show (fun n : ℤ ↦ (n : ZMod 2) = 0) = Even from funext fun _ ↦
        propext ZMod.intCast_eq_zero_iff_even]
  exact Jensen.mix_eq_sub hs

theorem torsion (hr : burden p < ∞) (hw : TrimPair X) :
    imprint p = τ X := by
  rw [h.formula hr,τ_pivot_D_trim _ hw h.nuclear (h.regular_iff.mpr hr)]

lemma contractible (hr : burden p < ∞) (s : Sums X.R) :
    Nonempty (Homotopy (𝟙 (X.complex' s)) 0) := by
  have := h.regular_iff.mpr hr
  exact ⟨X.contraction s⟩

end Diagonal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
