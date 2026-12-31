module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.QPVolume
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Screen

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped Slices

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : ℕ → Type}

namespace Packets

variable (P : Packets K)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- A row-independent majorant seam. -/
lemma seam_majorant (x : HS I K) :
    ∃ y ∈ P.hnull I, 0 ≤ y ∧ x ≤ y ∧ ∀ᶠ n in uf.f, ∀ i j, reps y n i = reps y n j := by
  obtain ⟨c,q,c1,h⟩ := (x.fit.weight 0).bound
  let y := HB.mk _ (RowQP.uniform (I := I) q) • HS.const I P.veil
  have k : Draw y (fun n _ => c n • P.veil) := (HB.draw_mk _ _).smul (HS.draw_const _)
  have nn (n) : 0 ≤ c n := zero_le_one.trans (c1 n)
  refine ⟨reel k, ?_, ?_, ?_, k.eventually.mono fun _ e i j => (e i).trans (e j).symm⟩
  · ultra with n i; exact P.null.smul_mem _ P.veil_mem
  · ultra with n i; exact smul_nonneg (nn n) P.veil_nonneg
  · ultra [h] with n hn i
    exact (P.le_veil _).trans
      (smul_le_smul_of_nonneg_right ((le_abs_self _).trans (hn i)) P.veil_nonneg)

end Packets

lemma HP.row_majorant (hI : QBatch I) (p : HP I K) :
    ∃ q, 0 ≤ q ∧ p ≤ q ∧ ∀ᶠ n in uf.f, ∀ i j, reps q n i = reps q n j := by
  have := hI.finite
  let := fun n => Fintype.ofFinite (I n)
  let f n := ∑ i, |reps p n i|
  have fn n : 0 ≤ f n := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h : PoleFit (I := I) (fun n _ => f n) := by
    refine .of_nonneg (Eventually.of_forall fun n _ => fn n) (.uniform ?_)
    simp only [f,map_sum]
    exact hI.sum p.fit
  refine ⟨HP.mk _ h, ?_, ?_, (HP.draw_mk _ h).eventually.mono fun _ e i j => (e i).trans (e j).symm⟩
  · ultra with n i; exact fn n
  · ultra with n i
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |reps p n i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))

namespace Packets

variable (P : Packets K) (b : ℕ → ℝ)

private lemma twist_induction (M : HD I K → Prop)
    (zero : M 0) (add : ∀ d e, M d → M e → M (d+e))
    (pole : ∀ i p, M (mark i p)) (pair : ∀ r x, M (stitch r x)) : ∀ d, M d := by
  rintro ⟨a,c⟩
  rw [show (⟨a,c⟩ : HD I K) = rect a + web c by ext <;> simp]
  apply add
  · induction a using Finsupp.induction with
    | zero => rwa [map_zero]
    | single_add i p _ _ _ ih => rw [map_add]; exact add _ _ (pole i p) ih
  · induction c using Finsupp.induction with
    | zero => rwa [map_zero]
    | single_add r x _ _ _ ih => rw [map_add]; exact add _ _ (pair r x) ih

lemma hbar_high_zero (hb : 0 ≤ b) : (P.hbar I b).High 0 := by
  refine ⟨(P.hbar I b).null_zero, fun j => ?_⟩
  simp only [Bed.w, hbar_bed, map_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero, hbed_b]
  ultra with n i; exact hb j

/-- Each twist has a nonnegative, high, row-independent majorant. -/
lemma uniform_majorant (hb : 0 ≤ b) (hI : QBatch I) (d : HD I K) :
    ∃ e ≥ d, 0 ≤ e ∧ (P.hbar I b).High e ∧
      ∀ᶠ n in uf.f, ∀ i j, reps e n i = reps e n j := by
  have z : (P.hbar I b).High 0 := P.hbar_high_zero b hb
  have ok : (P.hbar I b).OK := P.hbar_ok hb
  revert d
  apply twist_induction
  · exact ⟨0, le_rfl, le_rfl, z,
      draw_zero.eventually.mono fun _ h i j => (h i).trans (h j).symm⟩
  · rintro _ _ ⟨d,ld,nd,hd,ud⟩ ⟨e,le,ne,he,ue⟩
    refine ⟨d+e, add_le_add ld le, add_nonneg nd ne, hd.add ok ne he.1, ?_⟩
    filter_upwards [ud,ue,((draw d).add (draw e)).eventually] with n h k a i j
    rw [a i,a j,h i j,k i j]
  · intro i p
    obtain ⟨q,n,l,u⟩ := p.row_majorant hI
    have h : (0 : HD I K) ≤ mark i q := mark_nonneg.mpr n
    refine ⟨_, mark_le_mark.mpr l, h, z.up ok h ((P.hbar I b).null_mark i q), ?_⟩
    filter_upwards [u, ((draw q).mark i).eventually] with _ k a j j'
    rw [a j,a j',k j j']
  · intro r x
    obtain ⟨y,m,n,l,u⟩ := P.seam_majorant x
    have h : (0 : HD I K) ≤ stitch r y := stitch_nonneg.mpr n
    refine ⟨_, stitch_le_stitch.mpr l, h, z.up ok h (((P.hbar I b).null_stitch ..).mpr m), ?_⟩
    filter_upwards [u, ((draw y).stitch r).eventually] with _ k a j j'
    rw [a j,a j',k j j']

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
