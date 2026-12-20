module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type*} (W : Coh) {A : W.C.Ob} {X Y K : W.C.Cut}

/-- Sum of image gaps ≤ original gap, more precisely we can also subtract off
a cut K inside X whose images are already contained.

Here the arrows `f i` are assumed pairwise coprime, in the sense of the
`crt` hypothesis. To ensure the monotonicity of the charge on [K, X], we ask
that the interval have rank zero.
-/
theorem sum_gap_map_le (s : Finset ι) (f : ι → W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hX : X ≤ A.full) (hK : K ≤ X)
    (he : W.η.cut K = W.η.cut X)
    (hmap : ∀ i ∈ s, (f i).map K ≤ (f i).map Y) :
    ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y)
      ≤ W.charge X - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (W.charge_le hK hX he)
  | @insert i s hi ih =>
    let X' := X ⊓ (f i).comap ((f i).map Y)
    have hi₁ := Finset.mem_insert_self i s
    have hIX : X ≤ (f i).src.full := (hf i hi₁).symm ▸ hX
    have hK' : K ≤ X' := le_inf hK
      ((Arr.map_le_iff_le_comap (hK.trans hIX)).mp (hmap i hi₁))
    have h' : X' ≤ X := inf_le_left
    have he' : W.η.cut K = W.η.cut X' :=
      le_antisymm (W.η.cut_mono hK') ((W.η.cut_mono h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (f j).map X = (f j).map X' := by
      refine le_antisymm ?_ ((f j).map_mono h')
      have hj₁ : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : X ⊓ (f i).ker ≤ X' := inf_le_inf_left _ ((f i).ker_le_comap _)
      rw [← crt i hi₁ j hj₁ (by rintro rfl; exact hi hj) X hX, Arr.map_sup]
      exact sup_le ((f j).map_mono hker)
        (((f j).map_mono inf_le_right).trans (by rw [Arr.map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (h'.trans hX) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, W.charge.gap_map (f i) hIX]
    change W.charge X - W.charge X' + _ ≤ _
    rw [← sub_add_sub_cancel (W.charge X) (W.charge X') (W.charge K)]
    refine add_le_add le_rfl (le_trans ?_ hsum)
    exact le_of_eq (Finset.sum_congr rfl (fun j hj => by rw [hsame j hj]))

/-- Suppose additionally `g` has kernel of full generic rank, contained in every
kernel here, and image charge the sum of image charges. Then `g` has the *exact*
gap, not merely an upper bound.
-/
theorem gap_map_eq_sum (s : Finset ι) (f : ι → W.C.Arr) (g : W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    (hg : g.src = A)
    (hker : ∀ i ∈ s, g.ker ≤ (f i).ker)
    (hfull : W.η.cut g.ker = (W.η.ob A).full)
    (htotal : W.charge g.im = ∑ i ∈ s, W.charge (f i).im)
    (hX : X ≤ A.full) (hY : Y ≤ A.full) :
    W.charge.gap (g.map X) (g.map Y) =
      ∑ i ∈ s, W.charge.gap ((f i).map X) ((f i).map Y) := by
  let q (U : W.C.Cut) := W.charge (g.map U)
  let p (U : W.C.Cut) := ∑ i ∈ s, W.charge ((f i).map U)
  have hle (U V : W.C.Cut) (hle : V ≤ U) (hu : U ≤ A.full) :
      p U - p V ≤ q U - q V := by
    have hv := hle.trans hu
    have e : q U - q V = W.charge U - W.charge (U ⊓ g.comap (g.map V)) := by
      change _ = W.charge.gap U _
      rw [← W.charge.gap_map g (by wt)]
      rw [Charge.gap, inf_of_le_right (g.map_mono hle)]
    rw [e]
    apply le_trans _ (W.sum_gap_map_le (Y := V) s f hf crt hu inf_le_left ?_ ?_)
    · unfold p
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum (fun i _ => by rw [Charge.gap, inf_of_le_right ((f i).map_mono hle)])
    · rw [W.η.cut_infT hu (by wt)]
      exact inf_of_le_left <| (W.η.cut_le_fullT hu).trans
        (hfull.ge.trans <| W.η.cut_mono <| g.ker_le_comap _)
    · intro i hi
      have h := hf i hi
      rwₒ [Arr.map_le_iff_le_comap, Arr.comap_map, Arr.comap_map]
      rw [h, hg]
      exact inf_le_right.trans (sup_le_sup (hker i hi) le_rfl)
  have hbot : p ⊥ = q ⊥ := by simp [p, q]
  have htop : p A.full = q A.full := by
    unfold q p
    rw [Arr.map_full hg, htotal]
    exact Finset.sum_congr rfl (fun i hi => by rw [Arr.map_full (hf i hi)])
  have eq (U : W.C.Cut) (hu : U ≤ A.full) : p U = q U := by
    have hl := hle U ⊥ bot_le hu
    have hr := hle A.full U hu le_rfl
    rw [hbot] at hl
    rw [htop] at hr
    exact le_antisymm (sub_le_sub_iff_right _ |>.mp hl) (sub_le_sub_iff_left _ |>.mp hr)
  rw [W.charge.gap_eq_sup, ← Arr.map_sup]
  change q _ - q _ = _
  rw [← eq _ (sup_le hX hY), ← eq _ hY]
  simp_rw [p, ← Finset.sum_sub_distrib, Charge.gap_eq_sup, Arr.map_sup]

end OAI.NumberTheory.BSD.RADCOM.Coh
