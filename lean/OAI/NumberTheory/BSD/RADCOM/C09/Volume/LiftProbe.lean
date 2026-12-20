module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.ProbeLine
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic

/-!
# Projection lifts (centered probe inequalities)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Classical

namespace Sky.Lift

variable {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw]

lemma center_proj {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (i : ι)
      {s t T : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hT : t ≤ T) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    S.center (B.aug 0) (D'.aug x (T/a)) - S.center (B.aug 0) (D.aug x (T/a)) ≤
      (T-t) * (S.center B D' - S.center B D) +
        s * S.center ((B.erase i).aug 0)
          ((D.select f).aug (QMat.select f * x) (t/a))
    := by
  obtain ⟨r, hr⟩ := exists_injective_rank ι
  obtain ⟨u, hu⟩ := exists_higher_rank r
  obtain ⟨p,hp⟩ := ProbeLines.exists_forward x hu
  have h := Edges.centering_recover S.pos hr D
  have h' := h.shift_const (atOne i s)
  exact le_of_tendsto_of_tendsto'
    ((h'.probe_vol hp T S B).sub (h.probe_vol hp T S B))
    ((((h'.vol S B).sub (h.vol S B)).const_mul (T-t)).add
      (((h.erase i).probe_vol (hp.erase i) t S (B.erase i)).const_mul s))
    (fun n => Laws.projectTwo _ _ i (p n) hs ht hT)

lemma loss_aug {ι : Type} [Finite ι]
      (B : Edges ι Packet) (D : HMat ι) (x y : QCol ι)
      {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    S.loss (B.aug 0) (D.aug x (t/a)) (y.vcat 0) u ≤ t * S.loss B D y u
    := by
  let := Fintype.ofFinite ι
  obtain ⟨r0,hr0⟩ := exists_injective_rank ι
  let r i := r0 i + 1
  have hr : Function.Injective r := fun _ _ h => hr0 (Nat.add_right_cancel h)
  have hr' : ∀ i, 0 < r i := fun _ => Nat.succ_pos _
  obtain ⟨p,hp⟩ := ProbeLines.exists_backward x hr'
  obtain ⟨q,hq⟩ := ProbeLines.exists_backward y hr'
  have hm := (hp.sum_mass (fun i => (hr' i).le)).const_add t
  have hm' := (hq.sum_mass (fun i => (hr' i).le)).const_add u
  rw [add_zero] at hm hm'
  have h := Edges.centering_recover S.pos hr D
  have hd := (h.probe hp t).probe_vol (hq.vaug_zero 0) u S (B.aug 0)
  simp only [← Edges.aug_add, zero_add] at hd
  have H := le_of_tendsto_of_tendsto'
    (((hm'.mul (h.probe_vol hp t S B)).add (hm.mul (h.probe_vol hq u S B))).sub
      ((hm.mul hm').mul (h.vol S B))) hd
    (fun n => Laws.probeDouble (S := S) _ _ (p n) (q n) ht hu)
  unfold Sky.loss
  linear_combination H

lemma center_three {ι : Type} [Finite ι]
      (D : HMat ι) (hD : ∀ i, 0 < widths a D i)
      (x : QCol ι) (i j : ι) (hne : i ≠ j) (hcov : ∀ r, r = i ∨ r = j)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    let D' := D + wdiag a (atOne i s)
    let f : {r // r ≠ i} → ι := Subtype.val
    widths a D j * (S.center 0 (D'.aug x (t/a)) - S.center 0 (D.aug x (t/a))) ≤
      (S.center 0 D' - S.center 0 D) *
        S.center 0 ((D.select f).aug (QMat.select f * x) (t/a))
    := by
  obtain ⟨r,hr,hri⟩ := exists_finer_rank (fun k => if k = i then 1 else 0)
  obtain ⟨u,hu⟩ := exists_higher_rank r
  obtain ⟨p,hp⟩ := ProbeLines.exists_forward x hu
  have h := Edges.centering_recover S.pos hr D
  have hm : Tendsto (fun n k => (Edges.recover r D n i k).mass) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro k
    have hki : r k ≤ r i := by
      by_cases heq : k = i
      · exact heq ▸ le_rfl
      by_contra! H
      simpa [heq] using hri i k H.le
    simp only [← Packet.comass_star, Edges.flip]
    exact h.comass hki
  have hc : Tendsto (fun n k => (p n k).comass) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun k => (hp k).comass (hu k).le
  have hc' := h.shift_zero hc
  let d := atOne i s
  exact le_of_tendsto_of_tendsto'
    ((((h.shift_const d).probe hp t).vol0 S |>.sub ((h.probe hp t).vol0 S)).const_mul _)
    ((((hc'.shift_const d).vol0 S).sub (hc'.vol0 S)).mul
      ((((h.shift_zero hm).erase i).probe (hp.erase i) t).vol0 S))
    (fun n => Laws.three _ _ hD i j hne hcov (p n) hs ht)

end Sky.Lift
end OAI.NumberTheory.BSD.RADCOM.C09
