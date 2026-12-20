module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Laws
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Defs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Mixed
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Anchor

/-!
# Kernel ranks on the diagonal

We prove separately affine behavior of the kernel rank of a hom of ready
frames, by the kernel defect estimate and homogeneity in each position.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet

variable {p q : Finset Pos}

private lemma diagonal_base' (p : Finset Pos) : (base p).Diagonal := by
  rw [base, ← Rat.cast_smul_eq_qsmul ℝ]
  exact (HMat.Diagonal.diagId _).smul _

lemma Ok.exists_add_of_diagonal {v : HMat ℕ} (h : Ok (p ∪ q) v) (hd : v.Diagonal)
    (hpq : Disjoint p q) : ∃ w z, Ok p w ∧ Ok q z ∧ w + z = v := by
  let A := v + base (p ∪ q)
  have ha : A.Diagonal := hd.add (diagonal_base' _)
  have hon : A.On (marks p ∪ marks q) := by simpa using h.pdf.on
  have he : A.onSet (marks p) + A.onSet (marks q) = A := by
    refine HMat.ext <| QMat.ext fun i j => ?_
    change A.onSet (marks p) i j + A.onSet (marks q) i j = A i j
    simp only [HMat.onSet_apply, Finset.mem_coe]
    by_cases h0 : A i j = 0
    · simp [h0]
    obtain rfl : i = j := by_contra fun hn => h0 (ha hn)
    rcases Finset.mem_union.mp (hon.1 h0) with hi | hi
    · simp [hi, Finset.disjoint_left.mp (disjoint_marks hpq) hi]
    · simp [hi, Finset.disjoint_right.mp (disjoint_marks hpq) hi]
  refine ⟨_, _, ok_sub_base.mpr (h.pdf.onSet (marks_mono Finset.subset_union_left)),
    ok_sub_base.mpr (h.pdf.onSet (marks_mono Finset.subset_union_right)), ?_⟩
  rw [sub_add_sub_comm, he, ← base_union hpq]
  exact add_sub_cancel_right ..

namespace Frame

variable {T : Tower} [T.Laws] {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length]
  [Laws T C] {F G : Frame T C} {Ω : Set Pos}
  {w z d : HMat ℕ}

private lemma half_diff (hf : F.Ready Ω)
    (hpq : Disjoint p q) (hp : (↑p : Set Pos) ⊆ Ω) (hq : (↑q : Set Pos) ⊆ Ω)
    (hc : p.card = 1) (hw : Ok p w) (hz : Ok q z)
    (hon : d.On (marks p)) (hd : d.Step) :
    F.r (scale p w (1/2) + z + d) - F.r (scale p w (1/2) + z) =
      F.r (w+z+d) - F.r (w+z) := by
  have he : scale p w (1/2) + z + d = scale p (w+d+d) (1/2) + z := by
    unfold scale
    module
  have hw₁ := hw.add_nonneg (hd.width hon) hd.nonneg
  have hw₂ := hw₁.add_nonneg (hd.width hon) hd.nonneg
  rw [he, Laws.rank_scale hf hp hq hpq hw₂ hz (by norm_num),
    Laws.rank_scale hf hp hq hpq hw hz (by norm_num), hc, pow_one,
    show w+d+d+z = w+z+d+d by abel]
  have h : F.r (w+z) + F.r (w+z+d+d) = 2 * F.r (w+z+d) :=
    (hf.ex (union_sub hp hq)).rank_affine (Pen.isLocal_loc _) (hw.add hz hpq)
      (hon.mono (marks_mono Finset.subset_union_left)) hd
  push_cast
  linarith only [h]

private lemma exists_low (hf : F.Ready Ω) (hg : G.Ready Ω)
    (hpq : Disjoint p q) (hp : (↑p : Set Pos) ⊆ Ω) (hq : (↑q : Set Pos) ⊆ Ω)
    (hc : p.card = 1) (hw : Ok p w) (hz : Ok q z)
    (hon : d.On (marks p)) (hd : d.Step)
    (n : ℕ) :
    ∃ u, Ok (p ∪ q) u ∧ u ≤ w+z ∧
      F.r (u+d) - F.r u = F.r (w+z+d) - F.r (w+z) ∧
      2^n * G.r u = G.r (w+z) := by
  induction n generalizing w with
  | zero => exact ⟨_, hw.add hz hpq, le_rfl, rfl, by simp⟩
  | succ n ih =>
    have hpos : (0:ℚ) < 1/2 := by norm_num
    obtain ⟨u, hu, hle, hF, hG⟩ := ih (hw.scale hpos)
    have hlow : scale p w (1/2) ≤ w := by
      rw [scale, sub_le_iff_le_add]
      simpa using smul_le_smul_of_nonneg_right (show (1:ℚ)/2 ≤ 1 by norm_num) hw.pdf.nonneg
    refine ⟨_, hu, hle.trans (add_le_add hlow le_rfl),
      hF.trans (half_diff hf hpq hp hq hc hw hz hon hd), ?_⟩
    rw [pow_succ', mul_assoc, hG, Laws.rank_scale hg hp hq hpq hw hz hpos,
      hc, pow_one]
    push_cast
    ring

open OAI.NumberTheory.HeckeWeil.AR

variable [Pen.Laws] [C.Reg] {a : HMat ℕ → C.Arr}

private lemma ker_diagonal_aux (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω)
    (hpq : Disjoint p q) (hp : (↑p : Set Pos) ⊆ Ω) (hq : (↑q : Set Pos) ⊆ Ω)
    (hc : p.card = 1) (hw : Ok p w) (hz : Ok q z)
    (hon : d.On (marks p)) (hd : d.Step) :
    len (a (w+z)).ker + len (a (w+z+d+d)).ker ≤ 2 * len (a (w+z+d)).ker := by
  let δ := len (a (w+z)).ker + len (a (w+z+d+d)).ker - 2 * len (a (w+z+d)).ker
  by_contra! hh
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (G.r (w+z) / δ) one_lt_two
  obtain ⟨u, hu, hle, hF, hG⟩ := exists_low hf hg hpq hp hq hc hw hz hon hd n
  have hs := union_sub hp hq
  have ha' : (F.pen (p ∪ q)).HomOn (G.pen (p ∪ q)) a (F.pen (p ∪ q)).dom := by
    simpa only [Pen.Hom, pen_dom, Set.inter_self] using ha.pen hs
  have h : δ ≤ (F.r (w+z+d) - F.r (w+z)) - (F.r (u+d) - F.r u) + G.r u :=
    ha'.ker_defect_le rfl rfl (hf.ex hs) (hg.ex hs).toLex
      (Pen.isLocal_loc _) (Pen.isLocal_loc _) hu (hw.add hz hpq) hle
      (hon.mono (marks_mono Finset.subset_union_left)) hd
  rw [hF, sub_self, zero_add] at h
  rw [div_lt_iff₀ (show 0 < δ from sub_pos.mpr hh), ← hG] at hn
  exact hn.not_ge (mul_le_mul_of_nonneg_left h (by positivity))

lemma Hom.ker_diagonal (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω)
    (hp : (↑p : Set Pos) ⊆ Ω) (hw : Ok p w) (hwd : w.Diagonal)
    {i} (hi : i ∈ marks p) (hon : d.On {i}) (hd : d.Step) :
    len (a w).ker + len (a (w+d+d)).ker ≤ 2 * len (a (w+d)).ker := by
  obtain ⟨x, hx, hix⟩ := mem_marks.mp hi
  have hix' : i ∈ marks {x} := mem_marks.mpr ⟨x, by simp, hix⟩
  have he : {x} ∪ p.erase x = p := by simp [Finset.insert_erase hx]
  have hx' : Disjoint ({x} : Finset Pos) (p.erase x) := by simp
  rw [← he] at hw
  obtain ⟨y,z,hy,hz,rfl⟩ := hw.exists_add_of_diagonal hwd hx'
  exact ker_diagonal_aux ha hf hg hx'
    (by simpa using hp hx)
    (fun _ hu => hp (Finset.mem_of_mem_erase hu))
    (by simp) hy hz (hon.mono (by simpa)) hd


lemma Hom.kernel_flat [C.Ranked] (ha : F.Hom Ω G a) (hf : F.Ready Ω) (hg : G.Ready Ω)
    (hp : (↑p : Set Pos) ⊆ Ω) :
    (F.pen p).FlatCut (fun w => (a w).ker) := by
  let D := {w | Ok p w ∧ w.Diagonal}
  have db (q : ℚ) (s : Finset ℕ) : (q • HMat.diagId s).Diagonal := by
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact (HMat.Diagonal.diagId _).smul _
  have hgrid : Pen.Grid (marks p) D := by
    refine { width := fun hw => hw.1.width, lower := ?_, step := ?_ }
    · intro w hw
      obtain ⟨q,hq,hw'⟩ := (box_domain p).lower hw.1
      exact ⟨q,hq,hw',hw.2.sub (db _ _)⟩
    · intro w i hw hi q hq
      exact ⟨(box_domain p).grid.step hw.1 hi hq, hw.2.add (db _ _)⟩
  have hD : Pen.hull (marks p) D = box p := by
    apply Set.Subset.antisymm ((box_domain p).hull_subset (fun _ hx => hx.1))
    intro w hw
    change Ok p w at hw
    obtain ⟨q,hq,hle⟩ := hw.pdf.exists_rat_pos_lower
    exact ⟨hw.width, _, ⟨ok_sub_base.mpr ((HMat.PD.diagId _).rat_smul hq),
      (db ..).sub (diagonal_base' _)⟩, sub_le_iff_le_add.mpr hle⟩
  have ha' : (F.pen p).HomOn (G.pen p) a (F.pen p).dom := by
    simpa only [Pen.Hom, pen_dom, Set.inter_self] using ha.pen hp
  apply (ha'.lexCut_ker (hg.ex hp).toSeparated (fun _ h => h)).flatCut_of_grid_rank
    (hf.ex hp).toLex (Pen.isLocal_loc _) hgrid hD
  intro i hi w hw q hq
  exact ha.ker_diagonal hf hg hp hw.1 hw.2 hi ((HMat.Width.diagId _).rat_smul q).on
    ((HMat.Step.axis i).rat_smul hq.le)

end Frame
end OAI.NumberTheory.BSD.RADCOM.SF
