module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Rows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Desk.Translate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetBound

/-! Ranks of integer-centered jet predicates. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
namespace BSD.P2.Collision

open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

lemma here_int (D : Desk) (j : ℕ) : Here D.F (jet D.a j) := by
  simpa using here_jet (j:D.F) D.a

namespace Desk

lemma origin {D : Desk} {p : Pole} (hp : p.Valid D.F) (hw : 0 ≤ p.width)
    {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    size (D.cut p (jet D.a (0:ℕ)) h) = (1-h) * p.width := by
  have hz : Here D.F (atX 0) := by simpa using here_atX (0:D.F)
  rw [cut_jet,Nat.cast_zero,size_cut hp hz]
  rw [atX,reference_jet_exact _ _ (fun _ => D.ha) _ _ (Pencil.line_binary (.inl rfl)),
    max_eq_left (mul_nonneg hh.1 D.pos.le)]
  rw [mul_div_cancel_right₀ _ D.pos.ne',max_eq_right (sub_nonneg.mpr hh.2),posPart_of_nonneg hw]

lemma fee_nn (D : Desk) (j) : 0 ≤ (D.fee j).width := by
  have := D.pos
  rw [fee,Pole.width_smul,Pole.width_H,mul_one,pad]
  positivity

lemma upper (D : Desk) {p : Pole} (hp : p.Valid D.F) (hw : 0 < p.width) (j : ℕ)
    {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    p.width - size (D.cut p (jet D.a j) h) ≤ h * (p.width + D.a * pad j) := by
  have hq : 0 ≤ (p+D.fee j).width := by rw [Pole.width_add]; exact add_nonneg hw.le (D.fee_nn _)
  have H := dirDist_pull_le (D.translate j p) ⊤ (D.cut _ (jet D.a (0:ℕ)) h)
  erw [pull_translate hp j,CategoryTheory.Subobject.pull_top,dirDist,dirDist,top_inf_eq,top_inf_eq,
    size_top,size_top,D.length,D.length,posPart_of_nonneg hw.le,posPart_of_nonneg hq,
    origin (hp.add (D.fee_valid j)) hq hh, Pole.width_add,fee,Pole.width_smul,Pole.width_H,mul_one,
    ← one_sub_mul,sub_sub_cancel] at H
  exact H

lemma lower_diff (D : Desk) {p q} (hp : p.Valid D.F) (hq : q.Valid D.F) (le : q ≤ p)
    (arch : ∀ v : AbsPlace, v.IsArch → q (.inl v) = p (.inl v)) (hw : 0 ≤ q.width) (j : ℕ)
    {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    size (D.cut p (jet D.a j) h) - size (D.cut q (jet D.a j) h) ≤
      (1-h) * (p.width-q.width) := by
  have hq' : 0 ≤ (q+D.fee j).width := by rw [Pole.width_add]; exact add_nonneg hw (D.fee_nn _)
  have le' := add_le_add_left le (D.fee j)
  have hp' : 0 ≤ (p+D.fee j).width := by
    refine hq'.trans (sub_nonneg.mp ?_)
    rw [← Pole.width_sub]; exact Pole.width_nonneg (sub_nonneg.mpr le')
  rw [← gap_drop hp hq le]
  erw [← pull_translate hp]
  refine (dirDist_mono le_rfl (pull_drop hp hq le arch j)).trans ((dirDist_pull_le ..).trans ?_)
  have hf := D.fee_valid j
  erw [gap_drop (hp.add hf) (hq.add hf) le', origin (hp.add hf) hp' hh,
    origin (hq.add hf) hq' hh, Pole.width_add,Pole.width_add, ← mul_sub,add_sub_add_right_eq_sub]

lemma joint_eval (D : Desk) {p : Pole} (hp : p.Valid D.F) {J : ℕ}
    (pos : 0 < J) (j : Fin J → ℕ) (inj : Function.Injective j) :
    reference D.u family D.widths p.width
      (meet univ fun i => jet D.a (j i)) (J:ℝ)⁻¹ = 0 := by
  classical
  have ne : (univ : Finset (Fin J)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  let b : Fin J ↪ (family ()).Point := ⟨fun i => some (j i), fun _ _ h =>
    inj (Nat.cast_injective (Option.some.inj h))⟩
  have hg : ∀ x ∈ univ.map b, (family ()).GoodPoint x D.canvas.F := by
    intro x hx
    obtain ⟨i,-,rfl⟩ := mem_map.mp hx
    simpa [b] using good (j i : D.canvas.F)
  rw [← size_cut hp (Uses.meet ne (fun _ _ => here_int D _)), size_eq_zero]
  apply bot_unique
  have hs : (D.widths () : ℝ) ≤ ∑ _x ∈ univ.map b, (J:ℝ)⁻¹ * D.a := by
    simp [pos.ne', widths]
  erw [← Canvas.iInf_jetScore_eq_bot hp hg hs]
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨i,-,rfl⟩ := mem_map.mp hx
  change _ ≤ D.cut p (atX (j i)) _
  rw [← cut_jet]
  exact (meet_iff ne).mp le_rfl i (mem_univ _)

end Desk

variable (u : Factorial) {a : ℚ} (ha : 0 < a) {w : ℝ} (hw : 0 < w)
include ha hw

omit hw in
public lemma joint {J : ℕ} (pos : 0 < J) (j : Fin J → ℕ) (inj : Function.Injective j) :
    reference u family (fun _ => a) w
      (meet univ fun i => jet a (j i)) (J:ℝ)⁻¹ = 0 := by
  let D : Desk := ⟨u,Classical.ofNonempty,a,ha⟩
  let p := w • Pole.H
  have hp : p.Valid D.F := Pole.Valid.H.smul _
  have wp : p.width = w := by simp [p]
  rw [← wp]
  exact D.joint_eval hp pos j inj

public lemma jet_upper (j : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) :
    w - reference u family (fun _ => a) w (jet a j) h ≤ h * (w + a * pad j) := by
  let D : Desk := ⟨u,Classical.ofNonempty,a,ha⟩
  let p := w • Pole.H
  have hp : p.Valid D.F := Pole.Valid.H.smul _
  have wp : p.width = w := by simp [p]
  rw [← wp]
  have H := D.upper hp (wp.symm ▸ hw) j hh
  rw [Desk.size_cut hp (here_int D j)] at H
  exact H

omit hw in
public lemma jet_lower (j : ℕ) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
    {m : ℝ} (hm : m ∈ Set.Ioc (0:ℝ) w) :
    h * m ≤ m - reference u family (fun _ => a) w (jet a j) h +
      reference u family (fun _ => a) (w-m) (jet a j) h := by
  let D : Desk := ⟨u,Classical.ofNonempty,a,ha⟩
  let p := w • Pole.H
  have hp : p.Valid D.F := Pole.Valid.H.smul _
  have wp : p.width = w := by simp [p]
  let v : Place ℚ := .finite ⟨2,Nat.prime_two⟩
  let q := p - m • Pole.atBase v
  have hq : q.Valid D.F := hp.sub (Pole.Valid.smul ⟨Pole.isPin_atBase _,Pole.atLevel_atBase ..⟩ _)
  have le : q ≤ p := sub_le_self _ (smul_nonneg hm.1.le (Pole.atBase_nonneg _))
  have eq : q.width = w-m := by simp [q,wp]
  have arc (x : AbsPlace) (hx : x.IsArch) : q (.inl x) = p (.inl x) := by
    rw [AbsPlace.IsArch] at hx
    simp [q,Pole.atBase_inl,hx,v]
  have H := D.lower_diff hp hq le arc (by rw [eq]; exact sub_nonneg.mpr hm.2) j hh
  rw [Desk.size_cut hp (here_int D j),Desk.size_cut hq (here_int D j),eq,wp,sub_sub_cancel] at H
  change _ ≤ m - reference D.u _ D.widths w (jet D.a j) h + _
  linarith

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
