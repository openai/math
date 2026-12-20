module

public import OAI.NumberTheory.BSD.C15.Pencil.Alignment
public import OAI.NumberTheory.BSD.C15.Independent.Detection
public import OAI.NumberTheory.BSD.C15.Finite.Binary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed.Bank
open C15.PK

variable {X : Case} {S : ArithSys} {F : Bank X S}
  {s t r : Shape} {i j : Axis} {e : ℚ}
  {U : (F.obj s).DCut} {V : (F.obj t).DCut} {Q : ShaFiniteness.Algebraic X.E}

-- Keep the elaborator from speculatively searching for a module over ℂ
-- when instance search asks for a Kalg-module.
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

variable [MarkAPI] [SectionsAPI] [SplitAPI] [TestAPI] [DetectionAPI]

namespace Aligned

variable {c : Weier} {u w : ℚ} {o : Option Kalg}
    (ha : F.Aligned s t i j U V e) (h : s.Join t r)
    (hx : s.Unary i w) (hj : j ∈ t.z)

include ha h hx hj

/-- Transfer with additive loss in depth, if there is plenty of width on the donor side. -/
theorem transfer_simple (hn : U ≠ ⊥)
    (hk : (F.gen s U).Kill (c.weight i) (evalPencil o (c.pencil X.E i)) u)
    (hw : 30 * (u + e) < w) :
    (F.gen t V).Kill (c.weight j) (evalPencil o (c.pencil X.E j)) (u + e) := by
  have hu := add_pos hk.pos ha.pos
  obtain ⟨a, hna⟩ := F.exists_not_kill_pencil_gen hx c hu hw hn
  have hs := c.pairPK_none X.E hx.mem
  have ht := c.pairPK_none X.E hj
  have hz := (hk.rect_left h V).transfer_evalPencil (ha.at_join h c) (ht.mono h.z_right)
    (fun α _ => secPK_const (pkInt_none α)) a
  rw [F.kill_rect_mul_iff h (hs a) (ht.evalPencil fun α _ => pkInt_none α) hu] at hz
  exact hz.resolve_left hna

/-- Prefix principle. Suppose a prefix of degree n doesn't kill, but appending
a coordinate test does. Transfer that test, if there is enough width left over. -/
theorem transfer_prefix {n : ℕ} {f : MarkVal}
    (hf : (sectionsPK X.E s.z none).Sec (n • i.sq) f)
    (hn : ¬ (F.gen s U).Kill (n • i.sq) f u)
    (hk : (F.gen s U).Kill (n • i.sq + c.weight i)
      (f * evalPencil o (c.pencil X.E i)) u)
    (hw : 30 * (u + e) < w - u * n) :
    (F.gen t V).Kill (c.weight j) (evalPencil o (c.pencil X.E j)) (u + e) := by
  have hu := hk.pos
  have hs := hf.step hx.toValid u
  have hx' : (s.dec (u • n • i.sq)).Unary i (w - u * n) := by
    simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using hx.dec (u * n)
  rw [F.kill_gen_iff_dmap hs hf hu] at hn
  rw [F.kill_gen_mul_iff hs hf
    ((c.pairPK_none X.E hx.mem).evalPencil fun α _ => pkInt_none α) hu] at hk
  exact (ha.shorten_left h hs hf hu.le).transfer_simple (h.step_left_add hs) hx' hj hn hk hw

theorem transfer_eval (hn : U ≠ ⊥)
    (hk : (F.gen s U).Kill (c.weight i) (evalPencil o (c.pencil X.E i)) u)
    (hw : c.degree * u + 60 * e < w) :
    (F.gen t V).Kill (c.weight j) (evalPencil o (c.pencil X.E j)) (2 * e) := by
  obtain ⟨n, hnu, hf, hk'⟩ := hk.pick_pow ha.pos (F.not_kill_one_gen h.left hn)
  have heq : n • c.weight i = (n * c.degree) • i.sq := (mul_smul ..).symm
  have hs := hk.sec.pow n
  rw [heq] at hs hf hk'
  rw [two_mul]
  apply ha.transfer_prefix h hx hj hs hf hk'
  rw [Nat.cast_mul]
  have := mul_le_mul_of_nonneg_left hnu.le (Nat.cast_nonneg (α := ℚ) c.degree)
  linarith only [this, hw]

/-- Transfer of a pencil-component test, to depth twice the alignment depth. -/
theorem transfer {a : Fin 2} (hn : U ≠ ⊥)
    (hk : (F.gen s U).Kill (c.weight i) (c.pencil X.E i a) u)
    (hw : c.degree * u + 60 * e < w) :
    (F.gen t V).Kill (c.weight j) (c.pencil X.E j a) (2 * e) := by
  obtain ⟨o, ho⟩ : ∃ o : Option Kalg, ∀ k : Axis,
      c.pencil X.E k a = evalPencil o (c.pencil X.E k) := by
    rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
    · exact ⟨none, fun _ => rfl⟩
    · exact ⟨some 0, fun _ => by simp⟩
  rw [ho i] at hk
  rw [ho j]
  exact ha.transfer_eval h hx hj hn hk hw

theorem transfer_support (hn : U ≠ ⊥) (hk : F.Support s i U Q u)
    (hw : 3 * u + 60 * e < w) :
    F.Support t j V Q (2 * e) := by
  intro c
  apply ha.transfer_eval h hx hj hn (hk c)
  refine lt_of_le_of_lt (add_le_add_left ?_ _) hw
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast c.degree_le) hk.pos.le

end Aligned

/-! ## Finite support

Split a binary form into factors, and pick a leaf in which both coordinate tests have
the prefix property. The finite list of candidates here is chosen **before** any
shape parameters.
-/

omit [MarkAPI] [SectionsAPI] [SplitAPI] [TestAPI] [DetectionAPI] in
private theorem prefix_width (n h : ℕ) (hh : 0 < h) (hn : n < 2 * h + 3)
    (w : ℚ) (hw : 1000 ≤ w) :
    30 * (1 / (2 * h) + 1) < w - 1 / (2 * h) * n := by
  have hn' : (n : ℚ) < 2 * h + 3 := by exact_mod_cast hn
  have hh' : (1:ℚ) ≤ h := by exact_mod_cast hh
  suffices 30 * (1 / (2 * h) + 1) < 1000 - (1 : ℚ) / (2 * h) * n by linarith
  field_simp
  linarith

-- Match bval API (generic CommRing downstream)
attribute [local instance high] Ring.toIntAlgebra

theorem finiteSupport (X : Case) {f : Polynomial ℤ} {h : ℕ}
    (hf : f ≠ 0) (hd : f.natDegree ≤ h) (hh : 0 < h) :
    ∃ pts : Finset (ShaFiniteness.Algebraic X.E),
      ∀ {S : ArithSys} {F : Bank X S} {s t : Shape} {i j : Axis} {w : ℚ}
        {U : (F.obj s).DCut} {V : (F.obj t).DCut},
        F.Aligned s t i j U V 1 →
        s.Unary i w → t.Valid → s.Apart t → j ∈ t.z → 1000 ≤ w → U ≠ ⊥ →
        (F.gen s U).Kill (h • Weier.X.weight i)
          (bval f h (Weier.X.pencil X.E i)) (1 / (2 * h)) →
        ∃ Q ∈ pts, F.Support t j V Q 2 := by
  classical
  choose pick hp using Weier.coord_X_surj X.E
  obtain ⟨a, ha, xs, hlen, hxs⟩ := bval_split Kalg hf hd
  refine ⟨(xs.map pick ++ xs.map (-pick)).toFinset, ?_⟩
  intro S F s t i j w U V hal hx ht hap hj hw hn hk
  rw [hxs (Weier.X.pencil X.E i), (F.gen s U).kill_smul_iff ha (pkInt_none _) (pkInt_none _)] at hk
  subst h
  obtain ⟨o, ho, Q, hQ, hpref⟩ := Test.Kill.pick_point
    (xs := xs) (p := fun c => c.pencil X.E i) (d := i.sq)
    hk (F.not_kill_one_gen hx.toValid hn)
    (fun c => c.pairPK_none X.E hx.mem)
    (Weier.pencil_denom X.E i) (Weier.pencil_equation X.E hx.color)
    (fun α => secPK_const (pkInt_none α)) hp
  refine ⟨Q, ?_, fun c => ?_⟩
  · rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map]
    exact hQ.imp (fun e => ⟨o, ho, e.symm⟩) (fun e => ⟨o, ho, e.symm⟩)
  · obtain ⟨k, hk', g, hg, ng, kg⟩ := hpref c
    apply (hal.transfer_prefix (hx.join ht hap) hx hj hg ng kg
      (prefix_width _ _ hh hk' w hw)).mono
    have : (1:ℚ) ≤ xs.length := by exact_mod_cast hh
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith

end OAI.NumberTheory.BSD.Mixed.Bank
