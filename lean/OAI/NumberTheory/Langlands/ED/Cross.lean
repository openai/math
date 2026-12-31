module

public import OAI.NumberTheory.Langlands.ED.Evaluator

/-!
# Projective agreement criterion for framed points

If arrow values and coefficients satisfy a cross-multiplication rule
along positive multiples of just one positive width, all arrows are
correctly evaluated in suitable frames. Indeed in each nonnegative width
the coefficients generate the unit ideal and the sections are basepoint
free. Thus the rule gives an actual frame transforming values to
coefficients. These frames form a cocycle (they depend on the offset),
necessarily trivial by directedness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG LineData Division
open Division (Arrow)

variable {d : Type} [Fintype d] [Division] [Laws]
variable {A B : CommAlgCat.{0} K0} {W V U H : Width d}
variable [Curve] [OriginData] [LineData] [Realize] [FiberLaw]
variable {F : Evaluator d A} {x : TE d A} {y : TE d B}

namespace Fiber
omit [Division] [Realize] [Laws]

lemma map_smul (φ : A ⟶ B) (h : (TE d).map φ x = y) (a : A) (m : Fiber x) :
    map φ h (a • m) = φ a • map φ h m :=
  congrArg (mk _) (QC.map_smul' _ φ h ..)

lemma isUnit_of_local {m : Fiber x}
    (h : ∀ {B : CommAlgCat.{0} K0} [IsLocalRing B] (φ : A ⟶ B), IsUnit (map φ rfl m)) :
    IsUnit m := by
  obtain ⟨W, m⟩ := m
  rw [isUnit_iff, QC.Line.isFrame_iff_span, Submodule.eq_top_iff']
  intro n
  let S := Submodule.span A {m}
  suffices S.mkQ n = 0 from (Submodule.Quotient.mk_eq_zero S).mp this
  refine QC.eq_of_local_test (A := A) _ _ fun B _ φ Q _ _ g => ?_
  let M := (L W).sheaf
  have hb := M.isBC (x := x) φ rfl
  obtain ⟨a, ha⟩ := QC.Line.isFrame_iff_smul.mp
    ((isUnit_iff _).mp (h φ)) (M.map φ rfl n)
  let f := hb.lift (g.comp S.mkQ)
  have hf (n) : f (M.map φ rfl n) = g (S.mkQ n) := hb.lift_apply (g.comp S.mkQ) n
  have hm : S.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
    (Submodule.subset_span (Set.mem_singleton _))
  rw [← hf, ← ha, _root_.map_smul]
  erw [hf, hm, map_zero, smul_zero]

end Fiber

namespace Evaluator

def Cross (F : Evaluator d A) (x : TE d A) (H : Width d) : Prop :=
  ∀ s t : Sec d, s.width = H → t.width = H →
    F.coeff 0 s • value x t = F.coeff 0 t • value x s

def Reads (F : Evaluator d A) (W H : Width d) (m : Fiber x) : Prop :=
  m.width = H ∧ ∀ s : Sec d, s.width = H → value x s = F.coeff W s • m

lemma Cross.offset (h : F.Cross x H) (hH : H.Nonneg) (W : Width d) (s t : Sec d)
    (hs : s.width = H) (ht : t.width = H) :
    F.coeff W s • value x t = F.coeff W t • value x s := by
  obtain ⟨a, ha⟩ := F.offset W 0 hH
  rw [ha s hs, ha t ht, mul_smul, mul_smul, h s t hs ht]

lemma Cross.reads (h : F.Cross x H) (hH : H.Nonneg) (W : Width d) :
    ∃ m : Fiber x, F.Reads W H m := by
  let P (a : A) := ∃ m : (L H).sheaf.obj x, ∀ s : Sec d, ∀ v,
    value x s = Fiber.mk H v → a • v = F.coeff W s • m
  suffices P 1 by
    obtain ⟨m, hm⟩ := this
    refine ⟨Fiber.mk H m, rfl, fun s hs => ?_⟩
    obtain ⟨v, hv⟩ := (value x s).exists_mk hs
    have e := hm s v hv.symm
    rw [one_smul] at e
    rw [← hv, e]
    rfl
  refine F.coeff_induction W hH P ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, fun s v hv => by rw [add_smul, hm s v hv, hn s v hv, smul_add]⟩
  · rintro a b ⟨m, hm⟩
    exact ⟨a • m, fun s v hv => by rw [mul_smul, hm s v hv, smul_comm]⟩
  · intro t ht
    obtain ⟨m, hm⟩ := (value x t).exists_mk ht
    refine ⟨m, fun s v hv => Fiber.mk_injective _ ?_⟩
    rw [← Fiber.smul_mk, ← Fiber.smul_mk, hm, ← hv]
    exact h.offset hH _ _ _ ht (congrArg Fiber.width hv)

omit [Laws] in
lemma Reads.map {m : Fiber x} (h : F.Reads W H m)
    (φ : A ⟶ B) (he : (TE d).map φ x = y) :
    (F.map φ).Reads W H (Fiber.map φ he m) :=
  ⟨h.1, fun s hs => by rw [map_coeff, ← Fiber.map_smul, ← h.2 s hs, map_value]⟩

omit [Laws] [Realize] in
lemma cancel_coeff {m n : Fiber x} (F : Evaluator d A) (W : Width d) (hH : H.Nonneg)
    (hw : m.width = n.width)
    (h : ∀ s : Sec d, s.width = H → F.coeff W s • m = F.coeff W s • n) : m = n := by
  refine Fiber.ext_local hw (fun φ => ?_)
  obtain ⟨s, hs, hu⟩ := (F.map φ).exists_coeff_unit hH W
  apply hu.smul_left_cancel.mp
  rw [map_coeff, ← Fiber.map_smul, ← Fiber.map_smul, h s hs]

variable [GeometryLaw]

lemma exists_value_unit [IsLocalRing A] (x : TE d A) (h : H.Nonneg) :
    ∃ s : Sec d, s.width = H ∧ IsUnit (value x s) := by
  refine twice_induction (P := fun H => ∃ s : Sec d, s.width = H ∧ IsUnit (value x s))
    h ⟨1, rfl, by simp⟩ ?_ ?_
  · rintro _ _ ⟨s, rfl, hs⟩ ⟨t, rfl, ht⟩
    exact ⟨s*t, rfl, by rw [map_mul]; exact hs.mul ht⟩
  · intro u
    rcases GeometryLaw.basefree x 0 u with h | h <;> exact ⟨_, by simp [Sec.w_symbol], h⟩

lemma Reads.unit {m : Fiber x} (h : F.Reads W H m) (hH : H.Nonneg) : IsUnit m := by
  refine Fiber.isUnit_of_local (fun φ => ?_)
  obtain ⟨s, hs, hu⟩ := exists_value_unit ((TE d).map φ x) hH
  rw [(h.map φ rfl).2 s hs, ← one_mul (Fiber.map φ rfl m), ← smul_mul_assoc] at hu
  exact (IsUnit.mul_iff.mp hu).2

lemma cancel_value {m n : Fiber x} (hH : H.Nonneg) (hw : m.width = n.width)
    (h : ∀ s : Sec d, s.width = H → m * value x s = n * value x s) : m = n := by
  refine Fiber.ext_local hw (fun φ => ?_)
  obtain ⟨s, hs, hu⟩ := exists_value_unit ((TE d).map φ x) hH
  apply hu.mul_right_cancel
  rw [← map_value φ rfl, ← map_mul, ← map_mul, h s hs]

lemma Cross.of_high (h : F.Cross x H) (hH : H.Nonneg) (hw : (H - W).Nonneg) :
    F.Cross x W := by
  obtain ⟨m, hm⟩ := h.reads hH 0
  have e (t u : Sec d) (ht : t.width = W) (hu : u.width = H - W) :
      value x t * value x u = (F.coeff 0 t * F.coeff W u) • m := by
    rw [← map_mul, hm.2, coeff_mul, zero_add, ht]
    rw [Sec.w_mul, ht, hu, add_sub_cancel]
  intro s t hs ht
  refine cancel_value hw (ht.trans hs.symm) fun u hu => ?_
  rw [smul_mul_assoc, smul_mul_assoc, e _ _ ht hu, e _ _ hs hu,
    smul_smul, smul_smul, mul_left_comm]

def Compatible (F : Evaluator d A) (x : TE d A) : Prop :=
  ∀ W, F.Cross x W

omit [GeometryLaw] [Laws] in
lemma Compatible.map (h : F.Compatible x) (φ : A ⟶ B) :
    (F.map φ).Compatible ((TE d).map φ x) := by
  intro W s t hs ht
  rw [map_coeff, map_coeff, ← map_value φ rfl, ← map_value φ rfl, ← Fiber.map_smul,
    ← Fiber.map_smul, h W s t hs ht]

omit [Curve] [OriginData] [LineData] [Division] [Laws] [Realize] [FiberLaw] [GeometryLaw]
  [Fintype d] in
lemma nsmul_nonneg (n : ℕ) (h : H.Nonneg) : (n • H).Nonneg := by
  induction n with
  | zero => rw [zero_smul]; exact Width.nonneg_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

lemma compatible_of_ray (hH : H.Positive) (h : ∀ n : ℕ, F.Cross x (n • H)) :
    F.Compatible x := by
  intro W
  obtain ⟨n, hn⟩ := (hH.eventually_nsmul_sub W).exists
  exact (h n).of_high (nsmul_nonneg _ hH.nonneg) hn.nonneg

omit [GeometryLaw] [Laws] in
lemma cocycle {m n o : Fiber x} (hw : (V - W).Nonneg) (hv : (U - V).Nonneg)
    (hm : F.Reads W (V - W) m) (hn : F.Reads V (U - V) n)
    (ho : F.Reads W (U - W) o) : m * n = o := by
  have he : (m*n).width = o.width := by rw [Fiber.width_mul, hm.1, hn.1, ho.1]; abel
  refine F.cancel_coeff V hv he fun t ht => F.cancel_coeff W hw he fun s hs => ?_
  have a := ho.2 (s*t) (by rw [Sec.w_mul, hs, ht]; abel)
  rw [coeff_mul, hs, add_sub_cancel, mul_smul, map_mul, hm.2 s hs, hn.2 t ht,
    smul_mul_assoc, mul_smul_comm] at a
  exact a

omit [Curve] [OriginData] [LineData] [Division] [Laws] [Realize] [FiberLaw] [GeometryLaw]
  [Fintype d] in
lemma diff_nonneg (hw : (V - W).Nonneg) (hv : (U - V).Nonneg) :
    (U - W).Nonneg := by simpa using hv.add hw

namespace Compatible

lemma anchor (h : F.Compatible x) (W : Width d) :
    ∃ a : (Fiber x)ˣ, a.val.width = W ∧
      ∀ U, (U - W).Nonneg → (U - 0).Nonneg →
        ∀ m n : Fiber x, F.Reads W (U - W) m → F.Reads 0 (U - 0) n → a.val * m = n := by
  obtain ⟨V, hv, hv'⟩ := common W 0
  obtain ⟨m, hm⟩ := (h _).reads hv W
  obtain ⟨n, hn⟩ := (h _).reads hv' 0
  let a := (hn.unit hv').unit / (hm.unit hv).unit
  have he : a.val * m = n :=
    congrArg Units.val (div_mul_cancel (hn.unit hv').unit (hm.unit hv).unit)
  refine ⟨a, ?_, ?_⟩
  · have g := congrArg Fiber.width he
    rw [Fiber.width_mul, hm.1, hn.1, sub_zero] at g
    exact add_right_cancel (g.trans (add_sub_cancel ..).symm)
  intro U hu hu' m₁ n₁ hm₁ hn₁
  obtain ⟨Z, hz, hz'⟩ := common V U
  obtain ⟨p, hp⟩ := (h _).reads hz V
  obtain ⟨q, hq⟩ := (h _).reads hz' U
  obtain ⟨r, hr⟩ := (h _).reads (diff_nonneg hv hz) W
  obtain ⟨s, hs⟩ := (h _).reads (diff_nonneg hv' hz) 0
  apply (hq.unit hz').mul_right_cancel
  rw [mul_assoc, cocycle hu hz' hm₁ hq hr, cocycle hu' hz' hn₁ hq hs,
    ← cocycle hv hz hm hp hr, ← mul_assoc, he, cocycle hv' hz hn hp hs]

lemma bases (h : F.Compatible x) :
    ∃ b : ∀ W, (L W).Frame x,
      ∀ (W V : Width d) (s : Sec d), s.width = V - W →
        value x s * Fiber.mk W (b W).vec = F.coeff W s • Fiber.mk V (b V).vec := by
  choose a ha hac using h.anchor
  have bm (W) : ∃ e : (L W).Frame x, Fiber.mk W e.vec = (a W).val := by
    obtain ⟨m, hm⟩ := (a W).val.exists_mk (ha W)
    obtain ⟨e, rfl⟩ := (Fiber.isUnit_iff m).mp (hm.symm ▸ (a W).isUnit)
    exact ⟨_, hm⟩
  choose b hb using bm
  refine ⟨b, fun W V s hs => ?_⟩
  rw [hb, hb]
  obtain ⟨Z, hz, hz'⟩ := common W V
  obtain ⟨U, hu, hu'⟩ := common Z 0
  have step (W) (hw : (U - W).Nonneg) (r : Fiber x) (hr : F.Reads 0 (U - 0) r)
      (t : Sec d) (ht : t.width = U - W) :
      (a W).val * value x t = F.coeff W t • r := by
    obtain ⟨p, hp⟩ := (h _).reads hw W
    rw [hp.2 t ht, mul_smul_comm, hac W U hw hu' p r hp hr]
  obtain ⟨r, hr⟩ := (h _).reads hu' 0
  have hv := diff_nonneg hz' hu
  refine cancel_value hv ?_ fun t ht => ?_
  · rw [Fiber.width_mul, Fiber.width_smul, value_width, ha, ha, hs, sub_add_cancel]
  · rw [mul_comm (value x s), mul_assoc, ← map_mul, smul_mul_assoc,
      step W (diff_nonneg hz hu) r hr _ (by rw [Sec.w_mul, hs, ht]; abel), step V hv r hr t ht,
      coeff_mul, hs, add_sub_cancel, mul_smul]

end Compatible
end Evaluator

namespace Framed

variable [GeometryLaw]
variable {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]

set_option backward.isDefEq.respectTransparency.types false in
lemma compatible_iff (p : Framed k d R) (x : TE d (overK0 k R)) :
    p.evaluator.Compatible x ↔ ∃ b, p.Matches x b := by
  have cp (W V : Width d) (a : Arrow W V) : p.evaluator.coeff W (symbol a) = p.eval a :=
    p.readScalar_symbol a
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.bases
    refine ⟨b, fun {W V} a => ?_⟩
    have e := hb W V (symbol a) (Sec.w_symbol a)
    rw [value_symbol_mul, Fiber.smul_mk] at e
    rw [← cp]
    unfold QC.Line.Frame.entry
    rw [Fiber.mk_injective _ e]
    simp
  · rintro ⟨b, hb⟩ H s t hs ht
    have step : ∀ s : Sec d, s.width = H →
        value x s * Fiber.mk 0 (b 0).vec = p.evaluator.coeff 0 s • Fiber.mk H (b H).vec := by
      intro u hu
      subst hu
      conv_lhs => lhs; rw [← symbol_arr u]
      have e : p.evaluator.coeff 0 u =
          (b _).coeff ((realize u.arr).app x (b 0).vec) :=
        (p.readScalar_zero u.arr).trans (hb u.arr)
      rw [value_symbol_mul, e, Fiber.smul_mk, QC.Line.Frame.coeff_smul_vec]
    apply (Fiber.isUnit_frame (b 0)).mul_right_cancel
    rw [smul_mul_assoc, smul_mul_assoc, step s hs, step t ht, smul_comm]

end Framed
end OAI.NumberTheory.Langlands.ED
