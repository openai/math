module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Slide.Unscaled

/-! # Differentiation of germs. Also the retraction onto constants. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

namespace Slide

open Germ Precision Filter Limits

variable {S : Probe} [S.Saturated] {d : Disk}
variable (i : Index) (x : Ban ℂ S) (X : Entire (Ban ℂ S))

variable {X Y : Entire (Ban ℂ S)} {n : ℕ}

def chart (d : Disk) (f : X ⟶ Y) : Series X.base Y.base :=
  Formal.center f.series d.c 1

lemma expansion_eq (b : Round d) (f : X ⟶ Y) (j) :
    expansion b.toIdx f j = r b.toIdx ^ j • chart d f j := by
  rw [← Formal.center_zero_apply, chart, f.isEntire.center_center, mul_zero, add_zero,
    one_mul, expansion, b.center]

open Linear

lemma j_entry (b : Round d) (f : X ⟶ Y) (j k : Fin n) :
    u _ b.toIdx j ≫ jAt b.toIdx n f ≫ v _ b.toIdx k =
      if j.val ≤ k.val then chart d f (k.val - j.val) else 0 := by
  rw [u, v, comp_smul, comp_smul, smul_comp, ι_jAt_π, Jensen.toe]
  simp only [Fin.le_def]
  split
  · rename_i h
    rw [expansion_eq, smul_smul (r b.toIdx ^ j.val), ← pow_add,
      Nat.add_sub_of_le h, inv_smul_smul₀ (pow_ne_zero _ b.cast_ne_zero)]
  · rw [smul_zero, smul_zero]

lemma Lower.natural (L : Lower d) {x y : Ban ℂ S} {f : x ⟶ y} (hf : Tame f) :
    (O i d).map (Entire.const hf) ≫ L.slide i (Entire.of y) =
      L.slide i (Entire.of x) ≫ (O i d).map (Entire.const hf) := by
  refine Reads.exact_eq ((Reads.map i d _).comp (L.reads i _))
    ((L.reads i _).comp (Reads.map i d _)) (fun c n => ?_)
  rw [jAt_const]
  refine Ban.pi_ext' fun j => Ban.pi_ext fun k => ?_
  simp [Lower.step]

lemma good_head (x : Ban ℂ S) (P : Idx) :
    IsGood (fun N => (Ban.π _ 0 : JetObj (P.n N) x ⟶ x)) :=
  HasRate.of_bound 0 (by simp [Negl])

lemma exists_head (X : Entire (Ban ℂ S)) (d : Disk) :
    ∃ g : G i X d ⟶ (asFunctor i).obj X.base,
      ∀ c : Round d, inc i X c ≫ g = asMap i (good_head _ c.toIdx) := by
  refine desc (fun c => asMap i (good_head _ c.toIdx)) ?_
  intro a b h
  rw [hop, jumpJet_app, ← asMap_comp]
  refine asMap_congr fun N => ?_
  simpa [v,Idx.n] using jump_v (n := a.n N) (m := b.n N) X.base (a.concentric b) 0

/-- Evaluation at the center. -/
def head (X : Entire (Ban ℂ S)) (d : Disk) := (exists_head i X d).choose

lemma head_inc (c : Round d) :
    inc i X c ≫ head i X d = asMap i (good_head _ c.toIdx) :=
  (exists_head _ _ _).choose_spec c

lemma const_inc (c : Round d) :
    const i d X = asMap i (good_ι c.toIdx X.base) ≫ inc i X c :=
  (constJet_ι i c.ok X).symm

lemma const_head (X : Entire (Ban ℂ S)) (d : Disk) :
    const i d X ≫ head i X d = 𝟙 _ := by
  rw [const_inc i (Classical.arbitrary _), Category.assoc, head_inc,
    ← asMap_comp]
  exact (asMap_congr fun _ => Ban.ι_π_self ..).trans (asMap_id ..)

theorem const_mono (X : Entire (Ban ℂ S)) (d : Disk) : Mono (const i d X) :=
  mono_of_mono_fac (const_head i X d)

def freeze (n : ℕ) : JetObj n x ⟶ JetObj n x :=
  if h : 0 < n then Ban.π _ ⟨0,h⟩ ≫ Ban.ι (fun _ : Fin n => x) ⟨0,h⟩ else 0

omit [S.Saturated] in
lemma freeze_succ (n) : freeze x (n+1) = Ban.π _ 0 ≫ Ban.ι _ 0 := by
  rw [freeze, _root_.dite_eq_left (by omega)]
  rfl

lemma head_reads (X : Entire (Ban ℂ S)) (d : Disk) :
    Reads (head i X d ≫ const i d X) (fun _ => freeze X.base) := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · simpa only [Idx.n, freeze_succ] using (good_head X.base c.toIdx).comp (good_ι _ _)
  rw [← Category.assoc, head_inc, const_inc i c, ← Category.assoc, ← asMap_comp]

omit [S.Saturated] in
lemma u_zero (x : Ban ℂ S) (P : Idx) (n : ℕ) :
    u x P (0 : Fin (n+1)) = Ban.ι (fun _ : Fin (n+1) => x) 0 := by simp [u]

lemma Lower.const_zero (L : Lower d) (h : ∀ k, L.a 0 k = 0) :
    const i d X ≫ L.slide i X = 0 := by
  let c := Classical.arbitrary (Round d)
  rw [const_inc i c, Category.assoc, (L.reads i X).step, ← Category.assoc, ← asMap_comp]
  refine Eq.trans (congrArg (· ≫ inc i X c)
    ((asMap_congr fun N => ?_).trans (asMap_zero ..))) zero_comp
  refine v_ext X.base c.toIdx fun k => ?_
  rw [← u_zero _ c.toIdx, Category.assoc, L.read, Fin.val_zero, h, zero_smul, zero_comp]

/-- Formal differentiation shifts unscaled Taylor coefficients. -/
def differential (d : Disk) : Lower d where
  a j k := if k+1 = j then j else 0
  triangular j k h := _root_.ite_eq_right (by omega)
  moderate P _ _ := by
    have h := P.pos
    refine ⟨P.disk.r⁻¹, by positivity, fun j k => ?_⟩
    split
    · subst j
      rw [norm_div, norm_mul, norm_pow, norm_pow, pow_succ, r,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, Complex.norm_natCast]
      rw [mul_comm _ P.disk.r, mul_div_mul_right _ _ (pow_ne_zero k h.ne'),
        mul_comm _ (_+1 : ℝ), ← div_eq_mul_inv]
      gcongr
      linarith
    · rw [zero_mul, zero_div, norm_zero]
      positivity

omit [S.Saturated] in
lemma u_differential (P : Idx) (j : Fin n) :
    u x P j ≫ (differential d).step x P n =
      (j.val : ℂ) • u x P ⟨j.val-1,by omega⟩ := by
  refine v_ext x P fun k => ?_
  rw [Category.assoc, Lower.read, smul_comp, u_v, smul_smul, differential]
  simp only
  obtain h | h := eq_or_ne j.val 0
  · simp [h]
  simp only [show k.val+1 = j.val ↔ j.val-1 = k.val by omega]
  split <;> simp

omit [S.Saturated] in
lemma differential_v (P : Idx) (k : Fin n) (h : k.val+1 < n) :
    (differential d).step x P n ≫ v x P k =
      (↑k.val+1 : ℂ) • v x P ⟨k.val+1,h⟩ := by
  refine u_ext x P fun j => ?_
  rw [Lower.read, comp_smul, u_v, smul_smul, differential]
  simp only
  split
  · rename_i h
    rw [_root_.ite_eq_left h.symm, ← h, Nat.cast_add, Nat.cast_one, mul_one]
  · rename_i h
    rw [_root_.ite_eq_right (Ne.symm h), mul_zero]

def derivative (X : Entire (Ban ℂ S)) (d : Disk) : G i X d ⟶ G i X d :=
  (differential d).slide i X

lemma derivative_const {x y : Ban ℂ S} {f : x ⟶ y} (hf : Tame f) :
    (O i d).map (Entire.const hf) ≫ derivative i (Entire.of y) d =
      derivative i (Entire.of x) d ≫ (O i d).map (Entire.const hf) :=
  (differential d).natural i hf

/-- Leibniz rule in commutator form, checked via unscaled Taylor
coefficients at the disk center. -/
lemma derivative_rule (f g : X ⟶ Y)
    (h : ∀ j, chart d g j = (j+1 : ℂ) • chart d f (j+1)) :
    (O i d).map f ≫ derivative i Y d - (derivative i X d ≫ (O i d).map f) =
      (O i d).map g := by
  apply Reads.trim (((Reads.map i d f).comp ((differential d).reads i _)).sub
    (((differential d).reads i _).comp (Reads.map i d f))) (Reads.map i d _)
  intro b n j k _ hk
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, differential_v _ _ _ hk,
    comp_smul, comp_smul, Category.assoc, ← Category.assoc _ ((differential _).step ..),
    u_differential, smul_comp, j_entry, j_entry, j_entry]
  simp only
  obtain hj | hj := eq_or_ne j.val 0
  · simp [hj,h]
  simp only [show j.val-1 ≤ k.val ↔ j.val ≤ k.val+1 by omega,
    show k.val-(j.val-1) = k.val+1-j.val by omega, ← sub_smul]
  split
  · split
    · rw [h, Nat.cast_sub (by omega),
        show k.val+1-j.val = (k.val-j.val)+1 by omega,
        add_sub_right_comm]
    · rw [show j.val = k.val+1 by omega, Nat.cast_add, Nat.cast_one, sub_self, zero_smul]
  · rw [_root_.ite_eq_right (by omega), smul_zero]

end Slide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
