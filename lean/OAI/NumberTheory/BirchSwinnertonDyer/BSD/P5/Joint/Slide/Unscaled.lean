module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Germs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-! # Unscaled Taylor coefficients on concentric charts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

namespace Slide

open Germ Precision Filter Limits

variable {S : Probe} [S.Saturated] {d : Disk}
variable (i : Index) (x : Ban ℂ S) (X : Entire (Ban ℂ S))

variable {P Q : Idx} {n m : ℕ}

abbrev r (P : Idx) : ℂ := P.disk.r
abbrev jetX (x : Ban ℂ S) (n : ℕ) := JetObj n x
abbrev jets (x : Ban ℂ S) (P : Idx) := fun N => JetObj (P.n N) x

/-- Unscaled Taylor coordinates (column). -/
def u (P : Idx) (j : Fin n) : x ⟶ JetObj n x :=
  r P ^ j.val • Ban.ι (fun _ => x) j

/-- Unscaled Taylor coordinates (readout). -/
def v (P : Idx) (k : Fin n) : JetObj n x ⟶ x :=
  (r P ^ k.val)⁻¹ • Ban.π _ k

open Linear

section
omit [S.Saturated]

lemma u_ext (P : Idx) {y : Ban ℂ S} {f g : JetObj n x ⟶ y}
    (h : ∀ j, u x P j ≫ f = u x P j ≫ g) : f = g := by
  simp only [u, smul_comp] at h
  exact Ban.pi_ext' fun j => smul_right_injective _ (pow_ne_zero _ P.cast_ne_zero) (h j)

lemma v_ext (P : Idx) {y : Ban ℂ S} {f g : y ⟶ JetObj n x}
    (h : ∀ k, f ≫ v x P k = g ≫ v x P k) : f = g := by
  simp only [v, comp_smul] at h
  exact Ban.pi_ext fun k =>
    smul_right_injective _ (inv_ne_zero (pow_ne_zero _ P.cast_ne_zero)) (h k)

lemma u_v (P : Idx) (j k : Fin n) :
    u x P j ≫ v x P k = (if j.val = k.val then (1 : ℂ) else 0) • 𝟙 _ := by
  rw [u, v, smul_comp, comp_smul]
  obtain rfl|h := eq_or_ne j k
  · rw [_root_.ite_eq_left rfl, one_smul, smul_inv_smul₀ (pow_ne_zero _ P.cast_ne_zero), Ban.ι_π_self]
  · rw [_root_.ite_eq_right (fun e => h (Fin.ext e)), Ban.ι_π_ne _ h, smul_zero, smul_zero, zero_smul]

end

lemma jump_entry (e : P.disk.c = Q.disk.c) (j : Fin n) (k : Fin m) :
    u x P j ≫ jump P Q n m x ≫ v x Q k =
      (if j.val = k.val then (1 : ℂ) else 0) • 𝟙 _ := by
  rw [u, v, comp_smul, comp_smul, smul_comp, entry_jump, Idx.relC_zero e,
    Formal.bin_zero_left]
  split
  · rename_i h
    rw [_root_.ite_eq_left h.symm, h, smul_smul (r P ^ j.val), ← mul_pow, Idx.radius_rel', smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ Q.cast_ne_zero)]
  · rename_i h
    rw [_root_.ite_eq_right (Ne.symm h), zero_smul, smul_zero, smul_zero]

lemma u_jump (e : P.disk.c = Q.disk.c) (j : Fin n) (h : j.val < m) :
    u x P j ≫ jump P Q n m x = u x Q ⟨j.val,h⟩ := by
  refine v_ext x Q fun k => ?_
  rw [Category.assoc, jump_entry _ e, u_v]

lemma jump_v (e : P.disk.c = Q.disk.c) (k : Fin m) :
    jump P Q n m x ≫ v x Q k =
      if h : k.val < n then v x P ⟨k.val,h⟩ else 0 := by
  refine u_ext x P fun j => ?_
  rw [jump_entry _ e]
  symm; split
  · rw [u_v]
  · rw [_root_.ite_eq_right (by omega), zero_smul, comp_zero]

/-- Column finite, degree non-increasing, moderate on each chart. -/
structure Lower (d : Disk) where
  a : ℕ → ℕ → ℂ
  triangular (j k) : j < k → a j k = 0
  moderate (P : Idx) : P.Over d → P.disk.c = d.c →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k, ‖a j k * r P ^ k / r P ^ j‖ ≤ C * (j+1 : ℝ)

namespace Lower

variable (L : Lower d)

def entry (P : Idx) (j k : ℕ) := L.a j k * r P ^ k / r P ^ j

omit [S.Saturated] in
def step (P : Idx) (n : ℕ) : JetObj n x ⟶ JetObj n x :=
  Ban.liftPi fun k => Ban.descPi fun j => L.entry P j k • 𝟙 x

omit [S.Saturated] in
lemma read (P : Idx) (j k : Fin n) :
    u x P j ≫ L.step x P n ≫ v x P k = L.a j k • 𝟙 x := by
  rw [u, v, step, smul_comp, comp_smul, comp_smul,
    Ban.liftPi_π, Ban.ι_descPi, smul_smul, smul_smul, entry]
  congr 1
  field_simp [P.cast_ne_zero]

lemma step_jump (e : P.disk.c = Q.disk.c) (h : n ≤ m) :
    L.step x P n ≫ jump P Q n m x = jump P Q n m x ≫ L.step x Q m := by
  refine u_ext x P fun j => v_ext x Q fun k => ?_
  rw [Category.assoc, Category.assoc, jump_v x e, ← Category.assoc _ (jump ..),
    u_jump x e j (by omega), Category.assoc, read]
  split
  · rw [read]
  · rw [comp_zero, comp_zero, L.triangular _ _ (by simp; omega), zero_smul]

open Topology

private lemma lin_le (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, a * n + b ≤ Real.exp (t * n) := by
  have h0 : Tendsto (fun n : ℕ => t * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ht
  have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h0).const_mul (a/t)).add
    (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h0).const_mul b)
  filter_upwards [h.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp))] with n hn
  simp only [Function.comp_def, pow_one, pow_zero, one_mul,
    ← mul_assoc, div_mul_cancel₀ _ ht.ne', ← add_mul, Real.exp_neg] at hn
  rw [← div_eq_mul_inv] at hn
  exact ((div_lt_one (Real.exp_pos _)).mp hn).le

private lemma scaled (P : Idx) (C : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, C * (P.n n) ≤ Real.exp (t * n) := by
  simpa [Idx.n, mul_add, mul_assoc] using lin_le (C * P.k) C ht

lemma good (hp : P.Over d) (ep : P.disk.c = d.c) :
    IsGood (fun N => L.step x P (P.n N)) := by
  obtain ⟨C, hC, h⟩ := L.moderate P hp ep
  intro t ht
  apply Negl.mono (Negl.const ENNReal.zero_ne_top)
  filter_upwards [scaled P C (half_pos ht), scaled P 1 (half_pos ht)] with N hb hN
  rw [nonpos_iff_eq_zero, step, Ban.ocost_liftPi_eq_zero]
  intro k
  rw [Ban.descPi_eq_sum]
  apply nonpos_iff_eq_zero.mp
  refine (ocost_sum _ _ (fun _ => t/2*N) ?_).trans ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_mul] at hN
    refine (mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine Finset.sum_nonpos fun j _ => ?_
    rw [Ban.ocost_π_comp]
    refine (ocost_smul _ _ (s := 0) ?_).trans_eq (ocost_id _ le_rfl)
    rw [Real.exp_zero,mul_one]
    refine (h _ _).trans ((mul_le_mul_of_nonneg_left ?_ hC).trans hb)
    exact_mod_cast j.isLt

end Lower

/-! Descending along concentric charts. -/

structure Round (d : Disk) extends Idx where
  ok : toIdx.Over d
  center : disk.c = d.c

lemma cofinal (h : P.Over d) (k : Q.Over d) :
    ∃ c : Round d, P.Steps c.toIdx ∧ Q.Steps c.toIdx := by
  obtain ⟨a,b,-,t⟩ := Charts.exists_cofinal d
  obtain ⟨n,h,k⟩ := ((t P h).and (t Q k)).exists
  exact ⟨⟨(a n).1,(a n).2,b n⟩,h,k⟩

instance (d) : Nonempty (Round d) := by
  obtain ⟨_,h⟩ := Classical.arbitrary (Charts d)
  obtain ⟨c,-⟩ := cofinal h h
  exact ⟨c⟩

lemma Round.concentric (a b : Round d) : a.disk.c = b.disk.c :=
  a.center.trans b.center.symm

abbrev jObj (P : Idx) := (asJet i P).obj X
abbrev G (d : Disk) := (O i d).obj X

abbrev hop (h : P.Over Q.disk) := (jumpJet i h).app X
abbrev inc (c : Round d) := (Germ.ι i c.ok).app X

@[reassoc]
lemma hop_trans {R : Idx} (h : P.Over Q.disk) (k : Q.Over R.disk) :
    hop i X h ≫ hop i X k = hop i X (h.mono k.inside.le) :=
  NatTrans.congr_app (jumpJet_trans _ _ _) _

@[reassoc]
lemma hop_inc {a b : Round d} (h : a.toIdx.Over b.disk) :
    hop i X h ≫ inc i X b = inc i X a :=
  NatTrans.congr_app (jumpJet_ι _ h b.ok) _

variable {i X} {z : (i.site S).RAb}

lemma round_ext {f g : G i X d ⟶ z} (h : ∀ c, inc i X c ≫ f = inc i X c ≫ g) : f = g := by
  apply Germ.hom_ext
  intro P p
  obtain ⟨c,k,-⟩ := cofinal p p
  rw [← NatTrans.congr_app (jumpJet_ι i k.1 c.ok) X, NatTrans.comp_app]
  exact (Category.assoc ..).trans ((congrArg (_ ≫ ·) (h c)).trans (Category.assoc ..).symm)

lemma desc (f : (c : Round d) → (jObj i X c.toIdx ⟶ z))
    (hf : ∀ (a b : Round d) (h : a.toIdx.Steps b.toIdx), hop i X h.1 ≫ f b = f a) :
    ∃ g : G i X d ⟶ z, ∀ c, inc i X c ≫ g = f c := by
  choose r hr _ using fun (P : Idx) (p : P.Over d) => cofinal p p
  let g (P : Idx) (p : P.Over d) := hop i X (hr P p).1 ≫ f (r P p)
  have eq (P : Idx) (p : P.Over d) (c : Round d) (h : P.Steps c.toIdx) :
      hop i X h.1 ≫ f c = g P p := by
    obtain ⟨b,s,t⟩ := cofinal c.ok (r P p).ok
    unfold g
    rw [← hf _ _ s, ← hf _ _ t, hop_trans_assoc, hop_trans_assoc]
  have k (P Q : Idx) (p : P.Over d) (q : Q.Over d) (u : P ⟶ Q) :
      ((diagram i).obj X).map u ≫ g Q q = g P p := by
    rcases Idx.le_iff.mp u.le with rfl|h
    · rw [show u = 𝟙 P from rfl, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [show u = homOfLE h.le from rfl, diagram_obj_map _ _ h, ← eq P p _ (h.trans (hr Q q))]
    exact hop_trans_assoc ..
  refine ⟨Germs.desc _ k, fun c => (Germs.ι_desc _ k _).trans ?_⟩
  exact hf _ _ (hr _ c.ok)

variable {Y Z : Entire (Ban ℂ S)}

structure Reads (g : G i X d ⟶ G i Y d)
    (a : Round d → (n : ℕ) → (JetObj n X.base ⟶ JetObj n Y.base)) : Prop where
  good (c : Round d) : IsGood (fun N => a c (c.n N))
  step (c : Round d) : inc i X c ≫ g = asMap i (good c) ≫ inc i Y c

namespace Reads

variable {g g' : G i X d ⟶ G i Y d} {h : G i Y d ⟶ G i Z d}
    {a a' : Round d → (n : ℕ) → (JetObj n X.base ⟶ JetObj n Y.base)}
    {b : Round d → (n : ℕ) → (JetObj n Y.base ⟶ JetObj n Z.base)}

lemma comp (u : Reads g a) (v : Reads h b) :
    Reads (g ≫ h) (fun c n => a c n ≫ b c n) :=
  ⟨fun c => (u.good c).comp (v.good c), fun c => by
    rw [← Category.assoc, u.step, Category.assoc, v.step,
      ← Category.assoc _ (asMap _ (v.good c)), ← asMap_comp]⟩

lemma sub (u : Reads g a) (v : Reads g' a') :
    Reads (g - g') (fun c n => a c n - a' c n) :=
  ⟨fun c => (u.good c).sub (v.good c), fun c => by
    rw [Preadditive.comp_sub, u.step, v.step, ← Preadditive.sub_comp, ← asMap_sub]⟩

lemma map (i : Index) (d : Disk) (f : X ⟶ Y) :
    Reads ((O i d).map f) (fun c n => jAt c.toIdx n f) :=
  ⟨fun _ => good_jAt _ _, fun c => ((Germ.ι i c.ok).naturality f).symm⟩

lemma id (i : Index) (X : Entire (Ban ℂ S)) (d : Disk) :
    Reads (𝟙 (G i X d)) (fun _ _ => 𝟙 _) := by
  simpa only [jAt_id, CategoryTheory.Functor.map_id] using map i d (𝟙 X)

lemma exact_eq (u : Reads g a) (v : Reads g' a') (e : ∀ c n, a c n = a' c n) :
    g = g' := by
  obtain rfl : a = a' := funext fun c => funext (e c)
  exact round_ext fun c => (u.step c).trans (v.step c).symm

end Reads

lemma Lower.exists_slide (L : Lower d) (i : Index) (X : Entire (Ban ℂ S)) :
    ∃ g : G i X d ⟶ G i X d,
      Reads g (fun c => L.step X.base c.toIdx) := by
  let f (c : Round d) := asMap i (L.good X.base c.ok c.center)
  refine (desc (i := i) (X := X) (d := d) (fun c => f c ≫ inc i X c) ?_).imp fun g h =>
    ⟨fun c => L.good _ c.ok c.center, h⟩
  intro a b h
  have e : f a ≫ hop i X h.1 = hop i X h.1 ≫ f b := by
    unfold f hop
    rw [jumpJet_app, ← asMap_comp, ← asMap_comp]
    exact asMap_congr fun N => L.step_jump _ (a.concentric b) (Idx.n_le h.le N)
  rw [← Category.assoc, ← e, Category.assoc, hop_inc]

def Lower.slide (L : Lower d) (i : Index) (X : Entire (Ban ℂ S)) :
    G i X d ⟶ G i X d :=
  (L.exists_slide i X).choose

lemma Lower.reads (L : Lower d) (i : Index) (X : Entire (Ban ℂ S)) :
    Reads (L.slide i X) (fun c => L.step X.base c.toIdx) :=
  (L.exists_slide i X).choose_spec

private lemma taller (a : Round d) :
    ∃ b c : Round d, a.toIdx.Over b.disk ∧ b.toIdx.Over c.disk ∧ a.k < b.k ∧ c.k < b.k := by
  obtain ⟨b, h, -⟩ := cofinal a.ok a.ok
  obtain ⟨c, k, -⟩ := cofinal b.ok b.ok
  obtain ⟨P, u, e, l⟩ := Idx.exists_disk k.1.inside (max a.k c.k + 1)
  refine ⟨⟨P, u.mono c.ok.inside.le, by rw [e,b.center]⟩, c, ?_, u, ?_, ?_⟩
  · change a.toIdx.Over P.disk
    rw [e]
    exact h.1
  · exact lt_of_le_of_lt (le_max_left _ _) l
  · exact lt_of_le_of_lt (le_max_right _ _) l

/-- Equality on germs: can ignore the final row **and** column of
the two readings. Read on a taller chart than either the input or
the subsequent restriction. -/
lemma Reads.trim {g g' : G i X d ⟶ G i Y d}
    {f f' : Round d → (n : ℕ) → (JetObj n X.base ⟶ JetObj n Y.base)}
    (r : Reads g f) (s : Reads g' f')
    (e : ∀ (b : Round d) (n) (j k : Fin n), j.val+1 < n → k.val+1 < n →
      u X.base b.toIdx j ≫ f b n ≫ v Y.base b.toIdx k =
        u X.base b.toIdx j ≫ f' b n ≫ v Y.base b.toIdx k) :
    g = g' := by
  refine round_ext fun a => ?_
  obtain ⟨b, c, h, t, l, m⟩ := taller a
  have q : hop i X h ≫ asMap i (r.good b) ≫ hop i Y t =
      hop i X h ≫ asMap i (s.good b) ≫ hop i Y t := by
    simp only [hop, jumpJet_app, ← asMap_comp]
    apply asMap_congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine u_ext X.base a.toIdx fun j => v_ext Y.base c.toIdx fun k => ?_
    have hj := j.isLt.trans_le (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right l hN))
    have hk := k.isLt.trans_le (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right m hN))
    simp only [← Category.assoc, u_jump _ (a.concentric b) j (Nat.lt_succ_of_lt hj)]
    simp only [Category.assoc, jump_v _ (b.concentric c), _root_.dite_eq_left (Nat.lt_succ_of_lt hk)]
    exact e _ _ _ _ (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hk)
  rw [← hop_inc _ _ h, Category.assoc, Category.assoc, r.step, s.step]
  simpa only [Category.assoc, hop_inc] using q =≫ inc i Y c

end Slide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
