module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Raw
public import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.UnaryAPI
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Linear
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.Cat.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HFrame
open Sheet Filter Arr Mold

attribute [local wt] Coh.Reading.map_src Coh.Reading.map_tgt

variable (W : Coh) [W.Coords] (E : Curve)
variable {A B C : HMat ℕ} {s t : Finset ℕ}

variable [FrameAPI] [Kit] [Curve.WidthRank]

lemma Pos.iso (ha : Pos A) : W.Isom (raw W E A) (W.horiz E A) (g W E A) :=
  ha.elim fun _ ha => g_iso W E ha

lemma send_conj (ha : Pos A) (hb : Pos B) (f : Op E) :
    Conj (g W E A) (g W E B) (W.lit.map (mat E A B f)) (W.hsend E A B f) := by
  have a := (ha.iso W E).on
  have b := (hb.iso W E).on
  refine ⟨by wt, by wt, (ha.iso W E).iso, (hb.iso W E).iso, ?_⟩
  rwₒ [send, comp_assoc, comp_assoc, (ha.iso W E).iso.inv_comp, comp_id]

lemma send_id (ha : A.PD s) :
    W.hsend E A A (fun _ => LinearMap.id) = (W.η.ob (W.horiz E A)).id := by
  have a := (g_iso W E ha).on
  rwₒ [send, mat_id, W.lit.map_id (good E ha), id_comp, (g_iso W E ha).iso.comp_inv, a.tgt]

omit [Curve.WidthRank] in
lemma valid_id (ha : Pos A) : Valid E A A (fun _ => LinearMap.id) := by
  refine ⟨ha, ha, .of_forall (fun _ _ => id), ?_⟩
  rw [mat_id]
  exact Mat.global_id (ha.good E)

variable {E} {f k : Op E}

namespace Valid

lemma conj (hf : Valid E A B f) :
    Conj (g W E A) (g W E B) (W.lit.map (mat E A B f)) (W.hsend E A B f) :=
  send_conj W E hf.src hf.tgt f

section
omit [Kit] [Curve.WidthRank]

lemma send_congr (hf : Valid E A B f)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, f D x = k D x) :
    W.hsend E A B f = W.hsend E A B k := by
  rw [send, send, W.lit.map_congr hf.ok (hf.src.mat_congr B h)]

omit [FrameAPI]

lemma send_add (hf : Valid E A B f) (hk : Valid E A B k) :
    W.hsend E A B (f+k) = W.hsend E A B f + W.hsend E A B k := by
  rwₒ [send, mat_add, W.lit.map_add hf.ok hk.ok, add_comp, comp_add, send, send]

lemma send_smul (hf : Valid E A B f) (x : KB) :
    W.hsend E A B (x • f) = x • W.hsend E A B f := by
  rw [send, mat_smul, W.lit_smul hf.ok, Arr.smul_comp, Arr.comp_smul, send]

end

lemma send_comp (hk : Valid E B C k) (hf : Valid E A B f) :
    W.hsend E B C k ⊚ W.hsend E A B f = W.hsend E A C (HFrame.comp k f) := by
  have a := (hf.src.iso W E).on
  have b := (hf.tgt.iso W E).on
  have c := (hk.tgt.iso W E).on
  apply (hf.conj W).leftIso.epi.cancel (by wt) (by wt)
  rwₒ [comp_assoc, ← (hf.conj W).eq, ← comp_assoc, ← (hk.conj W).eq,
    comp_assoc, ← ((hk.comp hf).conj W).eq, ← W.lit.map_comp hk.ok hf.ok,
    W.lit.map_congr (hk.ok.comp hf.ok) (hf.mat_comp C k)]

lemma send_tensor {A' B'} {s' t'} {f' : Op E}
    (hk : Valid E (A+A') (B+B') k) (hf : Valid E A B f) (hf' : Valid E A' B' f')
    (ha : A.PD s) (ha' : A'.PD s') (hs : Disjoint s s')
    (hb : B.PD t) (hb' : B'.PD t') (ht : Disjoint t t')
    (h : ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, ∀ y ∈ (E.dLine D A').sects,
      k D (x*y) = f D x * f' D y) :
    W.hsend E (A+A') (B+B') k = W.hsend E A B f * W.hsend E A' B' f' := by
  have i := global_join E ha ha' hs
  have j := global_join E hb hb' ht
  have aa := (hf.src.iso W E).on
  have bb := (hf.tgt.iso W E).on
  have aa' := (hf'.src.iso W E).on
  have bb' := (hf'.tgt.iso W E).on
  have gaa := (hk.src.iso W E).on
  have gbb := (hk.tgt.iso W E).on
  have haa := horiz_add W E ha ha' hs
  apply ((hf.conj W).leftIso.mul (hf'.conj W).leftIso).epi.cancel _ (by wt)
  · rwₒ [← comp_mul_comp, ← (hf.conj W).eq, ← (hf'.conj W).eq, comp_mul_comp,
      ← g_join W E ha ha' hs, ← g_join W E hb hb' ht, ← comp_assoc, ← (hk.conj W).eq,
      comp_assoc, ← W.lit.map_comp hk.ok i, W.lit.map_congr (hk.ok.comp i)
        (mat_join E ha ha' hb hb' hf.run hf'.run h),
      W.lit.map_comp j (hf.ok.ten hf'.ok), W.lit.map_ten hf.ok hf'.ok, ← comp_assoc]
  · rw [tgt_mul, aa.tgt, aa'.tgt, W.src_hsend, haa, W.η.ob_mulT]

lemma integral (hf : Valid E A B f) {c : ℝ} (h : Cost (mat E A B f) c) :
    W.Integral (W.horiz E A) ((W.place none).shift c (W.horiz E B)) (W.hsend E A B f) := by
  have i := W.lit.all_integral hf.ok h.pays
  rw [W.lit_line] at i
  rw [send]
  exact ((hf.tgt.iso W E).toIntegral.shift _ _).comp (i.comp (hf.src.iso W E).inv.toIntegral)

lemma integral_zero (hf : Valid E A B f) (h : Cost (mat E A B f) 0) :
    W.Integral (W.horiz E A) (W.horiz E B) (W.hsend E A B f) := by
  simpa using hf.integral W h

lemma arr_send {W V : Coh} [W.Coords] [V.Coords] (F : W.Map V) [F.Coords]
    (hf : Valid E A B f) : F.g.arr (W.hsend E A B f) = V.hsend E A B f := by
  obtain ⟨_,ha⟩ := hf.src
  obtain ⟨_,hb⟩ := hf.tgt
  have a := (hf.src.iso W E).on
  have b := (hf.tgt.iso W E).on
  rwₒ [send, F.g.arr_compT, F.g.arr_compT, F.g.arr_invT (hf.conj W).leftIso,
    F.lit_map hf.ok, arr_g E F ha, arr_g E F hb, send]

/-! ## Transfer -/

omit [FrameAPI] [Kit] [Curve.WidthRank] in
private lemma conj_pair {C : Sheet} {a b x y x' y' : C.Arr}
    (h : Conj a b x x') (k : Conj a b y y') :
    Conj a (b ⊞ b) (x.pair y) (x'.pair y') where
  on := by wt
  on' := by wt
  leftIso := h.leftIso
  rightIso := h.rightIso.plus h.rightIso
  eq := by rwₒ [plus_pair, h.eq, k.eq, pair_comp]

lemma mono_pair (hf : Valid E A B f) (hk : Valid E A B k)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, f D x = 0 → k D x = 0 → x = 0) :
    ((W.hsend E A B f).pair (W.hsend E A B k)).Mono := by
  rw [← (conj_pair (hf.conj W) (hk.conj W)).mono_iff, ← W.lit.map_pair hf.ok hk.ok]
  apply W.lit.mono_map (hf.ok.pair hk.ok)
  filter_upwards [hf.pair_kernel hk h] with D H v
  rw [Mat.mulVec_pair_eq_zero]
  exact fun p => H v p.1 p.2

lemma mono_send (hf : Valid E A B f)
    (h : ∀ᶠ D in divFilter, ∀ x ∈ (E.dLine D A).sects, f D x = 0 → x = 0) :
    (W.hsend E A B f).Mono := by
  rw [← (hf.conj W).mono_iff]
  apply W.lit.mono_map hf.ok
  exact (hf.pair_kernel hf (h.mono fun _ H _ hx ex _ => H _ hx ex)).mono fun _ H v p => H v p p

end Valid

lemma send_image_le {ι : Type} [Fintype ι] {C : ι → HMat ℕ} {p : ι → Op E}
    (hf : Valid E A B f) (hp : ∀ i, Valid E (C i) B (p i))
    (h : ∀ᶠ D in divFilter,
      LinearMap.range (mat E A B f D).mulVecLin ≤ Finset.univ.sup fun i =>
        LinearMap.range (mat E (C i) B (p i) D).mulVecLin) :
    (W.hsend E A B f).im ≤ Finset.univ.sup fun i => (W.hsend E (C i) B (p i)).im := by
  have q := (g W E B).map_mono (W.lit.im_le_sup Finset.univ (fun i => mat E (C i) B (p i))
    (fun i _ => (hp i).ok) hf.ok h)
  rw [map_finset_sup, (hf.conj W).im] at q
  exact q.trans (Finset.sup_mono_fun (fun i _ => ((hp i).conj W).im.le))

end OAI.NumberTheory.BSD.RADCOM.HFrame

namespace OAI.NumberTheory.BSD.RADCOM.HFrame

/-! ## Unary coordinates -/

open Sheet Filter

variable (W : Coh) [W.Coords] (E : Curve)
variable {p q : ℚ}

abbrev axis (i : ℕ) (p : ℚ) := p • HMat.diagId {i}

lemma pd_axis (i : ℕ) (hp : 0 < p) : (axis i p).PD {i} :=
  (HMat.PD.diagId _).rat_smul hp

variable [BandBasis]

lemma reg_axis (i : ℕ) (hp : 0 < p) :
    reg E (axis i p) = ⟨.unary p, fun D => E.axisFrame i (usize p D)⟩ := by
  rw [reg_eq E (pd_axis i hp), Finset.card_singleton,
    axis, ← Rat.cast_smul_eq_qsmul ℝ, ← QMat.sq_unitRow,
    funext (E.frame_axis i (w := p) (by positivity))]
  exact Reg.ofFrames_plain 1 (fun D => E.axisFrame i (usize p D)) (fun _ => E.axisFrame_proj ..)

@[expose] def axMat (i j : ℕ) (p q : ℚ) (f : Op E) :
    (Mold.unary p).Mat (.unary q) :=
  fun D => (E.axisFrame i (usize p D)).mat (E.axisFrame j (usize q D)) (f D)

lemma Valid.axMat {E : Curve} {i j : ℕ} {f} (hp : 0 < p) (hq : 0 < q)
    (hf : Valid E (axis i p) (axis j q) f) :
    (HFrame.axMat E i j p q f).Global ⊤ := by
  have h := hf.ok
  unfold mat sh at h
  rw [reg_axis E i hp, reg_axis E j hq] at h
  exact h

variable [FrameAPI]

lemma axisFrame_for (i : ℕ) (hp : 0 < p) :
    ∀ᶠ D in divFilter, (E.axisFrame i (usize p D)).For (E.dLine D (axis i p)) := by
  have h := frame_for E (pd_axis i hp)
  unfold fr at h
  rw [reg_axis E i hp] at h
  exact h

variable [Kit] [Curve.WidthRank]

lemma e_axis (i : ℕ) (hp : 0 < p) :
    e W E (axis i p) = W.unaryIn i p := by
  rw [(normal W E).singleton (pd_axis i hp)]
  change (W.lit.obj (sh ..)).enter _ = _
  rw [sh, reg_axis E i hp]
  rfl

lemma horiz_axis (i : ℕ) (hp : 0 < p) : W.horiz E (axis i p) = W.unary i p := by
  rw [← tgt_e, e_axis W E i hp, W.tgt_unaryIn]

lemma conj_axis (i j : ℕ) (hp : 0 < p) (hq : 0 < q) (f : Op E) :
    Arr.Conj (W.η.arr (W.unaryIn i p)) (W.η.arr (W.unaryIn j q))
      (W.lit.map (axMat E i j p q f)) (W.hsend E (axis i p) (axis j q) f) := by
  have h := send_conj W E ⟨_, pd_axis i hp⟩ ⟨_, pd_axis j hq⟩ f
  unfold g mat sh at h
  rw [e_axis W E i hp, e_axis W E j hq, reg_axis E i hp, reg_axis E j hq] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.HFrame
