module
public import OAI.NumberTheory.BSD.C10.Project.Grow
import OAI.NumberTheory.BSD.C10.Project.Wire
import OAI.NumberTheory.BSD.C10.Project.Cone
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.C09.Quaternion.Sums
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Matrix Quaternion

namespace OAI.NumberTheory.BSD.C10

open Sum QHerm

namespace Project

theorem QHerm_factor {J : Type} [DecidableEq J] [Fintype J]
    {T : QHerm J} (h : 0 ≤ T) : ∃ F : Matrix J J ℍ, cong 1 F = T := by
  obtain ⟨y,rfl⟩ := exists_sum_rankOne h
  obtain ⟨F,-,hF⟩ := as_probe_matrix y
  exact ⟨F,hF⟩

theorem QHerm_inv_one {J : Type} [DecidableEq J] [Fintype J] :
    (1 : QHerm J)⁻¹ = 1 :=
  ext (Ring.inverse_one _)

variable {I : Idx}

private theorem recall_factor {T : QHerm I} (h : 0 ≤ T) :
    ∃ (R : Matrix (I ⊕ I) I ℍ) (r : ℝ), 0 ≤ r ∧
      cong 1 Rᴴ = r • 1 ∧ (cong 1 R).submatrix inl = T := by
  obtain ⟨F, rfl⟩ := QHerm_factor h
  let r := ‖cong 1 Fᴴ‖
  obtain ⟨G, hG⟩ := QHerm_factor (sub_nonneg.mpr (le_norm_smul (cong 1 Fᴴ)))
  refine ⟨Matrix.fromRows F Gᴴ, r, norm_nonneg _, ?_, ?_⟩
  · suffices cong 1 (Matrix.fromRows F Gᴴ)ᴴ = cong 1 Fᴴ + cong 1 G by
      rw [this, hG, add_sub_cancel]
    apply ext
    rw [cong_m, Matrix.conjTranspose_conjTranspose, one_m, Matrix.mul_one, Axial.adj_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  · rw [Axial.cong_fromRows]
    rfl

/-- Auxiliary queries on two banks of fresh anchors with covariance `c`.
Their residual is exactly identity, and the install shifts old entries
as desired when they are linked to the first bank. -/
theorem recall_relay {T : QHerm I} (h : 0 ≤ T) {c : ℝ} (hc : 0 ≤ c) :
    ∃ s : AuxList (I.sum I), s.res (c • 1) = 1 ∧
      (s.tilt (c • 1)).submatrix inl = T := by
  obtain ⟨R, r, hr, hR, hT⟩ := recall_factor h
  let d := 1 + c * r
  let s := AuxList.ofMatrix (I.sum I) I R (fun _ => d) (fun _ => by unfold d; positivity)
  have Rs : s.R = R := AuxList.ofMatrix_R ..
  have Ds : s.D = d • 1 := diagonal_const d
  have hs : s.res (c • 1) = 1 := by
    rw [AuxList.res, Ds, Rs, cong_smul, hR, smul_smul]
    unfold d
    rw [add_smul, one_smul, add_sub_cancel_right]
  refine ⟨s, hs, ?_⟩
  rw [AuxList.tilt, hs, QHerm_inv_one, Rs, hT]

/-- How to use the tilt from `recall_relay`. -/
theorem cong_left_bank {A J : Type} [Fintype J] (T : QHerm (I ⊕ J))
    (C : Matrix A I ℍ) :
    T.cong (Matrix.fromCols C 0) = (T.submatrix inl).cong C := by
  classical
  rw [submatrix_eq_cong_one, cong_cong]
  congr 1
  ext a (i|j) : 1
  · simp [Matrix.mul_apply, Matrix.one_apply]
  · simp [Matrix.mul_apply]

end Project

end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10.PConfig

open QHerm

/-- An installation that can be used for projection along `f`. -/
structure Hatch {p q : PConfig} (f : p.Emb q) where
  install : q.Install
  over : p.Emb install.post
  hom : over.hom = f.hom.trans install.face.toHom

namespace Hatch

variable {p q : PConfig} {f : p.Emb q} (g : Hatch f)

@[simp] theorem over_anc : g.over.anc = f.anc := by
  rw [Emb.anc, g.hom]
  rfl

/-- At input `Y`, residual `rI` and post-install old covariance `X`.
We state these separately from the margin condition. -/
structure Exposes (Y : QHerm q.A) (r : ℝ) (X : QHerm p.A) : Prop where
  pos : 0 < r
  res : g.install.res Y = r • 1
  up : (g.install.up Y).submatrix g.over.anc = X

theorem Exposes.pd {g : Hatch f} {Y : QHerm q.A} {r : ℝ} {X : QHerm p.A}
    (h : g.Exposes Y r X) : (g.install.res Y).PD := by
  rw [h.res]
  exact pd_one.smul h.pos

/-- No installation cost (and therefore unchanged links). -/
def Free {ι : Type*} (Y : QHerm q.A) (M : Matrix q.A ι ℍ) : Prop :=
  (g.install.tilt Y).m * M = 0

theorem Free.jet {g : Hatch f} {ι : Type*} {Y : QHerm q.A} {M : Matrix q.A ι ℍ}
    (h : g.Free Y M) : g.install.jet Y * M = M := by
  rw [AuxList.jet, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
    add_zero]

/-- Post-installation links vanish in old rows. -/
def Frozen {ι : Type*} (Y : QHerm q.A) (M : Matrix q.A ι ℍ) : Prop :=
  (g.install.jet Y * M).submatrix g.over.anc id = 0

end Hatch

section Recall

variable (p : PConfig) {I : Idx}

/-- A single recall hatch works for arbitrary crosses and base covariances. -/
theorem exists_recall_hatch {c : ℝ} (hc : 1 ≤ c) {T : QHerm I} (hT : 0 ≤ T) :
    ∃ g : Hatch (p.toGrow (I.sum I)),
    (∀ (X : QHerm p.A) (C : Matrix p.A I ℍ),
      g.Exposes (X.block (Matrix.fromCols C 0) (c • 1)) 1 (X + T.cong C)) ∧
    ∀ Y (B : Matrix p.A I ℍ), g.Free Y (Matrix.fromRows B 0) := by
  obtain ⟨s, hs, hT⟩ := Project.recall_relay hT (zero_le_one.trans hc)
  have hc' := smul_le_smul_of_nonneg_right hc (pd_one (ι := (I.sum I))).nonneg
  rw [one_smul] at hc'
  have h : (s.res 1).PD := s.pd_res_of_le hc' (by rw [hs]; exact pd_one)
  let g : Hatch (p.toGrow (I.sum I)) :=
    ⟨p.spawn s h, p.spawnEmb s h, p.spawnEmb_hom s h⟩
  refine ⟨g, fun X C => ⟨zero_lt_one, ?_, ?_⟩, fun Y B =>
    p.spawn_tilt_mul s h Y (by rfl)⟩
  · refine (p.spawn_res s h _).trans ?_
    rw [one_smul]; exact hs
  · refine (p.spawn_up s h _).trans ?_
    change X + (s.tilt (c • 1)).cong (Matrix.fromCols C 0) = _
    rw [Project.cong_left_bank, hT]

end Recall

section Freeze

variable (p : PConfig) (I : Idx) {c : ℝ}

/-- Install axial columns to freeze old variation. -/
def axialHatch (hc : 1 < c) : Hatch (p.toGrow I) :=
  ⟨p.axial I hc, p.axialEmb I hc, p.axialEmb_hom I hc⟩

variable (hc : 1 < c) (X : QHerm p.A) (B : Matrix p.A I ℍ)

private theorem axial_core {S : QHerm I} (hS : S.PD) :
    let Y := Axial.pre X c (- (B * S.m)) S
    ((p.axial I hc).up Y).submatrix Sum.inl = X + S.cong B ∧
    ((show Matrix (p.A ⊕ I) (p.A ⊕ I) ℍ from (p.axial I hc).jet Y) * Matrix.fromRows B 1).submatrix Sum.inl id = 0 := by
  dsimp only
  rw [axial_up_pre _ _ _ _ _ hS, Axial.post_inl, axial_jet_pre_mul _ _ _ _ _ hS,
    Matrix.mul_one]
  constructor
  · congr 1
    apply ext
    rw [cong_m, cong_m, Matrix.neg_mul, Matrix.mul_assoc B S.m, hS.mul_inv,
      Matrix.mul_one, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.conjTranspose_mul, herm, Matrix.mul_assoc]
  · rw [Matrix.neg_mul, Matrix.mul_assoc B S.m, hS.mul_inv, Matrix.mul_one, add_neg_cancel]
    rfl

theorem axial_freeze {t l : ℝ} (ht : t < l) :
    let Y := Axial.pre X c (- (l • B)) (l • 1) +
      (t • (1 : QHerm I)).cong (Matrix.fromRows B 1)
    (p.axialHatch I hc).Exposes Y (l - t) (X + (l • (1 : QHerm I)).cong B) ∧
    (p.axialHatch I hc).Frozen Y (Matrix.fromRows B 1) := by
  dsimp only
  rw [Axial.pre_add_cong, Matrix.conjTranspose_one, Matrix.mul_one, cong_one, ← sub_smul,
    show - (l • B) + B * (t • (1 : QHerm I)).m =
        - (B * ((l - t) • (1 : QHerm I)).m) by
      simp only [smul_m, one_m, Matrix.mul_smul, Matrix.mul_one]
      rw [sub_smul]
      abel]
  have h := sub_pos.mpr ht
  obtain ⟨h₁, h₂⟩ :=
    axial_core p I hc (X + (t • (1 : QHerm I)).cong B) B (pd_one.smul h)
  refine ⟨⟨h, p.axial_res_pre .., h₁.trans ?_⟩, h₂⟩
  rw [add_assoc, ← cong_add, sub_smul, add_sub_cancel]

end Freeze

end OAI.NumberTheory.BSD.C10.PConfig

namespace OAI.NumberTheory.BSD.C10.XStage

open scoped Matrix.Norms.Frobenius
open PConfig Project Filter

variable {I : Idx} {Ω : Sample} (s : XStage I Ω)

/-- The recall hatch over a stage, respecting splitting whenever
the wire respects it. -/
theorem recallHatch
    {C : Ω → Matrix s.A I ℍ} (hC : Continuous C)
    {T : QHerm I} (hT : 0 ≤ T) :
    ∃ (t : XStage I Ω) (f : s.Emb t) (g : Hatch f.emb),
    (∀ {R loc}, s.Split R loc → R.Mat loc R.site C →
      ∃ loc', (∀ a, loc' (f.anc a) = loc a) ∧ t.Split R loc') ∧
    (∀ Z x, g.Exposes (t.varX Z x) 1 (s.varX Z x + T.cong (C x))) ∧
    ∀ Y, g.Free Y t.B := by
  let D (x : Ω) : Matrix s.A (I.sum I) ℍ := Matrix.fromCols (C x) 0
  have hD : Continuous D := by
    refine continuous_matrix (fun i => ?_)
    rintro (j|j)
    · exact hC.matrix_elem i j
    · exact continuous_const
  obtain ⟨c, hok, hc⟩ := ((s.p.eventually_ok_block (I.sum I) s.cont hD s.ok).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨g, hg, hfree⟩ := s.p.exists_recall_hatch hc hT
  refine ⟨_, s.toGrow (I.sum I) D (fun _ => c • 1) 0 hD continuous_const hok, g,
    ?_, ?_, fun Y => hfree Y s.B⟩
  · intro R loc hs hC'
    exact ⟨Sum.elim loc (Sum.elim R.site R.site), fun _ => rfl,
      hs.grow _ _ _ (hC'.fromCols .zero) (.smul _ .one) .zero⟩
  · intro Z x
    change g.Exposes ((s.X x).block (D x) (c • 1) +
      Z.cong (Matrix.fromRows s.B 0)) _ _
    rw [Axial.cong_fromRows, ← QHerm.block_add, Matrix.conjTranspose_zero,
      Matrix.mul_zero, add_zero,
      show Z.cong (0 : Matrix (I.sum I) I ℍ) = 0 by apply QHerm.ext; simp, add_zero]
    exact hg (s.varX Z x) (C x)

/-- Freeze at scalar tip `l`; applies along scalar variation
right up to (but excluding) the tip. -/
theorem freezeHatch (l : ℝ) :
    ∃ (t : XStage I Ω) (f : s.Emb t) (g : Hatch f.emb),
      s.Keeps t f.emb ∧
      ∀ {a : ℝ}, a < l → ∀ x,
        g.Exposes (t.varX (a • 1) x) (l - a) (s.varX (l • 1) x) ∧
        g.Frozen (t.varX (a • 1) x) t.B := by
  obtain ⟨c, hok, hc⟩ := ((s.p.eventually_ok_pre I s.cont
    (continuous_const (y := -(l • s.B))) (continuous_const (y := l • 1)) s.ok).and
      (eventually_gt_atTop 1)).exists
  refine ⟨_, s.toGrow I (fun _ => -(l • s.B)) (fun _ => c • 1 - l • 1) 1
    continuous_const continuous_const hok, s.p.axialHatch I hc, ?_,
    fun ha x => s.p.axial_freeze I hc (s.X x) s.B ha⟩
  intro R loc hs
  exact ⟨Sum.elim loc R.site, fun _ => rfl, hs.grow _ _ _ (hs.B.smul _).neg
    (.sub (.smul _ .one) (.smul _ .one)) .one⟩

open QHerm

private theorem sub_cong {A J : Type} (Q : QHerm I) (M : Matrix A I ℍ) (f : J → A) :
    (Q.cong M).submatrix f = Q.cong (M.submatrix f id) := rfl

theorem resetHatch (t : XStage I Ω) {u : ℝ} (hu : 0 ≤ u)
    (f : s.p.Emb t.p) (hf : s.Keeps t f)
    (hfB : t.B.submatrix f.anc id = s.B)
    (hfX : ∀ x, (t.X x).submatrix f.anc = s.varX (u • 1) x) :
    ∃ (r : XStage I Ω) (e : s.Emb r) (i : t.p.Emb r.p) (g : Hatch i),
      e.emb = f.trans i ∧ s.Keeps r e.emb ∧
      r.B.submatrix i.anc id = t.B ∧
      (∀ Z x, g.Exposes (r.varX Z x) 1 (t.varX Z x)) ∧
      ∀ x, g.Free (r.X x) r.B := by
  let D := Real.sqrt u • s.B
  have hD : cong 1 D = (u • (1 : QHerm I)).cong s.B := by
    apply ext
    simp only [cong_m, D, one_m, smul_m, Matrix.conjTranspose_smul, star_trivial,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hu]
  let H x := t.X x - t.p.floor
  have hH (x) : (H x).PD := t.ok x
  have h (x) : ((H x).submatrix f.anc).PD := (hH x).submatrix f.anc.injective
  let C x := wire (H x) f.anc D
  have hC : Continuous C :=
    continuous_wire (D := fun _ => D) (t.cont.sub continuous_const) h continuous_const
  let t' : XStage I Ω :=
    { t with
      X := fun x => t.X x - cong 1 (C x)
      cont := by fun_prop
      ok := by
        intro x
        rw [OK, sub_right_comm]
        apply (pd_sub_wire (hH x) (h x) D).mpr
        rw [show H x = t.X x - t.p.floor from rfl, submatrix_sub, hfX, varX, f.floor_submatrix,
          ← hD, sub_right_comm, add_sub_cancel_right]
        exact s.ok x }
  let e : s.Emb t' := ⟨f, hfB, fun x => by
    change (t.X x - cong 1 (C x)).submatrix f.anc = _
    rewrite [submatrix_sub, hfX, varX, sub_cong]
    rw [show (C x).submatrix f.anc id = D from wire_restrict (h x) D, hD, add_sub_cancel_right]⟩
  obtain ⟨r, i, g, hi, hg, hfree⟩ := t'.recallHatch hC pd_one.nonneg
  refine ⟨r, e.trans i, i.emb, g, rfl, ?_, i.B, ?_, fun _ => hfree _⟩
  · intro R loc hs
    obtain ⟨k, hk, ht⟩ := hf hs
    have hD' : R.Mat (k ∘ f.anc) R.site (fun _ => D) := by
      rw [show k ∘ f.anc = loc from funext hk]
      exact hs.B.smul _
    have hsC : R.Mat k R.site C :=
      split_wire (ht.X.sub (ht.split.floor R)) h hD'
    have ht' : t'.Split R k :=
      ⟨ht.split, ht.B, ht.X.sub (.cong .one hsC)⟩
    obtain ⟨k', hk', hr⟩ := hi ht' hsC
    exact ⟨k', fun a => (hk' _).trans (hk a), hr⟩
  · intro Z x
    have heq : t'.varX Z x + cong 1 (C x) = t.varX Z x := by
      change t.X x - cong 1 (C x) + Z.cong t.B + _ = t.X x + Z.cong t.B
      rw [add_right_comm, sub_add_cancel]
    rw [← heq]
    exact hg Z x

end OAI.NumberTheory.BSD.C10.XStage
