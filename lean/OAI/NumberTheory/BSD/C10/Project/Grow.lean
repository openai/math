module
public import OAI.NumberTheory.BSD.C10.Project.Axial
public import OAI.NumberTheory.BSD.C10.DSL.Install
public import OAI.NumberTheory.BSD.C10.DSL.Sum
public import OAI.NumberTheory.BSD.C10.Stage.Basic
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open scoped Matrix Matrix.Norms.Frobenius Quaternion
open Sum QHerm

namespace AuxList

variable {I A : Idx}

abbrev fresh (s : AuxList I) (A : Idx) : AuxList (A.sum I) :=
  s.push _ .inr

variable (s : AuxList I)

theorem fresh_R :
    (s.fresh A).R = Matrix.fromRows 0 s.R := by
  refine Eq.trans (s.push_R (B := A.sum I) .inr) ?_
  ext (a|i) j : 1
  · exact qpush_mul_apply_of_notMem (f := inr) (by rintro ⟨k, hk⟩; cases hk) _ _
  · exact qpush_mul_apply inr_injective _ _ _

theorem fresh_D : (s.fresh A).D = s.D := rfl

theorem fresh_res (X : QHerm (A.sum I)) :
    (s.fresh A).res X = s.res (X.submatrix inr) := by
  have h := s.res_push (B := A.sum I) .inr X
  rw [show ⇑(Function.Embedding.inr : I ↪ A.sum I) = inr from rfl] at h
  exact h

theorem fresh_tilt (X : QHerm (A.sum I)) :
    (s.fresh A).tilt X = (s.tilt (X.submatrix inr)).cong (qpush inr) := by
  have h := s.tilt_push (B := A.sum I) .inr X
  rw [show ⇑(Function.Embedding.inr : I ↪ A.sum I) = inr from rfl] at h
  exact h

theorem fresh_up (X : QHerm (A.sum I)) :
    ((s.fresh A).up X).submatrix inl =
      X.submatrix inl + (s.tilt (X.submatrix inr)).cong (X.off inl inr) := by
  rw [up_eq, fresh_tilt, cong_cong]
  apply ext
  simp only [submatrix_m, add_m, submatrix_eq_qpush, cong_m, off, Matrix.mul_add,
    Matrix.add_mul, Matrix.conjTranspose_mul, herm,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem fresh_tilt_mul {κ : Type*} (X : QHerm (A.sum I)) {M : Matrix (A.sum I) κ ℍ}
    (h : M.submatrix inr id = 0) :
    ((s.fresh A).tilt X).m * M = 0 := by
  rw [fresh_tilt, cong_m, Matrix.mul_assoc, qpushH_mul, h, Matrix.mul_zero]

theorem fresh_jet_mul {κ : Type*} (X : QHerm (A.sum I)) {M : Matrix (A.sum I) κ ℍ}
    (h : M.submatrix inr id = 0) :
    (s.fresh A).jet X * M = M := by
  rw [jet, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, s.fresh_tilt_mul X h,
    Matrix.mul_zero, add_zero]

section Axial
variable (I : Idx) {c : ℝ}

/-- One singleton-supported unit query of diagonal c per anchor. -/
@[instance_reducible] def axial (hc : 1 < c) : AuxList I :=
  ⟨⟨I, fun _ => ⟨1, fun _ => 1, c, zero_lt_one.trans hc⟩⟩,
    fun i => ⟨fun _ => i, show Function.Injective (fun _ : Fin 1 => i) from
      fun _ _ _ => Subsingleton.elim ..⟩⟩

variable (hc : 1 < c)

theorem axial_emb (i : I) (j) : (axial I hc).emb i j = i := rfl

theorem axial_R : (axial I hc).R = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.one_apply]
  split
  · next h =>
      subst i
      exact (axial I hc).cfg.R_in j (0 : Fin 1)
  · next h =>
      exact (axial I hc).cfg.R_out (fun ⟨_, e⟩ => h e.symm)

theorem axial_D : (axial I hc).D = c • 1 := diagonal_const c

theorem axial_res (X : QHerm I) : (axial I hc).res X = c • 1 - X := by
  rw [res, axial_D, axial_R, Matrix.conjTranspose_one, cong_one]

theorem axial_res_one : ((axial I hc).res 1).PD := by
  rw [axial_res, show c • (1 : QHerm I) - 1 = (c-1) • 1 by rw [sub_smul, one_smul]]
  exact pd_one.smul (sub_pos.mpr hc)

end Axial

end AuxList

end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C10.PConfig

open scoped Matrix Matrix.Norms.Frobenius Quaternion
open Sum Filter

variable (p : PConfig)

section Fresh

variable {I : Idx} (s : AuxList I) (hs : (s.res 1).PD)

theorem spawn_legal (hs : (s.res 1).PD) :
    ((s.fresh p.A).res (p.grow I).floor).PD := by
  rw [AuxList.fresh_res, floor_grow]
  exact hs

/-- Installing queries on fresh anchors. -/
@[instance_reducible] def spawn (s : AuxList I) (hs : (s.res 1).PD) : (p.grow I).Install :=
  (s.fresh p.A).install _ (p.spawn_legal s hs)

theorem spawn_toAuxList : (p.spawn s hs).toAuxList = s.fresh p.A := rfl

/-- The original configuration embeds even after installation. -/
def spawnEmb (s : AuxList I) (hs : (s.res 1).PD) : p.Emb (p.spawn s hs).post where
  hom := (p.toGrow I).hom.trans (p.spawn s hs).face.toHom
  sep := {
    aux := by
      rintro ((i|i)|i) j k h
      · exact ⟨i,rfl⟩
      · exact Empty.elim i
      · exact False.elim (inr_ne_inl h)
    ord := fun i => False.elim ((p.spawn s hs).post.pure.false i) }

theorem spawnEmb_hom :
    (p.spawnEmb s hs).hom = (p.toGrow I).hom.trans (p.spawn s hs).face.toHom := rfl

@[simp] theorem spawnEmb_anc : (p.spawnEmb s hs).anc = Function.Embedding.inl := rfl

variable (Y : QHerm (p.grow I).A)

theorem spawn_res : (p.spawn s hs).res Y = s.res (Y.submatrix Sum.inr) :=
  AuxList.fresh_res (A := p.A) s Y

theorem spawn_up :
    ((p.spawn s hs).up Y).submatrix Sum.inl =
      Y.submatrix Sum.inl + (s.tilt (Y.submatrix Sum.inr)).cong (Y.off Sum.inl Sum.inr) :=
  AuxList.fresh_up (A := p.A) s Y

theorem spawn_tilt_mul {κ : Type*} {M : Matrix (p.grow I).A κ ℍ}
    (h : M.submatrix Sum.inr id = 0) :
    ((p.spawn s hs).tilt Y).m * M = 0 :=
  AuxList.fresh_tilt_mul (A := p.A) s Y h

theorem spawn_jet_mul {κ : Type*} {M : Matrix (p.grow I).A κ ℍ}
    (h : M.submatrix Sum.inr id = 0) :
    (p.spawn s hs).jet Y * M = M :=
  AuxList.fresh_jet_mul (A := p.A) s Y h

end Fresh

section Axial

variable (I : Idx) {c : ℝ}

/-- Singleton-supported unit queries on fresh anchors. -/
@[instance_reducible] def axial (hc : 1 < c) : (p.grow I).Install :=
  p.spawn _ (AuxList.axial_res_one I hc)

def axialEmb (hc : 1 < c) : p.Emb (p.axial I hc).post :=
  p.spawnEmb _ (AuxList.axial_res_one I hc)

variable (hc : 1 < c)

theorem axial_toAuxList :
    (p.axial I hc).toAuxList = (AuxList.axial I hc).fresh p.A := rfl

theorem axial_emb (i : I) (j) : (p.axial I hc).emb i j = Sum.inr i := rfl

theorem axialEmb_hom :
    (p.axialEmb I hc).hom = (p.toGrow I).hom.trans (p.axial I hc).face.toHom := rfl

@[simp] theorem axialEmb_anc : (p.axialEmb I hc).anc = Function.Embedding.inl := rfl

theorem axial_R : (p.axial I hc).R = Matrix.fromRows 0 (1 : Matrix I I ℍ) := by
  refine (AuxList.fresh_R (A := p.A) (AuxList.axial I hc)).trans ?_
  rw [AuxList.axial_R]

theorem axial_D : (p.axial I hc).D = c • (1 : QHerm I) :=
  AuxList.axial_D I hc

theorem axial_res (Y : QHerm (p.grow I).A) :
    (p.axial I hc).res Y = c • (1 : QHerm I) - Y.submatrix (show I → _ from Sum.inr) :=
  (p.spawn_res _ (AuxList.axial_res_one I hc) Y).trans (AuxList.axial_res I hc _)

variable (X : QHerm p.A) (C : Matrix p.A I ℍ) {S : QHerm I}

theorem axial_res_pre (S : QHerm I) :
    (p.axial I hc).res (Axial.pre X c C S) = S := by
  rw [axial_res, Axial.pre_inr, sub_sub_cancel]

theorem axial_up_pre (hS : S.PD) :
    (p.axial I hc).up (Axial.pre X c C S) = Axial.post X c C S := by
  rw [AuxList.up, axial_res_pre, axial_R]
  exact Axial.up_pre X c C hS

theorem axial_jet_pre_mul (hS : S.PD) {κ : Type*}
    (M : Matrix p.A κ ℍ) (N : Matrix I κ ℍ) :
    (show Matrix (p.A ⊕ I) (p.A ⊕ I) ℍ from (p.axial I hc).jet (Axial.pre X c C S)) * Matrix.fromRows M N =
      Matrix.fromRows (M + C * (S⁻¹.m * N)) (c • (S⁻¹.m * N)) := by
  rw [AuxList.jet, AuxList.tilt, axial_res_pre, axial_R]
  exact Axial.jet_mul X c C hS M N

theorem axial_ok_post (hS : S.PD) (h : (p.grow I).OK (Axial.pre X c C S)) :
    (p.axial I hc).post.OK (Axial.post X c C S) := by
  rw [← p.axial_up_pre I hc X C hS]
  exact (p.axial I hc).ok_up h (by rwa [axial_res_pre])

end Axial

section Margin

variable (I : Idx)
variable {Ω : Type*} [TopologicalSpace Ω]

theorem eventually_ok_preOn {K : Set Ω} (hK : IsCompact K)
    {X : Ω → QHerm p.A} {C : Ω → Matrix p.A I ℍ} {S : Ω → QHerm I}
    (hX : ContinuousOn X K) (hC : ContinuousOn C K) (hS : ContinuousOn S K)
    (hok : ∀ x ∈ K, p.OK (X x)) :
    ∀ᶠ c in atTop, ∀ x ∈ K, (p.grow I).OK (Axial.pre (X x) c (C x) (S x)) :=
  Axial.eventually_pre hK hX hC hS (p.grow I).floor (by rw [floor_grow]; exact hok)

variable [CompactSpace Ω]
variable {X : Ω → QHerm p.A} {C : Ω → Matrix p.A I ℍ}

theorem eventually_ok_pre {S : Ω → QHerm I}
    (hX : Continuous X) (hC : Continuous C) (hS : Continuous S)
    (hok : ∀ x, p.OK (X x)) :
    ∀ᶠ c in atTop, ∀ x, (p.grow I).OK (Axial.pre (X x) c (C x) (S x)) := by
  simpa only [Set.mem_univ, forall_true_left] using p.eventually_ok_preOn I
    isCompact_univ hX.continuousOn hC.continuousOn hS.continuousOn (fun x _ => hok x)

theorem eventually_ok_block
    (hX : Continuous X) (hC : Continuous C) (hok : ∀ x, p.OK (X x)) :
    ∀ᶠ c : ℝ in atTop, ∀ x, (p.grow I).OK ((X x).block (C x) (c • 1)) := by
  simpa only [Axial.pre, sub_zero] using
    p.eventually_ok_pre I hX hC (continuous_const (y := 0)) hok

end Margin

end OAI.NumberTheory.BSD.C10.PConfig

namespace OAI.NumberTheory.BSD.C10

open scoped Matrix Matrix.Norms.Frobenius Quaternion

variable {I : Idx} {Ω : Sample}

namespace PConfig

variable {p : PConfig}

theorem Split.grow {α : Type*} {loc : p.A → α} (h : p.Split loc)
    (J : Idx) (k : J → α) :
    (p.grow J).Split (Sum.elim loc k) := by
  rintro (i|i)
  · exact h i
  · exact Empty.elim i

theorem Split.axial {α : Type*} {loc : p.A → α} (h : p.Split loc)
    (J : Idx) {c : ℝ} (hc : 1 < c) (k : J → α) :
    (p.axial J hc).post.Split (Sum.elim loc k) := by
  rintro (i|i)
  · exact h.grow J k i
  · exact fun _ _ => rfl

theorem Split.locate {α : Type*} [Nonempty α] {loc : p.A → α} (h : p.Split loc) :
    ∃ k : p.cfg.aux.ix → α, ∀ i j, loc (p.cfg.auxEmb i j) = k i := by
  have ex (i) : ∃ a, ∀ j, loc (p.cfg.auxEmb i j) = a := by
    cases isEmpty_or_nonempty (p.cfg.aux.g i).supp
    · exact ⟨Classical.ofNonempty, fun j => isEmptyElim j⟩
    · exact ⟨_, fun j => h i j Classical.ofNonempty⟩
  exact Classical.skolem.mp ex

theorem Split.precision (R : Region I Ω) {loc : p.A → R.Index} (h : p.Split loc) :
    R.Herm loc (fun _ => p.cfg.precision) := by
  cases isEmpty_or_nonempty R.Index
  · exact Region.Mat.const fun i => isEmptyElim (loc i)
  obtain ⟨k, hk⟩ := h.locate
  have hR : R.Mat loc k (fun _ => p.cfg.R) := by
    refine .const fun i j he => p.cfg.R_out ?_
    rintro ⟨x,rfl⟩
    exact he (hk j x)
  have hD : R.Herm k (fun _ => p.cfg.D) := .diagonal _
  exact .sub .one ((hD.inv fun _ => p.cfg.D_pd.isUnit).cong hR)

theorem Split.floor (R : Region I Ω) {loc : p.A → R.Index} (h : p.Split loc) :
    R.Herm loc (fun _ => p.floor) :=
  (h.precision R).inv fun _ => p.good.isUnit

end PConfig

namespace XStage

variable (s t : XStage I Ω)

/-- The larger stage preserves every given splitting. -/
def Keeps (f : s.p.Emb t.p) : Prop :=
  ∀ {R : Region I Ω} {loc}, s.Split R loc →
    ∃ loc', (∀ a, loc' (f.anc a) = loc a) ∧ t.Split R loc'

theorem Keeps.refl : s.Keeps s (.id _) :=
  fun h => ⟨_, fun _ => rfl, h⟩

theorem Keeps.trans {s t u : XStage I Ω} {f : s.p.Emb t.p} {g : t.p.Emb u.p}
    (h : s.Keeps t f) (k : t.Keeps u g) :
    s.Keeps u (f.trans g) := by
  intro R loc hs
  obtain ⟨_, hf, ht⟩ := h hs
  obtain ⟨_, hg, hu⟩ := k ht
  exact ⟨_, fun a => (hg _).trans (hf a), hu⟩

theorem Split.shift {s : XStage I Ω} {R : Region I Ω} {loc} (h : s.Split R loc)
    {Z : QHerm I} (hZ : s.Legal Z) (hs : R.Herm R.site (fun _ => Z)) :
    (s.shift Z hZ).Split R loc :=
  ⟨h.split, h.B, h.X.add (hs.cong h.B)⟩

theorem Keeps.shift {s t : XStage I Ω} {f : s.p.Emb t.p} (h : s.Keeps t f)
    {a : ℝ} (ha : t.Legal (a • 1)) :
    s.Keeps (t.shift _ ha) f := by
  intro R loc hs
  obtain ⟨_, e, ht⟩ := h hs
  exact ⟨_, e, ht.shift ha (.smul a .one)⟩

/-- Add fresh anchors. -/
@[instance_reducible] def grow (J : Idx) (C : Ω → Matrix s.A J ℍ) (D : Ω → QHerm J)
    (M : Matrix J I ℍ) (hC : Continuous C) (hD : Continuous D)
    (hok : ∀ x, (s.p.grow J).OK ((s.X x).block (C x) (D x))) : XStage I Ω where
  p := s.p.grow J
  B := Matrix.fromRows s.B M
  X x := (s.X x).block (C x) (D x)
  ok := hok
  cont := by exact QHerm.continuous_block.comp (s.cont.prodMk (hC.prodMk hD))

variable (J : Idx) (C : Ω → Matrix s.A J ℍ) (D : Ω → QHerm J)
    (M : Matrix J I ℍ) (hC : Continuous C) (hD : Continuous D)
    (hok : ∀ x, (s.p.grow J).OK ((s.X x).block (C x) (D x)))

theorem grow_p : (s.grow J C D M hC hD hok).p = s.p.grow J := rfl
theorem grow_B : (s.grow J C D M hC hD hok).B = Matrix.fromRows s.B M := rfl

theorem grow_X (x : Ω) :
    (s.grow J C D M hC hD hok).X x = (s.X x).block (C x) (D x) := rfl

def toGrow : s.Emb (s.grow J C D M hC hD hok) :=
  ⟨s.p.toGrow J, rfl, fun _ => rfl⟩

theorem toGrow_emb : (s.toGrow J C D M hC hD hok).emb = s.p.toGrow J := rfl

theorem toGrow_anc :
    (s.toGrow J C D M hC hD hok).anc = Function.Embedding.inl := rfl

variable {s J C D M}

theorem Split.grow {R : Region I Ω} {loc} {k : J → R.Index} (h : s.Split R loc)
    (hC : Continuous C) (hD : Continuous D)
    (hok : ∀ x, (s.p.grow J).OK ((s.X x).block (C x) (D x)))
    (hc : R.Mat loc k C) (hd : R.Herm k D) (hm : R.Mat k R.site (fun _ => M)) :
    (s.grow J C D M hC hD hok).Split R (Sum.elim loc k) :=
  ⟨h.split.grow J k, h.B.fromRows hm, h.X.block hc hd⟩

end XStage
end OAI.NumberTheory.BSD.C10
