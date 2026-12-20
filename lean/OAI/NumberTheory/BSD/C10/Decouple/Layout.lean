module
public import OAI.NumberTheory.BSD.C10.Decouple.Sound
public import OAI.NumberTheory.BSD.C10.Query.Fresh
import OAI.NumberTheory.BSD.QMx.Tactic
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
set_option autoImplicit false

open Sum Function Filter
open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.C10.Decoupling

open QHerm

/-- Layout using n copies per axis of I, over an initial permanent
configuration p. -/
structure Layout (e : Engine) (p : PConfig) (I : Idx) (S : Seed) (n : ℕ) where
  D : ℝ
  c : ℝ
  hD : 0 < D
  hc : 1 < c
  fits : S.long n ≤ e.a * D
  n_pos : 0 < n

/-- Shifted covariance on the old block. -/
def vary {α β : Type} [DecidableEq β] [Fintype β] (X : QHerm α)
    (B : Matrix α β ℍ) (s : ℝ) : QHerm α :=
  X + (s • (1 : QHerm β)).cong B

theorem vary_def {α β : Type} [DecidableEq β] [Fintype β] (X : QHerm α)
    (B : Matrix α β ℍ) (s : ℝ) :
    vary X B s = X + s • (1 : QHerm β).cong B := by
  rw [vary, cong_smul]

namespace Layout

variable {e : Engine} {p : PConfig} {I : Idx} {S : Seed} {n : ℕ}
  (l : Layout e p I S n)

/-! Configurations and embeddings. -/

abbrev M (_l : Layout e p I S n) := copies I n

abbrev start := p.grow l.M

abbrev pre := l.start.grow I

abbrev install : l.pre.Install := l.start.axial I l.hc

abbrev post := l.install.post

def old : p.Emb l.pre :=
  (p.toGrow l.M).trans (l.start.toGrow I)

def pairEmb : l.start.Emb l.post := l.start.axialEmb I l.hc

def port : p.Emb l.post := (p.toGrow l.M).trans l.pairEmb

def u : l.M ↪ l.pre.A := Embedding.inr.trans .inl

def v : I ↪ l.pre.A := .inr

theorem port_hom :
    l.port.hom = l.old.hom.trans l.install.face.toHom := rfl

theorem fresh : l.old.Fresh l.u := (p.fresh_toGrow l.M).post _

theorem install_list :
    l.install.toAuxList = Axis.list I l.v l.hc := rfl

/-! Extend the probe matrix. -/

def reach (B : Matrix p.A I ℍ) : Matrix l.post.A I ℍ :=
  Matrix.fromRows (Matrix.fromRows B 0) ((l.c / √S.δ) • 1)

theorem reach_port (B : Matrix p.A I ℍ) :
    (l.reach B).submatrix l.port.anc id = B := rfl

/-! The covariance before installation. -/

def first (a : ℕ) (I : Idx) (S : Seed) (n : ℕ) {α : Type} (D : ℝ)
    (X : QHerm α) (B : Matrix α I ℍ) (r : ℝ) : QHerm (α ⊕ copies I n) :=
  Axial.pre X D (√S.δ • (B * (fan I n)ᴴ))
    (pool a n ((r+S.ε) • (1 : QHerm I)))

def arm (I : Idx) (S : Seed) (n : ℕ) {α : Type}
    (B : Matrix α I ℍ) (r : ℝ) : Matrix (α ⊕ copies I n) I ℍ :=
  Matrix.fromRows (√S.δ • B) (-(r • fan I n))

variable (X : QHerm p.A) (B : Matrix p.A I ℍ) (r : ℝ)

def Y : QHerm l.pre.A :=
  Axial.pre (first e.a I S n l.D X B r) l.c (arm I S n B r) (r • 1)

theorem Y_old : (l.Y X B r).submatrix l.old.anc = X := rfl

theorem Y_u :
    (l.Y X B r).submatrix l.u =
      l.D • (1 : QHerm (copies I n)) - pool e.a n ((r+S.ε) • (1 : QHerm I)) := rfl

theorem Y_u_right :
    (l.Y X B S.right).submatrix l.u =
      (l.D - (e.a:ℝ)⁻¹) • (1 : QHerm (copies I n)) := by
  rw [Y_u, S.right_add, one_smul, pool_eq, sub_self, cong_zero, zero_add, sub_smul]

theorem Y_cross_u :
    (l.Y X B r).off l.old.anc l.u =
      √S.δ • (B * (fan I n)ᴴ) := rfl

theorem Y_cross_v :
    (l.Y X B r).off l.old.anc l.v = √S.δ • B := rfl

theorem Y_link :
    (l.Y X B r).off l.old.anc l.u =
      √(S.δ / n) • B.submatrix id Prod.fst := by
  rw [Y_cross_u, mul_fanH, smul_smul, Real.sqrt_div S.δ_pos.le, mul_one_div]

theorem res_Y :
    l.install.res (l.Y X B r) = r • (1 : QHerm I) :=
  l.start.axial_res_pre I l.hc _ _ _

theorem res_Y_pd {r : ℝ} (hr : 0 < r) :
    (l.install.res (l.Y X B r)).PD := by
  rw [res_Y]
  exact pd_one.smul hr

theorem residue_Y :
    residue l.M I l.u l.v l.D l.c (l.Y X B r) =
      pair e.a n (r • (1 : QHerm I)) S.ε := by
  rw [residue, pair, Y_u, sub_sub_cancel, add_smul,
    show (l.Y X B r).off l.u l.v = -(r • fan I n) from rfl, neg_neg,
    show (l.Y X B r).submatrix l.v = l.c • (1 : QHerm I) - r • (1 : QHerm I) from rfl,
    sub_sub_cancel, smul_m, one_m, Matrix.mul_smul, Matrix.mul_one]

/-! The covariance after installation. -/

def corner : QHerm l.M :=
  l.D • (1 : QHerm l.M) - pool e.a n (S.ε • (1 : QHerm I))

def core : QHerm l.post.A :=
  (X.block 0 l.corner).block (Matrix.fromRows 0 (-(l.c • fan I n))) (-(l.c • 1))

def Z : QHerm l.post.A :=
  vary (l.core X) (l.reach B) (S.δ/r)

theorem Z_shift (κ : ℝ) :
    vary (l.Z X B (S.left κ)) (l.reach B) ((1-κ)*S.s) = l.Z X B S.right := by
  rw [Z, Z, S.δ_div_left, S.δ_div_right]
  unfold vary
  rw [add_assoc, ← cong_add, ← add_smul, ← add_mul, add_sub_cancel, one_mul]

private theorem pair_aux (H : QHerm I) :
    X.block 0 l.corner + H.cong (Matrix.fromRows B 0) =
      (X + H.cong B).block 0 l.corner := by
  qmx

theorem Z_pair :
    (l.Z X B r).submatrix l.pairEmb.anc =
      (vary X B (S.δ/r)).block 0 l.corner :=
  l.pair_aux X B ((S.δ/r) • 1)

theorem Z_port :
    (l.Z X B r).submatrix l.port.anc = vary X B (S.δ/r) :=
  congrArg (·.submatrix inl) (l.Z_pair X B r)

theorem Z_u :
    l.D • (1 : QHerm l.M) - (l.Z X B r).submatrix l.u =
      pool e.a n (S.ε • (1 : QHerm I)) := by
  have h : (l.Z X B r).submatrix l.u = l.corner :=
    congrArg (·.submatrix inr) (l.Z_pair X B r)
  rw [h, corner, sub_sub_cancel]

private theorem inv_pivot {r : ℝ} (hr : 0 < r) :
    (r • (1 : QHerm I))⁻¹ = r⁻¹ • 1 := by
  apply QHerm.ext
  have h := (pd_one.smul hr : (r • (1 : QHerm I)).PD).mul_inv
  rw [smul_m, one_m, Matrix.smul_mul, Matrix.one_mul] at h
  rw [smul_m, one_m, ← h, inv_smul_smul₀ hr.ne']

theorem up {r : ℝ} (hr : 0 < r) :
    l.install.up (l.Y X B r) = l.Z X B r := by
  refine (l.start.axial_up_pre I l.hc _ _ (pd_one.smul hr)).trans ?_
  unfold Axial.post first arm Z core corner vary reach Axial.pre
  rw [inv_pivot hr, pool_eq, pool_eq]
  have sq := Real.sq_sqrt S.δ_pos.le
  have s₁ : l.c / √S.δ * (S.δ/r) = l.c * √S.δ / r := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  have s₂ : l.c / √S.δ * (S.δ/r) * (l.c / √S.δ) = l.c ^ 2 * r⁻¹ := by
    rw [s₁]
    have hp := Real.sqrt_pos.2 S.δ_pos
    field_simp
  qmx
  all_goals cash only [hr,sq,s₁,s₂]

theorem ok_Z {r : ℝ} (hr : 0 < r) (h : l.pre.OK (l.Y X B r)) :
    l.post.OK (l.Z X B r) := by
  rw [← l.up X B hr]
  exact l.install.ok_up h (l.res_Y_pd X B hr)

theorem cont_Z : Continuous (fun X => l.Z X B r) := by
  unfold Z vary core
  exact (continuous_block.comp ((continuous_block.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))).prodMk
    (continuous_const.prodMk continuous_const))).add continuous_const

/-!
## Existence with margin

Use compactness of a stage, choosing common D and c for two endpoints.
The remaining syntax and exits can then be fixed for both endpoints.
-/

private theorem margin
    (e : Engine) (p : PConfig) (I : Idx) (S : Seed) (n : ℕ)
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {X : K → QHerm p.A} (hX : Continuous X) (hok : ∀ x, p.OK (X x))
    (B : Matrix p.A I ℍ) (r : ℝ) :
    ∀ᶠ D in atTop, ∀ᶠ c in atTop,
      ∀ x, ((p.grow (copies I n)).grow I).OK
        (Axial.pre (first e.a I S n D (X x) B r) c (arm I S n B r) (r • 1)) := by
  have h : ∀ᶠ D in atTop, ∀ x,
      (p.grow (copies I n)).OK (first e.a I S n D (X x) B r) :=
    p.eventually_ok_pre _ hX continuous_const continuous_const hok
  filter_upwards [h] with D hD
  have hc : Continuous (fun x => first e.a I S n D (X x) B r) :=
    Axial.continuous_pre.comp (hX.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const)))
  exact (p.grow (copies I n)).eventually_ok_pre I hc continuous_const continuous_const hD

theorem exists_two
    (e : Engine) (p : PConfig) (I : Idx) (S : Seed) {n : ℕ} (hn : 0 < n)
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {X : K → QHerm p.A} (hX : Continuous X) (hok : ∀ x, p.OK (X x))
    (B : Matrix p.A I ℍ) (r t : ℝ) :
    ∃ l : Layout e p I S n,
      (∀ x, l.pre.OK (l.Y (X x) B r)) ∧ (∀ x, l.pre.OK (l.Y (X x) B t)) := by
  have h := margin e p I S n hX hok B
  obtain ⟨D,hD,h₁,h₂⟩ := ((eventually_ge_atTop (S.long n / e.a)).and ((h r).and (h t))).exists
  obtain ⟨c,hc,h₃,h₄⟩ := ((eventually_gt_atTop 1).and (h₁.and h₂)).exists
  have ha := Nat.cast_pos (α := ℝ) |>.mpr e.N.pos
  exact ⟨⟨D,c,(div_pos (S.long_pos n) ha).trans_le hD,hc,(div_le_iff₀' ha).mp hD,hn⟩,h₃,h₄⟩

theorem exists_one
    (e : Engine) (p : PConfig) (I : Idx) (S : Seed) {n : ℕ} (hn : 0 < n)
    {X : QHerm p.A} (hok : p.OK X) (B : Matrix p.A I ℍ) (r : ℝ) :
    ∃ l : Layout e p I S n, l.pre.OK (l.Y X B r) := by
  obtain ⟨l,h,-⟩ := exists_two e p I S hn continuous_const (fun _ : Unit => hok) B r r
  exact ⟨l,h ()⟩

/-!
## Extension of stages
-/

variable {Ω : Sample} (b : XStage I Ω) (l : Layout e b.p I S n)
  {r : ℝ} (hr : 0 < r) (h : ∀ x, l.pre.OK (l.Y (b.X x) b.B r))

@[implicit_reducible] def extend (hr : 0 < r) (h : ∀ x, l.pre.OK (l.Y (b.X x) b.B r)) :
    XStage I Ω where
  p := l.post
  B := l.reach b.B
  X x := l.Z (b.X x) b.B r
  cont := (l.cont_Z _ _).comp b.cont
  ok x := l.ok_Z _ _ hr (h x)

theorem extend_X (x : Ω) :
    ((l.extend b hr h).X x).submatrix l.port.anc = b.varX ((S.δ/r) • 1) x :=
  l.Z_port _ _ _

theorem keeps : b.Keeps (l.extend b hr h) l.port := by
  intro R loc hloc
  let site := R.site
  let atM : l.M → R.Index := site ∘ Prod.fst
  let allLoc := Sum.elim (Sum.elim loc atM) site
  have hB : R.Mat allLoc site (fun _ => l.reach b.B) :=
    (hloc.B.fromRows .zero).fromRows (.smul _ .one)
  refine ⟨allLoc, fun _ => rfl, (hloc.split.grow _ atM).axial _ l.hc site, hB, ?_⟩
  have hf : R.Mat atM site (fun _ => fan I n) := by
    have g : R.Mat site atM (fun _ => qpush Prod.fst) :=
      .const fun i j h => by rw [qpush_apply, ite_eq_right (ne_of_apply_ne site h)]
    exact g.conjTranspose.smul _
  have hp : R.Herm atM (fun _ => l.corner) := by
    rw [corner, pool_eq]
    have hw : R.Herm site (fun _ => S.ε • (1 : QHerm I) - (1 : QHerm I)) :=
      .sub (.smul _ .one) .one
    exact .sub (.smul _ .one) (.add (hw.cong hf) (.smul _ .one))
  have hc : R.Herm allLoc (fun x => l.core (b.X x)) :=
    (hloc.X.block .zero hp).block (.fromRows .zero (hf.smul _).neg) (.neg (.smul _ .one))
  exact hc.add (Region.Herm.cong (.smul _ .one) hB)

end Layout

end OAI.NumberTheory.BSD.C10.Decoupling
