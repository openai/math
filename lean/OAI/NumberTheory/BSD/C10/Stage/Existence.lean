module

public import OAI.NumberTheory.BSD.C10.Stage.System
import OAI.NumberTheory.BSD.C10.Stage.Splitting
import OAI.NumberTheory.BSD.C10.Stage.PiecesConfig
import OAI.NumberTheory.BSD.C10.DSL.Sum
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XSystem.Build
open XStage Function
open scoped Matrix Quaternion Matrix.Norms.Frobenius

/-! ## Excess-over-floor -/

variable {Ω : Sample}

def excess (s : XStage Idx.unit Ω) (x : Ω) : QHerm s.A :=
  s.X x - s.p.floor

@[fun_prop] theorem cont_excess (s : XStage Idx.unit Ω) : Continuous (excess s) :=
  s.cont.sub continuous_const

theorem pd_excess (s : XStage Idx.unit Ω) (x : Ω) : (excess s x).PD :=
  s.ok x

variable {s t : XStage Idx.unit Ω}

theorem excess_sub (f : s.Emb t) (x : Ω) :
    (excess t x).submatrix f.anc = excess s x := by
  rw [excess, excess, QHerm.submatrix_sub, f.X, f.emb.floor_submatrix]

theorem X_of_excess (f : s.p.Emb t.p)
    (h : ∀ x, (excess t x).submatrix f.anc = excess s x)
    (x : Ω) :
    (t.X x).submatrix f.anc = s.X x := by
  have hx := h x
  rw [excess, excess, QHerm.submatrix_sub, f.floor_submatrix] at hx
  exact sub_left_inj.mp hx

/-- Factor backwards through a config isomorphism given coefficients
and excess on its domain. -/
theorem factor_back {u : XStage .unit Ω} (f : s.Emb t) (g : s.Emb u)
    (b : u.cfg.Iso t.cfg)
    (he : g.hom.trans b.toHom = f.hom)
    (hB : t.B.submatrix b.anc id = u.B)
    (hX : ∀ x, (excess t x).submatrix b.anc = excess u x) :
    ∃ k : t.Emb u, f.trans k = g := by
  have hinv : b.toHom.trans b.symm.toHom = u.cfg.id :=
    congrArg Config.Iso.toHom b.trans_symm
  have ha : b.anc ∘ b.symm.anc = id :=
    congrArg (fun e => (e.anc : _ → _)) b.symm_trans
  let c : t.p.Emb u.p := ⟨b.symm.toHom, b.symm.separated⟩
  have hc : f.hom.trans c.hom = g.hom := by
    rw [← he, Config.Hom.trans_assoc]
    exact congrArg g.hom.trans hinv
  refine ⟨⟨c, ?_, X_of_excess c (fun x => ?_)⟩, Emb.ext (PConfig.Emb.ext hc)⟩
  · change u.B.submatrix b.symm.anc id = _
    rw [← hB, Matrix.submatrix_submatrix, ha]
    rfl
  · change (excess u x).submatrix b.symm.anc = _
    rw [← hX, QHerm.submatrix_submatrix, ha]
    rfl

/-! ## Regression extension -/

variable {A D : Idx}

/-- Append variables by regression coefficients `R` and innovation
Gram `H`. -/
def append (G : QHerm A) (R : Matrix A D ℍ) (H : QHerm D) :
    QHerm (A.sum D) :=
  G.block (G.m * R) (H + G.cong Rᴴ)

theorem reg_identity {G : QHerm A} (hG : G.PD) (R : Matrix A D ℍ) :
    G⁻¹.cong (G.m * R)ᴴ = G.cong Rᴴ := by
  apply QHerm.ext
  rw [QHerm.cong_m, QHerm.cong_m, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, G.herm, Matrix.mul_assoc Rᴴ, hG.mul_inv]
  rw [Matrix.mul_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem pd_append {G : QHerm A} (hG : G.PD) (R : Matrix A D ℍ)
    {H : QHerm D} (hH : H.PD) :
    (append G R H).PD := by
  rw [append, QHerm.block_pd_iff_left, reg_identity hG, add_sub_cancel_right]
  exact ⟨hG,hH⟩

/-- Every positive block extension can be obtained by appending. -/
theorem append_realize {G : Ω → QHerm A} {C : Ω → Matrix A D ℍ}
    {N : Ω → QHerm D}
    (cg : Continuous G) (cc : Continuous C) (cn : Continuous N)
    (pd : ∀ x, ((G x).block (C x) (N x)).PD) :
    ∃ (R : Ω → Matrix A D ℍ) (H : Ω → QHerm D),
      Continuous R ∧ Continuous H ∧ (∀ x, (H x).PD) ∧
      ∀ x, (G x).block (C x) (N x) = append (G x) (R x) (H x) := by
  simp only [QHerm.block_pd_iff_left] at pd
  have ci : Continuous (fun x => (G x)⁻¹) :=
    continuous_iff_continuousAt.mpr fun x =>
      (pd x).1.continuousAt_inv.comp cg.continuousAt
  let R x := (G x)⁻¹.m * C x
  refine ⟨R, fun x => N x - (G x)⁻¹.cong (C x)ᴴ, ?_, ?_, fun x => (pd x).2, ?_⟩
  · exact (QHerm.continuous_m.comp ci).matrix_mul cc
  · fun_prop
  intro x
  have hr : (G x).m * R x = C x := by
    unfold R
    rw [← Matrix.mul_assoc, (pd x).1.mul_inv, Matrix.one_mul]
  dsimp only
  rw [append, ← hr, reg_identity (pd x).1, sub_add_cancel]

/-- Regression using only a sublist. -/
theorem append_sub {B : Idx} (a : A → B)
    (G : QHerm B) (R : Matrix A D ℍ) (H : QHerm D) :
    (append G (qpush a * R) H).submatrix (Sum.map a id) =
      append (G.submatrix a) R H := by
  have e : Sum.map a (@id D) = Sum.elim (Sum.inl ∘ a) Sum.inr :=
    funext fun x => by cases x <;> rfl
  rw [e, QHerm.submatrix_elim]
  change (G.submatrix a).block ((G.m * (qpush a * R)).submatrix a id)
    (H + G.cong (qpush a * R)ᴴ) = _
  have m : (G.m * (qpush a * R)).submatrix a id = (G.submatrix a).m * R := by
    rw [← qpushH_mul, QHerm.submatrix_m, submatrix_eq_qpush]
    simp only [Matrix.mul_assoc]
  rw [m, Matrix.conjTranspose_mul, ← QHerm.cong_cong, cong_qpushH]
  rfl

/-! ## Codes -/

structure Code (Ω : Sample) : Type where
  piece : PConfig.Piece
  beta : Matrix piece.decode.A Unit ℍ
  H : Ω → QHerm piece.decode.A
  contH : Continuous H
  pdH : ∀ x, (H x).PD
  /-- Universal coefficients indexed by old anchor number. -/
  row : ℕ → piece.decode.A → Ω → ℍ
  contRow : ∀ n j, Continuous (row n j)

def number (A : Idx) : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨_, Fin.val_injective⟩

namespace Code

variable (c : Code Ω)

abbrev p := c.piece.decode

def rows (A : Idx) (x : Ω) : Matrix A c.p.A ℍ :=
  Matrix.of fun i j => c.row (number A i) j x

@[fun_prop] theorem cont_rows (A : Idx) : Continuous (c.rows A) :=
  continuous_matrix fun i j => c.contRow (number A i) j

/-- Use the coefficients even after extending. -/
def coeff (f : s.Emb t) (x : Ω) : Matrix t.A c.p.A ℍ :=
  qpush f.anc * c.rows s.A x

@[fun_prop] theorem cont_coeff (f : s.Emb t) : Continuous (c.coeff f) :=
  continuous_const.matrix_mul (c.cont_rows s.A)

theorem coeff_refl (s : XStage .unit Ω) (x : Ω) :
    c.coeff (.refl s) x = c.rows s.A x := by
  change qpush (@id s.A) * c.rows s.A x = _
  rw [qpush_id, Matrix.one_mul]

variable {u : XStage .unit Ω}

theorem coeff_trans (f : s.Emb t) (g : t.Emb u) (x : Ω) :
    c.coeff (f.trans g) x = qpush g.anc * c.coeff f x := by
  rw [coeff, Emb.trans_anc, qpush_trans, Matrix.mul_assoc]
  rfl

/-- Graft functor on the coslice. -/
@[implicit_reducible]
def graft (f : s.Emb t) : XStage .unit Ω where
  p := t.p.sum c.p
  B := Matrix.fromRows t.B c.beta
  X x := append (excess t x) (c.coeff f x) (c.H x) + (show QHerm (t.A.sum c.p.A) from (t.p.sum c.p).floor)
  cont := by
    have := c.contH
    unfold append
    fun_prop
  ok x := by
    simp only [PConfig.OK, add_sub_cancel_right]
    exact pd_append (pd_excess _ _) _ (c.pdH x)

theorem graft_excess (f : s.Emb t) (x : Ω) :
    excess (c.graft f) x = append (excess t x) (c.coeff f x) (c.H x) :=
  add_sub_cancel_right _ _

def η (f : s.Emb t) : t.Emb (c.graft f) where
  emb := t.p.inl c.p
  B := rfl
  X := X_of_excess _ (fun x => by rw [graft_excess]; rfl)

def map {f : s.Emb t} {g : s.Emb u} (h : t.Emb u) (e : f.trans h = g) :
    (c.graft f).Emb (c.graft g) where
  emb := h.emb.sum (.id c.p)
  B := by
    refine Matrix.ext ?_
    rintro (i|i) j
    · exact Matrix.ext_iff.mpr h.B i j
    · rfl
  X := X_of_excess _ (fun x => by
    rw [graft_excess, graft_excess, ← e, coeff_trans, ← excess_sub h]
    exact append_sub ..)

end Code

/-! ## Cover and saturation -/

theorem exists_rows (R : Ω → Matrix A D ℍ) (h : Continuous R) :
    ∃ r : ℕ → D → Ω → ℍ, (∀ i j, Continuous (r i j)) ∧
      ∀ i j x, r (number A i) j x = R x i j := by
  let get (i : A) (j : D) (x : Ω) := R x i j
  refine ⟨Function.extend (number A) get 0, ?_, ?_⟩
  · intro i j
    by_cases h : i ∈ Set.range (number A)
    · obtain ⟨k,rfl⟩ := h
      rw [(number A).injective.extend_apply]
      unfold get
      fun_prop
    rw [Function.extend_apply' _ _ _ h]
    exact continuous_const
  · intro i j x
    rw [(number A).injective.extend_apply]

theorem cover (f : s.Emb t) :
    ∃ c : Code Ω, ∃ k, f.trans k = c.η (.refl s) := by
  obtain ⟨d,b,hb⟩ := f.emb.complement
  have ha : (b.iso.anc : _ → _) = Sum.elim f.anc b.rest.anc := by
    rw [show f.anc = b.anc from congrArg Config.Hom.anc hb.symm]
    rfl
  let C x := (excess t x).off f.anc b.rest.anc
  let N x := (excess t x).submatrix b.rest.anc
  have e x :
      (excess t x).submatrix b.iso.anc = (excess s x).block (C x) (N x) := by
    rw [ha, QHerm.submatrix_elim, excess_sub]
  have pd x : ((excess s x).block (C x) (N x)).PD := by
    rw [← e]
    exact (pd_excess t x).submatrix b.iso.anc.injective
  obtain ⟨R,H,cr,ch,ph,eq⟩ := append_realize (cont_excess s)
    ((QHerm.continuous_off ..).comp (cont_excess t))
    ((QHerm.continuous_submatrix ..).comp (cont_excess t)) pd
  obtain ⟨r,hr,er⟩ := exists_rows R cr
  let c : Code Ω := {
    piece := d
    beta := t.B.submatrix b.rest.anc id
    H := H
    contH := ch
    pdH := ph
    row := r
    contRow := hr
  }
  refine ⟨c, factor_back f _ b.iso (b.inl_iso.trans hb) ?_ ?_⟩
  · rw [ha]
    refine Matrix.ext ?_
    rintro (i|i) j
    · exact Matrix.ext_iff.mpr f.B i j
    · rfl
  · intro x
    have rows : c.rows s.A x = R x :=
      Matrix.ext fun i j => er i j x
    rw [e, Code.graft_excess, Code.coeff_refl, rows]
    exact eq x

theorem requests (Ω : Sample) :
    ∃ R : Requests Ω, Soluble R.cat := by
  let R : Requests Ω := {
    Code := Code Ω
    Hit := fun c {s _} f => ∃ g, (c.η (.refl s)).trans g = f
    cover := by
      intro _ _ f
      obtain ⟨c,k,hk⟩ := cover f
      refine ⟨c, ?_⟩
      rintro _ _ ⟨g,rfl⟩
      exact ⟨k.trans g, by rw [← Emb.trans_assoc, hk]⟩
  }
  refine ⟨R, ?_⟩
  intro s (c : Code Ω)
  let F : R.cat.Patch s := {
    obj := c.graft
    η := c.η
    map := c.map
    natural := fun _ _ => rfl
    map_id := fun _ => Emb.ext (PConfig.Emb.sum_id ..)
    map_seq := fun a b _ _ => Emb.ext (PConfig.Emb.sum_trans a.emb (.id c.p) b.emb (.id c.p))
  }
  exact ⟨F, Emb.refl _, rfl⟩

public theorem existence : XSystem.Existence :=
  of_requests requests splitting

end OAI.NumberTheory.BSD.C10.XSystem.Build
