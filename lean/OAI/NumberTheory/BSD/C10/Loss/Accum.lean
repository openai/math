module
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.Loss.Joint
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.Loss.Stage
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C09.Spread.Properties

public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open scoped Quaternion Matrix

/-!
## Head exits

A batch exit is injective once the lengths reach the corresponding
residual diagonal thresholds (`Batch.injective`).

For the accumulation setup all subbatches are normalized: section rank
unchanged and exit at unit lengths injective.
-/

namespace OAI.NumberTheory.BSD.C10.Batch
open Function

theorem diag_coord {A : Type} (X : QHerm A) (I : Idx) (u : I ↪ A) (x : ℝ)
    (h : X.submatrix u = x • (1 : QHerm I)) (i : I) :
    (X.m (u i) (u i)).re = x := by
  change ((X.submatrix u).m i i).re = _
  simp [h]

private theorem scalar_id {A : Type} [DecidableEq A] (x : ℝ) :
    x • (1 : QHerm A) = QHerm.diagonal (fun _ => x) := by
  ext i j : 2
  simp [Algebra.smul_def, Matrix.one_apply, Matrix.diagonal_apply, mul_ite]

variable (e : Engine) [e.N.Master] (p : PConfig)
variable (I : Idx) (u : I ↪ p.A) {D : ℝ} (hD : 0 < D)
include hD

private theorem normal_mixedV
    (h : p.floor.submatrix u = (D - 1/(e.a : ℝ)) • (1 : QHerm I)) :
    e.N.mixedV (pack I D).bg ((face p.cfg I u D).res p.floor) = 1 := by
  let := isEmpty_aux I D
  rw [e.N.mixedV_empty, bg_pack]
  have res : (face p.cfg I u D).res p.floor =
      (1/(e.a : ℝ)) • (1 : QHerm (pack I D).Row) := by
    rw [face_res _ _ _ hD,
      ← show (u ∘ (row I D).symm) = fun r => u ((row I D).symm r) from rfl,
      ← QHerm.submatrix_submatrix, h, QHerm.submatrix_smul,
      QHerm.submatrix_one _ (row I D).symm.injective,
      ← sub_smul, sub_sub_cancel]
  rw [res, QHerm.submatrix_smul, QHerm.submatrix_one _ Sum.inl_injective,
    scalar_id, e.N.V_zero_diagonal]
  simp only [mul_one_div_cancel e.N.a_pos.ne', max_eq_right zero_le_one, Finset.prod_const_one]

omit hD in
private theorem vert_eq (D : ℝ) (v w : (pack .unit D).Vert) : v = w :=
  (vert .unit D).symm.injective (by rfl)

private theorem mixedV_zero (a : p.A) (l : ℝ)
    (h : (e.a : ℝ) * (D - (p.floor.m a a).re) ≤ l)
    (v : (pack .unit D).Vert) :
    e.N.mixedV (pack .unit D).bg
      ((face p.cfg .unit (single a) D).res p.floor - QHerm.spike (.inl v) (l / e.a)) = 0 := by
  have : Subsingleton (pack .unit D).Vert := ⟨vert_eq D⟩
  apply e.N.mixedV_eq_zero
  intro pd
  rw [face_res _ _ _ hD] at pd
  refine (pd.diag_pos (.inl v)).not_ge ?_
  have h' : D - (p.floor.m a a).re ≤ l / e.a := (le_div_iff₀' e.N.a_pos).mpr h
  generalize l / (e.a : ℝ) = t at h' ⊢
  simpa [QHerm.diag, QHerm.spike_apply] using sub_nonpos.mpr h'

variable [e.Good] [EliminationLaws]

theorem injectivePi {l : I → ℝ} (hl : ∀ i, 0 ≤ l i)
    (h : ∀ i, (e.a : ℝ) * (D - (p.floor.m (u i) (u i)).re) ≤ l i) :
    Injective (e.exit (face p.cfg I u D) (exitPi I D l)).lim := by
  apply inj_of_singles
  intro i
  let v : (pack .unit D).Vert := vert .unit D ()
  apply Obj.Hom.ker_eq_bot.mp
  symm
  apply eq_of_len_eq bot_le
  let f := face p.cfg .unit (single (u i)) D
  rw [e.ker_ord_elim p f f (pack .unit D).id rfl _ v (fun w => vert_eq D w v) (isEmpty_aux ..),
    exit_ord_len _ _ (hl i),
    mixedV_zero e p hD _ _ (h i), mul_zero]
  simp

theorem injective {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ i, (e.a : ℝ) * (D - (p.floor.m (u i) (u i)).re) ≤ l) :
    Injective (e.exit (face p.cfg I u D) (exit I D l)).lim :=
  injectivePi e p I u hD (fun _ => hl) h

theorem normal
    (h : p.floor.submatrix u = (D - 1/(e.a : ℝ)) • (1 : QHerm I)) :
    Loss.Normal e p.cfg I u D where
  pos := e.sec_pos p
  vol J f := by
    rw [e.sec_elim p (face p.cfg J (f.trans u) D),
      normal_mixedV e p J (f.trans u) hD, mul_one]
    change p.floor.submatrix (u ∘ f) = _
    rw [← QHerm.submatrix_submatrix, h, QHerm.submatrix_smul, QHerm.submatrix_one _ f.injective]
  inj J f := by
    apply injective e p _ _ hD zero_le_one
    intro i
    change _ * (D - (p.floor.m (u (f i)) (u (f i))).re) ≤ _
    rw [diag_coord p.floor I u _ h, sub_sub_cancel, mul_one_div_cancel e.N.a_pos.ne']

end OAI.NumberTheory.BSD.C10.Batch

/-! ## Prices and accumulation -/

namespace OAI.NumberTheory.BSD.C10.Loss
open Batch

private theorem col {A : Type} [DecidableEq A] (i : A) :
    (query i).col = QCol.e i := by
  ext j k : 1
  rw [col_query, qpush_apply]
  rfl

variable {e : Engine} [e.Good] [e.N.Master] [e.Queryable] [DSL] [QueryAPI]

omit [e.Good] [e.N.Master] [DSL] [QueryAPI] in
private theorem fee_eq
    (r : PConfig) {D : ℝ} (hD : 0 < D)
    (i : r.A)
    (ht : (e.a : ℝ) * (D - r.floor.eval (query i).col) = 1)
    (c : ℝ) {F : e.L.Obj} (U : ((e.sec r.cfg).lim ⊗ₒ F).Cut) :
    fee (e.pull (face r.cfg .unit (single i) D) (exit .unit D (1 + c))) U =
      capCost len (e.rawW r (query i) (E := F)) U 1 c := by
  have h := e.rawW_mask r (query i) hD (P := [(.front (1+c).toNNReal, U)])
    (by simp [Tags.apart_cons])
  rw [Engine.rawMask, Tags.meet_cons, Tags.meet_nil, inf_top_eq, ht] at h
  rw [fee, capCost, one_mul]
  exact congrArg (len U - ·) h

omit [e.Queryable] [QueryAPI] in
private theorem rank_read
    {p q r : PConfig} (g : p.Emb q)
    (v : q.View r) {Y : QHerm q.A} (cov : v.cov = Y)
    {E : e.P.External} (V : Formula e p.cfg E) :
    len (V.eval (g.hom.trans v.hom)).lim =
      p.rank (Y.submatrix g.anc) V * (e.sec r.cfg).lim.vol := by
  subst Y
  exact (p.len_eval (g.view.trans v) V).trans (mul_comm ..)

/-- Reading one cost after realization, spectator, and link scaling. -/
private theorem cost_read
    {p q r : PConfig} (g : p.Emb q)
    (v : q.View r) {Y : QHerm q.A} (cov : v.cov = Y) (hY : q.OK Y)
    {X : QHerm p.A} (old : Y.submatrix g.anc = X)
    {E : e.P.External} (V : Formula e p.cfg E)
    (x : Shot.At q.A) (fresh : g.Fresh x.emb)
    {τ : ℝ} (hτ : 0 < τ) (b : QCol p.A)
    (link : (Y.m * x.col).submatrix g.anc id = Real.sqrt τ • b)
    (F : e.L.Obj) (s t : ℝ) :
    let U := (V.eval (g.hom.trans v.hom)).lim
    capCost len (e.rawW r (x.push v.anc) (E := E.lim ⊗ₒ F)) (U.incR F) (τ*s) (τ*t) =
      F.vol * ((e.sec r.cfg).lim.vol * (τ * p.F X b V s t)) := by
  subst X
  intro U
  have ok := g.ok_submatrix hY
  let G : e.P.External := .ofLim e.ultra F
  have re := capCost_transport_mul _ _ (rank_read g v cov)
    (fun t P => e.rawW_realize g x fresh v hY cov t P)
    (V.cyl G) (τ*s) (τ*t)
  refine re.trans ?_
  rw [link]
  have cyl := capCost_transport_mul _ _ (fun V => p.rank_cyl (Y.submatrix g.anc) V G)
    (fun t P => p.W_cyl ok (Real.sqrt τ • b) t G P) V (τ*s) (τ*t)
  rw [cyl, ← p.F_scale_sqrt ok b hτ, mul_comm _ G.lim.vol, mul_assoc, mul_comm (e.sec r.cfg).lim.vol]
  rfl

theorem accumulated {p q r : PConfig} (g : p.Emb q)
    (v : q.View r) {Y : QHerm q.A} (cov : v.cov = Y) (hY : q.OK Y)
    {X : QHerm p.A} (old : Y.submatrix g.anc = X)
    (I : Idx) (B : Matrix p.A I ℍ)
    {N : ℕ} {δ D A : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) (hD : 0 < D) (hA : 0 ≤ A)
    (fit : 1 + A/N ≤ e.a*D)
    (u : (I × Fin N) ↪ q.A) (fresh : g.Fresh u)
    (cross : Y.off g.anc u = Real.sqrt (δ/N) • B.submatrix id Prod.fst)
    (diag : Y.submatrix u = (D - 1/(e.a : ℝ)) • (1 : QHerm (I × Fin N)))
    {E : e.P.External} (V : Formula e p.cfg E)
    {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ N/δ) (htA : t ≤ A/δ) :
    let K := Idx.of (I × Fin N)
    let U := (V.eval (g.hom.trans v.hom)).lim
    let pulled := e.pull (face r.cfg K (u.trans v.anc) D) (exit K D (1 + A/N)) U
    let f := fun t s => ∑ i, capCost (p.rank X) (p.W X (B * QCol.e i)) V t s
    Budget (p.rank X V - len pulled / (e.sec r.cfg).lim.vol)
      (δ * f t t)
      (δ * (f t t + Real.exp (Fintype.card I * A) * (f (N/δ) (A/δ) - f t t)))
      (Fintype.card I * δ * t) := by
  -- Work with all array anchors present from the start.
  intro K U pulled f
  have hX : p.OK X := old ▸ g.ok_submatrix hY
  have rank : p.rank X V = len U / (e.sec r.cfg).lim.vol := by
    rw [← old, eq_div_iff (e.sec_pos r).ne']
    exact (rank_read g v cov V).symm
  let w := u.trans v.anc
  have d : r.floor.submatrix w = (D - 1/(e.a : ℝ)) • (1 : QHerm K) := by
    rw [← cov] at diag
    exact diag
  let b := fun i => B * QCol.e i
  let cost := fun i => capCost (p.rank X) (p.W X (b i)) V
  rw [rank]
  refine joint e r.cfg I w U hD hN hA hδ.le fit (Batch.normal e r K w hD d)
    (cost · t t) (cost · (N/δ) (A/δ))
    (fun i => (p.W_ok hX (b i)).capCost_mono _ (add_nonneg ht ht) htN htA) t ht ?_
  -- Remains to certify Prices: a low cap bound and an exact high fee.
  let τ := δ/N
  have τpos : 0 < τ := by unfold τ; positivity
  have τN : τ * (N/δ) = 1 := by unfold τ; field_simp
  have τA : τ * (A/δ) = A/N := by unfold τ; field_simp
  let W (i : K) {F : e.L.Obj} := e.rawW (E := F) r (query (w i))
  have hit (i : K) : (e.a : ℝ) * (D - r.floor.eval (query (w i)).col) = 1 := by
    rw [col, QHerm.eval_e]
    change _ * (D - (r.floor.m _ _).re) = _
    rw [diag_coord r.floor K w _ d, sub_sub_cancel, mul_one_div_cancel e.N.a_pos.ne']
  let m := (e.sec r.cfg).lim.vol
  have read (i : K) (F : e.L.Obj) (s t : ℝ) :
      capCost len (W i) (U.incR F) (τ*s) (τ*t) =
        F.vol * (m * (τ * cost i.1 s t)) := by
    let x := query (u i)
    have fresh' : g.Fresh x.emb := fresh.sub (single i)
    have link : (Y.m * x.col).submatrix g.anc id = Real.sqrt τ • b i.1 := by
      ext a k : 1
      rw [show x.col = QCol.e _ from col _, Matrix.submatrix_apply,
        QCol.mul_e_apply, Matrix.smul_apply]
      change Y.off g.anc u a i = Real.sqrt τ • (B * QCol.e i.1) a k
      rw [cross, Matrix.smul_apply, QCol.mul_e_apply]; rfl
    exact cost_read g v cov hY old V x fresh' τpos (b i.1) link F s t
  -- Now read at (t,t) and (N/δ,A/δ).
  constructor
  · intro i F
    exact capped_of_pressure _ _ _ (e.rawW_ok _ _)
      (fun U => fee_eq r hD (w i) (hit i) (A/N) U) (mul_nonneg τpos.le ht)
      ((mul_le_mul_of_nonneg_left htN τpos.le).trans_eq τN)
      ((mul_le_mul_of_nonneg_left htA τpos.le).trans_eq τA)
      (read i F t t)
  · intro i F
    have r₀ := read i F (N/δ) (A/δ)
    rw [τN, τA] at r₀
    exact (fee_eq r hD (w i) (hit i) (A/N) _).trans r₀

end OAI.NumberTheory.BSD.C10.Loss
