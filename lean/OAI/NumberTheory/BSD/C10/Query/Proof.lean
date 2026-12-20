module
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.Query.Spectator
import OAI.NumberTheory.BSD.C10.Query.Double
import OAI.NumberTheory.BSD.C10.Query.Joint
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import OAI.NumberTheory.BSD.C10.Stage.Floor
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped NNReal Quaternion Matrix Matrix.Norms.Frobenius OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10
namespace Engine

variable (e : Engine) [e.Queryable] (p : PConfig) (q : Shot.At p.A)

theorem len_rawProject {d : ℝ} (hd : 0 < d)
    {E : e.L.Obj} (P : Penalty ((e.sec p.cfg).lim ⊗ₒ E).Cut)
    {l : ℝ≥0} (hl : e.a * (d - p.floor.eval q.col) ≤ (l : ℝ)) :
    len (e.rawProject p.cfg q d P l) = e.rawW p q (e.a * (d - p.floor.eval q.col)) P := by
  have h := e.rawProject_inf p q hd P l ⊤
  rwa [Obj.Cut.incR_top, inf_top_eq, (e.rawW_ok p q).top _ l.coe_nonneg,
    (e.rawW_ok p q).bot _ l.coe_nonneg, (e.rawW_ok p q).vanishes (sub_nonpos.mpr hl),
    sub_zero] at h

end Engine

namespace PConfig

variable [DSL] {e : Engine} [e.Good] [e.Queryable] [e.N.Master]
variable {p p' m : PConfig} {X Y : QHerm p.A} (hX : p.OK X)
variable {E F : e.P.External}

omit [e.Queryable] in
private theorem len_eval' (v : p.View m) (hv : v.cov = X) (U : Formula e p.cfg E) :
    len (U.eval v.hom).lim = p.rank X U * (e.sec m.cfg).lim.vol := by
  rw [p.len_eval, hv, mul_comm]

include hX

theorem rawW_local (v : p.View m) (hv : v.cov = X) (q : Shot.At p.A) (t : ℝ)
    (P : Penalty (Formula e p.cfg E)) :
    e.rawW m (q.push v.anc) t (P.push fun U => (U.eval v.hom).lim) =
      p.wLocal X q t P * (e.sec m.cfg).lim.vol := by
  rw [wLocal]
  split
  next ht =>
    let d := t / e.a + X.eval q.col
    have hd : 0 < d := add_pos_of_pos_of_nonneg (div_pos ht e.N.a_pos)
      (QHerm.nonneg_iff.mp hX.pd.nonneg _)
    have h : e.a * (d - m.floor.eval (q.push v.anc).col) = t := by
      unfold d
      rw [q.eval_push, ← hv, View.cov, add_sub_cancel_right, mul_div_cancel₀ _ e.N.a_pos.ne']
    have hl := h.trans_le (Real.coe_toNNReal _ ht.le).ge
    rw [← len_eval' v hv, eval_project, Engine.projectCut_lim,
      Penalty.push_push, e.len_rawProject _ _ hd _ hl, h]
  next ht => rw [Engine.rawW, ite_eq_right ht, zero_mul]

theorem wLocal_ok (q : Shot.At p.A) :
    PressureOK (p.rank X) (p.wLocal X q (e := e) (E := E)) := by
  obtain ⟨r⟩ := hX.model
  refine (e.rawW_ok r.q (q.push r.view.anc)).pullback
    (fun U => (U.eval r.view.hom).lim) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (inv_nonneg.mpr (e.sec_pos r.q).le) ?_ ?_
  · intro U
    rw [len_eval' r.view r.cov, mul_comm (p.rank X U),
      inv_mul_cancel_left₀ (e.sec_pos r.q).ne']
  · intro t P
    rw [rawW_local hX r.view r.cov, mul_comm (p.wLocal X q t P),
      inv_mul_cancel_left₀ (e.sec_pos r.q).ne']

theorem rank_project_inf (q : Shot.At p.A) {d : ℝ} (hd : 0 < d)
    (P : Penalty (Formula e p.cfg E)) (l : ℝ≥0) (U : Formula e p.cfg E) :
    let t := e.a * (d - X.eval q.col)
    p.rank X (project p.cfg q d P l ⊓ U.cyl _) =
      p.wLocal X q t (Penalty.one l U + P) - p.wLocal X q t (Penalty.one l ⊥ + P) := by
  obtain ⟨r⟩ := hX.model
  dsimp only
  apply mul_right_cancel₀ (e.sec_pos r.q).ne'
  have he : r.q.floor.eval (q.push r.view.anc).col = X.eval q.col :=
    (q.eval_push r.view.anc _).trans (congrArg (·.eval q.col) r.cov)
  rw [sub_mul, ← rawW_local hX r.view r.cov, ← rawW_local hX r.view r.cov,
    ← len_eval' r.view r.cov]
  simp only [Formula.eval_inf, Formula.eval_cyl, eval_project, extproj, Engine.projectCut_lim,
    Penalty.push_push]
  rw [← he]
  simp only [Penalty.add_push, Penalty.one_push, Formula.eval_bot, extproj]
  exact e.rawProject_inf _ _ hd ..

theorem rank_project (q : Shot.At p.A) {d : ℝ} (hd : 0 < d)
    (P : Penalty (Formula e p.cfg E)) (l : ℝ≥0) :
    let t := e.a * (d - X.eval q.col)
    p.rank X (project p.cfg q d P l) =
      p.wLocal X q t P - p.wLocal X q t (Penalty.one l ⊥ + P) := by
  have h (F : e.P.External) : (⊤ : Formula e p.cfg E).cyl F = ⊤ :=
    Formula.ext fun _ => Transport.External.Cut.ext (fun _ => Obj.Cut.incR_top _)
  simpa only [h, inf_top_eq, (p.wLocal_ok hX q).top _ l.coe_nonneg] using
    p.rank_project_inf hX q hd P l ⊤

theorem wLocal_eq_rank (q : Shot.At p.A) {d : ℝ} (hd : 0 < d)
    (t : ℝ) (ht : e.a * (d - X.eval q.col) = t)
    (P : Penalty (Formula e p.cfg E)) {l : ℝ≥0} (hl : t ≤ (l : ℝ)) :
    p.wLocal X q t P = p.rank X (project p.cfg q d P l) := by
  rw [p.rank_project hX q hd, ht, (p.wLocal_ok hX q).bot _ l.coe_nonneg,
    (p.wLocal_ok hX q).vanishes (sub_nonpos.mpr hl), sub_zero]

/-- At a fixed shot diagonal, adding a penalty decreases pressure by
a difference of ranks, one term depending only on the added target. -/
theorem wLocal_drop (q : Shot.At p.A) {d : ℝ} (hd : 0 < d)
    (t : ℝ) (ht : e.a * (d - X.eval q.col) = t)
    (P : Penalty (Formula e p.cfg E)) (l : ℝ≥0) (U : Formula e p.cfg E) :
    p.wLocal X q t P - p.wLocal X q t (Penalty.one l U + P) =
      p.rank X (project p.cfg q d P l ⊔ U.cyl _) -
        p.rank X U * (e.out (q.s.exit d (.front l))).lim.vol := by
  have v := p.rank_val X (project p.cfg q d P l) (U.cyl _)
  rw [p.rank_project_inf hX q hd, p.rank_project hX q hd, ht, p.rank_cyl] at v
  cash only [v]

omit hX [e.Queryable] in
theorem wLocal_tr (f : p.Emb p') {Y : QHerm p'.A} (hY : p'.OK Y)
    (q : Shot.At p.A) (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p'.wLocal Y (q.push f.anc) t (P.push (·.tr f.hom)) =
      p.wLocal (Y.submatrix f.anc) q t P := by
  unfold wLocal
  rw [q.eval_push, ← tr_project, f.rank_tr hY]

/-- Two-sided bound at fixed query variance. -/
theorem wLocal_compare (q : Shot.At p.A) (h : X ≤ Y) (he : X.eval q.col = Y.eval q.col)
    (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p.wLocal Y q t P ≤ p.wLocal X q t P ∧
    p.wLocal X q t P - p.wLocal Y q t P ≤ P.sum (fun U => p.rank X U - p.rank Y U) := by
  constructor
  · unfold wLocal
    rw [he]
    split
    · exact p.rank_antitone _ hX h
    · exact le_rfl
  have hY := hX.mono h
  have nn (U : Formula e p.cfg E) : 0 ≤ p.rank X U - p.rank Y U :=
    sub_nonneg.mpr (p.rank_antitone U hX h)
  rcases le_or_gt t 0 with ht | ht
  · rw [(p.wLocal_ok hX q).vanishes ht, (p.wLocal_ok hY q).vanishes ht, sub_self]
    exact P.sum_nonneg fun U _ => nn U
  let d := t / e.a + X.eval q.col
  have hd : 0 < d := add_pos_of_pos_of_nonneg (div_pos ht e.N.a_pos)
    (QHerm.nonneg_iff.mp hX.pd.nonneg _)
  have hx : e.a * (d - X.eval q.col) = t := by
    unfold d
    rw [add_sub_cancel_right, mul_div_cancel₀ _ e.N.a_pos.ne']
  have hy : e.a * (d - Y.eval q.col) = t := by rwa [← he]
  induction P using Penalty.induction with
  | zero =>
      rw [(p.wLocal_ok hX q).base, (p.wLocal_ok hY q).base,
        p.rank_top_of_pos _ (e.sec_pos), p.rank_top_of_pos _ (e.sec_pos),
        sub_self, Penalty.zero_sum]
  | cons a ha U P ih =>
      let l : ℝ≥0 := ⟨a,ha⟩
      have hv := e.out_lim_vol_le (q.s.exit d (.front l))
      rw [Shot.exit_weight] at hv
      have hb : (e.out (q.s.exit d (.front l))).lim.vol ≤ a := hv
      rw [Penalty.add_sum, Penalty.one_sum, max_eq_left ha]
      change p.wLocal X q t (Penalty.one l U + P) - p.wLocal Y q t (Penalty.one l U + P) ≤ _
      cash -zeta only [ih, p.wLocal_drop hX q hd t hx P l U, p.wLocal_drop hY q hd t hy P l U,
        p.rank_antitone (project p.cfg q d P l ⊔ U.cyl _) hX h,
        mul_le_mul_of_nonneg_right hb (nn U)]

/-- Disjoint spectator. At a sum covariance, if targets come from the left,
then only shot atoms on the left matter. -/
theorem wLocal_sum {Y : QHerm p'.A} (hY : p'.OK Y)
    (q : Shot.At p.A) (q' : Shot.At (p.sum p').A)
    (hq : ∀ i, q'.atom (.inl i) = q.atom i)
    (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    (p.sum p').wLocal (X.block 0 Y) q' t (P.push (·.tr (p.inl p').hom)) = p.wLocal X q t P := by
  obtain ⟨r⟩ := hX.model
  obtain ⟨s⟩ := hY.model
  let v := r.view.sum s.view
  have hv : v.cov = X.block 0 Y := (r.sum s).cov
  let b := r.q.cfg.sumBlock s.q.cfg
  have vol : (e.sec (r.q.sum s.q).cfg).lim.vol =
      (e.sec r.q.cfg).lim.vol * (e.sec s.q.cfg).lim.vol :=
    (e.split b).lim.vol_eq.trans (TensorVol.vol_tens ..)
  apply mul_right_cancel₀ (e.sec_pos (r.q.sum s.q)).ne'
  rw [← rawW_local (hX.sum hY) v hv, vol, ← mul_assoc,
    ← rawW_local hX r.view r.cov,
    ← e.rawW_sum r.q s.q _ (q'.push v.anc) (q.agree_push _ _ q' hq) t E,
    Penalty.push_push, Penalty.push_push]
  refine congrArg (e.rawW _ _ _) (congrArg P.push (funext fun U => ?_))
  let N := e.splitR b E
  have h : N.lim.hom.map ((U.tr (p.inl p').hom).eval v.hom).lim =
      (U.eval r.view.hom).lim ⊗ₛ ⊤ :=
    congrArg Transport.External.Cut.lim (U.eval_block r.view.hom b)
  exact (Obj.Hom.comap_map_of_injective N.lim.injective _).symm.trans
    (congrArg N.lim.hom.comap h)

omit hX

theorem wLocal_compare_emb (f : p.Emb p') (q : Shot.At p'.A)
    {Y Z : QHerm p'.A} (hY : p'.OK Y) (h : Y ≤ Z) (he : Y.eval q.col = Z.eval q.col)
    (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    let w V := p'.wLocal V q t (P.push (·.tr f.hom))
    w Z ≤ w Y ∧ w Y - w Z ≤
      P.sum (fun U => p.rank (Y.submatrix f.anc) U - p.rank (Z.submatrix f.anc) U) := by
  simpa only [Penalty.push_sum, f.rank_tr hY, f.rank_tr (hY.mono h)] using
    (p'.wLocal_compare hY q h he t (P.push (·.tr f.hom)))

/-- Changing a cross block while fixing link is invisible to old targets. -/
theorem wLocal_cross (q : Shot) (X : QHerm p.A) (Y : QHerm q.supp)
    {B C : Matrix p.A q.supp ℍ}
    (hB : (p.grow q.supp).OK (X.block B Y)) (hC : (p.grow q.supp).OK (X.block C Y))
    (h : B * q.col = C * q.col) (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    let w V := (p.grow q.supp).wLocal V (q.place .inr) t
      (P.push (·.tr (p.toGrow q.supp).hom))
    w (X.block B Y) = w (X.block C Y) := by
  intro w
  let f := p.toGrow q.supp
  have hx : p.OK X := (without_expected_type f.ok_submatrix hB)
  let M (s : ℝ) := X + s • 1
  have hm : Tendsto M (𝓝[>] 0) (𝓝 X) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := X)).add (hi.smul
      (tendsto_const_nhds (x := (1 : QHerm p.A))))
  have hlim : Tendsto (fun s => P.sum fun U => p.rank X U - p.rank (M s) U)
      (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← P.sum_zero]
    refine P.tendsto_sum fun U _ => ?_
    have hc := (rank_locallyLipschitzOn _ U).continuousOn.continuousAt (p.isOpen_ok.mem_nhds hx)
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := p.rank X U)).sub (hc.tendsto.comp hm)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  obtain ⟨Z,hBZ,hCZ,hZ,hY⟩ := exists_joint_upper X Y h hs
  have hZ' : Z.submatrix f.anc = M s := hZ
  have he (D : Matrix p.A q.supp ℍ) :
      (X.block D Y).eval (q.place .inr).col = Z.eval (q.place .inr).col := by
    rw [q.eval_place, q.eval_place]
    exact hY.symm
  obtain ⟨hb,hb'⟩ := wLocal_compare_emb f (q.place .inr) hB hBZ (he B) t P
  obtain ⟨hc,hc'⟩ := wLocal_compare_emb f (q.place .inr) hC hCZ (he C) t P
  rw [hZ'] at hb' hc'
  exact abs_sub_le_iff.mpr ⟨(sub_le_sub_left hc _).trans hb', (sub_le_sub_left hb _).trans hc'⟩

/-- Reduction of a joint query on two fresh groups to its part on one
side; both sides share an old configuration, where targets live. -/
private theorem wLocal_double
    {p₁ p₂ : PConfig} (f : p.Emb p₁) (g : p.Emb p')
    (k : p'.Emb (p₁.sum p₂)) (hk : g.trans k = f.trans (p₁.inl p₂))
    {Y : QHerm p₁.A} {Z : QHerm p₂.A} (hY : p₁.OK Y) (hZ : p₂.OK Z)
    (q : Shot.At p₁.A) (q' : Shot.At p'.A)
    (hq : ∀ i, (q'.push k.anc).atom (.inl i) = q.atom i)
    (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p₁.wLocal Y q t (P.push (·.tr f.hom)) =
      p'.wLocal ((Y.block 0 Z).submatrix k.anc) q' t (P.push (·.tr g.hom)) := by
  rw [← wLocal_tr k (hY.sum hZ), ← wLocal_sum hY hZ q (q'.push k.anc) hq]
  simp only [Penalty.push_push, Formula.tr_tr, ← Emb.trans_hom, hk]

/-- Independence of fresh shot with prescribed link,
in the special case of bare fresh anchor extensions. -/
private theorem wLocal_pair (u v : Shot)
    {Y : QHerm u.supp} {Z : QHerm v.supp}
    {B : Matrix p.A u.supp ℍ} {C : Matrix p.A v.supp ℍ}
    (hB : (p.grow u.supp).OK (X.block B Y)) (hC : (p.grow v.supp).OK (X.block C Z))
    (h : B * u.col = C * v.col) (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    (p.grow u.supp).wLocal (X.block B Y) (u.place .inr) t
        (P.push (·.tr (p.toGrow u.supp).hom)) =
      (p.grow v.supp).wLocal (X.block C Z) (v.place .inr) t
        (P.push (·.tr (p.toGrow v.supp).hom)) := by
  have hY : (blank u.supp).OK Y :=
    (without_expected_type (p.inr (blank u.supp)).ok_submatrix hB)
  have hZ : (blank v.supp).OK Z :=
    (without_expected_type (p.inr (blank v.supp)).ok_submatrix hC)
  rw [wLocal_double _ (p.toGrow (u.sum v).supp) (p.firstDouble u.supp v.supp)
      rfl hB hZ _ ((u.sum v).place .inr) (p.firstDouble_agree u v),
    wLocal_double _ (p.toGrow (u.sum v).supp) (p.secondDouble u.supp v.supp)
      rfl hC hY _ ((u.sum v).place .inr) (p.secondDouble_agree u v)]
  have h₁ := (p.firstDouble u.supp v.supp).ok_submatrix (hB.sum hZ)
  have h₂ := (p.secondDouble u.supp v.supp).ok_submatrix (hC.sum hY)
  erw [p.submatrix_firstDouble X Y Z B] at h₁ ⊢
  erw [p.submatrix_secondDouble X Y Z C] at h₂ ⊢
  refine wLocal_cross (u.sum v) _ _ h₁ h₂ ?_ t P
  rw [Shot.col_sum]
  change B.fromCols 0 * Matrix.fromRows u.col v.col =
    Matrix.fromCols 0 C * Matrix.fromRows u.col v.col
  simp [Matrix.fromCols_mul_fromRows, h]

private theorem wLocal_bare (u : Shot) {Y : QHerm u.supp}
    {B : Matrix p.A u.supp ℍ} (hB : (p.grow u.supp).OK (X.block B Y))
    (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    (p.grow u.supp).wLocal (X.block B Y) (u.place .inr) t
        (P.push (·.tr (p.toGrow u.supp).hom)) = p.W X (B * u.col) t P := by
  have hx : p.OK X := (without_expected_type (p.toGrow u.supp).ok_submatrix hB)
  have hc := hx.unitCov (B * u.col)
  rw [unitCov, QHerm.aug] at hc
  rw [W]
  refine wLocal_pair u Shot.unit hB hc ?_ t P
  exact (Matrix.mul_one _).symm

/-- Fresh query independence, the canonical W interpretation. -/
theorem wLocal_fresh (f : p.Emb p') (q : Shot.At p'.A) (fresh : f.Fresh q.emb)
    {Y : QHerm p'.A} (hY : p'.OK Y) (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p'.wLocal Y q t (P.push (·.tr f.hom)) =
      p.W (Y.submatrix f.anc) ((Y.m * q.col).submatrix f.anc id) t P := by
  let k := f.growEmb q.s.supp q.emb fresh
  have h := wLocal_tr k hY (q.s.place .inr) t (P.push (·.tr (p.toGrow q.s.supp).hom))
  rw [Penalty.push_push] at h
  refine h.trans ?_
  have hx := k.ok_submatrix hY
  have eq : Y.submatrix k.anc =
      (Y.submatrix f.anc).block (Y.off f.anc q.emb) (Y.submatrix q.emb) :=
    Y.submatrix_elim f.anc q.emb
  rw [eq] at hx ⊢
  rw [q.link_col]
  exact wLocal_bare q.s hx t P

end PConfig
end OAI.NumberTheory.BSD.C10

/-! ### W laws -/

namespace OAI.NumberTheory.BSD.C10.PConfig

variable [DSL] {e : Engine} [e.Good] [e.Queryable] [e.N.Master]
variable {p p' m : PConfig} {X Y : QHerm p.A} (hX : p.OK X)
variable {E F : e.P.External}

private theorem realize (f : p.Emb p') (q : Shot.At p'.A) (fresh : f.Fresh q.emb)
    (v : p'.View m) {Y : QHerm p'.A} (hY : p'.OK Y) (hv : v.cov = Y) (t : ℝ)
    (P : Penalty (Formula e p.cfg E)) :
    e.rawW m (q.push v.anc) t (P.push fun U => (U.eval (f.hom.trans v.hom)).lim) =
      p.W (Y.submatrix f.anc) ((Y.m * q.col).submatrix f.anc id) t P * (e.sec m.cfg).lim.vol := by
  rw [← wLocal_fresh f q fresh hY, ← rawW_local hY v hv, Penalty.push_push]
  rfl

private theorem projected (f : p.Emb p') (q : Shot.At p'.A) (fresh : f.Fresh q.emb)
    {Y : QHerm p'.A} (hY : p'.OK Y) {d : ℝ} (hd : 0 < d)
    (P : Penalty (Formula e p.cfg E)) (l : ℝ≥0)
    (U : Formula e p.cfg E) :
    let w := p.W (e := e) (E := E) (Y.submatrix f.anc) ((Y.m * q.col).submatrix f.anc id)
      (e.a * (d - Y.eval q.col))
    p'.rank Y (project p'.cfg q d (P.push (·.tr f.hom)) l ⊓ (U.tr f.hom).cyl _) =
      w (Penalty.one l U + P) - w (Penalty.one l ⊥ + P) := by
  simp only [rank_project_inf hY q hd, ← wLocal_fresh f q fresh hY,
    Penalty.add_push, Penalty.one_push, Formula.tr_bot]

private theorem embed (f : p.Emb p') {Y : QHerm p'.A} (hY : p'.OK Y)
    (b : QCol p'.A) (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p'.W Y b t (P.push (·.tr f.hom)) =
      p.W (Y.submatrix f.anc) (b.submatrix f.anc id) t P := by
  let k := f.trans (p'.toGrow .unit)
  have hf := (p'.fresh_toGrow .unit).pre f
  have he : ((p'.unitCov Y b).m * (Shot.unit.place .inr).col).submatrix k.anc id =
      b.submatrix f.anc id :=
    congrArg (fun c : QCol p'.A => c.submatrix f.anc id)
      (Shot.link_unit Y b ((Y - p'.floor)⁻¹.eval b + 2))
  rw [W, Penalty.push_push]
  simp only [Formula.tr_tr]
  change (p'.grow .unit).wLocal _ _ _ (P.push (·.tr k.hom)) = _
  rw [wLocal_fresh k _ hf (hY.unitCov b), he]
  rfl

private theorem w_aug {b : QCol p.A} {r : ℝ}
    (hr : (p.grow .unit).OK (X.aug b r)) (t : ℝ) (P : Penalty (Formula e p.cfg E)) :
    p.W X b t P =
      (p.grow .unit).wLocal (X.aug b r) (Shot.unit.place .inr) t
        (P.push (·.tr (p.toGrow .unit).hom)) := by
  rw [wLocal_fresh _ _ (p.fresh_toGrow _) hr, toGrow_anc]
  have he : ((X.aug b r).m * (Shot.unit.place .inr).col).submatrix
      Function.Embedding.inl id = b := Shot.link_unit X b r
  rw [he]; rfl

private theorem lip (P : Penalty (Formula e p.cfg E)) :
    LocallyLipschitzOn {z : QHerm p.A × QCol p.A × ℝ | p.OK z.1}
      (fun z => p.W z.1 z.2.1 z.2.2 P) := by
  apply locLip_of_charts e.a
  intro d hd
  let l : ℝ≥0 := ⟨e.a * d, mul_nonneg e.N.a_pos.le hd.le⟩
  let U := project (p.grow .unit).cfg (Shot.unit.place .inr) d
    (P.push (·.tr (p.toGrow .unit).hom)) l
  refine ⟨_, rank_locallyLipschitzOn _ U, ?_⟩
  rintro ⟨X,b,t⟩ hr
  dsimp only at hr ⊢
  have ht : (X.aug b (d - t/e.a)).eval (Shot.unit.place .inr).col = d - t/e.a :=
    Shot.eval_unit _ _ _
  have hl : t ≤ e.a * d := by
    rw [mul_comm, ← div_le_iff₀ e.N.a_pos, ← sub_nonneg, ← ht]
    exact QHerm.nonneg_iff.mp hr.pd.nonneg _
  rw [w_aug hr]
  exact wLocal_eq_rank hr _ hd t
    (by rw [ht, sub_sub_cancel, mul_div_cancel₀ _ e.N.a_pos.ne']) _ (l := l) hl

include hX

private theorem cmp (h : X ≤ Y) (b : QCol p.A) (t : ℝ)
    (P : Penalty (Formula e p.cfg E)) :
    p.W Y b t P ≤ p.W X b t P ∧
    p.W X b t P - p.W Y b t P ≤ P.sum fun U => p.rank X U - p.rank Y U := by
  let r := (X - p.floor)⁻¹.eval b + 2
  have hx : (p.grow .unit).OK (X.aug b r) := hX.unitCov b
  have hr : X.aug b r ≤ Y.aug b r := by rw [QHerm.aug, QHerm.aug, QHerm.block_le_block]; exact ⟨h,le_rfl⟩
  rw [w_aug hx, w_aug (hx.mono hr)]
  exact (without_expected_type wLocal_compare_emb (p.toGrow .unit) (Shot.unit.place .inr)
    hx hr ((Shot.eval_unit X b r).trans (Shot.eval_unit Y b r).symm) t P)

private theorem reading (b : QCol p.A) :
    ∃ (m : PConfig) (v : p.View m) (q : Shot.At m.A), v.cov = X ∧
      (∀ (t : ℝ) {E : e.P.External} (P : Penalty (Formula e p.cfg E)),
        e.rawW m q t (P.push fun U => (U.eval v.hom).lim) =
          p.W X b t P * (e.sec m.cfg).lim.vol) ∧
      ∀ (r t : ℝ) {E : e.P.External} (P : Penalty (Formula e p.cfg E)),
        e.rawW m (q.dilate r) t (P.push fun U => (U.eval v.hom).lim) =
          p.W X (r • b) t P * (e.sec m.cfg).lim.vol := by
  obtain ⟨s⟩ := (hX.unitCov b).model
  let f := p.toGrow .unit
  let q : Shot.At (p.grow .unit).A := Shot.unit.place .inr
  have hb : ((p.unitCov X b).m * (show QCol (p.A ⊕ Unit) from q.col)).submatrix f.anc id = b :=
    Shot.link_unit X b ((X - p.floor)⁻¹.eval b + 2)
  refine ⟨s.q, f.view.trans s.view, q.push s.view.anc,
    by rw [View.trans_cov, s.cov]; rfl, ?_, ?_⟩
  · intro t E P
    refine (realize f q (p.fresh_toGrow _) s.view (hX.unitCov b) s.cov t P).trans ?_
    rw [hb]; rfl
  intro r t E P
  refine (realize f (q.dilate r) (p.fresh_toGrow _) s.view (hX.unitCov b) s.cov t P).trans ?_
  rw [Shot.At.col_dilate, Matrix.mul_smul, Matrix.submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, hb]
  rfl

private theorem ok (b : QCol p.A) : PressureOK (p.rank X) (p.W X b (e := e) (E := E)) := by
  obtain ⟨m,v,q,hv,h,-⟩ := reading (e := e) hX b
  refine (e.rawW_ok m q).pullback
    (fun U => (U.eval v.hom).lim) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (inv_nonneg.mpr (e.sec_pos m).le) ?_ ?_
  · intro U
    rw [len_eval' v hv, mul_comm (p.rank X U), inv_mul_cancel_left₀ (e.sec_pos m).ne']
  · intro t P
    rw [h, mul_comm (p.W X b t P), inv_mul_cancel_left₀ (e.sec_pos m).ne']

private theorem scale {r : ℝ} (hr : 0 < r) (b : QCol p.A) (t : ℝ)
    (P : Penalty (Formula e p.cfg E)) :
    p.W X (r • b) (r^2 * t) (P.scale (r^2)) = r^2 * p.W X b t P := by
  obtain ⟨m,v,q,-,h,hd⟩ := reading (e := e) hX b
  apply mul_right_cancel₀ (e.sec_pos m).ne'
  rw [← hd, mul_assoc, ← h, Penalty.scale_push, e.rawW_dilate _ _ hr]

private theorem cyl (b : QCol p.A) (t : ℝ) (F : e.P.External)
    (P : Penalty (Formula e p.cfg E)) :
    p.W X b t (P.push (·.cyl F)) = p.W X b t P * F.lim.vol := by
  obtain ⟨m,v,q,-,h,-⟩ := reading (e := e) hX b
  apply mul_right_cancel₀ (e.sec_pos m).ne'
  rw [← h, mul_right_comm, ← h, ← Engine.rawW_incR, Penalty.push_push, Penalty.push_push]
  rfl

private theorem iso (b : QCol p.A) (t : ℝ) (f : E ≅ₓ F) (P : Penalty (Formula e p.cfg E)) :
    p.W X b t (P.push (·.map f.hom)) = p.W X b t P := by
  obtain ⟨m,v,q,-,h,-⟩ := reading (e := e) hX b
  apply mul_right_cancel₀ (e.sec_pos m).ne'
  rw [← h, ← h]
  conv_rhs => rw [← e.rawW_bijective _ _ _ f.lim.bijective]
  rw [Penalty.push_push, Penalty.push_push]; rfl

private theorem limIso (b : QCol p.A) (t : ℝ) (f : E.lim ≅ₒ F.lim)
    (P : Penalty (Formula e p.cfg E)) :
    p.W X b t (P.push (·.mapLim (F := F) f.hom)) = p.W X b t P := by
  obtain ⟨m,v,q,-,h,-⟩ := reading (e := e) hX b
  apply mul_right_cancel₀ (e.sec_pos m).ne'
  rw [← h, ← h]
  conv_rhs => rw [← e.rawW_bijective _ _ _ f.bijective]
  simp only [Penalty.push_push, Formula.lim_eval_mapLim]

end OAI.NumberTheory.BSD.C10.PConfig

namespace OAI.NumberTheory.BSD.C10.PConfig

public theorem queryAPI [DSL] : QueryAPI where
  W_ok hX b := ok hX b
  W_locallyLipschitz := lip
  W_antitone hX h b t _ P := (cmp hX h b t P).1
  W_sub_le hX h b t _ P := (cmp hX h b t P).2
  W_embed f _ hY b t _ P := embed f hY b t P
  W_scale hX _ hr b t _ P := scale hX hr b t P
  W_cyl hX b t _ F P := cyl hX b t F P
  W_iso hX b t _ _ f P := iso hX b t f P
  W_limIso hX b t _ F f P := limIso (F := F) hX b t f P
  rawW_realize _ _ _ _ _ _ _ f q fresh v _ hY hv t _ P := realize f q fresh v hY hv t P
  project_rank_inf f q fresh _ hY _ hd _ P l U := projected f q fresh hY hd P l U

end OAI.NumberTheory.BSD.C10.PConfig
