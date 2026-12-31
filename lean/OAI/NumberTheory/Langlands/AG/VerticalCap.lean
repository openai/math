module

public import OAI.NumberTheory.Langlands.AG.VLine.VerticalEuler
public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.AG.RowsAPI
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Valuation formula for the vertical Euler cap on top cycles
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

open CategoryTheory.Limits

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {t : Parameter G}
variable {L M : VLine t} {s : L.Sec} {w : M.Sec} {f : Y ⟶ X}

section

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ChartDimAPI k] [ECyAPI k]

namespace ECy

open Langlands

lemma cap_relation (hx : Charted X) (hy : Charted Y) (hf : PQPRep f)
    {p q : ℤ} (hd : DimLE Y q)
    {α β : Op f} (ha : α.HasDegree (p-q)) (hb : β.HasDegree (p-q))
    {n m : ℕ} (e : n • α = m • β) (z : ECy X p) :
    n • cap α q z = m • cap β q z := by
  apply ext_above hx hy hf hd
  intro U V _ u v g hu hg
  rw [map_nsmul,map_nsmul,eval_cap hx hy hf hd ha hu hg,eval_cap hx hy hf hd hb hu hg]
  rw [← Nat.cast_smul_eq_nsmul ℚ n, ← Nat.cast_smul_eq_nsmul ℚ m] at e ⊢
  have := congrArg (fun x : Op f => x.act hg (eval u z)) e
  simpa only [Op.smul_act,LinearMap.smul_apply] using this

lemma coeff_cap_relation (hx : Charted X) (hy : Charted Y) (hf : PQPRep f)
    {p q : ℤ} (hd : DimLE Y q)
    {α β : Op f} (ha : α.HasDegree (p-q)) (hb : β.HasDegree (p-q))
    {U V : Space k} {i : U ⟶ X} {j : V ⟶ Y} {g : V ⟶ U}
    (sq : IsPullback j g f i) (hi : OpenImm i)
    {n m : ℕ} (e : n • α.base sq = m • β.base sq)
    {y : Y.Pt} (hy' : HasDim y q) (mem : ptMap f y ∈ Set.range (ptMap i))
    (z : ECy X p) :
    n * coeff y (cap α q z) = m * coeff y (cap β q z) := by
  have hu := hx.openImm hi
  have hj := hi.base sq.flip
  have hv := hy.openImm hj
  obtain ⟨v,rfl⟩ := sq.range_ptMap.symm.le mem
  obtain ⟨r,hr,H⟩ := coeff_pull hy hv hj.etale hd v ((hv.hasDim_etale hy hj.etale v).mp hy')
  apply mul_left_cancel₀ hr.ne'
  rw [mul_left_comm, ← H, mul_left_comm r, ← H,
    pull_cap hx hy hu hv hf hd ha hi.etale sq,
    pull_cap hx hy hu hv hf hd hb hi.etale sq,
    ← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul (coeff v), ← map_nsmul (coeff v),
    cap_relation hu hv (hf.base sq) (hv.dimLE_etale hy hj.etale hd) (ha.base sq) (hb.base sq) e]

end ECy
end

lemma Parameter.Regular.over_open [ChartedAPI k] (ht : t.Regular)
    (hx : Charted X) (hf : OpenImm f) : (t.over f).Regular where
  reduced := (hx.openImm hf).reduced
  dense := by
    change Dense (t.sec.pull f).zeroSetᶜ
    rw [QC.Sec.zeroSet_pull]
    exact ht.dense.preimage hf.isOpenMap

variable [ChowBM k] [Biv (Space k)] [Orientation k]
variable [ChartChow k] [ChartDimAPI k] [ECyAPI k]
variable [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [EulerOnAPI k]
variable [RowsAPI k]

open ECy

/-- At a top point with valuation center, the vertical cap realizes
the valuation times the parameter cap. -/
lemma VLine.Extends.coeff_vertical (hs : L.Extends s) (ht : t.Regular)
    (hx : Charted X) (hn : NormalP X) (hy : Charted Y) {d : ℤ}
    (hd : DimLE Y d) (hf : Carries f t.sec.zeroSet) (hrep : PQPRep f)
    {y : Y.Pt} (hy' : HasDim y d) (hroot : t.RootPoint (ptMap f y))
    {a : t.Touch} (ha : a.center = ptMap f y)
    (z : ECy X (d+1)) :
    ∃ q : ℚ, a.val L.div = q ∧
      coeff y (cap (eulerAt s f) d z) = q * coeff y (cap (eulerAt t.sec f) d z) := by
  obtain ⟨n,m,U,pos,ho,hmem,rel⟩ := hroot.ratio hx hn ht.dense L.div
  have val := a.val_ratio ho (ha.symm ▸ hmem) rel
  lift m to ℕ using by
    exact_mod_cast val ▸ mul_nonneg (Nat.cast_nonneg _) (a.val_nonneg hs.effective)
  rw [natCast_zsmul] at rel
  let sq := IsPullback.of_hasPullback f (X.onSet U).ι
  have hi := openImm_onSet ho
  have gt (L : VLine t) (w : L.Sec) (hw : L.Extends w) :
      (eulerAt w f).HasDegree (d+1-d) := by
    simpa using eulerAt_degree L.line.isLine w hf (hw.zero_subset_param ht)
  have e := VLine.base_relation ht hf hs VLine.extends_scalar sq (ht.over_open hx hi) n m rel
  refine ⟨m / (n : ℚ), ?_, ?_⟩
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, eq_div_iff (by positivity),
      mul_comm, val, Int.cast_natCast]
  · rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
    exact coeff_cap_relation hx hy hrep hd (gt _ _ hs) (gt _ _ VLine.extends_scalar)
      sq hi e hy' (by rwa [range_ptMap_onSet]) z

end OAI.NumberTheory.Langlands.AG
