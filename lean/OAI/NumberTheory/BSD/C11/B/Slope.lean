module
public import OAI.NumberTheory.BSD.C11.B.SlopeTheorem
import OAI.NumberTheory.BSD.C11.B.Slope.Fundamental
import OAI.NumberTheory.BSD.C11.B.Slope.Bins
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C11.Slope

open QHerm C10

variable {ι : Type} [Fintype ι] {L M : Type*} [RankLat L] [RankLat M]
  {a : ℝ} {D : QDegree ι L} {W : QCol ι → ℝ → Penalty L → ℝ} {e : Biform ι}
  {X : QHerm ι} {x : QCol ι} {J : Type} [Fintype J]

/-- The cost degree matches the chosen rank and cut charges. -/
structure Price (X : QHerm ι) (Q : Charge D J) (q : ℝ) (d : Degree L) : Prop where
  reg : d.reg = D.reg
  eq (y : L) : D.reg y → d.d y = Q.val X q y

namespace Price

variable {Q : Charge D J} {q : ℝ} {d : Degree L}

lemma regular (p : Price X Q q d) {δ : ℝ} (B : Bins d δ) : D.GradingRegular B.g := by
  intro j
  rw [← p.reg]
  exact B.regular j

lemma best (p : Price X Q q d) {y : L} {t : ℝ} (hy : d.Opt t y) :
    Q.Best X (q-t) y := by
  intro z hz
  have val (u : L) (hu : d.reg u) : Q.val X (q-t) u = d.d u - t * len u := by
    rw [p.eq _ (p.reg ▸ hu)]
    unfold Charge.val
    ring
  have hu : d.reg z := by rwa [p.reg]
  rw [val z hu, val y hy.reg, hy.eq]
  exact d.le_call hu t

end Price

/-! Chain criterion -/

namespace Charge

variable (Q : Charge D J)

def cost (X : QHerm ι) (hX : 0 ≤ X) :=
  (D.scalar X hX).fee Q.U Q.b

lemma reg_cost (X : QHerm ι) (hX : 0 ≤ X) : (Q.cost X hX).reg = D.reg := rfl

lemma price (X : QHerm ι) (hX : 0 ≤ X) : Price X Q 0 (Q.cost X hX) where
  reg := Q.reg_cost X hX
  eq y hy := by
    rw [cost, Degree.d_fee _ _ Q.nn hy, QDegree.d_scalar, val, zero_mul, add_zero]

lemma bounded (b : BoxField a D W) (X : QHerm ι) (hX : 0 ≤ X) :
    ∃ c, (Q.cost X hX).Bounded c :=
  ⟨_, (b.bounded_scalar X hX).fee Q.U Q.b⟩

lemma test (b : BoxField a D W) (hX : 0 ≤ X) (x : QCol ι)
    {A : F L} (hA : (Q.cost X hX).Simple A) :
    (Q.cost X hX).obj A + (D.probe x).spread A ≤
      (Q.cost (X + rankOne x) (add_nonneg hX (rankOne_nonneg x))).energy := by
  have hz := add_nonneg hX (rankOne_nonneg x)
  obtain ⟨_,bn⟩ := Q.bounded b _ hz
  have sa : (Q.cost _ hz).Simple A := ⟨hA.simple, by
    rw [Q.reg_cost, ← Q.reg_cost X hX]
    exact hA.reg⟩
  refine le_trans ?_ (bn.finite.obj_le sa.regular)
  have E : (Q.cost _ hz).d = fun y => (Q.cost _ hX).d y + (D.probe x).d y := by
    funext y
    by_cases hy : D.reg y
    · rw [(Q.price _ hz).eq _ hy, (Q.price _ hX).eq _ hy, QDegree.d_probe]
      unfold val
      rw [inner_add_right, inner_rankOne]
      ring
    · rw [Degree.d_eq_zero _ hy, Degree.d_eq_zero _ hy, Degree.d_eq_zero _ hy, add_zero]
  rw [Degree.obj, Degree.obj, sub_add_eq_add_sub]
  apply sub_le_sub _ le_rfl
  unfold Degree.spread
  rw [E]
  exact (hA.simple.spread_add (Q.cost _ hX).d_bot (D.probe x).d_bot).ge

lemma stair (b : BoxField a D W) (du : DualVariation a D W e)
    (hX : X.PD) (x y : QCol ι) (hY : rankOne y ≤ X) (g : Grading L)
    (hg : (Q.cost X hX.nonneg).Supervised g) :
    (Q.cost X hX.nonneg).energy + e (rankOne x) X +
      (∑ j, Q.b j * (D.d (Q.U j)).eval x) + a⁻¹ * D.mixSq g y x ≤
    (Q.cost (X + rankOne x) (add_nonneg hX.nonneg (rankOne_nonneg x))).energy := by
  by_cases hx : x = 0
  · subst x
    simp [QDegree.mixSq]
  obtain ⟨R⟩ := Ray.nonempty b.pos hX hx
  have p := Q.price X hX.nonneg
  have cl : (Q.cost X hX.nonneg).Closed := (b.closed.scalar hX).fee _ _
  obtain ⟨_,bd⟩ := Q.bounded b X hX.nonneg
  let c := a⁻¹ * D.mixSq g y x
  let s := √(total L)
  let err (δ : ℝ) := δ * (s^2/(4*R.w)) + δ*c + (s*δ)^2 / 2
  have t : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have cont : Continuous err := by unfold err; fun_prop
    simpa [err] using cont.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine sub_nonpos.mp (ge_of_tendsto t ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)]
    with δ hδ hδ'
  obtain ⟨B,⟨r⟩⟩ := Bins.exists_refining cl bd hg hδ
  have pay := proxy_stairs b du R (p.regular B) Q 0 B.lo B.hi B.anti
    (fun j => p.best (B.opt_hi j)) (fun j => p.best (B.opt_lo j))
    B.pos.le B.width hδ' hY
  rw [← Bins.flag] at pay
  dsimp only [err,c,s]
  cash only [pay, Q.test b hX.nonneg x B.simple, B.obj_eq,
    pow_le_pow_left₀ dist_nonneg B.near 2,
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (D.mixSq_le r y x) (inv_pos.mpr b.pos).le)
      (sub_nonneg.mpr hδ')]

end Charge

theorem stairs (b : BoxField a D W) (du : DualVariation a D W e) : D.Stairs a⁻¹ e := by
  intro y x X hX hY J _ U m hm nn g _ _ hg
  let Q : Charge D J := ⟨U,m,hm,fun j => (nn j).le⟩
  exact Q.stair b du hX x y hY g hg

/-! Bridge -/

variable {i : L → M} {h : Degree M}

def chargeT {T : F L} (hT : Bridge.On D.reg T) (g : Levels) :
    Charge D (Fin g.n) where
  U j := cut T (g j.succ)
  b := g.jump
  reg _ := hT.2 _
  nn _ := (g.jump_pos _).le

lemma price_tilt {T : F L} (hT : Bridge.On D.reg T) {g : Levels} (hg : g.Supports T)
    (hX : 0 ≤ X) :
    Price X (chargeT hT g) g.lo ((D.scalar X hX).tilt T) where
  reg := rfl
  eq y hy := by
    rw [Degree.d_tilt _ hy, QDegree.d_scalar, Charge.val, pair_comm, indic, hg.pair_ind_eq]
    simp [chargeT, inf_comm _ y, add_assoc]

lemma spread_T {T : F L} (hT : Bridge.On D.reg T) {g : Levels} (hg : g.Supports T)
    (H : Horizontal D W x i h) (τ : M → ℝ) (hb : τ ⊥ = 0) (ht : τ ⊤ = 0) :
    spread τ (pushF i T) =
      ∑ l, (chargeT hT g).b l * τ (i ((chargeT hT g).U l)) := by
  have e : spread τ (pushF i T) = spread (fun y => τ (i y)) T := by
    simp only [spread, layer, H.embed.toGrade.toPush.cut_pushF, H.embed.top]
  rw [e, hg.spread_eq (by rw [H.embed.bot, hb]), H.embed.top, ht, mul_zero, zero_add]
  rfl

lemma bridge_X (box : BoxField a D W) (du : DualVariation a D W e)
    (H : Horizontal D W x i h) (R : Ray a X x) {w : ℝ} (hw : 0 < w) (hw' : w ≤ R.w)
    {A T : F L} (hA : Bridge.On D.reg A) (hT : Bridge.On D.reg T)
    {U : F M} (hU : h.Simple U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ V, Bridge.On D.reg V ∧
      ((D.scalar X R.pd.nonneg).spread A - (D.scalar X R.pd.nonneg).spread V ≤
        dist V A * (dist A T + √(total L) * δ) - dist V A ^ 2) ∧
      e (rankOne x) X + h.spread U - (dist U (pushF i T) + δ * √(total L))^2/(4*w) ≤
        (D.probe x).spread V := by
  obtain ⟨_, hc, hp⟩ := (hT.1.capped.eventually.and (eventually_ge_atTop 0)).exists
  obtain ⟨B⟩ := Bins.nonempty ((box.closed.scalar R.pd).tilt T)
    ((box.bounded_scalar X R.pd.nonneg).tilt hp hc) hδ
  have ha : (D.scalar X R.pd.nonneg).Simple A := ⟨hA.1,hA.2⟩
  have hf := ((D.scalar X R.pd.nonneg).simple_tilt).mp B.simple
  refine ⟨B.flag, ⟨hf.simple,hf.reg⟩, ?_, ?_⟩
  · have d := B.dual ((D.scalar X R.pd.nonneg).simple_tilt.mpr ha) T
    rwa [Degree.spread_tilt _ ha.regular, Degree.spread_tilt _ hf.regular,
      add_sub_cancel_right, add_sub_cancel_right] at d
  · obtain ⟨g,hg⟩ := hT.1.levels
    have p := price_tilt hT hg R.pd.nonneg
    exact proxy_bridge box du R (p.regular B) _ g.lo B.lo B.hi B.anti
      (fun j => p.best (B.opt_hi j)) (fun j => p.best (B.opt_lo j))
      hδ.le B.width H _ (spread_T hT hg H) hU hw hw'

lemma spread_combo (x : QCol ι) {Y : QHerm ι} (hY : 0 ≤ Y) (t δ : ℝ)
    (p : 0 ≤ t • rankOne x + δ • Y) {A : F L} (hA : Simple A) :
    (D.scalar _ p).spread A = t * (D.probe x).spread A + δ * (D.scalar _ hY).spread A := by
  have f : (D.scalar _ p).d =
      fun y => t * (D.probe x).d y + δ * (D.scalar _ hY).d y := by
    funext y
    rw [QDegree.d_scalar, QDegree.d_scalar, QDegree.d_probe, inner_add_right,
      real_inner_smul_right, inner_rankOne, real_inner_smul_right]
  have e := hA.spread_add (f := fun y => t * (D.probe x).d y)
    (g := fun y => δ * (D.scalar _ hY).d y)
    (by rw [Degree.d_bot, mul_zero]) (by rw [Degree.d_bot, mul_zero])
  rw [spread_mul, spread_mul] at e
  rw [Degree.spread, f]
  exact e

lemma young2 (s d : ℝ) {t : ℝ} (ht : t < 1) :
    s * d ≤ (1-t) * (s^2/2) + d^2 / (2*(1-t)) := by
  rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ (by have := sub_pos.mpr ht; positivity)]
  cash only [sq_nonneg ((1-t)*s-d)]

/-- Apply the two estimates at the perturbed test. Consolidate all
errors at scale δ, using Young's inequality with the full coefficient
`1-t`. -/
lemma bridge_perturbed (box : BoxField a D W) (du : DualVariation a D W e)
    (H : Horizontal D W x i h) (hx : x ≠ 0)
    {A T : F L} (hA : Bridge.On D.reg A) (hT : Bridge.On D.reg T)
    {U : F M} (hU : h.Simple U)
    {Y : QHerm ι} (hY : Y.PD)
    {K : ℝ} (hK : 0 ≤ K) (bd : (D.scalar Y hY.nonneg).Growth K)
    {t δ : ℝ} (ht : 0 < t) (ht' : t < 1) (hδ : 0 < δ) :
    ∃ V, Bridge.On D.reg V ∧
      t * (D.probe x).spread A +
        (h.spread U - (dist U (pushF i T) + δ * √(total L))^2 / (4 * a⁻¹ * t)) +
        t * e (rankOne x) (rankOne x) +
        δ * (e (rankOne x) Y + (D.scalar Y hY.nonneg).spread A - K * size A) -
        (dist A T + δ * (√(total L) + K))^2 / (2 * (1 - t)) ≤
      (1 + t) * ((D.probe x).spread V - dist V A ^ 2 / 2) := by
  have ha := inv_pos.mpr box.pos
  obtain ⟨R⟩ := Ray.nonempty box.pos ((hY.smul hδ).nonneg_add
    (smul_nonneg ht.le (rankOne_nonneg x))) hx
  have hw : a⁻¹ * t ≤ R.w := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (R.le_r (le_add_of_nonneg_right (hY.smul hδ).nonneg))
      ha.le
  obtain ⟨V,hV,h1,h2⟩ := bridge_X box du H R (mul_pos ha ht) hw hA hT hU hδ
  refine ⟨V,hV,?_⟩
  rw [spread_combo x hY.nonneg _ _ _ hA.1, spread_combo x hY.nonneg _ _ _ hV.1] at h1
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h2
  have bV := (bd V ⟨hV.1,hV.2⟩).trans
    (mul_le_mul_of_nonneg_left (size_triangle V A) hK)
  cash only [h1, h2, mul_le_mul_of_nonneg_left bV hδ.le,
    young2 (dist V A) (dist A T + δ * (√(total L) + K)) ht']

theorem bridge (box : BoxField a D W) (du : DualVariation a D W e)
    (H : Horizontal D W x i h) :
    Bridge i D.reg (D.probe x) h a⁻¹ (e (rankOne x) (rankOne x)) := by
  intro A hA T hT U hU t ht ht' ε hε
  rw [QDegree.reg_probe] at hA ⊢
  have ha := box.pos
  have su : h.Simple U := ⟨hU.1,hU.2⟩
  by_cases hx : x = 0
  · subst x
    have hz := (box.bounded H).growth U su
    rw [norm_zero, zero_pow (by decide), mul_zero, zero_mul, zero_mul, Degree.spread] at hz
    have eA : spread (D.probe 0).d A = 0 := by simp [spread, layer]
    refine ⟨A,hA,?_⟩
    rw [eA, dist_self, rankOne_zero, map_zero]
    have ht0 := sub_pos.mpr ht'
    cash only [hz,hε,
      show 0 ≤ dist U (pushF i T) ^ 2 / (4 * a⁻¹ * t) from by positivity,
      show 0 ≤ dist A T ^ 2 / (2 * (1-t)) from by positivity]
  classical
  obtain ⟨Y,hY⟩ : ∃ Y : QHerm ι, Y.PD := ⟨_, pd_one⟩
  obtain ⟨K,hK,bd⟩ : ∃ K : ℝ, 0 ≤ K ∧ (D.scalar Y hY.nonneg).Growth K := by
    have b := box.bounded_scalar Y hY.nonneg
    exact ⟨_, mul_nonneg b.nonneg (Real.sqrt_nonneg _), b.growth⟩
  let lhs (δ : ℝ) :=
    t * (D.probe x).spread A +
      (h.spread U - (dist U (pushF i T) + δ * √(total L))^2 / (4 * a⁻¹ * t)) +
      t * e (rankOne x) (rankOne x) +
      δ * (e (rankOne x) Y + (D.scalar Y hY.nonneg).spread A - K * size A) -
      (dist A T + δ * (√(total L) + K))^2 / (2 * (1 - t))
  have c : Continuous lhs := by unfold lhs; fun_prop
  have l : Tendsto lhs (𝓝[>] 0) (𝓝 (lhs 0)) := c.continuousWithinAt
  obtain ⟨δ,hd,hδ⟩ := ((l.eventually (le_mem_nhds (sub_lt_self _ hε))).and
    self_mem_nhdsWithin).exists
  obtain ⟨V,hV,hv⟩ := bridge_perturbed box du H hx hA hT su hY hK bd ht ht' hδ
  refine ⟨V,hV,?_⟩
  simpa only [lhs, zero_mul, add_zero, Degree.spread] using
    (sub_le_iff_le_add.mp (le_trans (show lhs 0 - ε ≤ lhs δ from hd) hv))

end OAI.NumberTheory.BSD.C11.Slope

namespace OAI.NumberTheory.BSD.C11

public theorem slopeTheorem : SlopeTheorem where
  stairs := Slope.stairs
  bridge b d _ _ _ h := Slope.bridge b d h

end OAI.NumberTheory.BSD.C11
