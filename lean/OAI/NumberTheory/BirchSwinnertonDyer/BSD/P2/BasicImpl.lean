module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Cap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Similarity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic

/-! The local cost under level change. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped ENNReal

namespace BSD.P2

variable {F K : Level} {P Q P' Q' : Rx} {A B : Pole} {r : ℝ}

namespace Guard

open Level

section Finite

variable (w : FPlace F) (v : Place F)

lemma tsum_points (O : Set F.Time) (f : Point F → ℝ≥0∞) :
    ∑' z : points O, f z = f none + ∑' z : O, f (some z) := by
  have hd : Disjoint {none} (some '' O) := by simp
  rw [points, insert_eq,
    Summable.tsum_union_disjoint hd ENNReal.summable ENNReal.summable,
    tsum_singleton, tsum_image f (Option.some_injective _).injOn]

lemma finiteSum_eq (b P x y) :
    finiteSum w v (orbit w b) P x y =
      min (radius x) (radius y) * ENNReal.ofReal (P.x.down F v) +
      cap w b x y (fun z => ENNReal.ofReal (P.seam.down F z)) := by
  rw [finiteSum, tsum_points _ (fun z => weight w v P z * min (M w x y) (M w x z))]
  congr 1
  rw [min_M, weight_none]
  simp only [radius_none, min_eq_left le_top, indices_none', inter_empty, setLIntegral_empty, add_zero,
    div_eq_mul_inv]
  calc
    _ = ((index w : ℝ≥0∞)⁻¹ * index w) *
        ((ENNReal.ofReal (period w))⁻¹ * ENNReal.ofReal (period w)) *
        (min (radius x) (radius y) * ENNReal.ofReal (P.x.down F v)) := by ring
    _ = _ := by
      rw [ENNReal.inv_mul_cancel (index_pos' w).ne' (by simp),
        ENNReal.inv_mul_cancel (period_pos' w).ne' (by simp), one_mul, one_mul]

end Finite

section Raise

variable (h : F ≤ K)

lemma depth_restr (v : Place K) (hp : P.AtLevel F) (x) :
    depth (below h v) P (restrPoint h x) = depth v P x := by
  cases x with
  | none => exact (hp.x.down_of_le h v).symm
  | some x => exact hp.seam.down_restrTime h x

lemma finiteSum_raise (w : FPlace K) (v : Place K)
    {b} (hp : P.AtLevel F) {x} (hx : x ∈ points (orbit w b)) (y) :
    finiteSum w v (orbit w b) P x y ≤
      finiteSum (belowF h w) (below h v)
        (orbit (belowF h w) (restrTime h b)) P (restrPoint h x) (restrPoint h y) := by
  rw [finiteSum_eq, finiteSum_eq, hp.x.down_of_le h,
    radius_restrPoint, radius_restrPoint]
  apply add_le_add le_rfl
  simpa only [hp.seam.down_restrTime] using
    cap_restr_le h w hx y (fun z => ENNReal.ofReal (P.seam.down F z))

lemma ray_restr (g : K.G) (hp : P.AtLevel F) (z) :
    ray (restr h g) P z = ray g P z := by
  funext t
  rw [ray, ray, ← hp.seam.down_restrTime h]
  rfl

private lemma below_f (w : FPlace K) (g : K.G) :
    below h (g • Place.finite w) = restr h g • Place.finite (belowF h w) :=
  congrArg Place.finite (belowF_smul h w g)

private lemma below_i (w : IPlace K) (g : K.G) :
    below h (g • Place.infinite w) = restr h g • Place.infinite (belowI h w) :=
  congrArg Place.infinite (belowI_smul h w g)

lemma archEval_restr (w : IPlace K) (g : K.G) (hp : P.AtLevel F) (z) :
    archEval (belowI h w) (restr h g) P z = archEval w g P z := by
  rw [archEval, archEval, ray_restr h _ hp, ← restr_conjOver,
    ← map_mul, ray_restr h _ hp, hp.x.down_of_le h, below_i]

lemma archTest_restr (w : IPlace K) (g : K.G) (hp : P.AtLevel F)
    {x y} (hx : x ∈ points (chart w g)) (hy : y ∈ points (chart w g)) :
    archTest (belowI h w) (restr h g) P (restrPoint h x) (restrPoint h y) =
      archTest w g P x y := by
  simp only [archTest, coord_restrPoint h w g hx, coord_restrPoint h w g hy,
    archEval_restr h w g hp]

end Raise
end Guard

namespace GuardImpl

open Guard Level Filter

lemma cost_raise : P.AtLevel F → Q.AtLevel F → ∀ (h : F ≤ K) (w : Place K),
    cost K w P Q ≤ cost F (Level.below h w) P Q := by
  intro hp hq h w
  cases w with
  | finite w =>
    rw [cost_fin_le, below_finite]
    intro b x hx y hy hxp hyq
    rw [← depth_restr h _ hp, below_f] at hxp
    rw [← depth_restr h _ hq, below_f] at hyq
    apply (finiteSum_raise h w _ (hp.add hq) hx y).trans
    rw [below_f]
    exact finiteSum_le_cost (belowF h w) (restrTime h b)
      (restrPoint_mem_orbit h w hx) (restrPoint_mem_orbit h w hy) hxp hyq
  | infinite w =>
    rw [cost_arch_le, below_infinite]
    intro g x hx y hy hxp hyq
    rw [← depth_restr h _ hp, below_i] at hxp
    rw [← depth_restr h _ hq, below_i] at hyq
    rw [← archTest_restr h w g (hp.add hq) hx hy]
    exact archTest_le_cost (belowI h w) (restr h g)
      (restrPoint_mem_chart h w g hx) (restrPoint_mem_chart h w g hy) hxp hyq

lemma cost_mono : ∀ {w : Place F}, P ≤ P' → Q ≤ Q' →
    cost F w P Q ≤ cost F w P' Q' := by
  intro w hp hq
  cases w with
  | finite w =>
    rw [cost_fin_le]
    intro b x hx y hy hxp hyq
    exact (finiteSum_mono _ _ _ (add_le_add hp hq) x y).trans
      (finiteSum_le_cost w b hx hy (hxp.trans_le (depth_mono _ hp x))
        (hyq.trans_le (depth_mono _ hq y)))
  | infinite w =>
    rw [cost_arch_le]
    intro g x hx y hy hxp hyq
    exact (archTest_mono _ _ (add_le_add hp hq) x y).trans
      (archTest_le_cost w g hx hy (hxp.trans_le (depth_mono _ hp x))
        (hyq.trans_le (depth_mono _ hq y)))

lemma cost_comm : ∀ (F : Level) (w : Place F) (P Q : Rx), cost F w P Q = cost F w Q P := by
  intro F w P Q
  have le (P Q) : cost F w P Q ≤ cost F w Q P := by
    cases w with
    | finite w =>
      rw [cost_fin_le]
      intro b x hx y hy hxp hyq
      rw [finiteSum_comm, add_comm]
      exact finiteSum_le_cost w b hy hx hyq hxp
    | infinite w =>
      rw [cost_arch_le]
      intro g x hx y hy hxp hyq
      rw [archTest_comm, add_comm]
      exact archTest_le_cost w g hy hx hyq hxp
  exact le_antisymm (le P Q) (le Q P)

lemma cost_zero : ∀ (F : Level) (w : Place F) (P : Rx), cost F w P 0 = 0 := by
  intro F w P
  apply nonpos_iff_eq_zero.mp
  cases w with
  | finite w => rw [cost_fin_le]; simp
  | infinite w => rw [cost_arch_le]; simp

lemma cost_zero_left : ∀ (F : Level) (w : Place F) (P : Rx), cost F w 0 P = 0 := by
  intros; rw [cost_comm, cost_zero]

lemma cost_smul : 0 ≤ r → ∀ (F : Level) (w : Place F) (P Q : Rx),
    cost F w (r • P) (r • Q) = ENNReal.ofReal r * cost F w P Q := by
  intro hr F w P Q
  rcases hr.eq_or_lt with rfl|hr'
  · simp [cost_zero]
  cases w with
  | finite w =>
    simp only [cost, finiteCost, depth_smul, mul_pos_iff_of_pos_left hr', ← smul_add,
      finiteSum_smul w _ _ hr, ENNReal.mul_iSup]
  | infinite w =>
    simp only [cost, archCost_eq, depth_smul, mul_pos_iff_of_pos_left hr', ← smul_add,
      archTest_smul w _ hr', ENNReal.mul_iSup]

lemma GuardsAt.symm : GuardsAt F P Q A → GuardsAt F Q P A := by
  intro h
  refine ⟨h.nonneg, h.pin, h.right, h.left, h.level, fun w => ?_⟩
  rw [cost_comm]
  exact h.bound w

lemma GuardsAt.mono : GuardsAt F P Q A → A ≤ B → B.IsPin → B.AtLevel F →
    GuardsAt F P Q B := by
  intro h le pin level
  exact ⟨h.nonneg.trans le, pin, h.left, h.right, level,
    fun w => (h.bound w).trans (ENNReal.ofReal_le_ofReal (Pole.down_mono _ _ _ _ le))⟩

lemma GuardsAt.weaken : GuardsAt F P Q A → P' ≤ P → Q' ≤ Q →
    P'.AtLevel F → Q'.AtLevel F → GuardsAt F P' Q' A := by
  intro h hp hq lp lq
  exact ⟨h.nonneg, h.pin, lp, lq, h.level, fun w => (cost_mono hp hq).trans (h.bound w)⟩

lemma GuardsAt.raise : GuardsAt F P Q A → F ≤ K → GuardsAt K P Q A := by
  intro h le
  refine ⟨h.nonneg, h.pin, h.left.mono le, h.right.mono le, h.level.mono le, fun w => ?_⟩
  rw [h.level.down_of_le le]
  exact (cost_raise h.left h.right le w).trans (h.bound _)

lemma GuardsAt.inf : GuardsAt F P Q A → GuardsAt F P Q B → GuardsAt F P Q (A ⊓ B) := by
  intro ha hb
  refine ⟨le_inf ha.nonneg hb.nonneg, ha.pin.inf hb.pin, ha.left, ha.right,
    ha.level.inf hb.level, fun w => ?_⟩
  rw [Pole.down_inf, ENNReal.ofReal_min]
  exact le_min (ha.bound w) (hb.bound w)

lemma GuardsAt.smul : GuardsAt F P Q A → 0 ≤ r → GuardsAt F (r • P) (r • Q) (r • A) := by
  intro h hr
  refine ⟨smul_nonneg hr h.nonneg, h.pin.smul _, h.left.smul _, h.right.smul _,
    h.level.smul _, fun w => ?_⟩
  rw [cost_smul hr, Pole.down_smul, ENNReal.ofReal_mul hr]
  exact mul_le_mul_right (h.bound w) _

lemma Guards.eventually : Guards P Q A → ∀ᶠ F in atTop, GuardsAt F P Q A := by
  rintro ⟨F,h⟩
  exact (eventually_ge_atTop F).mono fun _ => GuardsAt.raise h

lemma Guards.symm : Guards P Q A → Guards Q P A := by
  rintro ⟨_,h⟩
  exact (GuardsAt.symm h).guards

lemma Guards.mono : Guards P Q A → A ≤ B → B.IsPin → Guards P Q B := by
  intro h le pin
  obtain ⟨_,h,l⟩ := ((Guards.eventually h).and B.eventually_atLevel).exists
  exact (GuardsAt.mono h le pin l).guards

lemma Guards.weaken : Guards P Q A → P' ≤ P → Q' ≤ Q → Guards P' Q' A := by
  intro h hp hq
  obtain ⟨_,h,lp,lq⟩ :=
    ((Guards.eventually h).and (P'.eventually_atLevel.and Q'.eventually_atLevel)).exists
  exact (GuardsAt.weaken h hp hq lp lq).guards

lemma Guards.inf : Guards P Q A → Guards P Q B → Guards P Q (A ⊓ B) := by
  intro ha hb
  obtain ⟨_,ha,hb⟩ := ((Guards.eventually ha).and (Guards.eventually hb)).exists
  exact (GuardsAt.inf ha hb).guards

lemma Guards.smul : Guards P Q A → 0 ≤ r → Guards (r • P) (r • Q) (r • A) := by
  rintro ⟨_,h⟩ hr
  exact (GuardsAt.smul h hr).guards

lemma Guards.zero : ∀ (P : Rx), Guards P 0 0 := by
  intro P
  obtain ⟨F,h⟩ := P.level
  exact ⟨F, le_rfl, by simp, h, by simp, by simp, by simp [cost_zero]⟩

lemma Guards.zero_left : ∀ (P : Rx), Guards 0 P 0 := by
  exact fun P => Guards.symm (Guards.zero P)

lemma GuardsAt.finiteCosts : GuardsAt F P Q A → FiniteCosts F P Q := by
  intro h
  refine ⟨fun w => (h.bound w).trans_lt ENNReal.ofReal_lt_top,
    (A.finite_support_down F).subset ?_⟩
  intro w hw hz
  exact hw (nonpos_iff_eq_zero.mp ((h.bound w).trans (by simp [hz])))

lemma FiniteCosts.symm : FiniteCosts F P Q → FiniteCosts F Q P := by
  intro h
  constructor
  · intro w; rw [cost_comm]; exact h.lt_top w
  · simpa only [cost_comm F _ P Q] using h.finite

lemma FiniteCosts.weaken : FiniteCosts F P Q → P' ≤ P → Q' ≤ Q → FiniteCosts F P' Q' := by
  intro h hp hq
  refine ⟨fun w => (cost_mono hp hq).trans_lt (h.lt_top w), h.finite.subset ?_⟩
  intro w hw hz
  exact hw (nonpos_iff_eq_zero.mp ((cost_mono hp hq).trans_eq hz))

lemma leastGuard_nonneg : ∀ (F : Level) (P Q : Rx), 0 ≤ leastGuard F P Q := by
  intros
  rw [leastGuard]
  split
  · rintro (v|x)
    · rw [Pole.ofPlaces_inl]
      exact ENNReal.toReal_nonneg
    · simp
  · exact le_rfl

lemma leastGuard_pin : ∀ (F : Level) (P Q : Rx), (leastGuard F P Q).IsPin := by
  intros
  rw [leastGuard]
  split <;> simp

lemma leastGuard_level : ∀ (F : Level) (P Q : Rx), (leastGuard F P Q).AtLevel F := by
  intros
  rw [leastGuard]
  split <;> simp

lemma FiniteCosts.down_leastGuard : FiniteCosts F P Q →
    ∀ w, (leastGuard F P Q).down F w = (cost F w P Q).toReal := by
  intro h w
  rw [leastGuard, _root_.dite_eq_left h, Pole.down_ofPlaces]
  rfl

lemma FiniteCosts.cost_eq : FiniteCosts F P Q →
    ∀ w, cost F w P Q = ENNReal.ofReal ((leastGuard F P Q).down F w) := by
  intro h w
  rw [FiniteCosts.down_leastGuard h, ENNReal.ofReal_toReal (h.lt_top w).ne]

lemma leastGuard_comm : ∀ (F : Level) (P Q : Rx),
    leastGuard F P Q = leastGuard F Q P := by
  intro F P Q
  rw [leastGuard, leastGuard]
  by_cases h : FiniteCosts F P Q
  · rw [_root_.dite_eq_left h, _root_.dite_eq_left (FiniteCosts.symm h)]
    congr 1
    ext w
    change (cost F w P Q).toReal = (cost F w Q P).toReal
    rw [cost_comm]
  · rw [_root_.dite_eq_right h, _root_.dite_eq_right (mt FiniteCosts.symm h)]

lemma leastGuard_le : ∀ {w : Place F} {c : ℝ}, 0 ≤ c →
    cost F w P Q ≤ ENNReal.ofReal c → (leastGuard F P Q).down F w ≤ c := by
  intro w c hc le
  by_cases h : FiniteCosts F P Q
  · rw [FiniteCosts.cost_eq h, ENNReal.ofReal_le_ofReal_iff hc] at le
    exact le
  · rw [leastGuard, _root_.dite_eq_right h, Pole.down_zero]
    exact hc

lemma leastGuard_zero : ∀ {w : Place F}, cost F w P Q = 0 →
    (leastGuard F P Q).down F w = 0 := by
  intro w hw
  exact le_antisymm (leastGuard_le le_rfl (by simp [hw]))
    (Pole.down_nonneg (leastGuard_nonneg F P Q) w)

lemma FiniteCosts.guardsAt : FiniteCosts F P Q → P.AtLevel F → Q.AtLevel F →
    GuardsAt F P Q (leastGuard F P Q) := by
  exact fun h hp hq =>
    ⟨leastGuard_nonneg F P Q, leastGuard_pin F P Q, hp, hq, leastGuard_level ..,
     fun w => (FiniteCosts.cost_eq h w).le⟩

lemma FiniteCosts.guards : FiniteCosts F P Q → P.AtLevel F → Q.AtLevel F →
    Guards P Q (leastGuard F P Q) := by
  exact fun h hp hq => (FiniteCosts.guardsAt h hp hq).guards

lemma FiniteCosts.raise : FiniteCosts F P Q → P.AtLevel F → Q.AtLevel F →
    F ≤ K → FiniteCosts K P Q := by
  exact fun h hp hq le =>
    GuardsAt.finiteCosts (GuardsAt.raise (FiniteCosts.guardsAt h hp hq) le)

lemma GuardsAt.least : GuardsAt F P Q A → leastGuard F P Q ≤ A := by
  rintro h (v|x)
  · rw [← h.level.down_res, ← (leastGuard_level ..).down_res]
    exact leastGuard_le (Pole.down_nonneg h.nonneg _) (h.bound _)
  · rw [leastGuard_pin F P Q x, h.pin x]

end GuardImpl
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
