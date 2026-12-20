module
public import OAI.NumberTheory.HeckeWeil.T.Score.Map
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split

/-!
# Joint convexity in the nonarchimedean case via OAI.NumberTheory.ExtendedRiemannHypothesis.Price.real_between
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View logBot expBot)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Tariff

lemma scalar_ultra (hc : ¬ C.arch) (x y : K) :
    C.scalar (x + y) ≤ max (C.scalar x) (C.scalar y) := by
  rcases le_max_iff.mp (C.ultra hc x y) with h | h
  · exact le_max_of_le_left (C.charge_mono (C.abv.nonneg _) h)
  · exact le_max_of_le_right (C.charge_mono (C.abv.nonneg _) h)

lemma abv_ultra (hc : ¬ C.arch) : IsNonarchimedean (fun x => expBot (C.scalar x)) := by
  intro x y
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.monotone.map_max]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.monotone (scalar_ultra hc x y)

/-- Absolute value corresponding to the tariff charge. -/
def abvOfUltra (hc : ¬ C.arch) : AbsoluteValue K ℝ where
  toFun x := expBot (C.scalar x)
  map_mul' x y := by rw [scalar_mul, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_add]
  nonneg' _ := OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _
  eq_zero' _ := by simp
  add_le' x y := (abv_ultra hc x y).trans
    (max_le (le_add_of_nonneg_right (OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _))
      (le_add_of_nonneg_left (OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _)))

end Tariff

namespace Price

variable (P : Price E C)

/-- Use earlier OAI.NumberTheory.ExtendedRiemannHypothesis price results. -/
def toERH (hc : ¬ C.arch) :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Price (width (E := E)) (Tariff.abvOfUltra hc) where
  val := P.val
  ultra := Tariff.abv_ultra hc
  val_eq_bot := P.val_eq_bot
  val_tmul := P.val_tmul
  val_smul L c T := by
    change _ = logBot (expBot (C.scalar c)) + _
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot, P.val_smul]
  width_nonneg s _ := width_nonneg s
  width_singleton := width_singleton
  direct hs hL hT := by rw [P.direct hs hL hT, C.c_nonarch hc, add_zero]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hi h
    let A : Matrix Y X K := Matrix.of (fun y x => f (x, y))
    have ha : IsLocal L M A := IsLocal.transpose hf
    have he : U = mv A T := by
      ext; rw [h, mv_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    rw [he]
    refine P.rules.mono_mv ha (C.feeOp_ultra hc fun y x => ?_) T
    apply OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.le_iff_le.mp
    simpa using! hi (x, y)

variable {X S : Type} [Finite X]

lemma val_joint (hc : ¬ C.arch) (L : Layout S X) (f g : S → E) (T : X → K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.book.val (L.map (a • f + b • g)) T ≤
      mix a b (P.book.val (L.map f) T) (P.book.val (L.map g) T) := by
  have : a = 1 - b := by linarith
  subst a
  by_cases hz : T = 0
  · rw [hz, P.rules.val_zero]; exact bot_le
  simp_rw [← P.rules.coe_real _ hz, mix_pair, WithBot.coe_le_coe]
  refine (P.toERH hc).real_between L T f g _ ⟨hb, by linarith⟩ fun i _ => ?_
  simp only [width_pair, Pi.add_apply, Pi.smul_apply, ← AffineMap.lineMap_apply_module,
    dist_left_lineMap, dist_lineMap_right]
  simp [abs_of_nonneg, ha, hb]

lemma vval_joint (hc : ¬ C.arch) (V : View S X) (f g : S → E) (T : X → K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.book.vval (V.map (a • f + b • g)) T ≤
      mix a b (P.book.vval (V.map f) T) (P.book.vval (V.map g) T) := by
  simp_rw [P.rules.vval_map]
  exact P.val_joint hc V.layout f g (V.expand T) ha hb hab

lemma real_joint (hc : ¬ C.arch) {V : View S X} (hv : V.Separates)
    {s t} (hs : V.Score s) (ht : V.Score t)
    (f g : S → E) (T : X → K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P.scoreReal (V.map (a • f + b • g)) (a • s + b • t) T ≤
      a * P.scoreReal (V.map f) s T + b * P.scoreReal (V.map g) t T :=
  P.real_interpolation hv hs ht _ _ _ T ha hb (fun _ T' => P.vval_joint hc _ f g T' ha hb hab)

lemma sc_collapse {V : View S X} (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → K) (f : S → E) (e : E) :
    P.score (V.map f) s T ≤ C.marks s T + ↑(freight V (fun _ => e) f) := by
  have eq : V.map (fun _ => e) = View.atom e X := by
    ext a x y
    by_cases h : a = e
    · subst a
      simp only [View.rel_map, forall_const, View.rel_atom]
      exact ⟨fun h => hv h, fun h => by rw [h]; exact fun _ => V.refl ..⟩
    · simp [h, Ne.symm h]
  simpa only [eq, P.sc_atom] using P.sc_move V hs (fun _ => e) f T

omit [FiniteDimensional ℝ E] in
private lemma constant_midpoint (g : E → ℝ) (hb : BddAbove (Set.range g))
    (h : ∀ x y, g ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) ≤ 2⁻¹ * g x + 2⁻¹ * g y) (x) :
    g x = ⨆ y, g y := by
  refine (le_ciSup hb x).antisymm ?_
  have hh : (⨆ y, g y) ≤ 2⁻¹ * g x + 2⁻¹ * (⨆ y, g y) := by
    refine ciSup_le fun y => ?_
    have hz := h x (y + y - x)
    rw [show (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • (y + y - x) = y by module] at hz
    exact hz.trans (by gcongr; exact le_ciSup hb _)
  linarith

lemma sc_transl (hc : ¬ C.arch) {V : View E X} (hv : V.Separates)
    {s} (hs : V.Score s) (T : X → K) (e : E) :
    P.score (V.map (· + e)) s T = P.score V s T := by
  by_cases hz : T = 0
  · simp [hz, P.sc_zero]
  let g (x : E) := P.scoreReal (V.map (· + x)) s T
  suffices g e = g 0 by
    rw [← P.coe_sc (sep_map hv _) _ hz, ← P.coe_sc hv _ hz]
    congr 1; simpa only [g, show (· + (0 : E)) = id from funext add_zero, View.map_id] using this
  have hb : BddAbove (Set.range g) := by
    obtain ⟨b, he⟩ := WithBot.ne_bot_iff_exists.mp (mt (C.marks_eq_bot (s := s)).mp hz)
    refine ⟨b + freight V 0 id, Set.forall_mem_range.mpr fun x => ?_⟩
    rw [← WithBot.coe_le_coe, WithBot.coe_add, he]
    unfold g
    rw [P.coe_sc (sep_map hv _) _ hz]
    simpa [freight] using P.sc_collapse hv hs T (· + x) x
  have mid (x y : E) : g ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y) ≤ 2⁻¹ * g x + 2⁻¹ * g y := by
    have h := P.real_joint hc hv hs hs (· + x) (· + y) T (a := 2⁻¹) (b := 2⁻¹)
      (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ)⁻¹ • (· + x) + (2 : ℝ)⁻¹ • (· + y) =
      (· + ((2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • y)) by ext; dsimp; module,
      show (2 : ℝ)⁻¹ • s + (2 : ℝ)⁻¹ • s = s by module] at h
    exact h
  exact (constant_midpoint g hb mid e).trans (constant_midpoint g hb mid 0).symm

end Price

end OAI.NumberTheory.HeckeWeil.T
