module

public import OAI.NumberTheory.Langlands.BlochKato.Hedge.Box

/-!
# Cutting into deeper slabs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Hedge
open Section Fam _root_.MeasureTheory Filter _root_.Topology Transverse Sheets
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {p : Nat.Primes}
  {R : Radar F} {M : F.Model} {L : Filter ℝ}
  {s c d : ℝ}
  {X Y Z : Strip F p}

local notation "e+" => ENNReal.ofReal

/-- Uniform Lipschitz bound locally in depth, using a rectangle. -/
lemma lip (f : Here R M p s) {Y : ℝ → F} (h : F.Rolls p s Y)
    (high : ∀ t, Y t ≤ M.val)
    (low : ∀ t, F.triangle p s (t+c) M.val ≤ Y t) {δ} (hd : 0 ≤ δ) (t z) :
    R.j p z (Y t) (Y (t+δ)) ≤ e+ (δ * (max (t+δ+c) 0 / s)) := by
  let b := max (t+δ+c) 0 / s
  have hb : 0 ≤ b := div_nonneg (le_max_right ..) f.pos.le
  let g := R.j p z
  rw [← ENNReal.add_le_add_iff_right (bounded f z le_rfl (low t)), add_comm,
    g.add (high t) (h.anti (by linarith))]
  refine (g.triangle _ (F.rect p δ b M.val) _).trans ?_
  rw [(f.film z).rect hd hb, one_mul]
  refine add_le_add le_rfl ?_
  rw [← (f.film z).cut δ 0 M.val (Y t)]
  unfold Fam.rect
  rw [g.trim_sup]
  · exact g.anti_right (by simpa using h.step t hd (le_refl (0:ℝ)))
  · refine le_trans (F.monoCut_le_triangle p s le_rfl hb ?_ M.val) (low _)
    rw [zero_add,mul_comm s,div_mul_cancel₀ _ f.pos.ne']
    exact le_max_left ..

-- To prove no_loss, account for the big triangle: area adds, forcing
-- the whole area of the small triangle to be retained by the translation.
private lemma cut_triangle (f : Here R M p s) {t a} (ht : 0 ≤ t) (ha : 0 ≤ a) (z) :
    R.j p z M.val (F.triangle p s t M.val) ≤
      R.j p z (F.monoCut p a 0 M.val) (F.triangle p s (t+a) M.val) := by
  have hs := f.pos
  have hb : 0 ≤ t/s := by positivity
  let g := R.j p z
  let H t := F.triangle p s t M.val
  let U := F.rect p a (t/s) M.val
  have area : g M.val U + (g M.val (H t) + g M.val (H a)) = g M.val (H (t+a)) := by
    unfold H U
    rw [(f.film z).rect ha hb, (f.film z).triangle hs ht, (f.film z).triangle hs ha,
      (f.film z).triangle hs (add_nonneg ht ha),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have fin : g M.val U ≠ ⊤ := by
    unfold U
    rw [(f.film z).rect ha hb]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.add_le_add_iff_right (bounded f z le_rfl (le_refl (H a))),
    ← ENNReal.add_le_add_iff_left fin, area]
  refine (g.triangle _ U _).trans (add_le_add le_rfl ((g.sup_left ..).trans
    (add_le_add le_rfl ?_)))
  rw [← (f.film z).cut 0 (t/s) M.val (H a)]
  refine g.anti_right ?_
  have := (F.rolls_triangle p s M.val).step a le_rfl hb
  rw [zero_add, mul_comm s, div_mul_cancel₀ _ hs.ne', add_comm a] at this
  exact this

/-- No directed gap is lost when translating into a deeper quotient. -/
lemma no_loss (f : Here R M p s) {t a} (ht : 0 ≤ t) (ha : 0 ≤ a)
    {x y : F} (hx : x ≤ M.val) (hy : y ≤ M.val) (h : F.triangle p s t M.val ≤ y) (z) :
    R.j p z x y ≤
      R.j p z (F.monoCut p a 0 x) (F.monoCut p a 0 y ⊔ F.triangle p s (t+a) M.val) := by
  let g := R.j p z
  let D := F.monoCut p a 0
  let H t := F.triangle p s t M.val
  rw [← ENNReal.add_le_add_iff_right (bounded f z hy (le_refl (H t))),
    ← ENNReal.add_le_add_iff_left (bounded f z le_rfl
      (h.trans (le_sup_right (a := x))))]
  conv_lhs =>
    rw [← g.sup x y, g.add le_sup_right h, g.add (sup_le hx hy) (h.trans le_sup_right)]
  refine (cut_triangle f ht ha z).trans
    ((g.triangle _ (D (x ⊔ y)) _).trans (add_le_add ((f.film z).cut ..).le ?_))
  refine (g.triangle _ (D y ⊔ H (t+a)) _).trans (add_le_add ?_ ?_)
  · rw [D.map_sup, g.trim_sup _ le_sup_left]
  · rw [g.sup, ← (f.film z).cut a 0 y (H t)]
    exact g.anti_right (by simpa using (F.rolls_triangle p s M.val).step t ha (le_refl (0:ℝ)))

lemma shift_box (f : Here R M p s) (hc : 0 ≤ c) (h : Box R M c s X) {a} (ha : 0 ≤ a) :
    Box R M (c+a) s (shift M c s X a) where
  soft t := ((h.soft t).monoCut f.jet f.good a 0).sup (Soft.const _)
  housed := by
    filter_upwards [h.housed] with z u t
    rw [shift,add_assoc]
    refine ⟨le_sup_right, sup_le ?_ (F.triangle_anti p s (by linarith) _)⟩
    exact (F.monoCut_le p ha le_rfl _).trans ((u t).2.trans (F.triangle_anti p s (by linarith) _))

end OAI.NumberTheory.Langlands.BlochKato.Hedge
