module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena.Fuse
public import OAI.NumberTheory.Langlands.EN.HeatBudget
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.Clear
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EN.Erase
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Shuttle
import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Fuel budgets through erasure
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections LatticeModifications Compression

variable {ι : Type} [Fintype ι] {A B M : Lab finiteKit} {E : GField}

namespace Arena
open _root_.Filter Topology

variable (D : Arena E) [D.Good]

abbrev Glow (A : Lab finiteKit) := (j : Post E) → ℝ → State (D.loc j) A

structure Fuel (o : State D.gen M) (x : State D.gen A) (z : D.Glow A) : Prop where
  hor {hor : D.Zone} : D.Stable hor → hor _ o → hor _ x
  budget {b : ℝ} : D.W.height o ≤ b →
    ∀ s T, (∀ j, 0 < T j) → D.W.heatBudget s T x (fun j => z j (T j)) ≤ b

def penalty (s : Finset (Post E)) (T : Post E → ℝ) (x : State D.gen A) (z : D.Glow A) :=
  ∑ j ∈ s, D.W.wt j / (2 * T j) * dist (D.send j (T j) x) (z j (T j)) ^ 2

structure Ash (o : State D.gen M) (x : State D.gen A) (z : D.Glow A) : Prop where
  hor {hor : D.Zone} : D.Stable hor → hor _ o → hor _ x
  height {b : ℝ} : D.W.height o ≤ b → D.W.height x ≤ b
  budget {b : ℝ} : D.W.height o ≤ b → ∀ s T, (∀ j, 0 < T j) → D.penalty s T x z ≤ b

namespace Fuel

variable {D} {o : State D.gen M} {x : State D.gen A} {z : D.Glow A}

lemma start (hx : ∀ {hor : D.Zone}, D.Stable hor → hor _ o → hor _ x)
    (ho : D.W.height x ≤ D.W.height o)
    (start : ∀ j t, 0 ≤ t → D.send j t x = z j t) :
    D.Fuel o x z := by
  refine ⟨hx,?_⟩
  intro b hb s T ht
  rw [← funext fun j => start j _ (ht j).le]
  exact le_trans ((heatBudget_sun (R := fun j => (D.W.sun j).atLab A)
    (fun j _ => (ht j).le)).le) (ho.trans hb)

lemma ash (f : D.Fuel o x z) : D.Ash o x z := by
  refine ⟨f.hor,?_,?_⟩
  · intro b hb
    simpa [World.heatBudget, heatBudget] using f.budget hb ∅ _ (fun _ => zero_lt_one)
  · intro b hb s T ht
    exact EReal.coe_le_coe_iff.mp ((le_add_of_nonneg_left (WorldLaw.height_nonneg _)).trans
      ((D.W.le_heatBudget (fun j _ => (ht j).le)).trans (f.budget hb s T ht)))

lemma rewire (f : D.Fuel o x z) (e : Gate A B) :
    D.Fuel o (push e x) (fun j t => push e (z j t)) := by
  refine ⟨fun h h0 => h.push e (f.hor h h0),?_⟩
  intro b hb s T ht
  apply le_of_eq_of_le _ (f.budget hb s T ht)
  simp only [World.heatBudget, heatBudget, WorldLaw.height_push,SunMap.heatEnergy,
    dist_push_zero, Solar.J_push]

lemma fresh (f : D.Fuel o x z) (B : Lab finiteKit) :
    D.Fuel (A := A.prod B) o (x ⊗ₑ 0) (fun j t => z j t ⊗ₑ 0) := by
  refine ⟨fun h h0 => h.tens (f.hor h h0) (h.clear (WorldLaw.height_zero _)),?_⟩
  intro b hb s T ht
  apply le_of_eq_of_le _ (f.budget hb s T ht)
  have k {G : Geo finiteKit} (u : State G A) :
      dist (u ⊗ₑ (0 : State G B)) 0 = dist u 0 := by
    rw [← zero_tens_zero G A B,dist_tens_tens_right]
  simp only [World.heatBudget, heatBudget, WorldLaw.height_tens,WorldLaw.height_zero,
    SunMap.heatEnergy,k,Solar.J_tens,Solar.J_zero_right,add_zero]

lemma mix (f : D.Fuel o x z) {x' z'} (f' : D.Fuel (A := A) o x' z') :
    D.Fuel o (interp x x' (1/2)) (fun j t => interp (z j t) (z' j t) (1/2)) := by
  refine ⟨fun h h0 => h.interp (f.hor h h0) (f'.hor h h0) _ (by constructor <;> norm_num),?_⟩
  intro b hb s T ht
  convert D.W.heatBudget_interp_le (fun j _ => ht j)
    (f.budget hb s T ht) (f'.budget hb s T ht) (t := 1/2) (by norm_num) (by norm_num)
    using 1
  congr 1
  ring

lemma add (f : D.Fuel o x z) {a} (ha : D.W.height (A := A) a = 0) {v : D.Glow A}
    (e : ∀ j t, 0 ≤ t → ((D.W.sun j).dir a).ray (z j t) t = v j t) :
    D.Fuel o (coneAdd x a) v := by
  refine ⟨fun h h0 => h.dilate (h.interp (f.hor h h0) (h.clear ha) _
    (by constructor <;> norm_num)) _ zero_le_two,?_⟩
  intro b hb s T ht
  rw [← funext fun j => e j _ (ht j).le]
  simpa using D.W.heatBudget_add_le (fun j _ => ht j) (f.budget hb s T ht)
    (y := a) (b := 0) (by simp [ha])

lemma fire (f : D.Fuel o x z) (p : Piece A B) :
    D.Fuel o (heat p x 1) (fun j t => heat p (z j t) t) := by
  rw [heat_eq_coneAdd_readLine p _ zero_le_one]
  apply f.add
  · simp [readLine, WorldLaw.height_push, WorldLaw.height_tens, WorldLaw.height_anchor, WorldLaw.height_zero]
  · intro j t ht; rw [← tag,(D.W.sun j).dir_tag p]; rfl

lemma cool (f : D.Fuel o x z) :
    D.Fuel o (warm x (-1)) (fun j t => warm (z j t) (-t)) := by
  rw [← coneAdd_anchor]
  apply f.add (WorldLaw.height_anchor ..)
  intro j t ht
  have e : (D.W.sun j).dir (anchor D.gen A (-1)) = thermalDir (D.loc j) A (-1) := by
    refine Tits.unique 0 fun t ht => ?_
    rw [thermalDir_ray _ _ _ ht, zero_warm]
    rw [Solar.dir_ray,dilate_anchor _ _ _ ht,Solar.map_anchor]
  rw [e,thermalDir_ray _ _ _ ht,mul_neg_one]

variable {x : State D.gen (A.prod B)} {z : D.Glow (A.prod B)}

lemma step (f : D.Fuel o x z) : D.Fuel o (Erase.step x) (fun j t => Erase.step (z j t)) := by
  have l := (f.fresh B).rewire (.assoc A B B)
  exact l.mix (l.rewire _)

lemma iter (f : D.Fuel o x z) (n : ℕ) :
    D.Fuel o (Erase.iter x n) (fun j t => Erase.iter (z j t) n) := by
  induction n with
  | zero => exact f
  | succ n ih => exact ih.step

lemma burnt (f : D.Fuel o x z) : D.Ash o (erase x) (fun j t => erase (z j t)) where
  hor h h0 := by
    apply h.erase
    intro ε he
    obtain ⟨n,hn⟩ := ((Erase.tendsto x).eventually (ge_mem_nhds he)).exists
    exact ⟨_,_,(f.iter n).hor h h0,hn⟩
  height {b} hb := by
    let a n := (split (Erase.iter x n)).1
    have l : Tendsto a atTop (𝓝 (erase x)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun n => by simpa using dist_split_fst_le (Erase.iter x n) (erase x ⊗ₑ 0)) (Erase.tendsto x))
    exact ((WorldLaw.height_lsc A).isClosed_preimage b).mem_of_tendsto l
      (Eventually.of_forall fun n => le_trans
        (le_add_of_nonneg_right (WorldLaw.height_nonneg _))
        ((WorldLaw.height_split ..).trans ((f.iter n).ash.height hb)))
  budget hb s T ht := by
    refine le_of_tendsto (x := atTop) ?_ (Eventually.of_forall fun n => (f.iter n).ash.budget hb s T ht)
    refine tendsto_finsetSum s fun j _ => tendsto_const_nhds.mul (Tendsto.pow ?_ 2)
    apply tendsto_iff_dist_tendsto_zero.mpr
    have r := (tendsto_const_nhds (x := T j) |>.mul (Erase.tendsto x)).add
      (Erase.tendsto (z j (T j)))
    rw [mul_zero,add_zero] at r
    apply squeeze_zero (fun _ => dist_nonneg) _ r
    intro n
    dsimp only
    have e := (D.W.sun j).dist_le (dilate (T j) (Erase.iter x n))
      (dilate (T j) (erase x ⊗ₑ 0))
    rw [dist_dilate _ _ (ht j).le,dilate_tens,dilate_zero,Solar.map_tens,Solar.map_zero] at e
    rw [← dist_tens_tens_right (D.send j (T j) (erase x)) _ (0 : State (D.loc j) (Erase.copies B n))]
    exact (dist_dist_dist_le ..).trans (add_le_add e le_rfl)

end Fuel

lemma Fuel.weave (L : Loom finiteKit) (ss : List Loom.Step)
    {o : State D.gen M} {x : State D.gen L.reg} {z : D.Glow L.reg} (f : D.Fuel o x z) :
    D.Ash o (L.run ss 1 x) (fun j t => L.run ss t (z j t)) := by
  induction ss generalizing x z with
  | nil => exact (f.rewire L.m.coord).burnt
  | cons s ss ih =>
    simp only [Loom.run]
    cases s
    · exact ih (f.fire L.a)
    · exact ih (f.fire L.u)
    · exact ih (f.fire L.v)
    · exact ih (f.fire L.n.compl).cool

lemma Thermal.lit (therm : D.Thermal) (s : Board ι M A) (f : s.latch) (B : Lab finiteKit)
    (o : State D.gen A) :
    D.Fuel o (s.start f B 1 o) (fun j t => s.start f B t (D.send j t o)) := by
  apply Fuel.start
  · intro _ h h0
    exact h.push _ (h.tens (h.push _ (h.tens
      (h.tens (h.clear (therm s.b s.smooth).1) (h.clear (WorldLaw.height_zero _)))
      (h.tens h0 (h.clear (WorldLaw.height_anchor ..))))) (h.clear (WorldLaw.height_anchor ..)))
  · simp [Board.start,Board.inject,Board.mold,WorldLaw.height_push,WorldLaw.height_tens,
      WorldLaw.height_zero, WorldLaw.height_anchor,(therm s.b s.smooth).1]
  · intro j t ht
    unfold Board.start Board.inject Board.mold send
    have h := (therm s.b s.smooth).2 j ht
    unfold send at h
    simp [dilate_tens,← push_dilate,dilate_anchor _ _ _ ht,Solar.map_push,Solar.map_tens,h]

variable {D}

lemma Thermal.fire (therm : D.Thermal) (r : Recipe ι M A) (x : State D.gen A) :
    D.Ash x (r.output 1 x) (fun j t => r.output t (D.send j t x)) :=
  Fuel.weave D (r.s.loom _) Loom.after (therm.lit D r.s r.f _ x)

lemma Thermal.budget (therm : D.Thermal) {η : ℝ} (he : 0 < η) :
    ∃ K ≥ (0 : ℝ), ∀ {ι : Type} [Fintype ι] {M A : Lab finiteKit} (r : Recipe ι M A)
    {x : State D.gen A} {b : ℝ}, D.W.height x ≤ b →
      D.W.height (r.output 1 x) ≤ b ∧ Almost (K * b) (D.Sparks r x η) := by
  obtain ⟨c,hc,wt⟩ := Good.lower (D := D)
  have h : 0 < c * η^2 / 2 := by positivity
  refine ⟨_, inv_nonneg.mpr h.le, ?_⟩
  intro ι _ M A r x b hb
  have f := therm.fire r x
  refine ⟨f.height hb,?_⟩
  intro s T ex
  let t j := if 0 < T j then T j else 1
  rw [← mul_le_mul_iff_right₀ h, mul_inv_cancel_left₀ h.ne', Finset.mul_sum]
  refine le_trans ?_ (f.budget hb s t (by intro; unfold t; split <;> first | assumption | norm_num))
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨ht,bad⟩ := ex j hj
  rw [show t j = T j by simp [t, ht],
    show c * η^2 / 2 * T j = c / (2 * T j) * (η * T j)^2 by field_simp]
  have := D.wt_pos j
  gcongr
  · exact wt _
  · exact le_of_not_ge bad

private lemma contract {H : Geo finiteKit} [Split H] (r : Recipe ι M A)
    (t : ℝ) (x y : State H A) :
    dist (r.output t x) (r.output t y) ≤ dist x y := by
  let : HeatLaws H := {
    dist := dist_heat_le
    push := fun p q f e h => push_heat _ _ _ (by simp [h,e.injective.eq_iff])
    tens := heat_prod }
  exact (Loom.dist_run ..).trans (by simp [Board.start,Board.inject])

theorem Thermal.fuse (therm : D.Thermal) : D.Fuse where
  contract r := contract r
  preserves h _ _ _ _ r _ hx := (therm.fire r _).hor h hx
  budget := therm.budget
  atSite {η} he ι _ M A r x j := by
    obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp (Good.dense A x) (η/3) (by positivity)
    obtain ⟨K,_,h⟩ := therm.budget (show 0 < η/3 by positivity)
    have b : D.W.height y ≤ (D.W.height y).toReal :=
      (EReal.coe_toReal hy.ne (ne_of_gt (lt_of_lt_of_le (by simp) (WorldLaw.height_nonneg _)))).ge
    filter_upwards [(h r b).2.eventually j, eventually_ge_atTop 0] with t k ht
    apply (dist_triangle4 _ (D.send j t (r.output 1 y)) (r.output t (D.send j t y)) _).trans
    apply (add_le_add (add_le_add (Solar.dist_le ..) k)
      ((contract ..).trans (Solar.dist_le ..))).trans
    rw [dist_dilate _ _ ht,dist_dilate _ _ ht,dist_comm y]
    linear_combination t * contract r 1 x y + 2 * t * d.le

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
