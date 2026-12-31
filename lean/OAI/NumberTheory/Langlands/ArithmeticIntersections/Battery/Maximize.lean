module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Seed
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery.Grade.Child
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
import OAI.NumberTheory.Langlands.WireSys.CornerEven
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Upgrading to independence

Find independent wire systems subject to given masses, marked arrows,
and constraints on named seeds. Criteria and proof via lex optimization.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

variable {C : Ac.{0}} [Tensor C]
variable {J : C → Type} {mass : C → ℝ} {marks : Set (Mark C)} {S₀ : Planted J}

private def contest (mass : C → ℝ) (marks : Set (Mark C)) (S₀ : Planted J) :=
  {S : Planted J | S.toWireSys ∈ trials mass marks ∧
    (∀ {X} (i : J X), S.EvenCut (S.seed i)) ∧ Respects S₀ S}

section Stability

/-! At a lex optimum, generated cuts are central. -/

open WireSys

variable {A : C}

private theorem corner_trial {S : WireSys C} (c : S.Corner A)
    (hS : S ∈ trials mass marks) : c.sys ∈ trials mass marks := by
  refine ⟨fun X => (c.mass_sys X).trans (hS.1 X), fun m hm => ?_⟩
  have h := hS.2 m hm
  have hp : S.EvenCut (⊤ : S.pred m.x) := by
    intro _ p
    rw [TensorPP.rect_top, S.rk_top, S.rk_cyl]
  have hq : S.EvenCut (⊥ : S.pred m.y) := by
    intro _ p
    rw [TensorPP.rect_bot, RankPP.rk_bot, RankPP.rk_bot, mul_zero]
  have hi : S.EvenCut (⊤ ⊓ S.pre m.f ⊥) := by rw [top_inf_eq]; exact h.ker_central
  have hs : S.EvenCut (S.map m.f ⊤ ⊔ ⊥) := by rw [sup_bot_eq]; exact h.ran_central
  have r := c.cast_map_sup_of_even _ _ _ hp hq hi hs
  have k := c.cast_inf_pre_of_even _ _ _ hp hq hi hs
  rw [c.cast_top, c.cast_bot, sup_bot_eq, sup_bot_eq] at r
  rw [c.cast_top, c.cast_bot, top_inf_eq, top_inf_eq] at k
  constructor
  · rw [← r, c.rk_cast h.ran_central, h.ran]
  · rw [← r]; exact c.even_cast h.ran_central
  · rw [← k]; exact c.even_cast h.ker_central

variable {S : Planted J}

private def kid (S : Planted J) (c : S.Corner A) : Planted J where
  toWireSys := c.sys
  seed i := c.cast (S.seed i)

private def grading (S : Planted J) (c : S.Corner A) : Grade S (kid S c) where
  g := c.cast
  mono := fun h => c.cast_mono h
  top := c.cast_top
  bot := c.cast_bot
  map := c.map_cast_le
  pre := c.cast_pre_le
  seed _ := rfl
  cyl := c.cast_cyl

private theorem kid_contest (h : S ∈ contest mass marks S₀) (c : S.Corner A) :
    kid S c ∈ contest mass marks S₀ := by
  have e {X} (i : J X) : S.EvenCut (S.seed i) := h.2.1 i
  refine ⟨corner_trial c h.1, fun i => c.even_cast (e i), h.2.2.trans ?_⟩
  constructor
  · exact fun i => c.rk_cast (e i)
  · intro X i j l u m p
    have d := c.cast_map_sup_of_even (aid _) _ _ (e i) (e j)
    have f := c.cast_inf_pre_of_even (aid _) _ _ (e i) (e j)
    simp only [PP.map_aid, PP.pre_aid, m, p] at d f
    exact ⟨(f (e l) (e u)).symm, (d (e l) (e u)).symm⟩
  · exact fun f _ _ p => c.cast_inc f p
  · exact fun _ _ p => (c.cast_cyl ..).symm.trans (congrArg c.cast p)
  · exact fun _ _ p => (c.cast_lcyl ..).symm.trans (congrArg c.cast p)

private theorem stability (hS : S ∈ contest mass marks S₀)
    (opt : Opt (contest mass marks S₀) S)
    {Y} (q : S.pred Y) (hq : (generated S).mem q) : S.EvenCut q := by
  intro X p
  rcases eq_or_ne p ⊥ with rfl | h₀
  · rw [TensorPP.bot_rect, RankPP.rk_bot, RankPP.rk_bot, zero_mul]
  rcases eq_or_ne p ⊤ with rfl | h₁
  · rw [TensorPP.top_rect, S.rk_top, S.rk_lcyl]
  let L : S.Corner X := ⟨⊥, p, bot_lt_iff_ne_bot.mpr h₀⟩
  let R : S.Corner X := ⟨p, ⊤, lt_top_iff_ne_top.mpr h₁⟩
  have avg {Y} (u : S.pred Y) :
      R.width * rk (R.cast u) + L.width * rk (L.cast u) = (R.width + L.width) * rk u := by
    rw [R.width_mul_rk_cast, L.width_mul_rk_cast]
    simp only [R, L, Corner.width, sub_add_cancel, TensorPP.top_rect, TensorPP.bot_rect,
      S.rk_lcyl, S.rk_top, RankPP.rk_bot, sub_zero]
  have tie := (grading S R).tie (grading S L) opt (kid_contest hS R) (kid_contest hS L)
    R.width_pos L.width_pos avg
  have h : rk (L.cast q) = rk q :=
    (grading S L).rk_of_agrees (fun r => (tie r).2) hq
  have e := L.width_mul_rk_cast q
  rw [h] at e
  simpa only [L, Corner.width, TensorPP.bot_rect, RankPP.rk_bot, sub_zero] using e.symm

end Stability

section Compactness

/-! Trial diagrams form a compact set. -/

open Filter Topology

section TrialUL

variable {I : Type} {U : UFrame I} {S : I → WireSys C} {T : WireSys C}
variable (Q : WireSys.UL U S T)

private theorem central_ul {Y} (q : ∀ i, (S i).pred Y)
    (h : ∀ i, Central (S i) (q i)) : Central T (Q.cls q) := by
  intro X p
  obtain ⟨p, rfl⟩ := Q.surj p
  rw [← Q.cls_rect]
  exact tendsto_nhds_unique (Q.tendsto_rk _)
    (((Q.tendsto_rk p).mul (Q.tendsto_rk q)).congr (fun i => (h i (p i)).symm))

include Q in
private theorem trial_ul (h : ∀ i, S i ∈ trials mass marks) : T ∈ trials mass marks := by
  refine ⟨fun X => tendsto_nhds_unique (Q.tendsto_mass X)
    (tendsto_const_nhds.congr (fun i => ((h i).1 X).symm)), fun m hm => ?_⟩
  constructor
  · rw [← Q.cls_top, ← Q.cls_map]
    exact tendsto_nhds_unique (Q.tendsto_rk _)
      (tendsto_const_nhds.congr (fun i => ((h i).2 m hm).ran.symm))
  · rw [← Q.cls_top, ← Q.cls_map]
    exact central_ul Q _ (fun i => ((h i).2 m hm).ran_central)
  · rw [← Q.cls_bot, ← Q.cls_pre]
    exact central_ul Q _ (fun i => ((h i).2 m hm).ker_central)

end TrialUL

section PlantedUL

variable {I : Type} {U : UFrame I} (S : I → Planted J) {T : WireSys C}
variable (Q : WireSys.UL U (fun i => (S i).toWireSys) T)

private def plantedLim : Planted J where
  toWireSys := T
  seed j := Q.cls (fun i => (S i).seed j)

private theorem val_ul {X : C} (t : Term J X) :
    Q.cls (fun i => val (S i) t) = val (plantedLim S Q) t := by
  induction t with
  | var => rfl
  | _ =>
    simp only [val, RankUL.cls_top, RankUL.cls_bot, RankUL.cls_sup,
      RankUL.cls_inf, RankUL.cls_map, RankUL.cls_pre, WireSys.UL.cls_cyl, *]
    rfl

private theorem diag_ul :
    Tendsto (fun i => diag (S i)) U.f (𝓝 (diag (plantedLim S Q))) := by
  rw [tendsto_pi_nhds]
  intro r
  unfold diag
  rw [← val_ul S Q r.t]
  exact Q.tendsto_rk _

private theorem lim_contest (h : ∀ i, S i ∈ contest mass marks S₀) :
    plantedLim S Q ∈ contest mass marks S₀ := by
  let p {X} (j : J X) (i : I) := (S i).seed j
  have r (i : I) : Respects S₀ (S i) := (h i).2.2
  refine ⟨trial_ul Q (fun i => (h i).1),
    fun j => central_ul Q (p j) (fun i => (h i).2.1 j), ?_⟩
  constructor
  · exact fun j => tendsto_nhds_unique (Q.tendsto_rk (p j))
      (tendsto_const_nhds.congr (fun i => ((r i).rank j).symm))
  · intro _ j k l u m n
    have d i := (r i).diamond _ _ _ _ m n
    exact ⟨(Q.cls_inf (p j) (p k)).symm.trans (congrArg Q.cls (funext fun i => (d i).1)),
      (Q.cls_sup (p j) (p k)).symm.trans (congrArg Q.cls (funext fun i => (d i).2))⟩
  · intro _ _ f j k e
    change T.map f (Q.cls (p j)) ≤ Q.cls (p k)
    rw [← Q.cls_map]
    exact Q.cls_le (Eventually.of_forall fun i => (r i).sends f _ _ e)
  · intro _ Y j k e
    exact (Q.cls_cyl Y (p j)).symm.trans (congrArg Q.cls (funext fun i => (r i).cyl _ _ e))
  · intro X _ j k e
    exact (Q.cls_lcyl X (p j)).symm.trans (congrArg Q.cls (funext fun i => (r i).lcyl _ _ e))

end PlantedUL

private theorem compact [RankQuotients.{0}] :
    IsCompact (diag '' contest mass marks S₀) := by
  let I : Type := diag '' contest mass marks S₀
  have : CompactSpace I := by
    refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun U _ => ?_⟩
    have hl : ∀ i : I, ∃ S ∈ contest mass marks S₀, diag S = i.val := fun i => i.property
    choose S hS d using hl
    have b : WireSys.Bdd ⟨U⟩ (fun i => (S i).toWireSys) := fun X =>
      ⟨mass X, Eventually.of_forall fun i => ((hS i).1.1 X).le⟩
    obtain ⟨T, ⟨Q⟩⟩ := b.exists_ul
    refine ⟨⟨_, _, lim_contest S Q hS, rfl⟩, Set.mem_univ _, tendsto_id'.mp ?_⟩
    exact tendsto_subtype_rng.mpr ((diag_ul S Q).congr d)
  exact isCompact_iff_compactSpace.mpr this

end Compactness

section Subsystem

/-! Restricting a trial to a subsystem retaining the seeds. -/

variable {S : Planted J} (U : S.Sub)
variable (seeds : ∀ {X} (j : J X), U.mem (S.seed j))

private def restrict : Planted J where
  toWireSys := U.sys
  seed j := ⟨S.seed j, seeds j⟩

private theorem restrict_respects : Respects S (restrict U seeds) where
  rank _ := rfl
  diamond _ _ _ _ m n := ⟨U.incl.injective m, U.incl.injective n⟩
  sends _ _ _ h := h
  cyl _ _ h := U.incl.injective h
  lcyl _ _ h := U.incl.injective h

private theorem restrict_trial (h : S.toWireSys ∈ trials mass marks) :
    U.sys ∈ trials mass marks :=
  ⟨h.1, fun m hm => ⟨(h.2 m hm).ran, fun p => (h.2 m hm).ran_central p.1,
    fun p => (h.2 m hm).ker_central p.1⟩⟩

end Subsystem

private theorem improved [RankQuotients.{0}] (h : (contest mass marks S₀).Nonempty) :
    ∃ T : Planted J, T.toWireSys ∈ trials mass marks ∧ T.Independent ∧ Respects S₀ T := by
  obtain ⟨S, hS, opt⟩ := exists_opt h compact
  let U := generated S
  have seeds {X} (j : J X) : U.mem (S.seed j) := ⟨.var j, rfl⟩
  refine ⟨restrict U seeds, restrict_trial U hS.1, ⟨?_⟩,
    hS.2.2.trans (restrict_respects U seeds)⟩
  exact fun p q => stability hS opt q.1 q.2 p.1

open WireSys in
public theorem upgradeSeeds [RankQuotients.{0}] : UpgradeSeeds := by
  intro C _ mass marks J S hS flat joint
  let V {X} (j : J X) : S.Sub :=
    Sub.orth ⊤ (S.seed j) ((semiflat_iff_semi_top ..).mp (flat j))
  let U : S.Sub := ⨅ X, ⨅ j : J X, V j
  have seeds {X} (j : J X) : U.mem (S.seed j) :=
    Sub.mem_iInf.mpr fun _ => Sub.mem_iInf.mpr fun k => ⟨trivial, joint k j⟩
  refine improved ⟨restrict U seeds, restrict_trial U hS, ?_, restrict_respects U seeds⟩
  intro Y j X p
  have h : (V j).mem p.1 :=
    Sub.mem_iInf.mp (Sub.mem_iInf.mp p.2 Y) j
  exact S.discrepancy_eq_zero_iff.mp ((S.discrepancy_comm ..).trans h.2)

/-! Upgrading approximately solvable invertibility constraints. -/

variable (S : WireSys C) {X Y : C}

theorem ker_add (f : Mor X Y) :
    rk (S.pre f ⊥) + rk (S.map f ⊤) = S.mass X := by
  have h := S.len.add f ⊤
  rw [top_inf_eq] at h
  exact h.symm

private theorem straight_full (m : Mark C)
    (h : rk (S.map m.f ⊤) = m.r) (hx : S.mass m.x = m.r) (hy : S.mass m.y = m.r) :
    Straight S m := by
  have e : S.map m.f ⊤ = ⊤ :=
    eq_of_le_of_rk_ge le_top (h.trans hy.symm).ge
  have z : rk (S.pre m.f ⊥) = 0 := by
    rw [← add_left_inj (rk (S.map m.f ⊤)), ker_add, hx, h, zero_add]
  have k : (⊥ : S.pred m.x) = S.pre m.f ⊥ := by
    apply eq_of_le_of_rk_ge bot_le
    rw [z, RankPP.rk_bot]
  refine ⟨h, fun p => ?_, fun p => ?_⟩
  · rw [e, TensorPP.rect_top, S.rk_cyl, S.rk_top]
  · rw [← k, TensorPP.rect_bot, RankPP.rk_bot, RankPP.rk_bot, mul_zero]

private def empty : Planted (fun _ : C => Empty) := ⟨S, fun i => i.elim⟩

private theorem empty_contest (S' : WireSys C) (h : S ∈ trials mass marks) :
    empty S ∈ contest mass marks (empty S') := by
  refine ⟨h, fun i => i.elim, ?_⟩
  exact ⟨fun i => i.elim, fun i => i.elim, fun _ i => i.elim,
    fun i => i.elim, fun i => i.elim⟩

public theorem upgrade [RankQuotients.{0}] : Upgrade := by
  intro C _ mass marks X Z u hxz h
  obtain ⟨W, hW, -⟩ := h 1 one_pos
  have hne : (contest mass marks (empty W)).Nonempty := ⟨_, empty_contest _ _ hW⟩
  let r : Request (fun _ : C => Empty) := ⟨_, .map u .top⟩
  obtain ⟨-, ⟨S, ⟨hS, _⟩, rfl⟩, hmax⟩ := compact.exists_isMaxOn (hne.image diag)
    (continuous_apply r).continuousOn
  have full : rk (S.map u ⊤) = mass X := by
    apply le_antisymm
    · rw [hxz, ← hS.1]
      exact S.rk_le_mass _
    · apply le_of_forall_pos_le_add
      intro ε he
      obtain ⟨T, hT, ht⟩ := h ε he
      have hb : rk (T.map u ⊤) ≤ rk (S.map u ⊤) := hmax ⟨_, empty_contest _ _ hT, rfl⟩
      exact sub_le_iff_le_add.mp (ht.le.trans hb)
  let m : Mark C := ⟨_, _, u, mass X⟩
  have hs : S.toWireSys ∈ trials mass (insert m marks) :=
    ⟨hS.1, Set.forall_mem_insert.mpr
      ⟨straight_full S.toWireSys m full (hS.1 X) ((hS.1 Z).trans hxz.symm), hS.2⟩⟩
  obtain ⟨T, ⟨ht, hmarks⟩, ind, -⟩ := improved ⟨_, empty_contest _ W hs⟩
  obtain ⟨hm, hmarks⟩ := Set.forall_mem_insert.mp hmarks
  exact ⟨_, ⟨ht, hmarks⟩, ind, hm.ran⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
