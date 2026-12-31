module

public import OAI.NumberTheory.Langlands.TariffStep
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Stabilize along passive depth

Fixed-window costs decrease when a passive variable is added; in fact
there is a proportional upper bound for each priced projector.

These projector bounds persist at equal added depth on the two sides:
swap the projector through the first new variable to reduce the depth by one.

At the limit costs are unchanged by an extra passive variable. By complement,
the proportional bounds become equalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Tariff

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology

variable {I V Ω : Type} {n : I → ℝ} (p : Tariff n V)
    {L : Panel.Law Ω}

section Restrict

variable {R S : AR n} {P : Passive Ω R S} (h : P.Valid L)
    {X Y : p.cat R} (f : Mor X Y) (D : p.Cut R X) (E : p.Cut R Y)

theorem raise_left :
    p.raise h (p.left R f D E) =
      p.left S ((p.up h).map f) (p.raise h D) (p.raise h E) := by
  funext v
  have e : (p.localF P.toHom v).Exact := (h.loc _).exact
  rw [raise, left, Pi.inf_apply, ImageCost.pull, e.sub_inf, e.sub_pull]
  rfl

theorem raise_right :
    p.raise h (p.right R f D E) =
      p.right S ((p.up h).map f) (p.raise h D) (p.raise h E) := by
  funext v
  have e : (p.localF P.toHom v).Exact := (h.loc _).exact
  rw [raise, right, Pi.sup_apply, ImageCost.push, e.sub_sup, e.sub_push]
  rfl

theorem raise_bot : p.raise h (⊥ : p.Cut R X) = ⊥ :=
  funext fun _ => AF.sub_bot _

def restrict (c : ImageCost (p.loc S)) : ImageCost (p.loc R) where
  cost _ U := c.cost _ (p.raise h U)
  mono _ _ _ hab := c.mono _ (fun v => AF.sub_mono _ (hab v))
  bot _ := by rw [raise_bot, c.bot]
  exchange g U V := by
    change c.cost _ (p.raise h (p.left R g U V)) + c.cost _ (p.raise h (p.right R g U V)) ≤ _
    rw [raise_left, raise_right]
    exact c.exchange ..

end Restrict

variable [Fintype V] {Z : Ladder n Ω} (h : Z.Good L)

def depth : ℕ → ∀ i, ImageCost (p.loc (Z.R i))
  | 0, i => p.charge (h.flat i)
  | N+1, i => p.restrict (h.tower.valid i) (depth N (i+1))

variable (i : ℕ) {X : p.cat (Z.R i)} (D : p.Cut (Z.R i) X)

theorem depth_zero :
    (p.depth h 0 i).cost _ D = p.cap (Z.R i) D := by
  rw [depth]
  rfl

theorem depth_succ (N) :
    (p.depth h (N+1) i).cost _ D =
      (p.depth h N (i+1)).cost _ (p.raise (h.tower.valid i) D) := by
  rw [depth]
  rfl

variable {w : Panel.Word Ω} {r : ℝ}

theorem depth_color (N : ℕ) (hp : L.Prices w r) :
    (p.depth h N (i+1)).cost _ (p.color (h.tower.valid i) w D) ≤
      (p.depth h N i).cost _ D * r := by
  induction N generalizing i with
  | zero =>
    rw [depth_zero, depth_zero]
    exact p.cap_color _ hp (h.flat i) (h.flat _) D
  | succ N ih =>
    rw [depth_succ, depth_succ, p.swap_color _ _ (h.tower.swap i)]
    exact ih _ _

private theorem has_price (L : Panel.Law Ω) : ∃ w r, L.Prices w r := by
  let q : Page Ω Unit := ⟨fun _ => Ω, (Equiv.funUnique Unit Ω).symm⟩
  exact ⟨_, _, .single q 0 0⟩

theorem depth_anti : Antitone (fun N => (p.depth h N i).cost _ D) := by
  obtain ⟨x, y, hp⟩ := has_price L
  apply antitone_nat_of_succ_le
  intro N
  rw [depth_succ]
  refine (p.color_compl_le _ _ x D).trans ?_
  refine (add_le_add (p.depth_color h i D N hp) (p.depth_color h i D N hp.compl)).trans ?_
  rw [← mul_add, add_sub_cancel, mul_one]

theorem depth_bdd : BddBelow (Set.range (fun N => (p.depth h N i).cost _ D)) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact (p.depth h N i).nonneg D⟩

def stableCap : ℝ := ⨅ N, (p.depth h N i).cost _ D

theorem tendsto_stableCap :
    Tendsto (fun N => (p.depth h N i).cost _ D) atTop (𝓝 (p.stableCap h i D)) :=
  tendsto_atTop_ciInf (p.depth_anti h i D) (p.depth_bdd h i D)

def stable : ImageCost (p.loc (Z.R i)) where
  cost _ := p.stableCap h i
  mono _ _ _ hab := le_of_tendsto_of_tendsto'
    (p.tendsto_stableCap ..) (p.tendsto_stableCap ..)
    (fun N => (p.depth h N i).mono _ hab)
  bot _ := by simp [stableCap, ImageCost.bot]
  exchange f U V := le_of_tendsto_of_tendsto'
    ((p.tendsto_stableCap ..).add (p.tendsto_stableCap ..))
    ((p.tendsto_stableCap ..).add (p.tendsto_stableCap ..))
    (fun N => (p.depth h N i).exchange f U V)

theorem tendsto_stable :
    Tendsto (fun N => (p.depth h N i).cost _ D) atTop (𝓝 ((p.stable h i).cost _ D)) :=
  p.tendsto_stableCap ..

theorem stable_le :
    (p.stable h i).cost _ D ≤ p.cap (Z.R i) D :=
  (ciInf_le (p.depth_bdd h i D) 0).trans (p.depth_zero h i D).le

theorem stable_raise :
    (p.stable h (i+1)).cost _ (p.raise (h.tower.valid i) D) = (p.stable h i).cost _ D :=
  tendsto_nhds_unique (p.tendsto_stable ..)
    (((p.tendsto_stable ..).comp (tendsto_add_atTop_nat 1)).congr (p.depth_succ h i D))

theorem stable_color_le (hp : L.Prices w r) :
    (p.stable h (i+1)).cost _ (p.color (h.tower.valid i) w D) ≤
      (p.stable h i).cost _ D * r :=
  le_of_tendsto_of_tendsto' (p.tendsto_stable ..) ((p.tendsto_stable ..).mul_const r)
    (fun N => p.depth_color h i D N hp)

theorem stable_color (hp : L.Prices w r) :
    (p.stable h (i+1)).cost _ (p.color (h.tower.valid i) w D) =
      (p.stable h i).cost _ D * r := by
  apply le_antisymm (p.stable_color_le h i D hp)
  have c := p.color_compl_le (h.tower.valid i) (p.stable h (i+1)) w D
  rw [stable_raise] at c
  linarith only [c, p.stable_color_le h i D hp.compl]

theorem rank_up {Y} (f : Mor X Y) :
    (p.stable h (i+1)).rank ((p.up (h.tower.valid i)).map f) = (p.stable h i).rank f := by
  rw [ImageCost.rank, ← raise_image, stable_raise]
  rfl

theorem rank_play (hp : L.Prices w r) {Y} (f : Mor X Y) :
    (p.stable h (i+1)).rank ((p.up (h.tower.valid i)).map f ≫ₐ
        ((p.play (h.tower.valid i)).eval w).app Y) =
      (p.stable h i).rank f * r := by
  rw [ImageCost.rank, ← color_image, p.stable_color h i _ hp]
  rfl

/-- On objects supported at the places. -/
theorem depth_local (N) (hx : IsZeroA (p.row (Z.R i) X)) :
    (p.depth h N i).cost _ D = p.sum (fun v => rk (D v)) := by
  induction N generalizing i with
  | zero =>
    have e : aid (p.gen (Z.R i) X) = 0 := (Z.R i).gen.map_isZero hx
    rw [depth_zero, ← EReal.coe_eq_coe_iff, p.coe_cap (h.flat i)]
    apply le_antisymm
    · exact (iInf_le _ ⊥).trans (p.cost_bot _ D).le
    · refine le_iInf fun u => ?_
      rw [← Mor.aid_push u, e, Mor.zero_push, cost_bot]
  | succ N ih =>
    rw [depth_succ, ih _ _ ((Z.step i).row.map_isZero hx)]
    exact congrArg _ (funext fun v => ((h.tower.valid i).loc (p.e v)).sb_eq (D v))

theorem stable_local (hx : IsZeroA (p.row (Z.R i) X)) :
    (p.stable h i).cost _ D = p.sum (fun v => rk (D v)) := by
  change p.stableCap .. = _
  simp [stableCap, p.depth_local h i D _ hx]

variable {R S : AR n}

abbrev hull (R : AR n) := Dock.hull (p.W R)

omit [Fintype V] in
theorem cost_prolong {P : Passive Ω R S} (hp : P.Valid L) {A} (U : p.Bundle R A)
    (c : ImageCost (p.loc S)) :
    c.cost (p.up hp (p.hull R A)) (p.raise hp (X := p.hull R A) U) =
      c.cost (p.hull S (P.row A)) (p.prolong P.toHom U) := by
  let e := p.wi P.toHom (p.hull R A)
  let f : Mor (p.up hp (p.hull R A)) (p.hull S (P.row A)) :=
    Dock.arrow (aid _) (fun v => (e v).hom) fun v => by
      rw [AF.map_aid, Mor.aid_seq]
      apply (e v).hom_isIso.cancel_left.mp
      rw [← Mor.seq_assoc, p.up_inc]
      change _ ≫ₐ aid _ = (p.localF P.toHom v).map (aid _) ≫ₐ _
      rw [Mor.seq_aid, AF.map_aid, Mor.aid_seq]
  have hf := Dock.isIso f (Mor.IsIso.aid _) (fun v => (e v).hom_isIso)
  exact (c.cost_push_iso f hf (p.raise hp (X := p.hull R A) U)).symm

theorem estimate_hull {A} (U : p.Bundle R A) (s) :
    p.cost R (X := p.hull R A) U s = p.estimate R U s := by
  have he : p.extra R (X := p.hull R A) U s =
      fun v => gap (U v) (R.sp (p.e v) s (-p.T) p.T) := by
    funext v
    rw [extra, spec]
    exact congrArg (gap (U v)) (Mor.aid_push _)
  rw [cost, bill, he]
  rfl

theorem bound_hull (N : ℕ) {A} (U : p.Bundle (Z.R i) A) :
    ((p.depth h N i).cost (p.hull (Z.R i) A) U : EReal) =
      p.bound Z N i A U := by
  induction N generalizing i with
  | zero =>
    rw [depth_zero, p.coe_cap (h.flat i), bound]
    exact iInf_congr (p.estimate_hull U)
  | succ N ih => rw [depth_succ, cost_prolong, bound, ih]

theorem value_hull {A} (U : p.Bundle (Z.R i) A) :
    ((p.stable h i).cost (p.hull (Z.R i) A) U : EReal) = p.value Z i U := by
  simp only [value, ← p.bound_hull h]
  apply tendsto_nhds_unique (EReal.tendsto_coe.mpr (p.tendsto_stable ..))
    (tendsto_atTop_iInf _)
  exact fun _ _ m => EReal.coe_le_coe (p.depth_anti h i _ m)

end OAI.NumberTheory.Langlands.AR.Tariff
