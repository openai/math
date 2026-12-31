module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Priced
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI

/-! # The wire pair as a universal one-bit ticket tensor -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

variable {S W V D C : Type} (F : Type) [Field F]

/-- A wire, split into spectator and center bundle. -/
def cable (e : D × C ≃ W) : Tri F W D C where
  mat := Matrix.of fun p c ↦ if p.1 = e (p.2,c) then 1 else 0
  score _ := 0

/-- A wire, with row permutation conditional on the ticket. Universal format:
all data in spectator register; column has the ticket only. -/
def ticket (τ : Equiv.Perm W) (t : ℝ) : Tri F W W Bool where
  mat := Matrix.of fun p b ↦ if p.1 = (if b then τ p.2 else p.2) then 1 else 0
  score b := if b then -t else 0

variable {F}

set_option backward.isDefEq.respectTransparency.types false in
lemma move_cable (e : D × C ≃ W) (τ : Equiv.Perm W) :
    (cable F e).move τ = cable F (e.trans τ) := by
  simp [Tri.move, Tri.reindex, cable, Equiv.symm_apply_eq]
  funext _ _; split_ifs <;> rfl

private lemma sound [Fintype D] [Fintype C] [Nonempty W] {X : Tri F W D C}
    (h : ∀ i : W, ∃ d c, ∀ w, X.mat (w,d) c = if w = i then 1 else 0) :
    X.Sound := by
  refine ⟨inferInstance,fun i ↦ ?_⟩
  obtain ⟨d,c,k⟩ := h i
  refine ⟨fun a b ↦ if a = d then if b = c then 1 else 0 else 0, fun w ↦ ?_⟩
  simp [mul_ite, Finset.sum_ite_irrel, k]

lemma sound_cable [Fintype D] [Fintype C] [Nonempty W] (e : D × C ≃ W) :
    (cable F e).Sound := by
  refine sound (fun i ↦ ⟨(e.symm i).1,(e.symm i).2,?_⟩)
  simp [cable]

lemma sound_ticket [Fintype W] [Nonempty W] (τ : Equiv.Perm W) (t : ℝ) :
    (ticket F τ t).Sound := by
  exact sound (fun i ↦ ⟨i,false,by simp [ticket]⟩)

lemma score_eqv {g : Price S F} {tar} (law : g.ScoreLaw tar)
    [Finite W] [Finite V] {A : Format S W} {B : Format S V}
    {t : W → F} {u : V → F} {σ : W → ℝ} {τ : V → ℝ}
    (hs : A.LocalSum σ) (ht : B.LocalSum τ)
    (f : W → V) (surj : Function.Surjective f)
    (fit : ∀ x i j, B.eqAt x (f i) (f j) ↔ A.eqAt x i j)
    (coeff : ∀ i, t i = u (f i)) (score : ∀ i, σ i = τ (f i)) :
    g.score A t σ = g.score B u τ :=
  law.pad f ⟨fit, fun i ↦ (coeff i).symm, fun j h ↦ (h (surj j)).elim⟩
    hs ht (fun i _ ↦ score i)

lemma raw_eqv {r : Runway S} {g : Price S F} {tar} (law : g.ScoreLaw tar)
    {D' C' : Type} [Fintype W] [Fintype D] [Fintype D'] [Fintype C] [Fintype C']
    {x : Format S D} {y : Format S D'}
    {X : Tri F W D C} {Y : Tri F W D' C'}
    (f : D × C → D' × C') (surj : Function.Surjective f)
    (fit : ∀ s i j,
      (y.prod (.single r.center)).eqAt s (f i) (f j) ↔
      (x.prod (.single r.center)).eqAt s i j)
    (coeff : ∀ w i, X.mat (w,i.1) i.2 = Y.mat (w,(f i).1) (f i).2)
    (score : ∀ i, X.score i.2 = Y.score (f i).2) :
    (r.ofPrice g).val x X = (r.ofPrice g).val y Y := by
  have h (J : ℝ) := score_eqv law (r.scores_local J x X) (r.scores_local J y Y)
      (t := X.entries) (u := Y.entries) (Prod.map id f)
      (Function.surjective_id.prodMap surj)
      (fun _ _ _ ↦ and_congr Iff.rfl (fit ..)) (fun _ ↦ coeff ..) (fun _ ↦ score _)
  have : r.net g x X = r.net g y Y := by
    funext J; simp [Runway.net, Runway.priced, h]
  simp [Runway.ofPrice, this]

set_option backward.isDefEq.respectTransparency.types false in
lemma ticket_cable {r : Runway S} {g : Price S F} {tar} (law : g.ScoreLaw tar)
    [Fintype D] [Fintype C] [Fintype W]
    (e : D × C ≃ W) (τ : Equiv.Perm W) (t : ℝ) {d : Format S D} {x : Format S W}
    (fit : FitTape (d.prod (.single r.center)) x e) :
    (r.ofPrice g).val d ((cable F e).cat (((cable F e).move τ).shift (-t))) =
      (r.ofPrice g).val x (ticket F τ t) := by
  rw [move_cable]
  refine raw_eqv law
    (fun i ↦ Sum.elim (fun c ↦ (e (i.1,c),false)) (fun c ↦ (e (i.1,c),true)) i.2) ?_ ?_ ?_ ?_
  · rintro ⟨w,_|_⟩
    · exact ⟨⟨(e.symm w).1, .inl (e.symm w).2⟩, by simp⟩
    · exact ⟨⟨(e.symm w).1, .inr (e.symm w).2⟩, by simp⟩
  · unfold FitTape at fit
    rintro s ⟨_,_|_⟩ ⟨_,_|_⟩ <;> simp [fit] <;> tauto
  · rintro w ⟨_,_|_⟩ <;> simp [cable, ticket, Tri.cat, Tri.shift, Tri.bump]
  · rintro ⟨_,_|_⟩ <;> simp [cable, ticket, Tri.cat, Tri.shift, Tri.bump]

lemma ticket_reindex {u : RawX F S} {tar} (law : u.Law tar)
    [Fintype W] [Fintype V] [Nonempty W]
    {τ : Equiv.Perm W} {σ : Equiv.Perm V} {x : Format S W} {y : Format S V} {t : ℝ}
    (e : W ≃ V) (fit : FitTape x y e) (comm : ∀ i, e (τ i) = σ (e i)) :
    u.val x (ticket F τ t) = u.val y (ticket F σ t) := by
  rw [← law.reindex _ (sound_ticket _ _) e e (.refl _) y fit]
  congr 1
  refine Tri.ext ?_ rfl
  ext p b
  cases b <;> simp [ticket, Tri.reindex, Equiv.symm_apply_eq, comm]

set_option backward.isDefEq.respectTransparency.types false in
/-- Slots unaffected by a permutation are spectators. -/
lemma spectator {u : RawX F S} {tar} (law : u.Law tar)
    [Fintype W] [Fintype V] [Nonempty W] [Nonempty V]
    (τ : Equiv.Perm W) (x : Format S W) (y : Format S V) (t : ℝ) :
    u.val (x.prod y) (ticket F (τ.prodCongr (.refl V)) t) =
      u.val x (ticket F τ t) + u.val y (cable F (Equiv.prodPUnit V)) := by
  rw [← law.prod _ (sound_ticket _ _) (sound_cable _) _,
    ← law.reindex _ (sound_ticket _ _) (.refl _) (.refl _)
      (Equiv.prodPUnit Bool).symm _ (.refl _)]
  congr 1
  refine Tri.ext ?_ (by simp [ticket, Tri.reindex, cable, Tri.prod])
  ext ⟨⟨_,_⟩,⟨_,_⟩⟩ ⟨_|_,_⟩ <;> simp [Tri.reindex, Tri.prod, ticket, cable] <;>
    split_ifs <;> simp_all


section Pow
variable (e : D × C ≃ W) (τ : Equiv.Perm W) (J : Type)

def copyJoin : (J → D) × (J → C) ≃ (J → W) where
  toFun p j := e (p.1 j,p.2 j)
  invFun w := (fun j ↦ (e.symm (w j)).1, fun j ↦ (e.symm (w j)).2)
  left_inv := by rintro ⟨_,_⟩; simp
  right_inv := by intro w; simp

variable [Fintype J]

lemma copy_fit {z : S} {d : Format S D} {x : Format S W}
    (fit : FitTape (d.prod (.single z)) x e) :
    FitTape ((Format.pi fun _ : J ↦ d).prod (.single z)) (Format.pi fun _ ↦ x)
      (copyJoin e J) := by
  unfold FitTape at *
  intro s a b
  by_cases h : s = z
  · simp [copyJoin, fit, h, forall_and, ← funext_iff]
  · simp [copyJoin, fit, h]

set_option backward.isDefEq.respectTransparency.types false in
lemma pow_cable : (cable F e).pow J = cable F (copyJoin e J) := by
  refine Tri.ext ?_ (by simp [Tri.pow, cable])
  ext ⟨w,d⟩ c
  simp [Tri.pow, cable, copyJoin]
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

lemma pow_move :
    ((cable F e).move τ).pow J = (cable F (copyJoin e J)).move (Equiv.arrowCongr (.refl J) τ) := by
  rw [move_cable, pow_cable, move_cable]
  rfl

end Pow

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
