module

public import OAI.NumberTheory.Langlands.EN.PullWorld
public import OAI.NumberTheory.Langlands.EN.Replication
import OAI.NumberTheory.Langlands.EN.PullSplit
import OAI.NumberTheory.Langlands.CAT0Mean
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Replication through repetition

Simply restrict the replication groups: the joint-register coherence
rules still hold by symmetry coherence, and the centers and projections
are unchanged under the grouping isos (a pulled state space is the same
state space at the repeated label). -/

noncomputable section

namespace OAI.NumberTheory.Langlands.EN
open Lab

variable {K L : LabelKit} {G : Geo L} {A B C D : Lab K} {F : KitFun K L}

private theorem inj₂ : Function.Injective
    (repeated₂ (G := G) (F := F) (A := A) (B := B)) :=
  (isometry_iff_dist_eq.mpr dist_repeated₂).injective

private def rep₃ (x : State (G.pull F) (A.prod (B.prod C))) :
    State G ((F A).prod ((F B).prod (F C))) :=
  push ((Gate.refl _).prod (F.mul B C).symm) (repeated₂ x)

private theorem inj₃ : Function.Injective
    (rep₃ (G := G) (F := F) (A := A) (B := B) (C := C)) := by
  apply Isometry.injective
  simp [isometry_iff_dist_eq, rep₃, dist_push]

private theorem rep_assoc (x : State (G.pull F) ((A.prod B).prod C)) :
    rep₃ (push (.assoc ..) x) = push (.assoc ..)
      (push ((F.mul A B).symm.prod (.refl _)) (repeated₂ x)) := by
  rw [rep₃, repeated₂, repeated₂, repeated_push]
  simp only [← push_trans]
  congr 1
  apply Gate.ext
  intro z
  apply Prod.ext
  · apply F.read_ext; simp
  · apply Prod.ext <;> apply F.read_ext <;> simp

private theorem rep_swap (x : State (G.pull F) (A.prod (B.prod C))) :
    rep₃ (push (.swap12 ..) x) = push (.swap12 ..) (rep₃ x) := by
  simp only [rep₃, repeated₂, repeated_push, ← push_trans]
  congr 1
  apply Gate.ext
  intro z
  apply Prod.ext
  · apply F.read_ext; simp
  · apply Prod.ext <;> apply F.read_ext <;> simp

private theorem rep_prod (e : Gate A C) (d : Gate B D)
    (x : State (G.pull F) (A.prod B)) :
    repeated₂ (push (e.prod d) x) = push ((F.gate e).prod (F.gate d)) (repeated₂ x) := by
  simp only [repeated₂, repeated_push, ← push_trans]
  congr 1
  apply Gate.ext
  intro z
  apply Prod.ext <;> apply F.read_ext <;> simp

namespace Motion

private def back (m : Motion G) (F : KitFun K L) : Motion (G.pull F) where
  left {A B} x := push (G := G) (B := F (A.prod B)) (F.mul A B) (m.left (repeated₂ x))

variable {m : Motion G}

private theorem back_left (m : Motion G) (x : State (G.pull F) (A.prod B)) :
    repeated₂ ((m.back F).left x) = m.left (repeated₂ x) :=
  push_symm_push (F.mul A B) _

private theorem left₃ (h : m.Lawful) (x : State (G.pull F) (A.prod (B.prod C))) :
    rep₃ ((m.back F).left x) = m.left (rep₃ x) := by
  rw [rep₃, back_left, rep₃, h.natural]

private theorem second₃ (h : m.Lawful) (x : State (G.pull F) (A.prod (B.prod C))) :
    rep₃ ((m.back F).second x) = m.second (rep₃ x) := by
  rw [second, rep_swap, left₃ h, rep_swap]
  rfl

private theorem comp_back {n : Motion G} (h : m.Compatible n)
    (hm : m.Lawful) (hn : n.Lawful) :
    (m.back F).Compatible (n.back F) := by
  intro _ _ _ x
  apply inj₃
  rw [left₃ hm, second₃ hn, second₃ hn, left₃ hm, h]

private theorem law_back (h : m.Lawful) : (m.back F).Lawful where
  left_zero _ _ := by
    apply inj₂
    rw [back_left]
    simp [repeated₂, h.left_zero]
  dist_left x y := by
    rw [← dist_repeated₂, back_left, back_left, h.dist_left, dist_repeated₂]
  left_warm {A B} x t := by
    apply inj₂
    have rep_warm (z : _) : repeated₂ (warm (A := A.prod B) (G := G.pull F) z t) =
        warm (repeated₂ z) t := by simp [repeated₂, push_warm]
    rw [back_left, rep_warm, h.left_warm, rep_warm, back_left]
  natural e f x := by
    apply inj₂
    rw [back_left, rep_prod, rep_prod, back_left, h.natural]
  spectator x z := by
    apply inj₃
    rw [left₃ h, rep_assoc, repeated₂_tens, push_prod, push_refl, rep_assoc,
      repeated₂_tens, push_prod, push_refl]
    change m.left (push (.assoc ..) (repeated₂ x ⊗ₑ repeated z)) =
      push (.assoc ..) (repeated₂ ((m.back F).left x) ⊗ₑ repeated z)
    rw [h.spectator, back_left]
  diagonal x := by
    apply inj₃
    rw [left₃ h, second₃ h, rep_assoc, rep_assoc, back_left, ← h.natural, h.diagonal]

private theorem whole_back (h : m.Lawful) (x : State (G.pull F) A) :
    repeated ((m.back F).whole x) = m.whole (repeated x) := by
  rw [whole, whole, push_prodUnit_symm, push_prodUnit_symm, repeated_push]
  change push _ (push _ (m.left (repeated₂ (x ⊗ₑ 0)))) = _
  rw [repeated₂_tens, repeated_zero, ← F.prodUnit, push_trans, push_trans,
    ← h.natural, push_prod, push_refl, push_zero]

private lemma ext' {a b : Motion G}
    (h : ∀ {A B : Lab L} (x : State G (A.prod B)), a.left x = b.left x) :
    a = b := by
  rcases a; rcases b
  congr
  funext A B x
  exact h _

private def backMonoid (G : Geo L) (F : KitFun K L) :
    Motion G →* Motion (G.pull F) where
  toFun m := m.back F
  map_one' := by
    apply ext'
    intro _ _ x
    apply inj₂
    rw [back_left]
    rfl
  map_mul' m n := by
    apply ext'
    intro _ _ x
    apply inj₂
    change _ = repeated₂ ((m.back F).left ((n.back F).left x))
    rw [back_left, back_left, back_left]
    rfl

end Motion

variable {V : Type} {W : World L V}

private def backs (p : RefSite V) :
    Motion (W.geo p) →* Motion ((W.pull F).geo p) :=
  match p with
  | .gen => Motion.backMonoid W.gen F
  | .loc v => Motion.backMonoid (W.loc v) F

private def repAt₂ (p : RefSite V) : State ((W.pull F).geo p) (A.prod B) →
    State (W.geo p) ((F A).prod (F B)) :=
  match p with
  | .gen | .loc _ => repeated₂

private abbrev StableHeight (W : World L V) :=
  ∀ {A B : Lab L} (e : Gate A B) (x : State W.gen A), W.height (push e x) = W.height x

namespace RepGroup

variable (R : RepGroup W) (h : StableHeight W)

private def pull (F : KitFun K L) (h : StableHeight W) (R : RepGroup W) :
    RepGroup (W.pull F) where
  carrier := R
  act := {
    toFun g p := backs p (R.act g p)
    map_one' := by
      rw [R.act.map_one]
      exact funext fun p => (backs p).map_one
    map_mul' g k := by
      rw [R.act.map_mul]
      exact funext fun p => (backs p).map_mul _ _
  }
  lawful g p := by
    cases p with
    | gen => exact Motion.law_back (R.lawful g .gen)
    | loc v => exact Motion.law_back (R.lawful g (.loc v))
  preserves g := {
    sun {A B} v x := by
      let m := R.act g .gen
      let n := R.act g (.loc v)
      change W.sun v (push (F.mul A B) (m.left (repeated₂ x))) =
        push (F.mul A B) (n.left (push (F.mul A B).symm (W.sun v (repeated x))))
      rw [(W.sun _).map_push, (R.preserves g).sun, ← (W.sun _).map_push]
      rfl
    height {A B} x := by
      change W.height (push (F.mul A B) ((R.act g .gen).left (repeated₂ x))) = _
      rw [h, (R.preserves g).height, repeated₂, h]
      rfl
  }

-- Same as mean_center (avoids a dependency).
set_option backward.isDefEq.respectTransparency.types false in
private theorem geo (p : RefSite V) {A B : Lab L} (x : State (W.geo p) (A.prod B)) :
    IsGeoMean Finset.univ (fun _ => 1) (fun g => (R.act g p).left x) (R.center p x) := by
  obtain ⟨z, hz⟩ := exists_isGeoMean (geoWeights_one Finset.univ_nonempty)
    (fun g => (R.act g p).left x)
  apply isGeoMean_of_min (geoWeights_one Finset.univ_nonempty)
  simp only [center, geoEnergy, one_mul]
  let e y := ∑ g, dist y ((R.act g p).left x) ^ 2
  refine Classical.epsilon_spec (p := fun z => ∀ y, e z ≤ e y) ?_
  exact ⟨z, fun y => by simpa [geoEnergy, e] using hz.min y⟩

private theorem cost_back (p : RefSite V)
    (x : State ((W.pull F).geo p) (A.prod B)) :
    dist ((R.pull F h).center p x) (splitProj x) =
      dist (R.center p (repAt₂ p x)) (splitProj (repAt₂ p x)) := by
  have i : Isometry (repAt₂ (A := A) (B := B) (W := W) (F := F) p) := by
    cases p <;> exact isometry_iff_dist_eq.mpr dist_repeated₂
  rw [← i.dist_eq]
  congr 1
  · apply IsGeoMean.unique _ (R.geo p (repAt₂ p x))
    apply (((R.pull F h).geo p x).map i).congr
    intro g _ _
    cases p with
    | gen => exact (R.act g .gen).back_left x
    | loc v => exact (R.act g (.loc v)).back_left x
  · cases p <;> exact repeated₂_splitProj x

private theorem whole_back (p : RefSite V) (g : R)
    (x : State ((W.pull F).geo p) A) :
    dist (((R.pull F h).act g p).whole x) x =
      dist ((R.act g p).whole (repeatedAt p x)) (repeatedAt p x) := by
  have i : Isometry (repeatedAt (A := A) (W := W) (F := F) p) := by
    cases p <;> exact isometry_iff_dist_eq.mpr dist_repeated
  rw [← i.dist_eq]
  congr 1
  cases p with
  | gen => exact Motion.whole_back (R.lawful g .gen) x
  | loc v => exact Motion.whole_back (R.lawful g (.loc v)) x

private theorem compatible_pull {S : RepGroup W} (c : R.Compatible S) :
    (R.pull F h).Compatible (S.pull F h) := by
  intro g k p
  cases p with
  | gen => exact Motion.comp_back (c g k .gen) (R.lawful ..) (S.lawful ..)
  | loc v => exact Motion.comp_back (c g k (.loc v)) (R.lawful ..) (S.lawful ..)

end RepGroup

public theorem Replicates.pull (hw : Replicates W)
    (h : ∀ {A B : Lab L} (e : Gate A B) (x : State W.gen A), W.height (push e x) = W.height x)
    (F : KitFun K L) :
    Replicates (W.pull F) := by
  obtain ⟨s, c, a⟩ := hw
  refine ⟨RepGroup.pull F h '' s, ?_, ?_⟩
  · rintro _ ⟨R, r, rfl⟩ _ ⟨S, k, rfl⟩
    exact R.compatible_pull h (c R r S k)
  intro ε hε ι _ p A x κ _ q hq B C y
  obtain ⟨R, r, u, -, v⟩ := a ε hε ι p _ (fun i => repeatedAt _ (x i))
    κ q hq _ _ (fun i => repAt₂ _ (y i))
  refine ⟨_, ⟨R, r, rfl⟩, fun i g => ?_, False.elim, fun i => ?_⟩
  · erw [R.whole_back h]
    exact u i g
  · rw [R.cost_back h]
    exact v i

end OAI.NumberTheory.Langlands.EN
