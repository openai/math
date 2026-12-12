import OAI.CategoryTheory.BigradedDG.HochschildTrace.TwoSidedBar

/-!
A functor lifts to a degree-preserving map on two-sided bar complexes that commutes with the
augmentation.
-/

/-! Lifting across the horizontal diagonal. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

variable {J K : Type} {B : PositiveCategory J} {R : PositiveCategory K} {D : BasedCompletion B}
  {E : BasedCompletion R}
variable {U V : DGFunctor C D}

structure BarTransformation (U V : DGFunctor C D) where
  map : ∀ {x y}, BarChains x y →ₗ[ℂ] BarChains (U x) (V y)
  natural : ∀ {x y x' y'} (a : hom x x') (b : hom y' y) (t : BarChains x y),
    map (actEnds a b t) = actEnds (U.map a) (V.map b) (map t)

namespace BarTransformation
variable (M N : BarTransformation U V)

def CommutesWithD (M : BarTransformation U V) :=
  ∀ {x y} (t : BarChains x y), barD (M.map t) = M.map (barD t)

def PreservesDegree (M : BarTransformation U V) :=
  ∀ {x y w} {t : BarChains x y}, (barComplex x y).IsHomogeneous w t →
    (barComplex (U x) (V y)).IsHomogeneous w (M.map t)

lemma map_simplex (p : Path A i j) (a : hom (C.generator i) x) (b : hom y (C.generator j)) :
    M.map (simplex p a b) = actEnds (U.map a) (V.map b) (M.map (pathSimplex C p)) := by
  rw [←actEnds_pathSimplex, M.natural]

def post : BarTransformation U V where
  map := barD ∘ₗ M.map
  natural := by
    intro _ _ _ _ a b t
    simp only [LinearMap.comp_apply, M.natural]
    exact (actEnds_barD ..).symm

def pre : BarTransformation U V where
  map := M.map ∘ₗ barD
  natural := by simp [M.natural,←actEnds_barD]

def difference : BarTransformation U V where
  map := M.map - N.map
  natural := by simp [M.natural,N.natural]

lemma level (h : ∀ {i j} (p : Path A i j),
    (barComplex ..).IsHomogeneous p.degree (M.map (pathSimplex C p))) : PreservesDegree M := by
  intro x y w t c
  refine gradedBarChains_induction t c ?_ ?_ ?_
  · rw [map_zero]; exact BasedComplex.IsHomogeneous.zero
  · intro _ _ l r; rw [map_add]; exact BasedComplex.IsHomogeneous.add l r
  · rintro _ _ _ _ p a b ca cb rfl
    rw [map_simplex]
    exact actEnds_degree (ca.map U) (cb.map V) (h p)

def AgreeBelow (n : ℕ) :=
  ∀ {i j} (p : Path A i j), p.len < n → M.map (pathSimplex C p) = N.map (pathSimplex C p)

lemma below (p : Path A i j) (h : M.AgreeBelow N p.len) :
    M.map (barD (pathSimplex C p)) = N.map (barD (pathSimplex C p)) := by
  rw [pathSimplex, barD_simplex, extend_post, extend_post]
  exact extend_congr (fun f cf => by
    rw [map_simplex,map_simplex,h f.word (by rw [BarFace.length p f cf]; omega)])

lemma map_eq (h : ∀ {i j} (p : Path A i j),
    M.map (barD (pathSimplex C p)) = N.map (barD (pathSimplex C p)) →
      M.map (pathSimplex C p) = N.map (pathSimplex C p)) (t : BarChains x y) :
    M.map t = N.map t := by
  have all (n) : M.AgreeBelow N n := by
    induction n with
    | zero => intro _ _ _ _; omega
    | succ n ih =>
      intro _ _ p hp
      exact h p (below _ _ p (fun q hq => ih q (by omega)))
  induction t using barChains_induction with
  | atom p => rw [map_simplex,map_simplex, all _ p (Nat.lt_succ_self _)]
  | _ => simp [*]

private lemma generatorFunctor
    (m : ∀ {i j}, Path A i j → BarChains (U (C.generator i)) (V (C.generator j))) :
    ∃ H : BarTransformation U V, ∀ {i j} (p : Path A i j), H.map (pathSimplex C p) = m p := by
  let φ {x y} : BarChains x y →ₗ[ℂ] BarChains (U x) (V y) :=
    liftSimplex fun p a b => actEnds (U.map a) (V.map b) (m p)
  have form {x y i j} (p : Path A i j) (a : hom (C.generator i) x) (b : hom y (C.generator j)) :
      φ (simplex p a b) = actEnds (U.map a) (V.map b) (m p) :=
    liftSimplex_simplex p _ _ _ (by simp [IsLinear]) (by simp [IsLinear])
  refine ⟨⟨φ, ?_⟩, ?_⟩
  · intro _ _ _ _ a b t
    induction t using barChains_induction with
    | atom => rw [actEnds_simplex,form,form,actEnds_actEnds,map_comp,map_comp]
    | _ => simp [*]
  · intro _ _ p
    change φ (pathSimplex C p) = _
    rw [pathSimplex, form, map_id, map_id, actEnds_id]

private lemma exists_recursiveLift
    (f : ∀ {i j}, Path A i j → BarChains (U (C.generator i)) (V (C.generator j)) →
      BarChains (U (C.generator i)) (V (C.generator j))) :
    ∃ H : BarTransformation U V, ∀ {i j} (p : Path A i j),
      H.map (pathSimplex C p) = f p (H.map (barD (pathSimplex C p))) := by
  obtain ⟨base, _⟩ := generatorFunctor (U := U) (V := V) (fun _ => 0)
  choose step eq using fun H : BarTransformation U V =>
    generatorFunctor (fun p => f p (H.map (barD (pathSimplex C p))))
  let S (n : ℕ) : BarTransformation U V :=
    Nat.rec (motive := fun _ => BarTransformation U V) base (fun _ => step) n
  obtain ⟨H, r⟩ := generatorFunctor (U := U) (V := V) (fun p => (S (p.len+1)).map (pathSimplex C p))
  have agree (n m) (h : n ≤ m) : (S n).AgreeBelow (S m) n := by
    induction n generalizing m with
    | zero => intro _ _ _ _; omega
    | succ n ih =>
      obtain (_|m) := m
      · omega
      intro _ _ p hp
      show (step (S n)).map _ = (step (S m)).map _
      rw [eq, eq, below (S n) (S m) p (fun q hq => ih m (by omega) q (by omega))]
  refine ⟨H, fun p => ?_⟩
  rw [r, below H (S p.len) p]
  · exact eq _ _
  intro _ _ q hq
  rw [r]
  exact agree _ _ hq q (Nat.lt_succ_self _)

lemma compare (c : M.CommutesWithD) (d : N.CommutesWithD)
    (e : ∀ {x y} (t : BarChains x y), augmentation (M.map t) = augmentation (N.map t)) :
    ∃ H : BarTransformation U V, ∀ {x y} (t : BarChains x y),
      barD (H.map t) + H.map (barD t) = M.map t - N.map t := by
  have lift {x y : D} (t : BarChains x y) :
      ∃ r, augmentation r = 0 ∧ (barD t = 0 → augmentation t = 0 → barD r = t) := by
    by_cases h : barD t = 0 ∧ augmentation t = 0
    · obtain ⟨r, dr⟩ := exact_of_augmentation_zero h.1 h.2
      exact ⟨r - expandId (augmentation r), by rw [map_sub,expandId_augmentation,sub_self], fun _ _ =>
        by rw [map_sub,dr,expandId_barD,sub_zero]⟩
    exact ⟨0, map_zero _, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose f m df using @lift
  obtain ⟨H, h⟩ := exists_recursiveLift (U := U) (V := V) (fun p t =>
    f (M.map (pathSimplex C p) - N.map (pathSimplex C p) - t))
  have clean {x y} (t : BarChains x y) : augmentation (H.map t) = 0 := by
    induction t using barChains_induction with
    | atom => rw [map_simplex,augmentation_actEnds,h,m]; simp
    | _ => simp [*]
  refine ⟨H, fun t => ?_⟩
  apply eq_sub_iff_add_eq.mp
  refine map_eq H.post ((M.difference N).difference H.pre) ?_ t
  intro i j p he
  change barD (H.map (barD (pathSimplex C p))) =
    M.map _ - N.map _ - H.map (barD (barD (pathSimplex C p))) at he
  rw [barD_sq, map_zero, sub_zero] at he
  change barD (H.map (pathSimplex C p)) = M.map _ - N.map _ - H.map (barD (pathSimplex C p))
  rw [h]
  apply df
  · rw [map_sub, map_sub, c, d, he, sub_self]
  · rw [map_sub, map_sub, e, sub_self, clean, sub_self]

end BarTransformation

structure BarLift (U : DGFunctor C D) extends BarTransformation U U where
  commutesWithD : toBarTransformation.CommutesWithD
  preservesDegree : toBarTransformation.PreservesDegree
  augmentation_comm : ∀ {x y} (t : BarChains x y), augmentation (map t) = U.map (augmentation t)

namespace BarLift

lemma build (U : DGFunctor C D) : Nonempty (BarLift U) := by
  have lifter {i j} (p : Path A i j) (t : BarChains (U (C.generator i)) (U (C.generator j))) :
      ∃ r : BarChains (U (C.generator i)) (U (C.generator j)), (barComplex ..).IsHomogeneous p.degree r ∧
        augmentation r = U.map (augmentation (pathSimplex C p)) ∧
        ((barComplex ..).IsHomogeneous (p.degree+homShift) t → augmentation t = 0 → barD t = 0 → barD r = t) := by
    have ca := (augmentation_homogeneous (pathSimplex_degree p C)).map U
    by_cases h : (barComplex ..).IsHomogeneous (p.degree+homShift) t ∧ augmentation t = 0 ∧ barD t = 0
    · obtain ⟨r, d, m, c⟩ := boundaryOfZeroClass_lift h.2.2 h.2.1 h.1 ca
      exact ⟨r, c, m, fun _ _ _ => d⟩
    · exact ⟨_, expandId_homogeneous ca, expandId_augmentation _, fun c m d => (h ⟨c, m, d⟩).elim⟩
  choose f cost matchF lift using @lifter
  obtain ⟨H, h⟩ := BarTransformation.exists_recursiveLift (U := U) (V := U) (fun p t => f p t)
  have ht : H.PreservesDegree := H.level (fun p => by rw [h]; apply cost)
  have hm {x y} (t : BarChains x y) : augmentation (H.map t) = U.map (augmentation t) := by
    induction t using barChains_induction with
    | atom p a b =>
      rw [←actEnds_pathSimplex, H.natural, augmentation_actEnds, augmentation_actEnds, h, matchF,
          map_comp, map_comp]
    | _ => simp [*]
  refine ⟨H, ?_, ht, hm⟩
  intro x y t
  refine H.post.map_eq H.pre ?_ t
  intro i j p he
  change barD (H.map (barD (pathSimplex C p))) = H.map (barD (barD _)) at he
  rw [barD_sq, map_zero] at he
  change barD (H.map (pathSimplex C p)) = H.map (barD (pathSimplex C p))
  rw [h]
  exact lift p _ (ht (barD_at (pathSimplex_degree p C))) (by rw [hm, augmentation_barD, fmap_zero])
    he

def std (U : DGFunctor C D) : BarLift U := (build U).some

def id (C : BasedCompletion A) : BarLift (idFunctor C) where
  map := LinearMap.id
  natural _ _ _ := rfl
  commutesWithD _ := rfl
  preservesDegree h := h
  augmentation_comm _ := rfl

def compFunctor {J' : DGFunctor D E} (n : BarLift J') (m : BarLift U) : BarLift (J' ◇ U) where
  map := n.map ∘ₗ m.map
  natural a b t := by
    simp only [LinearMap.comp_apply, m.natural]
    exact n.natural _ _ _
  commutesWithD t := by
    change barD (n.map (m.map t)) = n.map (m.map (barD t))
    rw [n.commutesWithD, m.commutesWithD]
  preservesDegree h := n.preservesDegree (m.preservesDegree h)
  augmentation_comm t := by
    change augmentation (n.map (m.map t)) = _
    rw [n.augmentation_comm, m.augmentation_comm]
    rfl

lemma compare_lifts {a : U ⇉ₛ V} {q : ℤ} (c : Homogeneous (intShift q) a)
    (m : BarLift U) (n : BarLift V) :
    ∃ P Q : BarTransformation V U, P.CommutesWithD ∧ Q.CommutesWithD ∧
      (∀ {x y} (t : BarChains x y), P.map t = actEnds (app a x) (HochschildTrace.id _) (m.map t)) ∧
      (∀ {x y} (t : BarChains x y), Q.map t = actEnds (HochschildTrace.id _) (app a y) (n.map t)) ∧
      ∀ {x y} (t : BarChains x y), augmentation (P.map t) = augmentation (Q.map t) := by
  let P : BarTransformation V U :=
    { map := actEnds (app a _) (HochschildTrace.id _) ∘ₗ m.map
      natural := fun u v t => by
        simp only [LinearMap.comp_apply, m.natural, actEnds_actEnds, comp_id, id_comp, c.natQ] }
  let Q : BarTransformation V U :=
    { map := actEnds (HochschildTrace.id _) (app a _) ∘ₗ n.map
      natural := fun u v t => by
        simp only [LinearMap.comp_apply, n.natural, actEnds_actEnds, comp_id, id_comp, c.natQ] }
  refine ⟨P, Q, fun t => ?_, fun t => ?_, fun _ => rfl, fun _ => rfl, fun t => ?_⟩
  · dsimp only [P, LinearMap.comp_apply]
    rw [←actEnds_barD, m.commutesWithD]
  · dsimp only [Q, LinearMap.comp_apply]
    rw [←actEnds_barD, n.commutesWithD]
  · dsimp only [P, Q, LinearMap.comp_apply]
    rw [augmentation_actEnds, augmentation_actEnds, m.augmentation_comm, n.augmentation_comm,
        comp_id, id_comp, c.natQ]

end BarLift

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
