module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Projection

/-!
# Dock square: projection respects quotient to principal

Abstractly, Y is another venue on global windows and each Laurent venue
(restricted to these windows) has a flow into it. Shapiro is compatible
via summing over places. In particular it is compatible with quotient to
the principal system (thus with identification principal⇄compact).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {I J : Type*} {C D : Type*} [Category* C] [Category* D]

section

variable [Preadditive C] [Preadditive D]
    {X : I → C} {Y : J → C} {k : J → I} {U V : C}

/-- Predicated version of a commutative square from a direct sum to
another — the map on the direct sums is given in components over a reindexing. -/
def FiberSquare (k : J → I) (u : ∀ i, X i ⟶ U) (v : ∀ j, Y j ⟶ V)
    (f : ∀ j, X (k j) ⟶ Y j) (g : U ⟶ V) : Prop :=
  ∀ i [Fintype {j // k j = i}],
    u i ≫ g = ∑ a : {j // k j = i},
      eqToHom (congrArg X a.prop.symm) ≫ f a.val ≫ v a.val

variable {u : ∀ i, X i ⟶ U} {v : ∀ j, Y j ⟶ V}
    {f : ∀ j, X (k j) ⟶ Y j} {g : U ⟶ V}

lemma FiberSquare.map (h : FiberSquare k u v f g) (F : C ⥤ D) [F.Additive] :
    FiberSquare k (fun i => F.map (u i)) (fun j => F.map (v j))
      (fun j => F.map (f j)) (F.map g) := by
  intro i _
  rw [← Functor.map_comp, h, F.map_sum]
  simp only [F.map_comp, eqToHom_map]

lemma FiberSquare.comm [Finite J] (h : FiberSquare k u v f g)
    {A B : C} (p : Parts X A) (q : Parts Y B) (w : A ⟶ B)
    (hw : ∀ j, w ≫ q.π j = p.π (k j) ≫ f j) :
    w ≫ q.desc v = p.desc u ≫ g := by
  refine p.ι_ext fun i => ?_
  let := Fintype.ofFinite {j // k j = i}
  have e : p.ι i ≫ w = ∑ a : {j // k j = i},
      eqToHom (congrArg X a.prop.symm) ≫ f a.val ≫ q.ι a.val := by
    refine q.π_ext fun j => ?_
    rw [Category.assoc, hw, Preadditive.sum_comp]
    by_cases c : k j = i
    · rw [Finset.sum_eq_single_of_mem ⟨j,c⟩ (Finset.mem_univ _) (fun a _ ne => by
        simp only [Category.assoc, q.ι_π_ne (show a.val ≠ j from fun he => ne (Subtype.ext he)), comp_zero])]
      subst i
      simp
    · rw [p.ι_π_ne_assoc (Ne.symm c), zero_comp, Finset.sum_eq_zero]
      intro a _
      have : a.val ≠ j := by rintro rfl; exact c a.prop
      simp [q.ι_π_ne this]
  rw [p.ι_desc_assoc, h, ← Category.assoc, e, Preadditive.sum_comp]
  simp

lemma FiberSquare.of_split {Z : I → C} {t : ∀ j, Z (k j) ⟶ Y j} (s : SplitsOver Z k t)
    (d : ∀ i, X i ⟶ Z i) (b : ∀ i, Z i ⟶ V)
    (hd : ∀ j, d (k j) ≫ t j = f j) (hb : ∀ i, u i ≫ g = d i ≫ b i) :
    FiberSquare k u (fun j => s.incl j ≫ b (k j)) f g := by
  intro i _
  rw [hb]
  calc
    d i ≫ b i =
        ∑ a, d i ≫ ((s i).parts.π a ≫ (s i).parts.ι a) ≫ b i := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, (s i).parts.total (by simp), Category.id_comp]
    _ = _ := Finset.sum_congr rfl (by
      rintro ⟨j,rfl⟩ _
      change d _ ≫ (((𝟙 _ ≫ t j) ≫ s.incl j) ≫ _) =
        𝟙 _ ≫ f j ≫ s.incl j ≫ _
      rw [Category.id_comp, Category.id_comp, Category.assoc (t j), ← Category.assoc, hd])

end

variable [Abelian C] [Abelian D] {live : Set ℝ} {n : Node} {F : C ⥤ D}

lemma Fold.fiberSquare [F.Additive]
    {X : I → n.Site live ⥤ C} {Y : J → n.Site live ⥤ C} {k : J → I}
    {U V : n.Site live ⥤ C}
    (a : ∀ i, Fold F (X i)) (b : ∀ j, Fold F (Y j)) (c : Fold F U) (d : Fold F V)
    {u : ∀ i, X i ⟶ U} {v : ∀ j, Y j ⟶ V}
    {f : ∀ j, X (k j) ⟶ Y j} {g : U ⟶ V} (h : FiberSquare k u v f g) :
    FiberSquare k (fun i => (a i).go c (u i)) (fun j => (b j).go d (v j))
      (fun j => (a (k j)).go (b j) (f j)) (c.go d g) := by
  intro i _
  rw [← go_comp, h, go_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨j,rfl⟩ _
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, go_comp _ (b j)]

lemma Transport.Hom.flow_send {X Y : Transport n} {P Q : Venue live C n}
    (f : Hom X Y) (m : P.Flow Q) :
    X.flow m ≫ f.send Q = f.send P ≫ Y.flow m := by
  exact (f.flow_systemMap m (.refl Q)).trans ((congrArg _ (Venue.Flow.ext fun _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)).trans
    (f.systemMap_flow (.refl P) m).symm)

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) (M : FRep (GalS K S))
    (Q : ∀ v : Place ℚ, Venue live C (.laur v)) {Y : Venue live C (.glob S)}
    (p : ∀ v : SPlace ℚ S, ((Q v.val).narrowTo (Node.toLaur S _)).Flow Y)

abbrev Atlas.Partitions.toY {A : Atlas K S} (s : A.Partitions) (w : SPlace K S) :=
  (s.pick_split Q M).incl w ≫ (A.M M).transport.flow (p (s.dest w))

namespace geographic

local notation "B" => FRep.coindRam i h M
local notation "R" => rational S
local notation "rP" => rational_partitions S
local notation "A" => geographic i h r
local notation "aP" => geographic_partitions i h r
local notation "k" => SPlace.below (K := K) (S := S) ℚ
local notation "g" => Route.transport (globRoute i h r M)

lemma dockSquare :
    FiberSquare k ((rP).toY B Q p) ((aP).toY M Q p)
      (fun w => (narrow (Node.toLaur S _)).map (locArrow i h r M Q w)) ((g).send Y) := by
  refine FiberSquare.of_split ((aP).pick_split Q M)
    (fun v => ((rP).pick_split Q B).incl v ≫ dockArrow i h r M Q v)
    (fun v => ((A).M M).transport.flow (p v)) ?_ ?_
  · intro w
    rw [Category.assoc, pick_square, SplitsOver.incl_proj_assoc]
  · intro v
    unfold Atlas.Partitions.toY
    rw [Category.assoc, Category.assoc]
    exact congrArg _ ((g).flow_send (p v))

lemma faceSquare [F.Additive]
    (a : ∀ v : SPlace ℚ S, Fold F (leftSystem i h M Q v))
    (b : ∀ w : SPlace K S, Fold F (rightSystem i h r M Q w))
    (c : Fold F (((R).M B).transport.system Y))
    (d : Fold F (((A).M M).transport.system Y)) :
    FiberSquare k (fun v => ((a v).narrowTo (Node.toLaur S _)).go c ((rP).toY B Q p v))
      (fun w => ((b w).narrowTo (Node.toLaur S _)).go d ((aP).toY M Q p w))
      (fun w => (a (k w)).go (b w) (locArrow i h r M Q w)) (c.go d ((g).send Y)) := by
  let a' v := (a v).narrowTo (Node.toLaur S _)
  let b' w := (b w).narrowTo (Node.toLaur S _)
  have e w : (a (k w)).go (b w) (locArrow i h r M Q w) =
      (a' (k w)).go (b' w) ((narrow _).map (locArrow i h r M Q w)) :=
    ((a (k w)).map_narrowTo (b w) (Node.toLaur S _) le_rfl (locArrow i h r M Q w)).symm
  rw [funext e]
  exact Fold.fiberSquare a' b' c d (dockSquare i h r M Q p)

end geographic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
