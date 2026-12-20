module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.PointClosed
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Const

/-!
# Dense sets of global points

Density defined by propagation of pointwise closed conditions (§PointClosed),
universally in the base algebra. Stable under arbitrary products.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Space

open CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B] {X Y : Space A} {R S : LR A}

def Dense (X : Space A) (T : Set (pt A ⟶ X)) : Prop :=
  ∀ ⦃B : Type⦄ [CommRing B] [IsLocalRing B] (φ : A →+* B) (Z : (X.base φ).Sub),
    Z.PointClosed → (∀ p ∈ T, Z (value (X := X.base φ) (p.base φ))) →
    ∀ x : X.base φ (LR.self B), Z x

theorem Sub.of_value [IsLocalRing A] {Z : X.Sub} {p : pt A ⟶ X} (hp : Z (value p)) :
    Z (p (R := R) ()) := by
  rw [← ofValue_value p, ofValue_apply]
  exact Z.map_mem _ (fun _ => hp)

namespace Dense

variable {T T' : Set (pt A ⟶ X)} {U : Set (pt A ⟶ Y)}

theorem mono (h : X.Dense T) (hs : T ⊆ T') : X.Dense T' :=
  fun _ _ _ φ Z hZ hh => h φ Z hZ fun p hp => hh p (hs hp)

theorem base (h : X.Dense T) (φ : A →+* B) :
    (X.base φ).Dense ((fun p => p.base φ) '' T) :=
  fun _ _ _ ψ Z hZ hh => h (ψ.comp φ) Z hZ fun p hp => hh _ ⟨p, hp, rfl⟩

theorem test (h : X.Dense T) {Z : X.Sub} (hZ : Z.PointClosed)
    (ht : ∀ p ∈ T, ∀ S, Z (p (R := S) ())) (x : X R) : Z x := by
  induction R using LR.induction_self with
  | step B φ => exact h φ (Z.base φ) (hZ.base φ) (fun p hp => ht p hp _) x

theorem test_value [IsLocalRing A] (h : X.Dense T) {Z : X.Sub} (hZ : Z.PointClosed)
    (ht : ∀ p ∈ T, Z (value p)) (x : X R) : Z x :=
  h.test hZ (fun p hp _ => Sub.of_value (ht p hp)) x

theorem eq_zero (h : X.Dense T) {L : Line X} {s : X.Fn} (hs : s ∈ L.sects)
    (ht : ∀ p ∈ T, p.comap s = 0) : s = 0 :=
  Fn.ext _ _ fun x => h.test (Line.pointClosed_V hs) (fun p hp S =>
    congrArg (fun f : (pt A).Fn => f (R := S) ()) (ht p hp)) x

theorem eq_zero_value [IsLocalRing A] (h : X.Dense T) {L : Line X} {s : X.Fn} (hs : s ∈ L.sects)
    (ht : ∀ p ∈ T, s (value p) = 0) : s = 0 :=
  Fn.ext _ _ (fun x => h.test_value (Line.pointClosed_V hs) ht x)

theorem nonempty (h : X.Dense T) (x : X R) : T.Nonempty := by
  by_contra hn
  have h1 : (1 : X.Fn) ∈ (0 : Line X).sects := Line.one_mem
  have := congrArg (fun f : X.Fn => f x) (h.eq_zero h1 fun p hp => (hn ⟨p, hp⟩).elim)
  exact one_ne_zero this

theorem image_of_split (h : X.Dense T) (p : X ⟶ Y) (i : Y ⟶ X) (hi : i ≫ p = 𝟙 Y) :
    Y.Dense ((fun x => x ≫ p) '' T) := by
  intro C _ _ φ Z hZ hh y
  have hx := h φ _ (hZ.pull (p.base φ)) (fun x hx => hh _ ⟨x,hx,rfl⟩) (i.base φ y)
  change Z ((i ≫ p).base φ y) at hx
  rw [hi] at hx
  exact hx

theorem prod (h : X.Dense T) (h' : Y.Dense U) :
    (X.prod Y).Dense (Set.image2 (fun x y => x.pair y) T U) := by
  intro C _ _ φ Z hZ hh z
  rcases z with ⟨x,y⟩
  let p := Hom.pair (𝟙 (X.base φ)) ((X.base φ).toPt ≫ ofValue (X := Y.base φ) y)
  suffices hp : Z (p x) by
    change Z (x, value (ofValue (X := Y.base φ) y)) at hp
    rwa [value_ofValue] at hp
  refine h φ _ (hZ.pull p) (fun t ht => ?_) x
  exact h' φ _ (hZ.pull (Hom.pair ((Y.base φ).toPt ≫ t.base φ) (𝟙 _)))
    (fun u hu => hh _ ⟨t,ht,u,hu,rfl⟩) (value (ofValue (X := Y.base φ) y))

variable {ι : Type} {F : ι → Space A} {T : ∀ i, Set (pt A ⟶ F i)}

private theorem pi_aux [IsLocalRing A] (h : ∀ i, (F i).Dense (T i))
    {Z : (pi F).Sub} (hZ : Z.PointClosed)
    (ht : ∀ p : ∀ i, pt A ⟶ F i, (∀ i, p i ∈ T i) → Z (value (Hom.pi p)))
    (x : pi F (LR.self A)) : Z x := by
  classical
  have step (t : Finset ι) (z : pi F (LR.self A))
      (hz : ∀ i, i ∉ t → z i ∈ value '' (T i)) : Z z := by
    induction t using Finset.induction_on generalizing z with
    | empty =>
      simp only [Finset.notMem_empty, not_false_eq_true, forall_true_left] at hz
      choose p hp e using hz
      have eq : value (Hom.pi p) = z := funext e
      rw [← eq]
      exact ht p hp
    | @insert j t _ ih =>
      rw [← vary_eq z z j (fun _ _ => rfl)]
      refine (h j).test_value (hZ.pull (vary (ofValue z) j)) (fun p hp => ih _ ?_) _
      intro i hi
      by_cases e : i = j
      · subst i
        rw [vary_same]
        exact ⟨p,hp,rfl⟩
      rw [vary_ne _ e]
      change value (ofValue z) i ∈ _
      rw [value_ofValue]
      exact hz i (by simp [e, hi])
  choose p hp using fun i => (h i).nonempty (x i)
  let z : Finset ι → pi F (LR.self A) :=
    fun t i => if i ∈ t then x i else value (p i)
  obtain ⟨S,g,hg,e⟩ := grid_pi_limit x z fun _ _ h => ite_eq_left h
  refine hZ.of_mapOne (S := S) (f := Algebra.ofId A S) ?_ ?_
  · have eq (a : A) : g (fun _ => a) = Algebra.ofId A S a := g.commutes a
    intro a b hab
    exact hg ((eq a).trans (hab.trans (eq b).symm))
  · change Z (ofValue x (R := S) ())
    have hh := (ofValue x).natural g (fun _ => ())
    change ofValue x (R := S) () = (pi F).map g (fun _ => value (ofValue x)) at hh
    rw [hh, value_ofValue, ← e]
    exact Z.map_mem g fun t => step t _ fun i hi => ⟨_, hp i, (ite_eq_right hi).symm⟩

theorem pi (h : ∀ i, (F i).Dense (T i)) :
    (pi F).Dense (Hom.pi '' {p | ∀ i, p i ∈ T i}) := by
  intro B _ _ φ Z hZ ht x
  refine pi_aux (fun i => (h i).base φ) hZ ?_ x
  intro p hp
  choose q hq e using hp
  rw [← (funext e : (fun i => (q i).base φ) = p)]
  exact ht _ ⟨q,hq,rfl⟩

end Dense
end OAI.NumberTheory.BSD.RADCOM.AG.Space
