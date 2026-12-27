module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FanDetect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Arc

/-!
# Unary observer on a block

For an active axis, a stack of its block with a spectator presents
every rectangle. Hence

* the rectangle line is binary, by the unary wire;
* a saturated shift on that wire gives a saturated shift on all
  rectangles, hence (by the seam extension theorem) on all twists.

Also prove criteria transporting `Rel` across spectators via
single-rectangle detection in each of the two blocks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Stack
open _root_.CategoryTheory CategoryTheory AxBlock Twist SharedCat P3
attribute [local instance 2000] Preorder.smallCategory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable {P S : Type*}
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid S]
variable {μ : BiAdd C D E}
variable {I : Type} [Finite I] [LinearOrder I]

section Unary

variable {i : I} {r : P}
variable {X : Sh Unit (Twist Unit P S) C}
variable {Y : Sh (Elsewhere i) (Twist (Elsewhere i) P S) D}
variable {Z : Sh I (Twist I P S) E}
variable (A : Stack μ (joinMap r (spot i) (rest i)) X Y Z)

abbrev beam (X : Sh Unit (Twist Unit P S) C) :=
  (TMap.ofHom (unaryHom ())).functor ⋙ Γ X

/-- Stack comparison with a possibly recast target. -/
def see {p : P} {b : Twist (Elsewhere i) P S} {z : Twist I P S}
    (u : joinMap r (spot i) (rest i) (unary () p) b = z) :
    μ.obj ((beam X).obj p) ((Γ Y).obj b) ≅ (Γ Z).obj z :=
  (A.app (unary () p) b) ≪≫ (Γ Z).mapIso (eqToIso u)

set_option backward.isDefEq.respectTransparency false
@[simp] lemma see_rfl (p : P) (b : Twist (Elsewhere i) P S) :
    A.see (p := p) (b := b) rfl = A.app (unary () p) b := by
  simp [see]

@[reassoc]
lemma see_nat {p p' : P} {b b' : Twist (Elsewhere i) P S} {z z' : Twist I P S}
    (u : joinMap r (spot i) (rest i) (unary () p) b = z)
    (v : joinMap r (spot i) (rest i) (unary () p') b' = z')
    (a : p ≤ p') (c : b ≤ b') (l : z ≤ z') :
    μ.map ((beam X).go a) ((Γ Y).go c) ≫ (A.see v).hom =
      (A.see u).hom ≫ (Γ Z).go l := by
  subst z z'
  rw [see_rfl, see_rfl]
  exact A.naturality (unary_mono () a) c

set_option backward.isDefEq.respectTransparency false in
include A in
lemma binary_rect [Mass P ℝ] (x : I → P)
    (h : Rect.Binary (0:ℝ) (beam X)) :
    Rect.Binary (0:ℝ) (Rect.line (rects ⋙ Γ Z) i x) := by
  let u := fun p => join_backdrop_put (S := S) r i (x := x) p (Rect.put i x p)
    (by simp) (by intro _ h; simp [h])
  refine (h.post (μ.right ((Γ Y).obj (backdrop i x)))).of_iso (Iso.symm ?_)
  refine NatIso.ofComponents (fun p => A.see (u p)) ?_
  intro p p' f
  have h' := A.see_nat (u p) (u p') f.le le_rfl (by
    rw [← u p, ← u p']
    exact TMap₂.monotone _ (unary_mono () f.le) le_rfl)
  rw [Functor.go_refl] at h'
  exact h'

variable {d : P} (f : Sat (beam X) (beam X) d)

private abbrev delta (S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    (i : I) (d : P) (x : I → P) := x + (unary (S := S) i d).pole

private def sprout (x y : I → P) (h : delta S i d x ≤ y) :
    (Γ Z).obj (rectangle x) ⟶ (Γ Z).obj (rectangle y) :=
  (A.see (join_backdrop r i x)).inv ≫
    μ.map (f.app _ _ (backdrop_fee i d h).1) ((Γ Y).go (backdrop_fee i d h).2) ≫
    (A.see (join_backdrop r i y)).hom

@[reassoc] private lemma see_sprout (x y : I → P) (h : delta S i d x ≤ y) :
    (A.see (join_backdrop r i x)).hom ≫ A.sprout f x y h =
      μ.map (f.app _ _ (backdrop_fee i d h).1) ((Γ Y).go (backdrop_fee i d h).2) ≫
      (A.see (join_backdrop r i y)).hom := by
  rw [sprout,Iso.hom_inv_id_assoc]

/-- Rectangular extension by external product. -/
private def spread : Sat (rects ⋙ Γ Z) (rects ⋙ Γ Z) (unary (S := S) i d).pole where
  app := A.sprout f
  pre {x y z} b h := by
    change (Γ Z).go (rects.map b).le ≫ _ = _
    rw [← cancel_epi (A.see (join_backdrop r i x)).hom, A.see_sprout,
      ← A.see_nat_assoc _ (join_backdrop r i y) (b.le i) (backdrop_mono i b.le),
      A.see_sprout, ← Category.assoc, ← μ.map_comp, Functor.go_go]
    rw [Functor.go, f.pre]
  post {x y z} h b := by
    change _ ≫ (Γ Z).go (rects.map b).le = _
    rw [← cancel_epi (A.see (join_backdrop r i x)).hom, A.see_sprout,
      A.see_sprout_assoc, ← A.see_nat _ (join_backdrop r i z)
        (b.le i) (backdrop_mono i b.le), ← Category.assoc, ← μ.map_comp, Functor.go_go]
    rw [Functor.go, f.post]


variable (g : Sat (Γ Z) (Γ Z) (unary i d))

private lemma spread_spec
    (hg : g.rect = A.spread f)
    (x y : Twist I P S) (h : x + unary i d ≤ y)
    (hx : x.seam = 0) (hy : y.seam = 0)
    (p q : P) (b c : Twist (Elsewhere i) P S)
    (ph : x.pole i = p) (qh : y.pole i = q)
    (bh : backdrop i x.pole = b) (ch : backdrop i y.pole = c)
    (a : p + d ≤ q) (t : b ≤ c)
    (u : joinMap r (spot i) (rest i) (unary () p) b = x)
    (v : joinMap r (spot i) (rest i) (unary () q) c = y) :
    μ.map (f.app p q a) ((Γ Y).go t) ≫ (A.see v).hom =
      (A.see u).hom ≫ g.app x y h := by
  subst p q b c
  rcases x with ⟨x,s⟩
  rcases y with ⟨y,w⟩
  change s = 0 at hx
  change w = 0 at hy
  subst s w
  change _ = _ ≫ g.rect.app x y h.1
  rw [hg]
  exact (A.see_sprout f x y h.1).symm

/-- A unary shift extends to the whole block. -/
theorem exists_extend
    (ext : Function.Surjective
      (Sat.rect (F := Γ Z) (G := Γ Z) (d := (unary (S := S) i d).pole))) :
    ∃ g : Sat (Γ Z) (Γ Z) (unary i d),
      ∀ p q (a : p + d ≤ q),
      ∀ h,
        μ.map (f.app p q a) (𝟙 _) ≫ (A.app (unary () q) (base r)).hom =
          (A.app (unary () p) (base r)).hom ≫ g.app _ _ h := by
  obtain ⟨g,hg⟩ := ext (A.spread f)
  refine ⟨g, fun p q a h => ?_⟩
  have e (p : P) : joinMap (S := S) r (spot i) (rest i) (unary () p) (base r) =
      spotMap r i p := by simp [spotMap_apply]
  have b := A.spread_spec f g hg _ _ h (by rw [e]; simp) (by rw [e]; simp)
    p q (base r) (base r) (by rw [e]; simp) (by rw [e]; simp)
    (by rw [e]; simp) (by rw [e]; simp) a le_rfl rfl rfl
  rw [Functor.go_refl, A.see_rfl, A.see_rfl] at b
  exact b

end Unary

section Two

variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable [Mass P ℝ]
variable {X : Sh I (Twist I P S) C} {Y : Sh J (Twist J P S) D}
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V] {Z : Sh K V E}
variable {τ : TMap₂ (Twist I P S) (Twist J P S) V} (A : Stack μ τ X Y Z)
variable {d : Twist I P S} {e : V}
variable {f : Sat X X d} {g : Sat Z Z e}

set_option backward.isDefEq.respectTransparency false in
/-- Test relation across a stack on one pair of rectangles. -/
lemma right_rel_of_tests {x x' : Twist I P S} {y y' : Twist J P S}
    (t : x.Tests d) (eq : x + d = x') (u : y.Tests 0)
    (a : Concentrated X x) (b : Concentrated X x')
    (tx : SingleTest (Γ X ⋙ μ.right ((Γ Y).obj y')) (Γ X ⋙ μ.right ((Γ Y).obj y')))
    (ty : SingleTest (Γ Y ⋙ μ.left ((Γ X).obj x)) (Γ Y ⋙ μ.left ((Γ X).obj x')))
    (fee : ∀ y, Txn.Fee (τ.right y) (τ.right y) d e)
    (comm : μ.map (f.Γ.app x x' eq.le) (𝟙 _) ≫ (A.app x' y).hom =
      (A.app x y).hom ≫ g.Γ.app _ _ (fee y eq.le))
    (c : Concentrated Y y') :
    (A.right c).Rel (A.right c) f g := by
  subst x'
  apply tx.rel t (fee _)
  exact ty.natural u (A.left a) (A.left b) (μ.toFunctor.map (f.Γ.app x _ le_rfl))
    g (fun y => fee y le_rfl) comm y'

omit [Mass P ℝ]

set_option backward.isDefEq.respectTransparency false in
/-- Shifts related to two distinct stacked factors commute at a
sufficiently wide rectangle. -/
lemma agree_comp {d' : Twist J P S} {e' : V}
    {f' : Sat Y Y d'} {g' : Sat Z Z e'}
    {x : Twist I P S} {y : Twist J P S}
    (p : τ.lin₁ d = e) (q : τ.lin₂ d' = e')
    (ax : Concentrated X x) (bx : Concentrated X (x + d))
    (ay : Concentrated Y y) (by' : Concentrated Y (y + d'))
    (h : ∀ {y} (hy : Concentrated Y y), (A.right hy).Rel (A.right hy) f g)
    (k : ∀ {x} (hx : Concentrated X x), (A.left hx).Rel (A.left hx) f' g') :
    (g.comp g').Γ.AgreeAt ((g'.comp g).relax (add_comm ..).le).Γ (τ x y) := by
  subst e e'
  have eq : τ (x+d) (y+d') = τ x y + (τ.lin₁ d + τ.lin₂ d') := by
    rw [τ.add₂, τ.add₁, add_assoc]
  apply (Sat.agreeAt_iff eq.ge eq.le).mpr
  rw [Sat.Γ_comp, Sat.Γ_relax, Sat.Γ_comp, Sat.relax_app,
    Sat.comp_app _ _ ((τ.add₁ x d y).ge) ((τ.add₂ (x+d) y d').ge),
    Sat.comp_app _ _ ((τ.add₂ x y d').ge) ((τ.add₁ x d (y+d')).ge),
    ← cancel_epi (A.app x y).hom]
  have l₁ := (h ay).comm x (x+d) le_rfl
  have l₂ := (h by').comm x (x+d) le_rfl
  have r₁ := (k ax).comm y (y+d') le_rfl
  have r₂ := (k bx).comm y (y+d') le_rfl
  simp only [left_app, right_app,
    TMap₂.left_apply, TMap₂.right_apply] at l₁ l₂ r₁ r₂
  rw [← Category.assoc, ← l₁, Category.assoc, ← r₂]
  conv_rhs => rw [← Category.assoc, ← r₁, Category.assoc, ← l₂]
  simp [BiAdd.comp_map_assoc]

end Two
end BSD.P2.Stack

namespace BSD.P2.Twist

variable {P S : Type*} {I : Type}
variable [AddCommGroup P] [Lattice P] [Mass P ℝ]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]

lemma Tests.base {r : P} (hr : 0 < mass r) : (@Twist.base I P S _ _ _ r).Tests 0 := by
  constructor <;> simp [hr]

lemma Tests.spot {r p d : P} (hr : 0 < mass r) (i : I)
    (h : mass d < mass p) :
    (spotMap (S := S) r i p).Tests (unary i d) := by
  refine ⟨by simp, by simp, fun j => ?_⟩
  by_cases e : j = i <;> simp [e,h,hr]

lemma Tests.pair {r p q d e : P} (hr : 0 < mass r) {i j : I} (ne : i ≠ j)
    (h : mass d < mass p) (k : mass e < mass q) :
    (joinMap (S := S) r (AxBlock.spot i) (AxBlock.spot j) (unary () p) (unary () q)).Tests
      (unary i d + unary j e) := by
  rw [joinMap_apply, ← spotMap_apply, ← spotMap_apply]
  refine ⟨by simp, by simp, fun l => ?_⟩
  by_cases a : l = i
  · simpa [a,boxplus,ne] using h
  by_cases b : l = j
  · simpa [b,boxplus,ne.symm] using k
  simpa [boxplus,a,b] using hr

end BSD.P2.Twist

end OAI.NumberTheory.BirchSwinnertonDyer
