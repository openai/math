module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.FiberProper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chern
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Biproduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sections

/-!
# Coefficient of the hyperplane class
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Box

variable {p : Nat.Primes} {X Y : Land}

namespace Ambi

open Function

section Class

/-- Hyperplane class via a ruler coordinate. -/
def light (v : X.Inv p) (x : X ⟶ ruler) : U p X ⟶ Tate v 1 :=
  cOne v (x.pic ruler.horizon)

theorem deg_light (v : X.Inv p) (x : X ⟶ ruler) :
    Deg 2 (light v x) := deg_cOne ..

theorem pb_light (f : X ⟶ Y) (v : Y.Inv p) (x : Y ⟶ ruler) :
    pb f (light v x) = light (v.pull f) (f ≫ x) := by
  simp [light, pb_cOne]

variable {A B : Box X}

def openUnit (a : Primary p A) : A ⟶ U p X ⊙[p] A :=
  have := isIso_leftUnitor a
  inv (leftUnitor p A)

instance (a : Primary p A) : IsIso (openUnit a) := by
  unfold openUnit
  infer_instance

theorem deg_openUnit (a : Primary p A) : Deg 0 (openUnit a) :=
  have := isIso_leftUnitor a
  deg_leftUnitor.inv₀

@[reassoc] theorem open_natural (a : Primary p A) (b : Primary p B) (u : A ⟶ B) :
    openUnit a ≫ U p X ◁[p] u = u ≫ openUnit b := by
  have := isIso_leftUnitor a
  have := isIso_leftUnitor b
  rw [← cancel_mono (leftUnitor p B)]
  simp [openUnit, leftUnitor_natural]

theorem pb_openUnit (f : Y ⟶ X) (a : Primary p A) :
    pb f (openUnit a) = openUnit (a.pull f) := by
  simp [openUnit]

@[reassoc] theorem exchange_two {C D : Box X} {g : C ⟶ D}
    (hg : Deg 2 g) (u : A ⟶ B) :
    g ▷[p] A ≫ D ◁[p] u = C ◁[p] u ≫ g ▷[p] B := by
  exact exchange_par_left hg u

/-- Action of the hyperplane class on a primary complex. -/
def ray (v : X.Inv p) (x : X ⟶ ruler) (a : Primary p A) :
    A ⟶ twist v 1 A :=
  openUnit a ≫ light v x ▷[p] A

@[reassoc] theorem ray_natural (v : X.Inv p) (x : X ⟶ ruler)
    (a : Primary p A) (b : Primary p B) (u : A ⟶ B) :
    ray v x a ≫ Tate v 1 ◁[p] u = u ≫ ray v x b := by
  rw [ray, ray, Category.assoc, exchange_two (deg_light ..), open_natural_assoc a b]

theorem pb_ray (f : Y ⟶ X) (v : X.Inv p) (x : X ⟶ ruler) (a : Primary p A) :
    pb f (ray v x a) = ray (v.pull f) (f ≫ x) (a.pull f) := by
  rw [ray, pb_comp, pb_openUnit, pb_whiskerRight, pb_light]
  rfl

end Class

section Sum

variable {A B C : Box Y} {i : A ⟶ C} {j : B ⟶ C} {r : C ⟶ A} {s : C ⟶ B}

private theorem sum_pull (f : X ⟶ Y) (S : Biproduct i j r s) :
    Biproduct (pb f i) (pb f j) (pb f r) (pb f s) where
  ap := by rw [← pb_comp, S.ap, pb_id]
  bq := by rw [← pb_comp, S.bq, pb_id]
  aq := by rw [← pb_comp, S.aq, map_zero]
  bp := by rw [← pb_comp, S.bp, map_zero]
  total := by rw [← pb_comp, ← pb_comp, ← map_add, S.total, pb_id]

private theorem sum_tensor (p : Nat.Primes) (T : Box Y) (S : Biproduct i j r s) :
    Biproduct (i ▷[p] T) (j ▷[p] T) (r ▷[p] T) (s ▷[p] T) where
  ap := by rw [← whiskerRight_comp, S.ap, whiskerRight_id]
  bq := by rw [← whiskerRight_comp, S.bq, whiskerRight_id]
  aq := by rw [← whiskerRight_comp, S.aq, map_zero]
  bp := by rw [← whiskerRight_comp, S.bp, map_zero]
  total := by rw [← whiskerRight_comp, ← whiskerRight_comp, ← map_add, S.total, whiskerRight_id]

/-- Given a pairing from a biproduct, a bijectivity condition in terms of
the two factors. -/
private theorem sum_bij (S : Biproduct i j r s) {f : X ⟶ Y} {D : Box X}
    {e : pull f C ⟶ D} {u : pull f A ⟶ D} {w : pull f B ⟶ D}
    (l : pb f i ≫ e = u) (h : pb f j ≫ e = w) (T : Box Y) :
    Bijective (fun t : T ⟶ C => pb f t ≫ e) ↔
      Bijective (fun t : (T ⟶ A) × (T ⟶ B) =>
        pb f t.1 ≫ u + pb f t.2 ≫ w) := by
  rw [← Bijective.of_comp_iff _ (S.bij_post T), ← l, ← h]
  apply iff_of_eq
  congr 1
  ext t
  dsimp only [Function.comp_apply]
  rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
    ← pb_comp, ← pb_comp, ← map_add, S.into]

private theorem with_id {f : X ⟶ Y} {T : Box Y} (u : pull f A ⟶ pull f B) :
    (fun t : (T ⟶ A) × (T ⟶ B) => pb f t.1 ≫ u + pb f t.2 ≫ 𝟙 (pull f B)) =
      fun t => pb f t.1 ≫ u + pb f t.2 := by simp

end Sum

private theorem reindex_Tate {f g : X ⟶ Y} (e : f = g) (v : Y.Inv p) :
    reindex e (Tate v 1) = 𝟙 (Tate (v.pull f) 1) := by subst g; rfl

private theorem reindex_U {f g : X ⟶ Y} (e : f = g) (p : Nat.Primes) :
    reindex e (U p Y) = 𝟙 (U p X) := by subst g; rfl

variable {f : X ⟶ Y} {x : X ⟶ ruler} (v : Y.Inv p)

include v in
private theorem PBC_ruler (hf : IsRuler f x) : PBC p f :=
  fun _ a _ _ _ _ _ sq => bc_isP v ⟨x,hf⟩ sq a

private theorem light_cart (hf : IsRuler f x)
    {C : Box Y} {i : U p Y ⟶ C} {j : Tate v 1 ⟶ C} {r : C ⟶ U p Y}
    {s : C ⟶ Tate v 1} (S : Biproduct i j r s)
    {e : pull f C ⟶ Tate (v.pull f) 1} (de : Deg 0 e)
    (l : pb f i ≫ e = light (v.pull f) x)
    (h : pb f j ≫ e = 𝟙 (Tate (v.pull f) 1)) :
    Cart f e := by
  apply (PBC_ruler v hf).cart hf.ft (primary_Tate _ _) de
  intro t W a b sq
  let g := t.asArrow
  have l' : pb b (pb g i) ≫ shiftCart sq.w e = light ((v.pull g).pull b) (a ≫ x) := by
    erw [← shiftCart_pb, l, shiftCart_apply, pb_light, reindex_U, Category.id_comp]
  have h' : pb b (pb g j) ≫ shiftCart sq.w e = 𝟙 (pull b (pull g (Tate v 1))) := by
    erw [← shiftCart_pb, h, shiftCart_apply, pb_id, reindex_Tate, Category.comp_id]
    rfl
  rw [ac_cart_iff (de.shiftCart sq.w), sum_bij (sum_pull g S) l' h', with_id]
  exact cOne_ruler (v.pull g) (hf.bc sq)

variable {A B : Box Y}

/-- Unique expression in terms of a pullback followed by the
hyperplane class action, and a bare pullback. -/
theorem orientation (hf : IsRuler f x) (b : Primary p B) :
    Bijective (fun t : (A ⟶ B) × (A ⟶ twist v 1 B) =>
      pb f t.1 ≫ ray (v.pull f) x (b.pull f) + pb f t.2) := by
  obtain ⟨C,i,j,r,s,S,_,_,dr,ds⟩ := exists_biproduct (U p Y) (Tate v 1) 2 0
  let u := light (v.pull f) x
  let d := 𝟙 (pull f (Tate v 1))
  let e := pb f r ≫ u + pb f s ≫ d
  have l : pb f i ≫ e = u := (sum_pull f S).descL u d
  have h : pb f j ≫ e = d := (sum_pull f S).descR u d
  have he : Cart f e := light_cart v hf S
    (((dr.pb f).comp (deg_light ..)).add ((ds.pb f).comp (deg_id _))) l h
  have t := (he.project_right hf.ft (PBC_ruler v hf) B).bij A
  let z := 𝟙 (twist v 1 B)
  have l' : pb f (openUnit b ≫ i ▷[p] B) ≫ (e ▷[p] pull f B) =
      ray (v.pull f) x (b.pull f) := by
    erw [pb_comp, pb_openUnit, pb_whiskerRight, Category.assoc, ← whiskerRight_comp, l]
    rfl
  have h' : pb f (z ≫ j ▷[p] B) ≫ (e ▷[p] pull f B) =
      𝟙 (pull f (twist v 1 B)) := by
    unfold z
    erw [Category.id_comp, pb_whiskerRight, ← whiskerRight_comp, h]
    exact whiskerRight_id ..
  rw [sum_bij ((sum_tensor p B S).base (openUnit b) z) l' h', with_id] at t
  exact t

/-- `β` is the coefficient of the hyperplane class in `g`. -/
def Slope (v : Y.Inv p) (f : X ⟶ Y) (x : X ⟶ ruler) (b : Primary p B)
    (g : pull f A ⟶ pull f (twist v 1 B)) (β : A ⟶ B) : Prop :=
  ∃ t : A ⟶ twist v 1 B, g = pb f β ≫ ray (v.pull f) x (b.pull f) + pb f t

theorem exists_slope (hf : IsRuler f x) (b : Primary p B)
    (g : pull f A ⟶ pull f (twist v 1 B)) :
    ∃ β, Slope v f x b g β :=
  let ⟨(_, _), ht⟩ := (orientation v hf b).surjective g
  ⟨_, _, ht.symm⟩

namespace Slope

variable {v} {b : Primary p B}
variable {g g' : pull f A ⟶ pull f (twist v 1 B)} {β β' : A ⟶ B}

theorem unique (h : Slope v f x b g β) (hf : IsRuler f x)
    (k : Slope v f x b g β') : β = β' := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨t',ht'⟩ := k
  have : (β,t) = (β',t') :=
    (orientation v hf b).injective (ht.symm.trans ht')
  exact (Prod.mk.inj this).1

theorem ray_add (t : B ⟶ twist v 1 B) :
    Slope v f x b (ray (v.pull f) x (b.pull f) + pb f t) (𝟙 B) :=
  ⟨t, by rw [pb_id, Category.id_comp]⟩

theorem diff (h : Slope v f x b g β) (k : Slope v f x b g' β) :
    ∃ t, g - g' = pb f t := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨t',rfl⟩ := k
  exact ⟨t-t', by rw [map_sub, add_sub_add_left_eq_sub]⟩

theorem bare (t : A ⟶ twist v 1 B) :
    Slope v f x b (pb f t) 0 :=
  ⟨t, by erw [map_zero, Limits.zero_comp, zero_add]⟩

variable {C : Box Y}

theorem pre (h : Slope v f x b g β) (z : C ⟶ A) :
    Slope v f x b (pb f z ≫ g) (z ≫ β) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨z ≫ t, by rw [Preadditive.comp_add, pb_comp, pb_comp, Category.assoc]⟩

theorem post (h : Slope v f x b g β) (c : Primary p C) (z : B ⟶ C) :
    Slope v f x c (g ≫ pb f (Tate v 1 ◁[p] z)) (β ≫ z) := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨t ≫ Tate v 1 ◁[p] z, ?_⟩
  erw [Preadditive.add_comp, pb_comp, pb_comp, Category.assoc, pb_whiskerLeft,
    ray_natural _ x (b.pull f) (c.pull f), Category.assoc]

end Slope

theorem reindex_twist {f g : X ⟶ Y} (e : f = g) (B : Box Y) :
    reindex e (twist v 1 B) = Tate (v.pull f) 1 ◁[p] reindex e B := by subst g; simp; rfl

/-- Stability of the coefficient under base change,
formulated for a composite to make reindexing convenient. -/
theorem Slope.shift {V W : Land} {i : W ⟶ X} {q : W ⟶ V} {j : V ⟶ Y}
    {v} {b : Primary p B} {D : Box X}
    {e : pull f A ⟶ D} {η : D ⟶ pull f (twist v 1 B)} {β : A ⟶ B}
    (h : Slope v f x b (e ≫ η) β)
    (w : i ≫ f = q ≫ j) :
    Slope (v.pull j) q (i ≫ x) (b.pull j)
      (shiftCart w e ≫ shiftCocart w η) (pb j β) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨pb j t, ?_⟩
  rw [shiftCocart_apply, ← Category.assoc, ← shiftCart_comp, ht, map_add, shiftCart_pb,
    Preadditive.add_comp, Category.assoc]
  congr 1
  · congr 1
    erw [shiftCart_apply, pb_ray, reindex_twist v w, Category.assoc,
      ray_natural _ _ _ ((b.pull j).pull q), ← Category.assoc,
      reindex_trans, reindex_refl, Category.id_comp]
  · erw [shiftCart_apply, pb_pb, pb_pb q j t, Category.assoc, pb_reindex_comm w,
      ← Category.assoc, reindex_trans, reindex_refl, Category.id_comp]

end Ambi
end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
