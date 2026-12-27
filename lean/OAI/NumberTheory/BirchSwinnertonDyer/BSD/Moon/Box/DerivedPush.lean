module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Right

/-!
# Derived pushforward

Derived right adjoint `R` chosen by the cartesian universal property
(`cartR`). Compatibility by cartesian composition. The adjunction
is on all derived maps; it also gives degree-preserving bijections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y Z : Land} {A C : Box X} {B B' B'' : Box Y} {i j k : ℤ}

structure RightChoice (f : Y ⟶ X) (B : Box Y) where
  obj : Box X
  ev : pull f obj ⟶ B
  cart : Cart f ev

opaque rightChoice (f : Y ⟶ X) (B : Box Y) : RightChoice f B :=
  Classical.choice (by
    obtain ⟨A, e, h⟩ := exists_cart f B
    exact ⟨A, e, h⟩)

/-- Derived pushforward. -/
def R (f : Y ⟶ X) (B : Box Y) : Box X := (rightChoice f B).obj

/-- The universal map. -/
def rev (f : Y ⟶ X) (B : Box Y) : pull f (R f B) ⟶ B := (rightChoice f B).ev

theorem cartR (f : Y ⟶ X) (B : Box Y) : Cart f (rev f B) :=
  (rightChoice f B).cart

@[simp] theorem deg_rev (f : Y ⟶ X) (B : Box Y) : Deg 0 (rev f B) :=
  (cartR f B).deg

/-- Derived adjunction bijection. -/
def adj (f : Y ⟶ X) : (pull f A ⟶ B) ≃+ (A ⟶ R f B) :=
  (cartR f B).equiv

variable {f : Y ⟶ X} {u : pull f A ⟶ B}

theorem cartR_lift (u : pull f A ⟶ B) : (cartR f B).lift u = adj f u := rfl

@[simp] theorem adj_symm_apply (v : A ⟶ R f B) :
    (adj f).symm v = pb f v ≫ rev f B := rfl

@[reassoc (attr := simp)] theorem adj_fac (f : Y ⟶ X) (u : pull f A ⟶ B) :
    pb f (adj f u) ≫ rev f B = u :=
  (cartR f B).lift_fac _

@[simp] theorem adj_pb_rev (v : A ⟶ R f B) : adj f (pb f v ≫ rev f B) = v :=
  (cartR f B).lift_pb _

@[simp] theorem adj_rev (f : Y ⟶ X) (B : Box Y) :
    adj f (rev f B) = 𝟙 _ :=
  (cartR f B).lift_self

theorem adj_eq_iff {v : A ⟶ R f B} :
    adj f u = v ↔ u = pb f v ≫ rev f B :=
  (cartR f B).lift_eq_iff

theorem eq_adj_iff {v : A ⟶ R f B} :
    v = adj f u ↔ pb f v ≫ rev f B = u :=
  (cartR f B).eq_lift_iff

theorem Deg.adj (du : Deg i u) : Deg i (adj f u) :=
  (cartR f B).deg_lift₀ du

@[simp] theorem deg_adj : Deg i (adj f u) ↔ Deg i u := by
  refine ⟨fun h => ?_, Deg.adj⟩
  simpa using (h.pb f).compR (deg_rev f B)

@[simp] theorem part_adj (k) (u : pull f A ⟶ B) :
    part k (adj f u) = adj f (part k u) :=
  (cartR f B).part_lift₀ ..

@[simp] theorem odd_adj (u : pull f A ⟶ B) :
    odd (adj f u) = adj f (odd u) :=
  (cartR f B).odd_lift₀ ..

@[simp] theorem par_adj (k) (u : pull f A ⟶ B) :
    par k (adj f u) = adj f (par k u) :=
  (cartR f B).par_lift₀ ..

theorem Cart.isIso_adj (h : Cart f u i) : IsIso (adj f u) :=
  (cartR f B).isIso_lift h

theorem cart_iff_adj (du : Deg i u) : Cart f u i ↔ IsIso (adj f u) :=
  (cartR f B).iff_isIso_lift du

@[reassoc] theorem adj_naturality_left (f : Y ⟶ X) (a : C ⟶ A) (u : pull f A ⟶ B) :
    adj f (pb f a ≫ u) = a ≫ adj f u :=
  (cartR f B).lift_natural ..

/-! ## Functoriality -/

def rm (f : Y ⟶ X) : (B ⟶ B') →+ (R f B ⟶ R f B') :=
  (adj f).toAddMonoidHom.comp (pre (rev f B))

@[simp] theorem adj_rev_comp (f : Y ⟶ X) (b : B ⟶ B') :
    adj f (rev f B ≫ b) = rm f b := rfl

@[reassoc (attr := simp)] theorem rev_nat (f : Y ⟶ X) (b : B ⟶ B') :
    pb f (rm f b) ≫ rev f B' = rev f B ≫ b :=
  adj_fac ..

theorem rm_eq_iff {b : B ⟶ B'} {v : R f B ⟶ R f B'} :
    rm f b = v ↔ rev f B ≫ b = pb f v ≫ rev f B' :=
  adj_eq_iff

@[reassoc] theorem adj_naturality_right (f : Y ⟶ X) (u : pull f A ⟶ B) (b : B ⟶ B') :
    adj f (u ≫ b) = adj f u ≫ rm f b := by rw [adj_eq_iff]; simp

theorem adj_square {u' : pull f C ⟶ B'} {a : C ⟶ A} {b : B' ⟶ B} :
    a ≫ adj f u = adj f u' ≫ rm f b ↔ pb f a ≫ u = u' ≫ b := by
  rw [← adj_naturality_left, ← adj_naturality_right, (adj f).injective.eq_iff]

@[simp] theorem rm_id (f : Y ⟶ X) (B : Box Y) : rm f (𝟙 B) = 𝟙 _ := by
  rw [rm_eq_iff]; simp

@[reassoc, simp] theorem rm_comp (f : Y ⟶ X) (b : B ⟶ B') (b' : B' ⟶ B'') :
    rm f (b ≫ b') = rm f b ≫ rm f b' := by rw [rm_eq_iff]; simp

@[simp] theorem rm_eqToHom (f : Y ⟶ X) (e : B = B') :
    rm f (eqToHom e) = eqToHom (congrArg (R f) e) := by
  subst e; exact rm_id ..

instance (f : Y ⟶ X) (b : B ⟶ B') [IsIso b] : IsIso (rm f b) :=
  ⟨rm f (inv b), by rw [← rm_comp]; simp, by rw [← rm_comp]; simp⟩

@[simp] theorem rm_inv (f : Y ⟶ X) (b : B ⟶ B') [IsIso b] :
    rm f (inv b) = inv (rm f b) := by
  rw [← cancel_epi (rm f b), ← rm_comp]; simp

theorem Deg.rm {b : B ⟶ B'} (db : Deg i b) (f : Y ⟶ X) : Deg i (rm f b) :=
  ((deg_rev f B).compL db).adj

@[simp] theorem part_rm (k) (f : Y ⟶ X) (b : B ⟶ B') :
    part k (rm f b) = rm f (part k b) := by
  rw [← adj_rev_comp, part_adj, (deg_rev f B).part_comp₀, adj_rev_comp]

@[simp] theorem par_rm (k) (f : Y ⟶ X) (b : B ⟶ B') :
    par k (rm f b) = rm f (par k b) := by
  rw [← adj_rev_comp, par_adj, par_comp, (deg_rev f B).par]
  simp

@[simp] theorem odd_rm (f : Y ⟶ X) (b : B ⟶ B') :
    odd (rm f b) = rm f (odd b) :=
  par_rm 1 ..

/-! ## Unit -/

def runit (f : Y ⟶ X) (A : Box X) : A ⟶ R f (pull f A) := adj f (𝟙 _)

@[simp] theorem adj_id (f : Y ⟶ X) (A : Box X) :
    adj f (𝟙 (pull f A)) = runit f A := rfl

@[simp] theorem deg_runit (f : Y ⟶ X) (A : Box X) : Deg 0 (runit f A) :=
  (deg_id _).adj

@[reassoc] theorem adj_unit (u : pull f A ⟶ B) :
    adj f u = runit f A ≫ rm f u := by
  simpa using adj_naturality_right f (𝟙 _) u

@[reassoc] theorem adj_pb (f : Y ⟶ X) (a : C ⟶ A) :
    adj f (pb f a) = a ≫ runit f A := by
  simpa using adj_naturality_left f a (𝟙 _)

@[reassoc] theorem runit_nat (f : Y ⟶ X) (a : C ⟶ A) :
    a ≫ runit f A = runit f C ≫ rm f (pb f a) := by
  rw [← adj_pb, adj_unit]

@[reassoc (attr := simp)] theorem pb_runit_rev (f : Y ⟶ X) (A : Box X) :
    pb f (runit f A) ≫ rev f _ = 𝟙 _ :=
  adj_fac ..

@[reassoc (attr := simp)] theorem runit_rm_rev (f : Y ⟶ X) (B : Box Y) :
    runit f (R f B) ≫ rm f (rev f B) = 𝟙 _ := by
  rw [← adj_unit, adj_rev]

instance (f : Y ⟶ X) [IsIso f] (B : Box Y) : IsIso (rev f B) :=
  (cartR f B).isIso

instance (f : Y ⟶ X) [IsIso f] (A : Box X) : IsIso (runit f A) :=
  (cart_id f A).isIso_adj

/-! ## Identification of the composite -/

def rcomp (g : Z ⟶ Y) (f : Y ⟶ X) (E : Box Z) :
    R f (R g E) ⟶ R (g ≫ f) E :=
  adj (g ≫ f) (pb g (rev f _) ≫ rev g E)

instance (g : Z ⟶ Y) (f : Y ⟶ X) (E : Box Z) : IsIso (rcomp g f E) :=
  ((cartR f _).comp (cartR g E)).isIso_adj

@[simp] theorem deg_rcomp (g : Z ⟶ Y) (f : Y ⟶ X) (E : Box Z) :
    Deg 0 (rcomp g f E) :=
  ((cartR f _).comp (cartR g E)).deg.adj

@[reassoc] theorem rcomp_rev (g : Z ⟶ Y) (f : Y ⟶ X) (E : Box Z) :
    pb (g ≫ f) (rcomp g f E) ≫ rev (g ≫ f) E = pb g (rev f _) ≫ rev g E :=
  adj_fac ..

@[reassoc] theorem adj_comp (g : Z ⟶ Y) (f : Y ⟶ X) {E : Box Z}
    (u : pull (g ≫ f) A ⟶ E) :
    adj (g ≫ f) u = adj f (adj g u) ≫ rcomp g f E := by
  rw [adj_eq_iff, pb_comp, Category.assoc, rcomp_rev, comp_pb,
      ← Category.assoc, ← pb_comp, adj_fac, adj_fac]

@[reassoc] theorem rcomp_nat (g : Z ⟶ Y) (f : Y ⟶ X) {E E' : Box Z} (u : E ⟶ E') :
    rm f (rm g u) ≫ rcomp g f E' = rcomp g f E ≫ rm (g ≫ f) u := by
  apply (cartR _ _).ext
  rw [pb_comp, Category.assoc, rcomp_rev, comp_pb, ← Category.assoc,
    ← pb_comp, rev_nat]
  rw [pb_comp (g ≫ f), Category.assoc, rev_nat, rcomp_rev_assoc]
  simp

/-! ## Change of base-arrow by equality -/

@[instance_reducible]
def req {f f' : Y ⟶ X} (h : f=f') (B : Box Y) : R f B ⟶ R f' B :=
  eqToHom (congrArg (fun g => R g B) h)

variable {f' f'' : Y ⟶ X}

@[simp] theorem req_refl (f : Y ⟶ X) (B : Box Y) :
    req (rfl : f=f) B = 𝟙 _ := rfl

instance (h : f=f') (B : Box Y) : IsIso (req h B) := by
  subst h; rw [req_refl]; infer_instance

@[simp] theorem deg_req (h : f=f') (B : Box Y) : Deg 0 (req h B) :=
  deg_eqToHom _

@[simp] theorem inv_req (h : f=f') (B : Box Y) :
    inv (req h B) = req h.symm B := by
  subst h; simp

@[reassoc (attr := simp)] theorem req_trans (h : f=f') (j : f'=f'') (B : Box Y) :
    req h B ≫ req j B = req (h.trans j) B := by
  subst h; subst j; simp

@[reassoc] theorem req_nat (h : f=f') (b : B ⟶ B') :
    rm f b ≫ req h B' = req h B ≫ rm f' b := by
  subst h; simp

@[reassoc] theorem req_rev (h : f=f') (B : Box Y) :
    pb f' (req h B) ≫ rev f' B = reindex h.symm _ ≫ rev f B := by
  subst h; simp

@[reassoc] theorem adj_req (h : f=f') (u : pull f A ⟶ B) :
    adj f u ≫ req h B = adj f' (reindex h.symm A ≫ u) := by
  subst h; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
