module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MultiArc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiDual

/-!
# Extending from obstructions

Reflect to translate the bijection for operators on sections to the analogous
one for obstructions.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Cross

open P2 Rect Arc Extend Multi

attribute [local instance 2000] Preorder.smallCategory
variable {C : Type*} [Category* C]

section
variable {A B : Type*} [Preorder A] [Preorder B]

private def opp (F : A ⥤ C) : Aᵒᵈ ⥤ Cᵒᵖ where
  obj x := Opposite.op (F.obj (OrderDual.ofDual x))
  map {x y} f := (F.go (show OrderDual.ofDual y ≤ OrderDual.ofDual x from f.le)).op
  map_id _ := by simp
  map_comp _ _ := by rw [← op_comp, F.go_go]

variable {F : A ⥤ C} {G : B ⥤ C} {r : A → B → Prop}

private def swap : Cross F G r ≃ Cross (opp G) (opp F)
    (fun y x => r (OrderDual.ofDual x) (OrderDual.ofDual y)) where
  toFun s :=
    { app := fun _ _ h => (s.app _ _ h).op
      naturality := fun ha hb h k =>
        congrArg Quiver.Hom.op (s.naturality hb ha k h).symm }
  invFun s :=
    { app := fun _ _ h => (s.app _ _ h).unop
      naturality := fun ha hb h k =>
        congrArg Quiver.Hom.unop (s.naturality hb ha k h).symm }
  left_inv _ := rfl
  right_inv _ := rfl

end

section
variable {A : Type*} [Preorder A]
  {F G : A ⥤ C} {r r' : A → A → Prop}

private theorem swap_bijective {i : A → A} (hi : Antitone i) (hi' : Function.Involutive i)
    (hr : ∀ x y, r' x y ↔ r (i y) (i x)) :
    let q : A ⥤ Aᵒᵈ := (show Monotone (OrderDual.toDual ∘ i) from hi).functor
    Function.Bijective fun s : Cross F G r =>
      (swap s).pull q q fun x y => (hr x y).mp := by
  intro q
  have h (x y) (e : q.obj x ≤ q.obj y) : x ≤ y := by
    simpa only [hi' _] using hi (show i y ≤ i x from e)
  refine (pull_bijective q q _ h h ?_).comp swap.bijective
  intro a b e
  refine ⟨i a, i b, (hr _ _).mpr ?_, hi' _, hi' _⟩
  simpa only [hi' _]

end

variable {I : Type*}

@[expose] public section

section
variable {P : Type*} [Preorder P]

/-- All obstructions. -/
def obstructions : (I → P) ⥤ (I → Arc P) :=
  Monotone.functor (f := fun a i => obs (a i)) fun _ _ h i => obsLE (h i)

/-- Restrict an operator on arcs to all-obstructions. -/
def toObstructions {r : I → P → P → Prop} {F G : Net (I → Arc P) C}
    (s : Cross F G (arcAll r)) :
    Cross (obstructions ⋙ F) (obstructions ⋙ G) (allPairs r) :=
  s.pull _ _ fun _ _ h => h

end

end

variable [Finite I] [Preadditive C]
  {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
  {F G : Net (I → Arc P) C} {o o' : I → W}

omit [IsOrderedAddMonoid W] [Flexible P] in
private theorem arc_rev_iff (r : P → P → Prop) (x y : Arc P) :
    Arc.Rel (fun a b => r (0 - b) (0 - a)) x y ↔ Arc.Rel r (rev 0 y) (rev 0 x) := by
  cases x <;> cases y <;> try rfl
  exact and_comm

public theorem toObstructions_bijective (f : ArcLaw o F) (g : ArcLaw o' G)
    {r : I → P → P → Prop} (hr : ∀ i, Abundant fun a b => r i (0 - b) (0 - a)) :
    Function.Bijective (toObstructions (F := F) (G := G) (r := r)) := by
  let r' i a b := r i (0 - b) (0 - a)
  have ha (x y) : arcAll r' x y ↔ arcAll r (revAll 0 y) (revAll 0 x) :=
    forall_congr' fun _ => arc_rev_iff _ _ _
  let i (x : I → P) j := 0 - x j
  have hs (x y) : allPairs r' x y ↔ allPairs r (i y) (i x) := Iff.rfl
  have hi : Antitone i := fun _ _ h j => sub_le_sub_left (h j) _
  have hi' : Function.Involutive i := by intro; ext; simp [i]
  rw [← (swap_bijective hi hi' hs).of_comp_iff']
  have bj := toSections_bijective (g.dual (map_zero _)) (f.dual (map_zero _)) hr
  have h := swap_bijective (F := F) (G := G) (revAll_anti 0) (revAll_rev 0) ha
  exact bj.comp h

public section

/-!
In particular the slope relations are abundant, so we can extend
operators across matching from sections or obstructions to arcs.
-/

variable [Module ℝ P] [IsOrderedModule ℝ P]

omit [IsOrderedAddMonoid W] in
theorem abundant_match (J : Slope) (s t : P) : Abundant (J.Match s t) where
  sup {a b c d} h g := by
    rw [Slope.match_iff_sub]
    intro x hx
    rw [← le_inv_smul_iff_of_pos (J.pos_of_mem hx), sub_le_iff_le_add,
      sup_le_iff, ← sub_le_iff_le_add, ← sub_le_iff_le_add,
      le_inv_smul_iff_of_pos (J.pos_of_mem hx), le_inv_smul_iff_of_pos (J.pos_of_mem hx)]
    exact ⟨(h.weaken le_rfl le_sup_left).sub_le hx, (g.weaken le_rfl le_sup_right).sub_le hx⟩
  fresh {x} hx {w} hw := by
    have n := J.hi_pos
    obtain ⟨p,h,m,d⟩ := Flexible.fresh _ (smul_nonneg (inv_nonneg.mpr n.le) hx) _ hw
    refine ⟨p, _, h, smul_nonneg n.le h, m, ?_, fun _ _ g => g.raise h⟩
    have e (a b : P) : J.hi • (a ⊓ b) = J.hi • a ⊓ J.hi • b :=
      (OrderIso.smulRight n).map_inf a b
    rw [← smul_zero J.hi, ← d, e, smul_inv_smul₀ n.ne']

omit [IsOrderedAddMonoid W] in
theorem abundant_match_rev (J : Slope) (s t : P) :
    Abundant fun a b => J.Match s t (0 - b) (0 - a) := by
  have e : (fun a b => J.Match s t (0 - b) (0 - a)) = J⁻¹.Match (-t) (-s) := by
    ext a b
    rw [← Slope.match_reflect_iff, zero_sub, zero_sub, neg_neg, neg_neg]
  rw [e]
  exact abundant_match ..

/-- Matching endpoints of arcs coordinatewise. -/
abbrev arcMatch (J : Slope) (u v : I → P) :=
  arcAll fun i => J.Match (u i) (v i)

abbrev vecMatch (J : Slope) (u v : I → P) :=
  allPairs fun i => J.Match (u i) (v i)

variable {J : Slope} {u v : I → P}
  {F' G' : Net (I → Arc P) C}

theorem match_sec_bijective (f : ArcLaw o F) (g : ArcLaw o' G) :
    Function.Bijective fun c : Cross F G (arcMatch J u v) => c.toSections :=
  toSections_bijective f g fun _ => abundant_match ..

theorem match_obs_bijective (f : ArcLaw o F) (g : ArcLaw o' G) :
    Function.Bijective fun c : Cross F G (arcMatch J u v) => c.toObstructions :=
  toObstructions_bijective f g fun _ => abundant_match_rev ..

theorem comm_of_sections (s : Cross F G (arcMatch J u v))
    (t : Cross F' G' (arcMatch J u v)) (l : F ⟶ F') (m : G ⟶ G')
    (f : ArcLaw o F) (g : ArcLaw o' G')
    (sq : ∀ a b (h : vecMatch J u v a b),
      l.app _ ≫ t.app (sections a) (sections b) h = s.app (sections a) (sections b) h ≫ m.app _) :
    ∀ a b h, l.app _ ≫ t.app a b h = s.app a b h ≫ m.app _ :=
  comm_lift _ _ _ (match_sec_bijective f g).injective s t l m sq

theorem comm_of_obstructions (s : Cross F G (arcMatch J u v))
    (t : Cross F' G' (arcMatch J u v)) (l : F ⟶ F') (m : G ⟶ G')
    (f : ArcLaw o F) (g : ArcLaw o' G')
    (sq : ∀ a b (h : vecMatch J u v a b),
      l.app _ ≫ t.app (obstructions.obj a) (obstructions.obj b) h =
        s.app (obstructions.obj a) (obstructions.obj b) h ≫ m.app _) :
    ∀ a b h, l.app _ ≫ t.app a b h = s.app a b h ≫ m.app _ :=
  comm_lift _ _ _ (match_obs_bijective f g).injective s t l m sq

end

end BSD.P3.Cross

end OAI.NumberTheory.BirchSwinnertonDyer
