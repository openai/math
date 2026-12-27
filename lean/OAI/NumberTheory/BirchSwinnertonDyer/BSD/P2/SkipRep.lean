module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Skip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy

/-!
# Comparisons with representing objects

Relating strict composite operations via `Skip`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory

universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X X' : Obj P} {Y : Obj Q}
variable {x x' : P} {y y' : Q} {z : R}
variable (F : P ⥤ Q) (G : Q ⥤ R) [F.Additive] [G.Additive]

namespace Skip

/-- Skip on representatives. -/
def repSkip (f : F.obj x ⟶ y) : Skip ((reps P).obj x) ((reps Q).obj y) :=
  mk (Obj.change F) ((reps Q).map f)

lemma repSkip_base (f : F.obj x ⟶ y) : (repSkip F f).base = Obj.change F := rfl

lemma repSkip_id (f : x ⟶ x') : repSkip (𝟭 _) f = here ((reps P).map f) := rfl

lemma repSkip_tight (f : F.obj x ⟶ y) [IsIso f] : (repSkip F f).Tight :=
  inferInstanceAs (IsIso ((reps Q).map f))

lemma repSkip_inj {f g : F.obj x ⟶ y} :
    repSkip F f = repSkip F g ↔ f = g :=
  mk_inj.trans (reps Q).map_injective.eq_iff

lemma repSkip_seq (f : F.obj x ⟶ y) (g : G.obj y ⟶ z) :
    repSkip F f ≫ₛ repSkip G g = repSkip (F ⋙ G) (G.map f ≫ g) :=
  (mk_inj (F := Obj.change (F ⋙ G))).mpr ((reps R).map_comp _ _).symm


lemma repSkip_left (f : x' ⟶ x) (g : F.obj x ⟶ y) :
    here ((reps P).map f) ≫ₛ repSkip F g = repSkip F (F.map f ≫ g) :=
  repSkip_seq (𝟭 P) F f g

lemma repSkip_right (f : F.obj x ⟶ y) (g : y ⟶ y') :
    repSkip F f ≫ₛ here ((reps Q).map g) = repSkip F (f ≫ g) :=
  repSkip_seq F (𝟭 Q) f g

lemma repSkip_square (f : F.obj x ⟶ y) (f' : F.obj x' ⟶ y') (a : x ⟶ x') (b : y ⟶ y') :
    here ((reps P).map a) ≫ₛ repSkip F f' = repSkip F f ≫ₛ here ((reps Q).map b)
      ↔ F.map a ≫ f' = f ≫ b := by
  rw [repSkip_left, repSkip_right, repSkip_inj]

lemma repSkip_square_id (a : x ⟶ x') :
    here ((reps P).map a) ≫ₛ repSkip F (𝟙 _) =
      repSkip F (𝟙 _) ≫ₛ here ((reps Q).map (F.map a)) := by
  rw [repSkip_square, Category.comp_id, Category.id_comp]

lemma repSkip_seq_id (g : G.obj (F.obj x) ⟶ z) :
    repSkip F (𝟙 _) ≫ₛ repSkip G g = repSkip (F ⋙ G) g := by
  rw [repSkip_seq, G.map_id]
  exact (repSkip_inj _).mpr (Category.id_comp g)

lemma repSkip_id_seq (f : F.obj x ⟶ y) :
    repSkip F f ≫ₛ repSkip G (𝟙 _) = repSkip (F ⋙ G) (G.map f) := by
  rw [repSkip_seq, Category.comp_id]

end Skip

namespace RepBy
open Skip
variable (r : RepBy X x)

/-- The local skip for the presentation iso. -/
abbrev skip := here r.iso.hom

lemma tight : r.skip.Tight := inferInstanceAs (IsIso r.iso.hom)

lemma skip_post (i : x ≅ x') :
    (r.post i).skip = r.skip ≫ₛ here ((reps P).map i.hom) := rfl

lemma rel_iff_skip {s : RepBy X' x'} {f : X ⟶ X'} {a : x ⟶ x'} :
    r.Rel s f a ↔ here f ≫ₛ s.skip = r.skip ≫ₛ here ((reps P).map a) :=
  here_inj.symm

lemma Rel.skip {r : RepBy X x} {s : RepBy X' x'} {f : X ⟶ X'} {a : x ⟶ x'} (h : r.Rel s f a) :
    here f ≫ₛ s.skip = r.skip ≫ₛ here ((reps P).map a) := (r.rel_iff_skip).mp h


variable (s : RepBy Y y)
lemma skip_iff {f : (Obj.change F).obj X ⟶ Y} {a : F.obj x ⟶ y} :
    (r.change F).Rel s f a ↔
      Skip.mk (Obj.change F) f ≫ₛ s.skip = r.skip ≫ₛ repSkip F a :=
  (mk_inj (F := Obj.change F)).symm

lemma skip_send (f : (Obj.change F).obj X ⟶ Y) :
    Skip.mk (Obj.change F) f ≫ₛ s.skip =
      r.skip ≫ₛ repSkip F ((r.change F).send s f) :=
  (r.skip_iff _ _).mp ((r.change F).rel_send ..)

lemma skip_sendIso (e : (Obj.change F).obj X ≅ Y) :
    Skip.mk (Obj.change F) e.hom ≫ₛ s.skip =
      r.skip ≫ₛ repSkip F (((r.change F).sendIso s e).hom) :=
  r.skip_send _ _ _

lemma push_skip (e : (Obj.change F).obj X ≅ Y) :
    Skip.mk (Obj.change F) e.hom ≫ₛ ((r.change F).pre e.symm).skip =
      r.skip ≫ₛ repSkip F (𝟙 _) :=
  (r.skip_iff _ _).mp (by simp [Rel])


section
variable (a : RepBy ((Obj.change F).obj X) y)

/-- The external skip for a presentation after a change. -/
abbrev ray : Skip X ((reps Q).obj y) := Skip.mk (Obj.change F) a.iso.hom

lemma ray_tight : (a.ray F).Tight := inferInstanceAs (IsIso a.iso.hom)

lemma ray_inj {a b : RepBy ((Obj.change F).obj X) y} :
    a.ray F = b.ray F ↔ a = b := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  apply RepBy.ext
  exact Iso.ext (mk_inj.mp h)

lemma ray_change :
    (r.change F).ray F = r.skip ≫ₛ repSkip F (𝟙 _) :=
  (mk_inj (F := Obj.change F)).mpr (by
    change (r.change F).iso.hom = (r.change F).iso.hom ≫ (reps Q).map (𝟙 (F.obj x))
    rw [(reps Q).map_id, Category.comp_id])

lemma ray_post (e : y ≅ y') :
    (a.post e).ray F = a.ray F ≫ₛ here ((reps Q).map e.hom) := rfl

lemma ray_post_change (e : F.obj x ≅ y) :
    ((r.change F).post e).ray F = r.skip ≫ₛ repSkip F e.hom := by
  rw [ray_post,ray_change,Skip.assoc,repSkip_right,Category.id_comp]

lemma rel_iff_ray {b : RepBy ((Obj.change F).obj X') y'} {f : X ⟶ X'} {g : y ⟶ y'} :
    a.Rel b ((Obj.change F).map f) g ↔
      here f ≫ₛ b.ray F = a.ray F ≫ₛ here ((reps Q).map g) :=
  (mk_inj (F := Obj.change F)).symm

end
end RepBy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
