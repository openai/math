module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filament

/-!
# Kernel of the completion

Take the unavailable intersection and union of positive tails after
realization. Both are available in Ind-Pro. On the intersection,
complements of positive-delay endomorphisms act by isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Depth.Roll
open P4 SharedCat

variable {C D : Type*} [Category* C] [Preadditive C] [RankCat C]
    [Category* D] [Abelian D]
    {T : TameSys C} [T.Law] [T.RankComplete]
    (J : Roll T ⥤ D)

abbrev silk (X : Roll T) : Filament D where
  V := J.obj X
  trim k := J.map (trim X k)
  high h := by rw [← J.map_comp, trim_trim _ h]

variable {X Y : Roll T}

omit [Abelian D] in
lemma carries (f : X ⟶ Y) {k l} (h : f.mat.Allows k l) :
    (silk J X).carries (silk J Y) (J.map f) k l := by
  change J.map _ ≫ J.map _ ≫ J.map _ = J.map _ ≫ J.map _
  rw [← J.map_comp, ← J.map_comp, ← J.map_comp, restricts h]

section
variable {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {G : A → B}
    (i : ∀ a, G a ⟶ F.obj a) [mi : ∀ a, Mono (i a)]
    (h : ∀ ⦃a b⦄ (f : a ⟶ b), ∃ g, g ≫ i b = i a ≫ F.map f)

def part : A ⥤ B where
  obj := G
  map f := (h f).choose
  map_id a := by rw [← cancel_mono (i a), (h _).choose_spec]; simp
  map_comp {a b c} f g := by
    rw [← cancel_mono (i c), (h _).choose_spec, Category.assoc, (h _).choose_spec,
      ← Category.assoc _ (i b), (h _).choose_spec, Category.assoc, F.map_comp]

private lemma part_sq {a b} (f : a ⟶ b) :
    (part i h).map f ≫ i b = i a ≫ F.map f := (h f).choose_spec

private lemma part_add [Preadditive A] [Preadditive B] [F.Additive] :
    (part i h).Additive := by
  constructor
  intro a b f g
  erw [← cancel_mono (i b), Preadditive.add_comp, part_sq, part_sq, part_sq, F.map_add,
    Preadditive.comp_add]

end

local instance (X : Roll T) : Mono (Y := (J ⋙ IP.const).obj X) (silk J X).see :=
  inferInstanceAs (Mono (silk J X).see)

local instance (X : Roll T) : Mono (Y := (J ⋙ IP.const).obj X) (silk J X).dim :=
  inferInstanceAs (Mono (silk J X).dim)

def S : Roll T ⥤ IP D :=
  part (F := J ⋙ IP.const) (fun X => (silk J X).see)
    (fun X Y f => (silk J X).s_map (silk J Y) (J.map f)
      (fun k => (f.good.literal.fwd k).imp (fun _ => carries J f)))

def K : Roll T ⥤ IP D :=
  part (F := J ⋙ IP.const) (fun X => (silk J X).dim)
    (fun X Y f => (silk J X).k_map (silk J Y) (J.map f)
      (fun l => (f.good.literal.bwd l).imp (fun _ => carries J f)))

@[reassoc]
lemma S_map (f : X ⟶ Y) :
    (S J).map f ≫ (silk J Y).see = (silk J X).see ≫ IP.const.map (J.map f) := by
  unfold S
  exact part_sq _ _ f

@[reassoc]
lemma K_map (f : X ⟶ Y) :
    (K J).map f ≫ (silk J Y).dim = (silk J X).dim ≫ IP.const.map (J.map f) := by
  unfold K
  exact part_sq _ _ f

instance [J.Additive] : (S J).Additive := by unfold S; apply part_add

instance [J.Additive] : (K J).Additive := by unfold K; apply part_add

def see : S J ⟶ J ⋙ IP.const where
  app X := (silk J X).see
  naturality _ _ f := S_map J f

lemma fade_nat (f : X ⟶ Y) :
    (K J).map f ≫ (silk J Y).fade = (silk J X).fade ≫ (S J).map f := by
  erw [← cancel_mono (silk J Y).see, Category.assoc, Category.assoc (silk J X).fade, Filament.fade_see,
    K_map, S_map, Filament.fade_see_assoc]

def fade : K J ⟶ S J where
  app X := (silk J X).fade
  naturality _ _ f := fade_nat J f

lemma K_trim (X : Roll T) (k : ℤ) :
    (K J).map (trim X k) = 𝟙 _ := by
  erw [← cancel_mono (silk J X).dim, K_map, Category.id_comp]
  exact (silk J X).dim_trim k

lemma K_delayed [J.Additive] {a : ℝ} (ha : 0 < a)
    (f : X ⟶ X) (h : Del a f) :
    IsIso ((K J).map (𝟙 X - f)) :=
  delayed (K J) (K_trim J) ha f h

end BSD.Depth.Roll

end OAI.NumberTheory.BirchSwinnertonDyer
