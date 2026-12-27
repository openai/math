module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Absolute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kar

/-!
# Gear in a scene

We define intertwinement on **short** gears by transport to a long system in the
fast Karoubi envelope. A scene includes such a long system and a short comparison.

Scenes can be transported (see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scene.Simulation`), even though a user need only
supply the transport data on the short systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear

variable {I G : Type} [LinearOrder I] [Group G]
  {p q : Aster I G → Prop} {d : Base I G}
  {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [FDel C]

structure Scene (d : Base I G) (X : Subtype p ⥤ C) where
  dom : Domain d p
  wide : Subtype d.Valid ⥤ FKar C
  placid : Placid wide
  step : Move dom.valid (FKar.of C) X wide

namespace Scene

variable {X : Subtype p ⥤ C} (s : Scene d X)
  {k : ℤ} {A B A' : Sample p} {K L M : CochainComplex C ℤ}
  (a : Gear X A K) (b : Gear X B L) (c : Gear X A' M)

abbrev push := s.step.push a

variable [HasFastSums C]

abbrev tower (k : ℤ) := Gear.tower k s.wide

abbrev up (A : Sample p) := A.relax s.dom.valid


def arrow (f : PMor k K L) : (s.tower k).obj (s.up A) ⟶ (s.tower k).obj (s.up B) :=
  (s.push a).arrow (s.push b) (f.map (FKar.of C))

lemma arrow_inj {f g : PMor k K L} :
    s.arrow a b f = s.arrow a b g ↔ f.classOf = g.classOf := by
  rw [arrow,arrow,Gear.arrow_inj]
  exact ⟨PMor.class_map_injective _, PMor.class_map_eq _⟩

lemma arrow_comp (f : PMor k K L) (g : PMor k L M) :
    s.arrow a c (f.comp g) = s.arrow a b f ≫ s.arrow b c g := by
  rw [arrow, PMor.map_comp, Gear.arrow_comp _ (s.push b)]; rfl

lemma arrow_eq {K' L' : CochainComplex C ℤ} (a' : Gear X A K') (b' : Gear X B L')
    {f : PMor k K L} (f' : PMor k K' L')
    (e : ∀ n, f.f n ≫ (b.align b').hom.f n = (a.align a').hom.f n ≫ f'.f n) :
    s.arrow a b f = s.arrow a' b' f' := by
  apply Gear.arrow_eq_of_eq
  intro n
  erw [Move.push_align, Move.push_align]
  exact congrArg (FKar.of C).map (e n)

abbrev Fits (f : PMor k K L) := Intertwines _ (s.arrow a b f)
abbrev Local (f : PMor k K L) := LocalIntertwines _ (s.arrow a b f)
abbrev Stays (f : PMor k K L) := Persistent _ (s.arrow a b f)
abbrev Split (k : ℤ) (A : Sample p) := Nonempty (Splitting (s.tower k) (s.up A))

lemma local_res [HasFiniteBiproducts C] (u : A ⟶ B) : s.Local a b (PMor.ofHom k (a.res b u)) := by
  rw [Local, arrow, PMor.map_ofHom, ← s.step.push_res]
  exact Gear.local_res ..

section

variable {s a b c}
  {f : PMor k K L} {g g' : PMor k L M}

lemma Fits.comp [IsCodirectedOrder (Sample d.Valid)]
    (hf : s.Fits a b f) (hg : s.Fits b c g) :
    s.Fits a c (f.comp g) := by
  rw [Fits, arrow_comp _ a b]
  exact Intertwines.comp hf hg

lemma Stays.agree (hf : s.Stays a b f) (z : s.Split k B)
    (hg : s.Fits b c g) (hg' : s.Fits b c g') :
    f.classOf ≫ g.classOf = f.classOf ≫ g'.classOf := by
  rw [← PMor.classOf_comp, ← PMor.classOf_comp, ← arrow_inj s a c,
    arrow_comp _ a b, arrow_comp _ a b]
  exact z.some.agree hf hg hg'


lemma Stays.fixed (hf : s.Stays a b f) {g : PMor k L L} (hg : s.Local b b g) :
    f.classOf ≫ g.classOf = f.classOf := by
  rw [← PMor.classOf_comp, ← arrow_inj s a b, arrow_comp _ a b]
  exact Persistent.fixed hf hg

end

end Scene

section Compare

variable {X : Subtype p ⥤ C} (s : Scene d X)
  [HasFastSums C] [HasFiniteBiproducts D]
  {Y : Subtype q ⥤ D} {h : p ≤ q} {F : C ⥤ D} [F.Additive]
  {k : ℤ} {A B : Sample p} {K L : CochainComplex C ℤ}
  {a : Gear X A K} {b : Gear X B L} {f : PMor k K L}

namespace Scene

/-- A move extends to long stars. -/
def Factors (v : Move h F X Y) (le : d.Valid ≤ q) : Prop :=
  ∃ (U : FKar C ⥤ D) (_ : U.Additive) (u : Move le U s.wide Y)
    (η : FKar.of C ⋙ U ⟶ F),
    (s.step.trans u).Compatible v η

end Scene


omit [HasFastSums C] [FDel C] in
lemma Move.Compatible.arrow {F' : C ⥤ D} [F'.Additive]
    {v : Move h F X Y} {v' : Move h F' X Y} {η : F ⟶ F'}
    (hv : v.Compatible v' η) :
    (v.push a).arrow (v.push b) (f.map F) = (v'.push a).arrow (v'.push b) (f.map F') := by
  apply Gear.arrow_eq_of_eq
  intro n
  erw [hv.align, hv.align]
  exact η.naturality (f.f n)


section
variable {E : Type*} [Category* E] [Preadditive E] {r : Aster I G → Prop}
  {h₁ : p ≤ r} {h₂ : r ≤ q} {F₁ : C ⥤ E} {F₂ : E ⥤ D}
  [F₁.Additive] [F₂.Additive] {Z : Subtype r ⥤ E}

omit [HasFastSums C] [FDel C] in
lemma Move.trans_arrow (v : Move h₁ F₁ X Z) (v' : Move h₂ F₂ Z Y) :
    ((v.trans v').push a).arrow ((v.trans v').push b) (f.map (F₁ ⋙ F₂)) =
      (v'.push (v.push a)).arrow (v'.push (v.push b)) ((f.map F₁).map F₂) := by
  rw [trans_push,trans_push,PMor.compFunctor_map]

end

namespace Scene

variable {s} {le : d.Valid ≤ q} {v : Move h F X Y}

lemma Fits.escape (hf : s.Fits a b f) (i : s.Factors v le) :
    (v.push a).Fits (v.push b) (f.map F) := by
  obtain ⟨U,_,u,η,e⟩ := i
  erw [Gear.Fits, ← e.arrow, Move.trans_arrow]
  exact Gear.Fits.map u (a:=s.push a) (b:=s.push b) (f:=f.map _) hf

lemma Local.escape (hf : s.Local a b f) (i : s.Factors v le) :
    (v.push a).Local (v.push b) (f.map F) := by
  obtain ⟨U,_,u,η,e⟩ := i
  erw [Gear.Local, ← e.arrow, Move.trans_arrow]
  exact Gear.Local.map u (a:=s.push a) (b:=s.push b) (f:=f.map _) hf

lemma Stays.escape (hf : s.Stays a b f) (i : s.Factors v le)
    (full : ∀ z, q z → z.face ⊆ B.block → d.Valid z) :
    (v.push a).Stays (v.push b) (f.map F) := by
  obtain ⟨U,_,u,η,e⟩ := i
  erw [Gear.Stays, ← e.arrow, Move.trans_arrow]
  exact Gear.Stays.map u (a:=s.push a) (b:=s.push b) (f:=f.map _) hf full

end Scene
end Compare

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
