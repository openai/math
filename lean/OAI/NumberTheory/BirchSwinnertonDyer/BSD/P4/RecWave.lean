module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Listen
public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation

/-! # Finite readings of the Mer union -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4

open Shore SharedCat

namespace Rec

variable {R : P2.Realization}
variable {C : Type*} [Category* C] [Abelian C]

/-- A stagewise-compatible covector on the implicit Mer union. -/
structure Ear (X : Shore R) (U : Fog R) where
  ear (q : ℝ) (a : Caps) : (fog R).obj (X.Γ q a) ⟶ U
  raise {q r a b} (h : q ≤ r) (e : Below a b) :
    (fog R).map (X.raise h e) ≫ ear r b = ear q a

namespace Ear
variable {X Y : Shore R} {U V W : Fog R}
variable (x : Ear X U) (y : Ear Y V)
variable (J : Fog R ⥤ C) (S : Set Nat.Primes)

omit [Abelian C] in
lemma flash_map {A B : L R} (f : A ⟶ B) :
    (flash J).map f = (mist J).map ((fog R).map f) := rfl

def hear : X.mer J S ⟶ (mist J).obj U :=
  X.merDesc J (fun q {a} _ => (mist J).map (x.ear q a)) (by
    intros
    rw [flash_map, ← Functor.map_comp, x.raise])

@[reassoc] lemma ι_hear (q) {a} (e : Support S a) :
    X.ι J q e ≫ x.hear J S = (mist J).map (x.ear q a) := by
  rw [hear, ι_merDesc]
  intros
  rw [flash_map, ← Functor.map_comp, x.raise]

lemma square (g : U ⟶ V) {f : X ⟶ Y} (h : f.In S)
    (t : ∀ {q r a b} (p : f.Pays q a r b),
      x.ear q a ≫ g = (fog R).map p.sectionMap ≫ y.ear r b) :
    x.hear J S ≫ (mist J).map g = h.merMap J ≫ y.hear J S := by
  apply mer_ext
  intro q a ha
  obtain ⟨r,b,hb,p⟩ := h.pays q ha
  rw [ι_hear_assoc, h.ι_merMap_assoc J p ha hb, ι_hear, flash_map,
    ← Functor.map_comp, ← Functor.map_comp, t p]

lemma compare (g : U ⟶ W) (k : V ⟶ W) {f : X ⟶ Y} (h : f.In S)
    (t : ∀ {q r a b} (p : f.Pays q a r b),
      x.ear q a ≫ g = (fog R).map p.sectionMap ≫ y.ear r b ≫ k) :
    x.hear J S ≫ (mist J).map g =
      h.merMap J ≫ y.hear J S ≫ (mist J).map k := by
  apply mer_ext
  intro q a ha
  obtain ⟨r,b,hb,p⟩ := h.pays q ha
  rw [ι_hear_assoc, h.ι_merMap_assoc J p ha hb, ι_hear_assoc, flash_map,
    ← Functor.map_comp, t p, Functor.map_comp, Functor.map_comp]

lemma post (z : Ear X V) (g : U ⟶ V) (t : ∀ q a, x.ear q a ≫ g = z.ear q a) :
    x.hear J S ≫ (mist J).map g = z.hear J S := by
  apply mer_ext
  intro q a ha
  rw [ι_hear_assoc, ι_hear, ← Functor.map_comp, t]

lemma piece {Z} (z : Ind.yoneda.obj Z ⟶ X.mer J S) :
    ∃ q a, ∃ h : Support S a, ∃ f, f ≫ X.ι J q h = z := by
  obtain ⟨k,f,e⟩ := Ind.stage (colimit.isColimit (X.bulgeDiagram J S)) z
  exact ⟨k.q,k.a,k.support,f,e⟩

lemma hear_split (q) {a} (ha : Support S a) (f) (e : f ≫ x.ear q a = 𝟙 _) :
    ∃ g, g ≫ x.hear J S = 𝟙 _ := by
  refine ⟨(mist J).map f ≫ X.ι J q ha, ?_⟩
  rw [assoc, ι_hear, ← Functor.map_comp, e, (mist J).map_id]

end Ear
end Rec

namespace Rect.Backdrop

open Rec

variable {C : Context} {A : Type*} [Category* A] [Abelian A]
variable (D : Backdrop C)
variable (J : Fog C.R ⥤ A) (S : Set Nat.Primes)
variable (Y : Primary)
variable {s t : Scene} (hs : Here C s.face) (ht : Here C t.face)
variable {I K : Slab}

local notation "φ" => cabinAQ C.R
local notation "μ" => mist J

def radio (I : Slab) :
    Ear (D.road Y hs).toShore ((φ).obj (D.step Y s I)) where
  ear := D.listen Y hs I
  raise := D.raise_listen Y hs I

/-- Physical step reading after realization and Mer union. -/
def wave (I : Slab) :
    (D.road Y hs).mer J S ⟶ (μ).obj ((φ).obj (D.step Y s I)) :=
  (D.radio Y hs I).hear J S

@[reassoc] lemma ι_wave (I q) {a} (e : Support S a) :
    (D.road Y hs).ι J q e ≫ D.wave J S Y hs I =
      (μ).map (D.listen Y hs I q a) :=
  (D.radio Y hs I).ι_hear ..

lemma wave_split (I : Slab) : ∃ g, g ≫ D.wave J S Y hs I = 𝟙 _ := by
  obtain ⟨f,e⟩ := D.listen_split Y hs I 0
  exact (D.radio Y hs I).hear_split J S _ .zero f e

instance (I : Slab) : Epi (D.wave J S Y hs I) := by
  obtain ⟨_,e⟩ := D.wave_split J S Y hs I
  exact epi_of_epi_fac e

@[reassoc] lemma wave_turn (h : Pass s t I K) (k : (D.crossWater Y hs ht h.le).In S) :
    D.wave J S Y hs I ≫ (μ).map ((φ).map (D.turn Y h)) =
      k.merMap J ≫ D.wave J S Y ht K :=
  (D.radio Y hs I).square (D.radio Y ht K) J S _ k (D.listen_turn Y hs ht h)

@[reassoc] lemma wave_thick (st : s ≤ t) (k : (D.crossWater Y hs ht st).In S)
    {P Q} (e : P ≤ Q) (f : Thick Y.height s P) (g : Thick Y.height t Q) :
    D.wave J S Y hs _ ≫ (μ).map ((φ).map (D.showCell Y f ≫ D.act Y e)) =
      k.merMap J ≫ D.wave J S Y ht _ ≫ (μ).map ((φ).map (D.showCell Y g)) :=
  (D.radio Y hs _).compare (D.radio Y ht _) J S _ _ k
    (fun p => D.listen_thick Y hs ht st p e f g)

@[reassoc] lemma wave_narrow (h : I ≤ K) :
    D.wave J S Y hs I ≫ (μ).map ((φ).map (D.turn Y (.self s h))) =
      D.wave J S Y hs K :=
  (D.radio Y hs I).post J S (D.radio Y hs K) _ (D.listen_narrow Y hs h)

lemma wave_sparse [J.Additive] {Z}
    (z : Ind.yoneda.obj Z ⟶ (D.road Y hs).mer J S) :
    ∃ b, ∀ I : Slab, b ≤ I.lo → z ≫ D.wave J S Y hs I = 0 := by
  obtain ⟨q,a,_,_,rfl⟩ := Ear.piece J S z
  refine ⟨q,fun I h => ?_⟩
  rw [assoc, ι_wave, listen_low _ _ _ h, Functor.map_zero, comp_zero]

variable {Y}
@[reassoc] lemma wave_send {Z} (f : Y ⟶ Z)
    (h : ((D.ribbon_valid hs).coeff f).carry.In S) (I) :
    D.wave J S Y hs I ≫ (μ).map ((φ).map (D.send f (.step s I))) =
      h.merMap J ≫ D.wave J S Z hs I :=
  (D.radio Y hs I).square (D.radio Z hs I) J S _ h (fun p => D.listen_send hs f p I)

end Rect.Backdrop
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
