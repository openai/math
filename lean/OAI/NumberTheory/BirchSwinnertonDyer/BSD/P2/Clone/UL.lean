module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Tags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussianUL

/-!
# Passing families of clones to rank ultralimits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.P2.Clone
open SharedCat Gauss

universe v

variable {ι : Type v}

abbrev ultra (C : ι → TensorCat.{v}) (u : Ultrafilter ι) :=
  Ultra.std (fun i => (C i).carrier) u

abbrev ulCat (C : ι → TensorCat.{v}) (u : Ultrafilter ι) [CountablyIncomplete u] :=
  TensorCat.of (ultra C u).UL

variable {C D : ι → TensorCat.{v}} {u : Ultrafilter ι} [CountablyIncomplete u]

/-- Ultralimit tags: pairs with representatives eventually tagged. -/
def ulRel (x : ulCat C u) (y : ulCat D u)
    (R : ∀ i, Subobject (x.rep i) → Subobject (y.rep i) → Prop)
    (S : Subobject x) (T : Subobject y) : Prop :=
  ∃ U V, (∀ᶠ i in u, R i (U i) (V i)) ∧ S = (ultra C u).cut x U ∧ T = (ultra D u).cut y V

namespace World

variable (W : ∀ i, World (C i) (D i))

def ulSeed (a : Card (ulCat C u) (ulCat D u)) : Prop :=
  ∃ R, (∀ᶠ i in u, (W i).keeps ⟨a.x.rep i,a.y.rep i,R i⟩) ∧
    ∀ ⦃S T⦄, a.tag S T → ulRel _ _ R S T

lemma ulValid : Valid (ulSeed (u := u) W) where
  reads a ha := by
    obtain ⟨P,k,t⟩ := ha
    choose! R r using fun i (h : (W i).keeps ⟨_,_,P i⟩) => (W i).reads h
    have good := k.mono r
    refine ⟨ulRel _ _ R, ?_, ⟨_,_,good.mono (fun _ h => h.2.1),
      (Ultra.cut_top ..).symm,(Ultra.cut_top ..).symm⟩, ?_⟩
    · constructor
      · exact ⟨_,_,good.mono (fun _ h => h.1.bot),(Ultra.cut_bot ..).symm,(Ultra.cut_bot ..).symm⟩
      · rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
        rw [← Ultra.cut_inf, ← Ultra.cut_inf]
        exact ⟨_,_,(good.and (r.and s)).mono (fun _ h => h.1.1.inf h.2.1 h.2.2),rfl,rfl⟩
      · rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
        rw [← Ultra.cut_sup, ← Ultra.cut_sup]
        exact ⟨_,_,(good.and (r.and s)).mono (fun _ h => h.1.1.sup h.2.1 h.2.2),rfl,rfl⟩
      · rintro _ _ ⟨_,_,r,rfl,rfl⟩
        exact tendsto_nhds_unique_of_eventuallyEq (Ultra.std_tendsto_size ..)
          (Ultra.std_tendsto_size ..) ((good.and r).mono fun _ h => h.1.1.size_eq h.2)
    · intro _ _ p
      obtain ⟨_,_,r,rfl,rfl⟩ := t p
      exact ⟨_,_,(good.and r).mono (fun _ h => h.1.2.2 h.2),rfl,rfl⟩
  tensor a b ha hb := by
    refine ⟨a.tensor b, ?_, .intro (Iso.refl _) ⟨Iso.refl _,fun _ _ h => by simpa⟩⟩
    obtain ⟨P,k,t⟩ := ha
    obtain ⟨Q,l,s⟩ := hb
    refine ⟨_,(k.and l).mono (fun i h => (W i).tensor h.1 h.2),?_⟩
    rintro _ _ (⟨_,_,p,rfl,rfl⟩|⟨_,_,q,rfl,rfl⟩)
    · obtain ⟨_,_,r,rfl,rfl⟩ := t p
      rw [← Ultra.cut_top, ← Ultra.cut_top (X := b.y), ← Ultra.cut_tensor, ← Ultra.cut_tensor]
      exact ⟨_,_,r.mono (fun _ h => .inl ⟨_,_,h,rfl,rfl⟩),rfl,rfl⟩
    · obtain ⟨_,_,r,rfl,rfl⟩ := s q
      rw [← Ultra.cut_top, ← Ultra.cut_top (X := a.y), ← Ultra.cut_tensor, ← Ultra.cut_tensor]
      exact ⟨_,_,r.mono (fun _ h => .inr ⟨_,_,h,rfl,rfl⟩),rfl,rfl⟩

end World

namespace Desk

variable (d : ∀ i, Desk (C i)) (u : Ultrafilter ι) [CountablyIncomplete u]

abbrev ul : Desk (ulCat C u) where
  D := ulCat (fun i => (d i).D) u
  gaussian := Gaussian.ul_std u (fun i => (d i).gaussian)
  world := (World.ulValid (fun i => (d i).world)).world

lemma ul_keeps (x : ulCat C u) (y : (ul d u).D) {R}
    (h : ∀ᶠ i in u, (d i).world.keeps ⟨x.rep i,y.rep i,R i⟩) :
    (ul d u).world.keeps ⟨x,y,ulRel x y R⟩ :=
  (World.ulValid _).keeps ⟨_,h,fun _ _ t => t⟩

lemma ul_covers (x : ulCat C u) {L : ∀ i, Subobject (x.rep i) → Prop}
    (h : ∀ᶠ i in u, (d i).Covers (x.rep i) (L i)) :
    (ul d u).Covers x (fun S => ∃ U, (∀ᶠ i in u, L i (U i)) ∧ S = (ultra C u).cut x U) := by
  have : ∀ i, Nonempty (d i).D := fun _ => ⟨𝟙_ _⟩
  choose! y R k t using fun i (hi : (d i).Covers (x.rep i) (L i)) => hi
  have e : (fun i => len (x.rep i)) =ᶠ[u] (fun i => len (y i)) := by
    filter_upwards [h] with i hi
    obtain ⟨_,link,top,_⟩ := (d i).world.reads (k i hi)
    simpa only [size_top] using link.size_eq top
  let Y : (ul d u).D := ⟨y, Ultra.std_bounded_of_tendsto ((Ultra.std_tendsto_len x).congr' e)⟩
  refine ⟨_,_,ul_keeps d u x Y (R := R) (h.mono k),?_⟩
  rintro _ ⟨U,g,rfl⟩
  choose! V v using fun i hi => t i hi (U i)
  exact ⟨_,U,V,(h.and g).mono (fun i p => v i p.1 p.2),rfl,rfl⟩

end Desk

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
