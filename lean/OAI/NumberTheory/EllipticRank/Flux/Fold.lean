module
public import OAI.NumberTheory.EllipticRank.Flux.Shade

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open HX.Obj
variable {m : Mill z} {α : Type*} {X Y : m.C.Obj}

/-- Layout, read as a test cut depending on params. -/
structure Mold (m : Mill z) (α : Type*) where
  carrier : m.C.Obj
  cut : α → carrier.Sub

namespace Mold
variable (a b c : Mold m α)

abbrev prod : Mold m α where
  carrier := a.carrier ×ₕ b.carrier
  cut x := (a.cut x).prod (b.cut x)

abbrev pow (I : NSA.Obj.{0}) [z.G.Small I] : Mold m α where
  carrier := a.carrier.pow I
  cut x := (a.cut x).pow I

/-- Can be folded with spellings, so PP noise can move. -/
def Folds : Prop :=
  ∃ f : a.carrier ⟶ₕ b.carrier, f.Surjective ∧ Nonempty (Spell f) ∧
    ∀ x, f.preimage (b.cut x) = a.cut x

namespace Folds

theorem refl : a.Folds a :=
  ⟨_,fun _ y => ⟨y,by simp⟩,⟨.id _⟩,fun x => by ext; simp⟩

variable {a b c}

theorem trans (h : a.Folds b) (k : b.Folds c) : a.Folds c :=
  let ⟨f,s,⟨p⟩,e⟩ := h
  let ⟨g,t,⟨q⟩,w⟩ := k
  ⟨_,t.comp s,⟨q.comp p⟩,fun x => by rw [Hom.preimage_comp,w,e]⟩

theorem prod {d : Mold m α} (h : a.Folds c) (k : b.Folds d) : (a.prod b).Folds (c.prod d) := by
  obtain ⟨f,s,⟨p⟩,e⟩ := h
  obtain ⟨g,t,⟨q⟩,w⟩ := k
  refine ⟨_,?_,⟨(p.comp (Spell.fst ..)).pair (q.comp (.snd ..))⟩,fun x => ?_⟩
  · intro _ z
    obtain ⟨u,hu⟩ := s z.fst
    obtain ⟨v,hv⟩ := t z.snd
    exact ⟨u.pair v,by simp [hu,hv]⟩
  · change Hom.preimage _ ((c.cut _).prod _) = (a.cut _).prod _
    rw [←e,←w]
    ext; simp

variable (a b c)

theorem assoc : ((a.prod b).prod c).Folds (a.prod (b.prod c)) := by
  refine ⟨_,?_,⟨((Spell.fst ..).comp (Spell.fst ..)).pair
    (((Spell.snd ..).comp (Spell.fst ..)).pair (.snd ..))⟩,?_⟩
  · intro _ z; exact ⟨(z.fst.pair z.snd.fst).pair z.snd.snd,by simp⟩
  intro x; ext; simp [Mold.prod,and_assoc]

theorem unassoc : (a.prod (b.prod c)).Folds ((a.prod b).prod c) := by
  refine ⟨_,?_,⟨((Spell.fst ..).pair ((Spell.fst ..).comp (.snd ..))).pair
    ((Spell.snd ..).comp (.snd ..))⟩,?_⟩
  · intro _ z; exact ⟨z.fst.fst.pair (z.fst.snd.pair z.snd),by simp⟩
  intro x; ext; simp [Mold.prod,and_assoc]

open Harp
variable (I J : NSA.Obj.{0}) [z.G.Small I] [z.G.Small J]

theorem split :
    (a.pow (UnionObj I J)).Folds ((a.pow I).prod (a.pow J)) := by
  have : (⊤ : Obs z.G).q.Small (UnionObj I J) :=
    inferInstanceAs (z.G.Small _)
  refine ⟨_,(a.carrier.powSum I J).surjective,⟨?spell⟩,fun x => ?_⟩
  case spell =>
    exact (Spell.pi fun _ => .eval ..).pair (Spell.pi fun _ => .eval ..)
  ext
  simp (disch := licit) [Mold.prod,pow,Sub.pow]
  constructor
  · rintro ⟨h,k⟩ i
    rcases UnionObj.cases i with (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact h _
    · exact k _
  · exact fun h => ⟨fun _ => h _,fun _ => h _⟩

theorem block :
    (a.pow (I ×ᵢ J)).Folds ((a.pow J).pow I) := by
  have : (⊤ : Obs z.G).q.Small (I ×ᵢ J) := inferInstanceAs (z.G.Small _)
  refine ⟨_,(a.carrier.powProd I J).surjective,⟨?spell⟩,fun x => ?_⟩
  case spell => exact Spell.pi fun _ => Spell.pi fun _ => .eval ..
  ext
  simp (disch := licit) [pow,Sub.pow]
  constructor
  · intro h z
    rw [← ipair_eta z]; exact h _ _
  · exact fun h _ _ => h _

variable {I J}
theorem rename (eq : hcard I = hcard J) :
    (a.pow I).Folds (a.pow J) := by
  have i := z.G.small_hFinite I
  have j := z.G.small_hFinite J
  obtain ⟨e⟩ : Nonempty (HEquiv I J) := by
    standardize with i j eq
    exact ⟨(Finite.equivFin I).trans ((finCongr eq).trans (Finite.equivFin J).symm)⟩
  refine ⟨_,(a.carrier.repow e).surjective,⟨?spell⟩,fun x => ?_⟩
  case spell => exact Spell.pi fun _ => .eval ..
  ext
  simp (disch := licit) [pow,Sub.pow]
  constructor
  · intro h t
    simpa using h (e t)
  · exact fun h _ => h _

end Folds
