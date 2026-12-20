module

public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Bullhorn
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Tonnage
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.StageRight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ

namespace Scenery
variable (z : Scenery)

abbrev twins := z.L ⊕ z.L

def join : z.Rod × z.Rod ≃+ (z.twins → 𝓞 z.K) where
  toFun x := Sum.elim x.1 x.2
  invFun f := (f ∘ .inl, f ∘ .inr)
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; cases i <;> rfl

def tandem : z.Rod × z.Rod ≃+ z.Tape z.twins :=
  z.join.trans (z.kit.coord _)

end Scenery
namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)

abbrev Yarn := F.Seats → P.Tape P.L

/-- Tape read from spool a. To be used with the one active spool of a cube. -/
def halyard (a : P.Path) : P.BandRead F.Seats P.L F.bull where
  toFun x s := P.encode (F.music a x s.1 s.2)
  map_zero' := by funext s; exact map_zero P.encode
  map_add' _ _ := by funext s; simp

abbrev twinHorn := F.bull.prod F.bull

def braces (a : P.Path) : P.BandRead F.Seats P.twins F.twinHorn where
  toFun x s := P.tandem (F.music a x.1 s.1 s.2,F.music a x.2 s.1 s.2)
  map_zero' := by funext s; exact map_zero _
  map_add' _ _ := by funext s; rw [Pi.add_apply,← map_add]; rfl

variable {f : Flyer P.toScenery} {k : P.U} {a : P.Path}
  (h : f.Print (P.item k).sku P.tix) (cover : P.Curtained)
  (empty : ∀ b, b ≠ a → f.span b = 0)
include h cover empty

lemma recover {R : P.Shape} {x : P.Ore R} {g}
    (m : Projects x (F.lot k) g) {u v}
    (e : F.voiced x ((F.spool a).comp g) u = F.voiced x ((F.spool a).comp g) v) :
    P.hear x g u = P.hear x g v := by
  funext i
  apply F.spool_ext
  intro b
  have E : F.voiced x ((F.spool b).comp g) u = F.voiced x ((F.spool b).comp g) v := by
    by_cases ha : b = a
    · subst b; exact e
    have r := (F.released_blend m h cover b).range
    have neg : P.n * (f.span b - P.fold) < 0 :=
      mul_neg_of_pos_of_neg P.stage.n_pos (sub_neg.mpr (by rw [empty b ha]; exact P.fold_pos))
    exact ((r u).zero neg).trans ((r v).zero neg).symm
  have H := congrArg F.record E
  rw [voiced_record,voiced_record] at H
  exact congrFun H i

lemma focus_halyard :
    P.Focus F.stops (P.n * (f.span a - P.fold)) (P.floor (F.lot k))
      (P.broadcast (F.lot k) (F.halyard a)) := by
  have m := Projects.refl (F.lot k)
  have b := F.released_blend m h cover a
  refine ⟨?_,fun u s => b.range u s.1 s.2,fun s =>
    (b.timbre s.1 s.2).by_eq (fun _ _ => congrArg P.encode)⟩
  intro u v e
  apply P.call_injective
  exact F.recover h cover empty m
    (funext fun i => funext fun j => P.encode.injective (congrFun e (i,j)))

lemma focus_braces :
    P.Focus F.stops (P.n * (f.span a - P.fold)) (P.floor (F.duo k k))
      (P.broadcast (F.duo k k) (F.braces a)) := by
  have l := Projects.fst (F.lot k) (F.lot k)
  have r := Projects.snd (F.lot k) (F.lot k)
  have b := F.released_blend l h cover a
  have c := F.released_blend r h cover a
  constructor
  · intro u v e
    have e' (s) := P.tandem.injective (congrFun e s)
    apply P.call_injective
    funext i
    exact Prod.ext
      (congrFun (F.recover h cover empty l
        (funext fun m => funext fun n => congrArg Prod.fst (e' (m,n)))) i)
      (congrFun (F.recover h cover empty r
        (funext fun m => funext fun n => congrArg Prod.snd (e' (m,n)))) i)
  · rintro u s ⟨(i|i),j⟩
    · exact b.range u s.1 s.2 (i,j)
    · exact c.range u s.1 s.2 (i,j)
  · intro s
    exact (b.timbre s.1 s.2).by_pair (c.timbre s.1 s.2)
      (fun _ _ e d => congrArg P.tandem (Prod.ext e d))

end Production.Panel

end OAI.NumberTheory.EllipticRank.Casting
