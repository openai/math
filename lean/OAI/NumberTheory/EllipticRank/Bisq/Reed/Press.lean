module
public import OAI.NumberTheory.EllipticRank.Bisq.Reed.Band
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Dot
public import OAI.NumberTheory.EllipticRank.Bisq.Halves
public import OAI.NumberTheory.RankCircuits.Rich.Stock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack
open scoped Bench Kilnbits

namespace Needle

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable (n : Needle z)

/-- Local operations with internal tokens. Feed a chip increment,
or fold by rounded midpoint; meaning depends on number of beats elapsed.
Internal side supports long computation. -/
structure Press where
  T : NSA.Obj.{3}
  stock : T
  read : ℕˢ → T → z.rawDeck.Flag
  legal : Legal read
  band (t x) : Banded t (read t x)
  feed : (Beat ×ᵢ Chip z.E ×ᵢ T) ⟶ᵢ T
  fold : (Beat ×ᵢ fixed Bool ×ᵢ T ×ᵢ T) ⟶ᵢ T
  rise (i c x) :
    read (hval i + 1) (feed (ipair i (ipair c x))) = read (hval i) x + (n.dot c).val.val
  step (i b x y) :
    read (hval i + 1) (fold (ipair i (ipair b (ipair x y)))) =
      (read (hval i + 1) x).halve (read (hval i + 1) y) b

attribute [legal] Press.legal

theorem press [z.main.C.FullStock] : Nonempty (Press n) := by
  -- As in Oscillator/Forge; lift clipping + token ops.
  let o := (std false : fixed Bool)

  obtain ⟨m⟩ := Flag.minted_on (fun _ : fixed Bool => z.rawDeck) (fun _ => net z)
  let get := m.get o
  have rg : Richly get := m.rich (fun _ => o) (fun x => x) (by is_internal) (by is_internal)
  have lg := rg.legal
  let read t x := roll t (get x).val
  have b (t x) : Banded t (read t x) := roll_box ..
  have lift (J : NSA.Obj.{3}) (i : J → Beat) (f : J → z.rawDeck.Flag)
      (r : Richly f) (w : ∀ j, Banded (hval (i j)+1) (f j)) :
      ∃ s : J ⟶ᵢ m.T, ∀ j, read (hval (i j)+1) (s j) = f j := by
    obtain ⟨_,⟨s,rfl⟩,e⟩ := m.lift (fun _ => o)
      (fun j => ⟨f j,(w j).on⟩) (by is_internal) (by rich)
    refine ⟨s, fun j => ?_⟩
    have a : (get (s j)).val = f j := congrArg Subtype.val (congrFun e.symm j)
    unfold read
    rw [a,rolled (w j)]
  obtain ⟨feed,e⟩ := lift (Beat ×ᵢ Chip z.E ×ᵢ m.T) (fun j => ifst j)
    (fun j => read (hval (ifst j)) (isnd (isnd j)) + (n.dot (ifst (isnd j))).val.val)
    (by unfold read roll Flag.zfloor; rich)
    (fun j => (b ..).add (by standardize; exact (Prod.fst j).isLt.le) (n.box_dot _))

  obtain ⟨fold,v⟩ := lift (Beat ×ᵢ fixed Bool ×ᵢ m.T ×ᵢ m.T) (fun j => ifst j)
    (fun j => (read (hval (ifst j)+1) (ifst (isnd (isnd j)))).halve
      (read (hval (ifst j)+1) (isnd (isnd (isnd j)))) (ifst (isnd j)))
    (by unfold read roll Flag.halve Flag.zfloor; rich)
    (fun _ => Flag.ZOn.halve (b ..) (b ..) _)
  refine ⟨⟨m.T,Classical.choice m.ne,read,by legal,b,feed,fold,fun i c x => ?_,
    fun i d x y => ?_⟩⟩
  · simpa using e (ipair i (ipair c x))
  · simpa using v (ipair i (ipair d (ipair x y)))
