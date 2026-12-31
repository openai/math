module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tack.Lugger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetty
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Sounding
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Tilt

/-!
# Posting through a lugger
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac
open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}

variable {k : Cabin} {ρ : k.Reindex x.cabin}
namespace Rise
open Timbral Cart Yard
namespace Tack
variable (b : x.Tack s v ρ r)
include b
variable [JacketKit]
open Vista

variable {j' : (x.recore k).Season} {z : x.Pose v} {w : (x.recore k).Pose v}
variable {d : j.Sounding s r D} {d' : j'.Sounding s (x.paint v ρ r) D}
variable {A : j.Vase s r U f D ι} {B' : j'.Vase s (x.paint v ρ r) U f D ι}

open Season.Vase

lemma sails {p p'} (h : Couple A B' (b.bridge U) p p') : b.Voyage U p.box p'.box := by
  filter_upwards [h.wrapped,housed h.left] with i e u
  exact ⟨congrFun (((b.courier i).wrapped_iff ..).mp e) (),u⟩

namespace Lugger
variable {b}
variable (G : b.Lugger U j.pennant j'.pennant z w d d')

abbrev mast : Mast z j U (w.dome j' U).plan.cat := ⟨G.l,G.exact,G.cost⟩

variable (h : A.Sound d) (k' : B'.Sound d')
include h k'

def postjetty : Jetty A B' (b.bridge U) b.rd b.rd' G.mast (Mast.native w j' U) where
  link u := (G.iso (b.sails u)).hom
  rig hp hq := fun m e => G.sails (b.sails hp) (b.sails hq) e m
  hinge {p p'} u := by
    apply Sq.MatchesOver.hinge
    intro e
    obtain ⟨c,hc⟩ := stitchAE (h.has u.left e)
    obtain ⟨c',hc',q⟩ := G.price (b.sails u) c p.tag.yaw e hc
    rw [u.yaw] at hc'

    unfold Mast.win
    rw [G.mast.exact.rim,(Mast.native w j' U).exact.rim]
    rw [h.rim b.rd z u.left c hc,k'.rim b.rd' w u.right c' hc']
    simp only [Mast.native, AF.id_sub]
    exact q

include G in
lemma post (a : A.Buoyant) (c : B'.Buoyant) (m n) :
    ∃ P : Post (b.bridge U) (A.poseDesk b.rd v z m) (B'.poseDesk b.rd' v w n), P.Level :=
  (G.postjetty h k').post a c (by change U.f.NeBot; infer_instance) (fun _ => rfl) m n

end Lugger
end Tack
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
