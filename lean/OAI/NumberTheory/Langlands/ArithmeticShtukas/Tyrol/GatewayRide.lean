module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Meridian
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Epilogue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Recolor
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport

/-! # From the entry seat to the summit -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory DG
open scoped Ac


open _root_.Filter LatticeModifications Supply Rush Place Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {f : Face}

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}

set_option backward.isDefEq.lazyProjDelta false

namespace Tyrol

open Alps Alps.Rise Teller Wall Lab Venue

variable {M : Model t hp s l y} {T : Rail M f} {n : ℕ}
variable {R : Roster} {D : Wall.Shape R} {Q : Counter D f}
variable {μ : Mist l y t} {x : Channel l y U V}
variable {S₀ : Theme I} {K : Ac.{0}} [Tensor K]
variable {b : Years K S₀} {i : S₀.Pad U}

open Travel Travel.Plot

variable {w : Bool → Wing hp s f x b i} {d : Bronze M f x b i}

lemma Post.expedition (p : Post T n x) :
    Expedition T n :=
  ⟨p.rail,p.oxygen,p.paint⟩

namespace Bronze

variable (d : Bronze M f x b i)

/-- Starting camp. -/
abbrev root (c) : (x.hall c).Camp (stage V) t :=
  ⟨i.tempo.roll x.oldLeg,i.name,d.seat c⟩

/-- Through the entry seat to any camp. -/
abbrev climb (T : Rail M f) {c} (a : (x.hall c).Camp (stage V) t) (α) :=
  d.go c α ≫ T.ride (d.root c) a α.val

end Bronze

/-- Summit camp. -/
abbrev summit (t : Timbral m) (f : Face) (x : Channel l y U V) (c : Cabin) :
    (x.hall c).Camp (stage V) t :=
  ((x.hall c).patch t).landing f (finalTempo V) 0

/-- Records of the final pad. -/
abbrev bell (hp : m.Polished) (s : g.Shop) (f : Face) (x : Channel l y U V) (e : Bool) :=
  ((film hp s l).finalPad V f (x.yaw e)).data

abbrev ridgeCard (f : Face) (V : UFrame J) : Card (stage V) :=
  ⟨finalTempo V,f,0⟩


abbrev ridge (f : Face) (V : UFrame J) : Deck (stage V) :=
  {ridgeCard f V}

abbrev Wing.forward (w : Wing hp s f x b i) (e : Bool) :=
  w.go ≫ (depot B).walk (x.movie hp s) ((film hp s l).finalPatch (x.yaw e))
    f f (i.roll x.oldLeg w.n) ((film hp s l).finalPad V f (x.yaw e))

namespace Post
variable (p' : Post T n x)
include p'

lemma valid_tempo : tempo.Valid :=
  tempo_valid p'.main

lemma climate (c : Cabin) : (x.hall c).Climate (stage V) f :=
  p'.alpine.climate c

lemma final (c : Cabin) :
    ((x.hall c).band (stage V) f).time (finalTempo V) :=
  p'.alpine.final_time c p'.valid_tempo

lemma mount (c : Cabin) :
    Dock f (summit t f x c) :=
  (p'.climate c).dock ((p'.oxygen.fuel (p'.climate c)).landing (p'.final c) 0)

lemma ring (c : Cabin) (e : Bool) :
    (x.hall c).Backstage m f e (ridge f V) (bell hp s f x e) := by
  have fuel : ((x.hall c).side m e).TightFuel ((x.hall c).band (stage V) f) f :=
    fun _ a => (p'.oxygen.fire (p'.climate c) e).can
      ((p'.climate c).snow a.time a.valid a.nonempty a.shape).over
  exact (p'.climate c).backstage (fuel.landing (p'.final c) 0)

end Post

namespace Ready

variable (p' : Post T n x) (h : Ready w d)
include h


lemma deck (c) : ({(d.root c).card f} : Deck (stage V)) = x.deck i :=
  congrArg (fun f => ({(d.root c).card f} : Deck (stage V))) h.face.symm

include p'

lemma root (c) : Dock f (d.root c) := by
  unfold Dock
  rw [h.deck]
  exact ⟨h.lifts.status c,(p'.climate c).spans⟩

lemma source (c) (e) :
    (x.hall c).Backstage m f e {(d.root c).card f} (w e).n :=
  ⟨(h.root p' c).snow,(h.deck c).symm ▸ h.wings e⟩

lemma advance (c) : (d.root c).tempo ≤ finalTempo V :=
  staged_le p'.valid_tempo h.tempo

variable [Theme.GrowLaw]

lemma climb_passport {c} {a : (x.hall c).Camp (stage V) t}
    (ha : Dock f a) (le : (d.root c).tempo ≤ a.tempo) (α) :
    (home f b i).Passport ((M.pod (stage V) (x.hall c) f a.data).v α.val)
      (.id _) d.rate (d.climb T a α) := by
  simpa only [mul_one] using! (h.lifts.passport c α).comp
    ((p'.expedition.rides (h.root p' c) ha le).passport _)

lemma climb_pass {c} {a : (x.hall c).Camp (stage V) t}
    (ha : Dock f a) (le : (d.root c).tempo ≤ a.tempo) :
    ∃ (H : Graph) (u : H.Map (b.scene U f i.data).seed), (homePic f b i).gen.Padded u ∧
    Wedge.Picture.Pass (fun _ => (homePic f b i).trim u)
      (fun α : {α // (x.hall c).Adept α} =>
        (M.pod (stage V) (x.hall c) f a.data).pic α.val)
      (d.climb T a) := by
  obtain ⟨H,u,pad,t⟩ := h.lifts.pass c
  exact ⟨H,u,pad,t.comp ((p'.expedition.rides (h.root p' c) ha le).pass.pre Subtype.val)⟩


lemma climb_trans {c} {a b : (x.hall c).Camp (stage V) t}
    (ha : Dock f a) (hb : Dock f b)
    (le : (d.root c).tempo ≤ a.tempo) (ab : a.tempo ≤ b.tempo) (α) :
    d.climb T a α ≫ T.ride a b α.val = d.climb T b α := by
  rw [Bronze.climb, Category.assoc, p'.expedition.ride_comp (h.root p' c) ha hb le ab]


lemma climb_ep [BareLaw] (c : Cabin) (e : Bool) (σ) :
    Joined M (x.hall c) (stage V) f e σ (summit t f x c).data (bell hp s f x e)
      (d.climb T (summit t f x c) ((x.hall c).adeptEp e σ)) ((w e).forward e) := by
  have eq := h.face
  subst f
  exact p'.expedition.joined (h.root p' c) (p'.mount c)
    (h.source p' c e) (p'.ring c e) (h.advance p' c) (h.lifts.epic c e σ)

variable {c k : Cabin} {ρ : k.Reindex c}

/-- Ride square with the target of recore expressed in a different root. -/
private lemma swing0 {a : (x.hall c).Camp (stage V) t}
    (ha : Dock f a) (le : (d.root c).tempo ≤ a.tempo)
    {α : (x.hall c).Reads} {β : (x.hall k).Reads}
    (rr : Policy.Recore ρ α β) (z : (x.hall k).Camp (stage V) t)
    (eq : M.draw (x := x.hall c) ρ (d.root c) = z) :
    T.ride (d.root c) a α ≫ M.swing (stage V) (x.hall c) f ρ a.data α β =
      M.recore (stage V) (x.hall c) f ρ (d.seat c) z.data α β ≫
        T.ride z (M.draw (x := x.hall c) ρ a) β := by
  subst z
  exact p'.expedition.ride_swing rr (h.root p' c) ha le

lemma climb_swing {a : (x.hall c).Camp (stage V) t}
    (ha : Dock f a) (le : (d.root c).tempo ≤ a.tempo)
    {α : {α // (x.hall c).Adept α}} {β : {β // (x.hall k).Adept β}}
    (rr : Policy.Recore ρ α.val β.val) :
    d.climb T a α ≫ M.swing (stage V) (x.hall c) f ρ a.data α.val β.val =
      d.climb T (c := k) (M.draw (x := x.hall c) ρ a) β := by
  have eq : M.draw (x := x.hall c) ρ (d.root c) = d.root k :=
    congrArg (Point.mk (d.root c).tempo i.name) (h.lifts.pairs c k ρ)
  rw [Bronze.climb,Category.assoc,h.swing0 p' ha le rr _ eq,← Category.assoc]
  exact congrArg (· ≫ T.ride (d.root k) (M.draw (x := x.hall c) ρ a) β.val) (h.lifts.recore c k ρ α β rr)

end Ready
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
