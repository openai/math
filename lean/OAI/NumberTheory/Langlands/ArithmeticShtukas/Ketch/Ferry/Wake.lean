module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Trial

/-!
From trajectory supplies through both endpoints to the Milk supply.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open scoped Ac
open LatticeModifications Filter Display Showroom WireSys Low Diagonal RX

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} [QLinear B.N]
variable {p : Nat.Primes} {d : Place.Actual B p} {t : Timbral d}
variable {I : Type} {G : WireSys B.N} {O : WireSys B.N.op}

variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {A : Stock B.N.op S} {L : WireSys B.N.op}
variable {Θ : Type}
variable (P : Ferry O L A Θ)
variable (r : Receiver t M) (g : Console M.op G.op A)

namespace Ferry

variable (U : UFrame I) (c : I → Cup t G) (age : I → Θ)

/-- Credentials **for one endpoint at a time**. -/
def Wake (e : Bool) (k : O.Junction (fun i => (c i).land)) : Prop :=
  ∃ f : ∀ i, Reply d L ((c i).mark e),
    Trial r g U (fun i => (c i).mark e) (fun i => (c i).hatch) age P.inc P.res f ∧
    ∀ {X} (x : O.pred X), ∃ y, P.pick.rel x y ∧
      k.rel x (fun i => f i (y (age i)))

def milk (j : S.Region) : Milk c O where
  pour C _ x i :=
    (r.ink g ((c i).mark false) (c i).hatch C).sp
      (P.inc (P.crate j x (age i)))

variable {P r g U c age}
variable [RankQuotients.{0}]

private theorem Wake.hears {e o j} {k : Streams c O}
    (wake : P.Wake r g U c age e (k e))
    (fuel : P.Fueled g o j) (hage : Tendsto age U.f P.sea.f)
    (hk : (k e).Valid U)
    (C : Cabin) (b : ∀ i, (c i).arms C)
    (hb : ∀ᶠ i in U.f, ((c i).mark e).Allows (b i)) :
    ∃ θ, (P.milk r g c age j).Warm r.valid U o k C e b θ := by
  obtain ⟨s,audit,tells⟩ := wake
  let cabin (_ : I) := C
  let n i := (c i).mark e
  let f i := (c i).hatch
  have ok := audit.scan_valid cabin b hb fuel.valid hage
  refine ⟨_,ok, ?_, ?_, ?_⟩
  · intro X x
    exact r.scan_ink g U n f age P.inc cabin b (fuel.crate_ok x).1
  · intro X x
    refine ok.congr (audit.quote cabin b hb (fuel.sticker x)) (Eventually.of_forall fun i => ?_)
    rw [Receiver.ink_blank]
    rfl
  · intro ep X x y hy
    obtain ⟨z, hz, hs⟩ := tells x
    refine ok.close (audit.ep cabin b hb ep hz) ?_
    exact (hk.same hs hy).congr fun i => (Emb.dist_app ..).symm

theorem supply {o j} {k : Streams c O}
    (fuel : P.Fueled g o j) (hage : Tendsto age U.f P.sea.f)
    (hj : r.knob.ρ.region j ≤ d.seed)
    (ho : ∀ i, Overcast (c i).hatch)
    (hk : ∀ e, (k e).Valid U)
    (wake : ∀ e, P.Wake r g U c age e (k e)) :
    (P.milk r g c age j).Supply r.valid U o k where
  seed C _ x hx i :=
    (r.ink_support g ((c i).mark false) (c i).hatch C ((fuel.crate_ok x).2 hx (age i))).mono
      ((C.V.diagStore _).mono hj)
  recore C D s _ x i :=
    r.ink_rebase g ((c i).mark false) (c i).hatch (ho i) C D s
      (P.inc (P.crate j x (age i)))
  hears C e := (wake e).hears fuel hage (hk e) C

end Ferry

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
