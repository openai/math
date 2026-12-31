module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirBand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.GlintAtom

/-!
# Raw digit waves are camera atoms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Air

open Real Set
open scoped NNReal
open Measurements Digit BLine Filter
open scoped Topology

variable {p : Nat.Primes} {D : ALab finiteKit} {r : Range}
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable (xs : List (Note p D (Tilt p (Cp p)) r))

open Arith Patchwork Epoch VerticalSystem
open scoped PF.PrimeCentral

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {N : Type} [Nontrivial N]
variable {h : Harp B p N} {L : LabelCat B.R.Bs Floor} [L.Law]
variable {k : (h.film L).price.Recovery} {cash : h.Bank}

variable [VerticalSystem] [PacketAPI] [PeriodAPI] [PPower p D] [ObserveAPI] [Literal.Helpers]

theorem atom (good : (h.camera L cash).Good)
    (comp : ∀ s, Compatible (h.r.c s) (cash s)) (ok : (h.stand L).Valid)
    (sc : (h.stand L).Scans k)
    (hv : IsOpen V) (hs : V ⊆ S.region) (hx : Moves xs S V) (P : Spool) :
    receive xs P (h.stand L) k ∈ (h.camera L cash).atoms k S V _ := by
  let x := send xs h.r P
  let A := L.sensorRow (P.roll D.lab)
  obtain ⟨M,c⟩ := moderate xs h.r P hx.octave
  have g s := band xs h.r P hs hx s (comp s)
  apply Camera.IsAtom.mem _ hv
  apply Camera.steadyAtom good rfl (fun s z => x (fun _ => z) s)
    (fun s => Stand.rebate (x (fun _ => 0)) s)
    (fun v => (h.stand L).scan A (x v))
  · exact .of_forall fun s => (g s).knows
  · exact fun z hz => ⟨_,still xs h.r P hs hx hz,.of_forall fun s _ h => congrFun h s⟩
  · intro v
    refine .of_forall fun s => ?_
    have pay : Stand.rebate (x v) s = Stand.rebate (x (fun _ => 0)) s := by
      unfold Stand.rebate x
      rw [tune _ _ _ v,(g s).cost (v s)]
    rw [ok.scan A (c v).1,← pay]
    have whole : x v s = x (fun _ => v s) s := tune xs h.r P v s
    rw [← whole]
    rfl
  · refine ⟨fun J => exp (M/(2*J^2)),fun v J hJ => ?_⟩
    obtain ⟨t,d,u,a,b⟩ := c v
    have e := ok.mild A t a b J hJ
    have m := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right u (show 0 ≤ 2*J^2 by positivity))
    exact ⟨e.1.trans m,e.2.trans m⟩
  · exact fun v => sc.rank A (c v).1
  · exact fun _ _ => rfl

end Air
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
