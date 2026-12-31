module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Storm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Vulcan
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-! Sluggish-year protocol from the annual power station. -/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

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
variable {a : Arena x t s U f D ι}

open Sparks Flue
namespace Arena
variable {A : I → Tokens} {μ : I → Marker}


variable [VelocityKit.{0}]

lemma Ground.cold (g : a.Ground) : U.CI :=
  let ⟨_,r⟩ := g.status.nonempty
  (g.status.valid.tempo _ r).ci

lemma Ground.icier (g : a.Ground) : (x.burst U).CI :=
  let ⟨_,t⟩ := @UFrame.CI.exists_tendsto _ U g.cold
  ⟨_,t.comp (x.cabin.fstBurst U).tendsto⟩

namespace Trail

variable [AddCommGroup D]
variable {k : a.Trail}

theorem Stormy.crane (m : a.Manor) (p : a.Permafrost) (s : k.Stormy) : k.Crane := by
  have : a.old.st.U.CI := m.cold
  have : k.edict.st.U.CI := m.icier
  have := m.cold
  let adj := m.key.aboard.toAdjusted
  intro z μ A y Y e l
  choose d t h using fun n => s.logs (Y n)
  have mark n := (l.step n).1.mark adj
  have wet n := (h n).wet (k.safety m.toGround p (mark n).subzero)
  have rise n := (tendsto_const_nhds (x := y n)).congr'
    ((k.rows (l.step n).1.size).mono fun _ e => e.symm)
  have pool := pool_shrinking (.of_forall fun n => ⟨m.mark k (mark n),rise n⟩) l.shrinking
  have live := wet_live (m.ep k).floor (m.ep k).aboard pool wet
  have diag := throttle (U := U) (V := fun _ => x.cabin.V) live
  apply ((l.rungs adj).and diag).mono
  rintro n _ ⟨r,red,alive⟩
  have f : k.Storm (Y := fun i => Y (n i) i) (fun i => d (n i) i) (fun v => t (n v.1) v) :=
    fun i => h (n i) i
  refine ⟨r,_,_,f.red,red,alive,?_⟩
  intro H K S T
  exact f.sparks (k.safety m.toGround p e.subzero)
    (r.fits.disj.mono fun _ d => (deg_union d).symm)

end Trail

variable [AddCommGroup D] [OpenWater]

theorem Manor.burnished (m : a.Manor) (p : a.Permafrost) (v : a.Vitrified)
    (col : ∀ k : a.Trail, k.Colors) (s : ∀ k : a.Trail, k.Stormy) :
    a.Burnished :=
  fun k => Trail.Crane.crimson m v p (col k) ((s k).crane m p)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
