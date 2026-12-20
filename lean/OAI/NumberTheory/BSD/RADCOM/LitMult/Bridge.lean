module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.BridgeAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-!
# Stationary literal multipliers

Stationary (tower) multipliers represented in the literal calculus.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tower
open Filter LitMult

variable (T : Tower)
variable {d e : HMat ℕ} {s t : T.A}
section
variable [T.CoreBridge]

/-- Represent a tower multiplier literally. -/
def baseMult (d : HMat ℕ) : T.A →ₗ[KB] LitMult T.E :=
  LinearMap.pi fun D => T.levelSection D d

lemma baseMult_apply (d s D) : T.baseMult d s D = T.levelSection D d s := rfl

lemma baseMult_one : T.baseMult 0 1 =ᶠ[divFilter] 1 :=
  divFilter.eventually_pos.mono fun _ h => T.levelSection_one h

lemma baseMult_mul [T.Levels] (hs : s ∈ T.H d) (ht : t ∈ T.H e) :
    T.baseMult (d+e) (s*t) =ᶠ[divFilter] T.baseMult d s * T.baseMult e t :=
  ((T.eventually_level hs).and (T.eventually_level ht)).mono
    fun _ h => T.levelSection_mul h.1 h.2

end

lemma baseMult_pull [T.Levels] [T.Bridge]
    {P : QMat ℕ ℕ} (hP : P.Integral True color color)
    (hd : d.Allowed) (hs : s ∈ T.H d) :
    T.baseMult (d.pull P) (T.pull P s) =ᶠ[divFilter] LitMult.pull d P (T.baseMult d s) := by
  filter_upwards [divFilter.eventually_pos, hd.eventually_doubled_sq, T.eventually_level hs]
    with D hD hd hs
  exact T.levelSection_pull hD hd hP rfl hs


/-- Stationary multipliers have zero cost. -/
class BaseMultAPI : Prop where
  good_baseMult (T : Tower) [T.Levels] [T.Bridge] {d s} :
    HMat.Allowed d → s ∈ T.H d → Good d (T.baseMult d s) 0

export BaseMultAPI (good_baseMult)

lemma adm_baseMult [BaseMultAPI] [T.Levels] [T.Bridge]
    (hd : d.Allowed) (hs : s ∈ T.H d) :
    Adm d (T.baseMult d s) :=
  ⟨_, T.good_baseMult hd hs⟩

end OAI.NumberTheory.BSD.RADCOM.Tower
