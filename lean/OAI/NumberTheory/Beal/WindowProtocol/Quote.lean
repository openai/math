module

public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.PowerPrice.Zoom
public import OAI.NumberTheory.Beal.Gauss.LocalModel
import OAI.NumberTheory.Beal.Gauss.Scale

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {v : FinPlace K} {κ : ℝ}
variable (h : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)

section
variable (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)

/-- Generic quote in a lab topped with a coefficient map and variables,
using the given seed zoom `b`. -/
def bid (b : L.I → ℝ) (T : ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun i => (P.rig e h T live (b i)).bid a (L.lab i).toPriceAt
    (PowerPrice.wt (P.score h T δ β) (L.b i))

lemma bid_scale [Costs] {g : ℝ} (hg : 0 < g) (b : L.I → ℝ) (T : ℝ) :
    P.bid h δ β live e (L.scale g hg) (a.scale g) b T =
      g⁻¹ • (P.scale g g⁻¹ (inv_pos.mpr hg)).bid (g*h) δ β live e L a b T := by
  unfold bid PowerPrice.Rig.bid
  rw [← Asymptotic.mk_const_mul]
  change Asymptotic.mk L.u _ = _
  apply congrArg
  funext i
  change Trial.price _ (a.scale g) ((L.lab i).toPriceAt.scale hg)
    (PowerPrice.extend _ (PowerPrice.wt _ (g * L.b i)) 0) = _
  rw [Trial.price_scale, PowerPrice.smul_extend, rig_scale, PowerPrice.Rig.trial_scale]
  have hwt : g • PowerPrice.wt (P.score h T δ β) (g * L.b i) =
      PowerPrice.wt ((P.scale g g⁻¹ (inv_pos.mpr hg)).score (g*h) T δ β) (L.b i) := by
    funext s t
    have he := P.score_scale g g⁻¹ (inv_pos.mpr hg) h T δ β s t
    rw [mul_inv_cancel₀ hg.ne', one_smul, one_smul, one_mul] at he
    simp only [Pi.smul_apply, PowerPrice.wt, he, smul_eq_mul]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hg.ne']
  rw [hwt]
  rfl

end

variable {e : K →+* F} {S : System e} (Z : Zoom S)

def frozen (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.frozen Z (fun n => P.rig e h T live n) (P.score h T δ β)

def warm (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.warm Z (fun n => P.rig e h T live n) (P.score h T δ β) z

lemma frozen_eq (hs : S.Valid) (v : FinPlace K) :
    P.frozen h δ β live Z =
      P.bid h δ β live e (Z.coldLab v) S.arena (fun i => Z.b i) :=
  funext fun _ => PowerPrice.frozen_eq _ _ _ hs v

lemma warm_eq (hk : 0 < κ) (z : Z.Z v κ) :
    P.warm h δ β live Z z =
      P.bid h δ β live e (Z.thermalLab hk z) S.arena (fun i => Z.b i) := rfl

lemma warm_le (hs : S.Valid) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    P.warm h δ β live Z z T ≤ P.frozen h δ β live Z T :=
  PowerPrice.warm_le _ _ _ hs hk z

lemma frozen_scale (hs : S.Valid) {g : ℝ} (hg : 0 < g) (T : ℝ) :
    (P.scale g 1 one_pos).frozen (g*h) (g • δ) (g • β) live Z T =
      g • P.frozen h δ β live Z T := by
  have he : (P.scale g 1 one_pos).score (g*h) T (g • δ) (g • β) = g • P.score h T δ β := by
    funext s t
    simpa only [mul_one, Pi.smul_apply, smul_eq_mul] using P.score_scale g 1 one_pos h T δ β s t
  simp only [frozen, rig_scale, he]
  exact PowerPrice.frozen_scale _ _ _ hs hg

end OAI.NumberTheory.Beal.WindowPrice.Mux
