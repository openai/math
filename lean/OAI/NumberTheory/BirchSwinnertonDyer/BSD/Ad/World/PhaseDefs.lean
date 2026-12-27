module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.IIDTiny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.MatrixBit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MatU.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RawMatch

/-!
The phase test (Ad F.3). Main definitions.

* `S.Mix X G`: mixed classical-quantum stabilized space (Neb).
* `x.fog G t` for classical `x : S.Sky X`: alongside quantum ghost at t.
* `z.wave f`: controlled action on Mix by `f : X → MatU G`.
* `x.cost t f`: displacement of `x.fog G t` under `wave f`.
* `x.phase e`: cost at t=1 for diagonal with entries exp(k·e).
* `x.test q`: sup of `phase (modulate q w)` over bounded frequencies `w`.
  This is the phase test. We take the symmetric frequencies in ± pairs,
  with an explicit sign register.
* `z.pulse p`: controlled action varying over both indices m (stabilization)
  and i (thermal). `x.Pays t f c`: bounded family with cost ≤ c.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open H.Row

variable (S : World)
variable (X G : Type) [Finite X] [Nonempty X] [Finite G] [Nonempty G]

/-- Stabilized quantum space. -/
abbrev Quantum := S.Neb (0 : S.Space (S.fullReg G))

/-- Mixed space. -/
abbrev Mix := S.Neb (S.bank X ⊗ₛ (0 : S.Space (S.fullReg G)))

private opaque mistKit :
    {g : (S : World) → (G : Type) → [Finite G] → [Nonempty G] → ℝ → S.Quantum G //
      ∀ S G [Finite G] [Nonempty G] t, (g S G t).val = S.bare (fun _ => S.a.q _ (S.k * t))} :=
  ⟨fun S _ _ _ _ => ⟨S.bare _, S.same_bare _ (Filter.Eventually.of_forall fun _ => le_rfl)⟩,
   fun _ _ _ _ _ => rfl⟩

/-- Template quantum point at t. -/
def ghost (t : ℝ) : S.Quantum G := mistKit.val S G t

theorem val_ghost (t : ℝ) :
    (S.ghost G t).val = S.bare (fun _ => S.a.q _ (S.k * t)) :=
  mistKit.property ..

variable {S X G}

/-- Adjoin a quantum ghost. -/
def Sky.fog (x : S.Sky X) (G : Type) [Finite G] [Nonempty G] (t : ℝ) : S.Mix X G :=
  x.neb ⊗ₛ S.ghost G t

theorem Sky.fog_eq (x : S.Sky X) (t : ℝ) : x.fog G t = x.neb ⊗ₛ S.ghost G t := by rfl

namespace Neb

/-- Gates realizing a pulse: explicit centered entry formula. -/
@[expose] def Provides (S : World) (p : Pulse X G)
    (g : ℕ → Gate S.e (S.fullReg X * S.fullReg G) (S.fullReg X * S.fullReg G)) : Prop :=
  ∀ m i a b, (g m).mat i a b =
    ∏ j, (MatU.block (p m i)).center.mat (a.1 j, a.2 j) (b.1 j, b.2 j)

open Info

private theorem same_pulse (p : Pulse X G) :
    ((S.bank X ⊗ₛ (0 : S.Space (S.fullReg G))).act (p.gate S.e)).Same
      (S.bank X ⊗ₛ (0 : S.Space (S.fullReg G))) := by
  obtain ⟨a,ha,b⟩ := p.bound_pos
  rw [bank, mast_eq, ← Space.bare_zero, ten_bare, act_bare]
  apply Space.Same.symm
  refine S.same_bare a ((S.eventually_above 0).mono fun m hm => ?_)
  have hx : (S.foot _ m 0 ⊗ₛ (0 : Core S.e (S.fullReg G))).Matched (id : X → X) := by
    simp only [mul_zero] at hm
    rw [foot, mul_zero, ← S.a.q_zero (S.fullReg G)]
    exact ((Core.Taps.ghz (S.rated_fullReg X) hm).sub hm le_rfl le_rfl).matched (S.rated_fullReg G) _
  exact le_of_sq_le_sq (hx.dist_sq_le (p.pattern S.e m)
    (fun _ x y h => congrArg _ h) (fun i => avg_le fun x => (b m i x).charge_le)) ha.le

-- Seal the action to keep conversions light.
private opaque pulseKit :
    {r : (S : World) → (X G : Type) → [Finite X] → [Nonempty X] → [Finite G] → [Nonempty G] →
          Pulse X G → S.Mix X G → S.Mix X G //
     ∀ S X G [Finite X] [Nonempty X] [Finite G] [Nonempty G] (p : Pulse X G),
        ∃ g, Provides S p g ∧ ∀ x, (r S X G p x).val = x.val.act g} :=
  ⟨fun S _ _ _ _ _ _ p x => (x.act (p.gate S.e)).rebase (same_pulse p),
    fun S _ _ _ _ _ _ p =>
      ⟨_, fun m i a b => (p.pattern S.e m).entry i a b, fun _ => rfl⟩⟩

/-- Controlled action (varying). -/
def pulse (p : Pulse X G) (z : S.Mix X G) : S.Mix X G :=
  pulseKit.val S X G p z

theorem pulse_spec (p : Pulse X G) :
    ∃ g, Provides S p g ∧ ∀ z : S.Mix X G, (z.pulse p).val = z.val.act g :=
  pulseKit.property ..

/-- Controlled action. -/
@[expose] def wave (f : X → MatU G) : S.Mix X G → S.Mix X G :=
  pulse (.const f)

end Neb

@[expose] section

namespace Sky

/-- The cost of a varying controlled gate at quantum temperature t. -/
def fee (x : S.Sky X) (t : ℝ) (p : Pulse X G) : ℝ :=
  dist (x.fog G t) ((x.fog G t).pulse p)

/-- The cost of a controlled gate. -/
def cost (x : S.Sky X) (t : ℝ) (f : X → MatU G) : ℝ :=
  dist (x.fog G t) ((x.fog G t).wave f)

/-- Upper bound on cost, including boundedness. -/
def Pays (x : S.Sky X) (t : ℝ) (f : ℕ → ℕ → X → MatU G) (c : ℝ) : Prop :=
  ∃ p : Pulse X G, p.val = f ∧ x.fee t p ≤ c

end Sky

/-- Phase gate (diagonal). -/
def tone (S : World) (e : X → G → ℂ) : X → MatU G :=
  fun x => MatU.diag (fun g => expU (S.k * e x g))

/-- Modulate query q with frequencies w, including a sign bit. -/
def modulate (q : X → ℂ) (w : G → ℂ) : X → G × Fin 2 → ℂ :=
  fun x g => w g.1 * q x * MatU.sign g.2

namespace Sky

/-- Phase cost, at quantum temperature one. -/
def phase (x : S.Sky X) (e : X → G → ℂ) : ℝ :=
  x.cost 1 (S.tone e)

/-- Phase costs tested for q. -/
def trials (x : S.Sky X) (q : X → ℂ) : Set ℝ :=
  {c | ∃ (P : Type) (_ : Finite P) (_ : Nonempty P) (w : P → ℂ),
    (∀ p, ‖w p‖ ≤ 1) ∧ x.phase (modulate q w) = c}

/-- The phase test of q: supremum cost for modulations. -/
def test (x : S.Sky X) (q : X → ℂ) : ℝ :=
  sSup (x.trials q)

end Sky

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
