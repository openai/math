module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherFletch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherCalorie
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineGlideTour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.After

/-!
# Thermal law of the kiln

Retaining the secular variables in the axial reduction
(ADS `dann`, F D7–10). Contracts here:

* `QuiverLaw`: composing optical fields with the jet extractor;
* `Thermal`: re-solve, and priced squarefree variation.

The coefficient in `u` with slots `v` on `S` is `mold`; `pour` is the
zeroth-order specialization. We also need coefficients of the axial
jet: `eyeRet`, restricting to `ticketRet` on the rest skies. These should
*not* in general be replaced by the axial jet on the optical-field coefficients: the extraction
itself is nonlinear. At certain leading orders the relation simplifies
(`Thermal.refract`).

At first order the oscillatory metric and stress vary according to
the linearized vacuum and feedback operators, **also a uniqueness
test for reading across different retention policies** (`Frozen`).
See also the scale analysis of that
linearization at the pilot in `Scales`.

Compare in particular F D8 "Response in the presence of old waves"
(mixing coefficients for distinct inputs with the old waves fixed);
for the leading-order jet rule compare D7 after (no
proper graph coefficients to multiply). The setting here is a
priced solve (including virtual elimination); thus we can take all
finite-order variations and can check the *full linearized equation*
at a changed background without expanding back about the pilot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Place Aurora
open scoped ComplexConjugate Matrix

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {b : Book}

/-! ## Axial jet extraction -/

/-- Sufficiently close to the meridian quadric to price the jet root. -/
def Tuned (b : Book) (J : Air → OH) : Prop :=
  ∀ a ⦃p⦄, Walk b p →
    Ark.Tone b.yr b.ann p (fun q => J a (b.ann.pocketChart p,q)) (Ark.step b.yr)

/-- Basic sight rules. The broad-width closure rule involving a calendar
is in `Thermal.fletch`. -/
structure QuiverLaw (o : Office b) : Prop where
  setting {p} : Walk b p → Ark.Setting b.ann p
  setting_band {p} : p ∈ b.ann.pocketBand → Fuzzy |p 2| (10*b.dial.Hdiam) →
    Ark.Setting b.ann p
  aperture (x q) : (x,q) ∈ o.oracle.Ω ↔ Ark.Plain b.yr q
  tune {h : Hearth (Fin (G.dim b.page))} {t l g y} :
    h.Warm (o.rig.furnace t) l → h.Done (o.rig.furnace t) l g y →
    Tuned b ((o.rig.furnace t).finish l g y).J
  lip {J J' a a' p r} : Tuned b J → Tuned b J' → Walk b p →
    (∀ z ∈ o.oracle.Ω, z.1 = b.ann.pocketChart p → Price r (J a z - J' a' z)) →
    Price (r-Ark.cut b.yr) (sight b J a p - sight b J' a' p)
  congr_setting {J J' : Air → OH} {a a' p} : Ark.Setting b.ann p →
    (∀ z ∈ o.oracle.Ω, z.1 = b.ann.pocketChart p → J a z = J' a' z) →
    sight b J a p = sight b J' a' p
  arc {J : K → Air → OH} {a p} : Walk b p →
    (∀ z ∈ o.oracle.Ω, Arc (fun t => J t a z)) →
    Arc (fun t => sight b (J t) a p)
  lifts {X R : Type} [Reps X R] {U : Set X} {J : X → Air → OH} :
    LiftsOn (fun z : X × Air × _ => J z.1 z.2.1 z.2.2) (U ×ˢ {z | z.2 ∈ o.oracle.Ω}) →
    LiftsOn (fun z : X × Air × _ => sight b (J z.1) z.2.1 z.2.2) (U ×ˢ {z | Walk b z.2})
  lifts_bolt {X R : Type} [Reps X R] {U : Set X} {J : X → Air → OH} :
    LiftsOn (fun z : X × Air × _ => J z.1 z.2.1 z.2.2) (U ×ˢ {z | z.2 ∈ o.oracle.Ω}) →
    LiftsOn (fun z : X × K × _ => bolt b (J z.1) z.2.1 z.2.2) (U ×ˢ {z | Walk b z.2})
  real {J : Air → OH} : (∀ a z, z ∈ o.oracle.Ω → conj (J a z) = J a z) →
    RealWalk b (arrow b J)
  pan {J : Air → OH} :
    (∀ ⦃a a' φ⦄, Dance b a a' φ → ∀ z, z ∈ o.oracle.Ω →
      J a' (φ.pos z.1, φ.m *ᵥ z.2) = J a z) →
    Pan b (sight b J)
  straight_zero {p J} : Walk b p →
    (∀ q, Ark.Plain b.yr q → J q = 0) →
    Ark.straight b.yr b.ann p J = 0
  vac {p} : Walk b p → ∀ a,
    Raw.E o.oracle.Λ (o.oracle.venue a) (b.ann.pocketChart p) = 0

theorem QuiverLaw.congr {o : Office b} (Q : QuiverLaw o)
    {J J' : Air → OH} {a a' p} (hp : Walk b p)
    (h : ∀ z ∈ o.oracle.Ω, z.1 = b.ann.pocketChart p → J a z = J' a' z) :
    sight b J a p = sight b J' a' p :=
  Q.congr_setting (Q.setting hp) h

/-! ## Vacuum linearization -/

variable (o : Office b)

/-- Total metric upon solving with retained `u`. -/
def ice (t : Ret) (u : Packet b.page) (a : Air) (θ : Clock (Fin (G.dim b.page))) : MF :=
  (u.spill o.oracle.venue).1 a + freeze ((pour o.rig t u).y a) θ

variable [Socket] (s : Show o.toJar) (τ : Season) (t : Ret)

/-- The first-order equation at `u`, in direction `v`. -/
structure Frozen (u v y F : Packet b.page) : Prop where
  feedback : (o.house s τ).Feedback (o.rig.furnace t) v.split.2 y F
  bd : ∃ p, Price p y
  lin (a θ) :
    freeze (F a) θ =
      Raw.L o.oracle.Λ (ice o t u a θ) (freeze ((center v + y) a) θ)

/-! ## Buzz: projection after solving -/

local notation "hut" => o.house s τ

/-- Rules for the projection onto retained oscillations. In particular
a re-solve cannot change these. -/
structure Buzzer : Prop where
  linear : IsLinearMap KC (buzz o.rig t)
  wave {y} : (hut).Wave y → (hut).Wave (buzz o.rig t y)
  price {y q} : (hut).Wave y → Price q y → Price (q-b.f) (buzz o.rig t y)
  arc {y} : (∀ x ∈ delta, (hut).Wave (y x)) → Arc y → Arc (fun x => buzz o.rig t (y x))
  lifts {X R : Type} [Reps X R] {y : X → Packet b.page} :
    (∀ x, (hut).Wave (y x)) → LiftsPacket y →
    LiftsPacket (fun x => buzz o.rig t (y x))
  moving {y} : (hut).Wave y → b.Moving y → b.Moving (buzz o.rig t y)
  lock {k y F} : (hut).Feedback (o.rig.furnace t) k y F → buzz o.rig t y = buzz o.rig t k
  companion {y} : (hut).Wave y → (hut).Wave (companion y) →
    buzz o.rig t (companion y) = companion (buzz o.rig t y)
  packetSum {X R : Type} [Reps X R] [Tabular X] {y : X → Packet b.page} :
    (∀ x, (hut).Wave (y x)) → LiftsPacket y →
    buzz o.rig t (packetSum y) = packetSum (fun x => buzz o.rig t (y x))

/-! ## Outputs and their variation -/

variable {σ : Type}

/-- Sky jet, varying through load `bare` and a specified retention. -/
def eyeRet (u : Packet b.page) (v : σ → Packet b.page) (S : Finset σ) :
    AirJet b.page :=
  fun a p i =>
    Butterfly.variation
      (fun k => sight b (o.rig.solve t .bare k).J a p i)
      (u.spill o.oracle.venue) (fun j => (v j).split) S

omit [Socket] in section

theorem rest_eyeRet (u : Packet b.page) (v : σ → Packet b.page) (S) :
    restJet (eyeRet o t u v S) = ticketRet o t u v S :=
  rfl

@[simp] theorem eyeRet_empty (u : Packet b.page) (v : σ → Packet b.page) :
    eyeRet o t u v ∅ = sight b (pour o.rig t u).J := by
  funext _ _ _
  exact Butterfly.variation_empty ..

@[simp] theorem ticketRet_empty (u : Packet b.page) (v : σ → Packet b.page) :
    ticketRet o t u v ∅ = arrow b (pour o.rig t u).J := by
  rw [← rest_eyeRet, eyeRet_empty]
  rfl

@[simp] theorem mold_empty {m : Menu} (r : Rig (Fin (G.dim m))) (u : Packet m)
    (v : σ → Packet m) :
    mold r t u v ∅ = pour r t u :=
  Furnace.response_empty ..

end

/-- Oscillation seed registering in mixed degree `S`. -/
abbrev seedSlot (u : Packet b.page) (v : σ → Packet b.page) (S : Finset σ) :
    Packet b.page :=
  (Butterfly.slot (u.spill o.oracle.venue) (fun i => (v i).split) S).2

local notation "port" => o.oracle.Ω

/-- Admissible re-solve response with feedback seed `k`. -/
structure Yield (k : Packet b.page) (Y : Output (Fin (G.dim b.page)))
    (A : AirJet b.page) : Prop where
  graded : (hut).Graded (o.rig.furnace t) Y
  feedback : (hut).Feedback (o.rig.furnace t) k Y.y Y.F
  met : Packet.Met hut Y.y
  symm : Packet.FSymm (m := b.page) Y.F
  lock : buzz o.rig t Y.y = buzz o.rig t k
  fletch : Fletch b s.widths A

/-- Shape and compatibility laws by coefficient. -/
structure Product (u : Packet b.page) (v : σ → Packet b.page) (S : Finset σ) :
    Prop extends Yield o s τ t
      (seedSlot o u v S) (mold o.rig t u v S) (eyeRet o t u v S) where
  moves : b.Moving u → (∀ i, b.Moving (v i)) → (mold o.rig t u v S).Moves b port
  pan : b.Moving u → (∀ i, b.Moving (v i)) → Pan b (eyeRet o t u v S)

/-- Two conjugate responses. As with jets, observations on the port. -/
structure Twins (Y Y' : Output (Fin (G.dim b.page))) (A A' : AirJet b.page) : Prop where
  y : companion Y.y = Y'.y
  F : companion Y.F = Y'.F
  H (a θ z) : z ∈ port → conj (Y.H a (θ,z)) = Y'.H a (θ,z)
  J (a z) : z ∈ port → conj (Y.J a z) = Y'.J a z
  G (ℓ a θ z) : z ∈ port → conj (Y.G ℓ a (θ,z)) = Y'.G ℓ a (θ,z)
  V (ℓ a z) : z ∈ port → conj (Y.V ℓ a z) = Y'.V ℓ a z
  eye (a) {p} : Walk b p → star (A a p) = A' a p

/-- Joint liftability, including dependence on the observation point. -/
structure Parade {X R : Type} [Reps X R] (Y : X → Output (Fin (G.dim b.page)))
    (A : X → AirJet b.page) : Prop where
  y : LiftsPacket (m := b.page) (fun x => (Y x).y)
  F : LiftsPacket (m := b.page) (fun x => (Y x).F)
  H : LiftsOn (fun z : X × Air × _ => (Y z.1).H z.2.1 z.2.2) {z | z.2.2.2 ∈ port}
  J : LiftsOn (fun z : X × Air × _ => (Y z.1).J z.2.1 z.2.2) {z | z.2.2 ∈ port}
  G (ℓ) : LiftsOn (fun z : X × Air × _ => (Y z.1).G ℓ z.2.1 z.2.2) {z | z.2.2.2 ∈ port}
  V (ℓ) : LiftsOn (fun z : X × Air × _ => (Y z.1).V ℓ z.2.1 z.2.2) {z | z.2.2 ∈ port}
  eye : LiftsOn (fun z : X × Air × _ => A z.1 z.2.1 z.2.2) {z | Walk b z.2.2}

/-- Baseline observations upon zero retained input. -/
structure Pilot : Prop where
  y : (pour o.rig t 0).y = 0
  F (a) : (pour o.rig t 0).F a = inert (Raw.E o.oracle.Λ (o.oracle.venue a))
  H (a θ z) : z ∈ port → (pour o.rig t 0).H a (θ,z) = Score.Q (o.oracle.venue a) z
  J (a z) : z ∈ port → (pour o.rig t 0).J a z = Score.Q (o.oracle.venue a) z
  F_vac (a θ x) : Fuzzy |b.ann.level x| (10*b.dial.Hdiam) →
    (pour o.rig t 0).F a (θ,x) = 0
  F_zero {p} : Walk b p → ∀ a θ, (pour o.rig t 0).F a (θ,b.ann.pocketChart p) = 0
  eye {p} : Walk b p → ∀ a, sight b (pour o.rig t 0).J a p = 0
  ice (a θ) : ice o t 0 a θ = o.oracle.venue a

/-! ## Thermal contract -/

/-- Economic part of the contract. -/
structure Rations : Prop where
  y : Calorie b hut packetSpec (fun u => (pour o.rig t u).y)
    (fun _ _ u v S => (mold o.rig t u v S).y)
  F : Calorie b hut packetSpec (fun u => (pour o.rig t u).F)
    (fun _ _ u v S => (mold o.rig t u v S).F)
  H (a θ) {z} : z ∈ port → Calorie b hut scalarSpec
    (fun u => (pour o.rig t u).H a (θ,z))
    (fun _ _ u v S => (mold o.rig t u v S).H a (θ,z))
  J (a) {z} : z ∈ port → Calorie b hut scalarSpec
    (fun u => (pour o.rig t u).J a z)
    (fun _ _ u v S => (mold o.rig t u v S).J a z)
  G (ℓ a θ) {z} : z ∈ port → Calorie b hut scalarSpec
    (fun u => (pour o.rig t u).G ℓ a (θ,z))
    (fun _ _ u v S => (mold o.rig t u v S).G ℓ a (θ,z))
  V (ℓ a) {z} : z ∈ port → Calorie b hut scalarSpec
    (fun u => (pour o.rig t u).V ℓ a z)
    (fun _ _ u v S => (mold o.rig t u v S).V ℓ a z)
  eye (a) {p} : Walk b p → ∀ i, Calorie b hut scalarSpec
    (fun u => sight b (pour o.rig t u).J a p i)
    (fun _ _ u v S => eyeRet o t u v S a p i)
  lifts {σ : Type} [Finite σ] {X R : Type} [Reps X R] [Tabular X]
      {u : X → Packet b.page} {v : σ → X → Packet b.page} :
    (∀ x, Kindling b hut (u x)) → LiftsPacket u → (∀ i, Bunch hut (v i)) →
    ∀ S, Parade o
      (fun x => mold o.rig t (u x) (fun i => v i x) S)
      (fun x => eyeRet o t (u x) (fun i => v i x) S)

/-- Full contract at a scan and retention. -/
structure Thermal : Prop extends Rations o s τ t where
  lit : (hut).Lit (o.rig.furnace t) .bare
  wild {v} : MetB hut v → (hut).Wild v.split
  wave_met {y} : (hut).Wave y → Packet.Met hut y
  paid {u} : Kindling b hut u →
    (hut).Paid (o.rig.furnace t) .bare (u.spill o.oracle.venue)
  buzzer (r) : Buzzer o s τ r
  quiver : QuiverLaw o
  fletch {J : Air → OH} :
    (hut).Nice (o.rig.furnace t) (fun a => inert (J a)) →
    Fletch b s.widths (sight b J)

  nominal : Pilot o t
  /-- First visible coefficient enters the axial jet linearly. -/
  refract {σ : Type} [Finite σ] {v : σ → Packet b.page} {S : Finset σ} :
    (∀ i, MetB hut (v i)) → S.Nonempty → ∀ (a : Air) ⦃p⦄, Walk b p →
    (∀ T ⊂ S, T.Nonempty →
      ∀ z ∈ port, z.1 = b.ann.pocketChart p → (mold o.rig t 0 v T).J a z = 0) →
    eyeRet o t 0 v S a p = Ark.straight b.yr b.ann p
      (fun q => (mold o.rig t 0 v S).J a (b.ann.pocketChart p,q))

  frozen {u v} : Kindling b hut u → MetB hut v →
    Frozen o s τ t u v
      (mold o.rig t u (fun _ : Unit => v) Finset.univ).y
      (mold o.rig t u (fun _ : Unit => v) Finset.univ).F
  frozen_unique {u v y F} : Kindling b hut u → MetB hut v →
    Frozen o s τ t u v y F →
      y = (mold o.rig t u (fun _ : Unit => v) Finset.univ).y ∧
      F = (mold o.rig t u (fun _ : Unit => v) Finset.univ).F

  fee (a) {p} : Walk b p → ∀ i, Calorie b hut scalarSpec
    (fun u => feeZ b (arrow b (pour o.rig t u).J) a p i)
    (fun _ _ u v S => feeZ b (ticketRet o t u v S) a p i)
  companion {σ : Type} [Finite σ] {u u'} {v v' : σ → Packet b.page} :
    Kindling b hut u → Kindling b hut u' →
    (∀ i, MetB hut (v i)) → (∀ i, MetB hut (v' i)) →
    companion u = u' → (∀ i, companion (v i) = v' i) →
    ∀ S, Twins o (mold o.rig t u v S) (mold o.rig t u' v' S)
      (eyeRet o t u v S) (eyeRet o t u' v' S)
  mold {σ : Type} [Finite σ] {u} {v : σ → Packet b.page} :
    Kindling b hut u → (∀ i, MetB hut (v i)) →
    ∀ S, Product o s τ t u v S

/-! ## Some consequences and restatements -/

variable {o s τ t}

theorem Thermal.stable (T : Thermal o s τ t) :
    (hut).space.Stable :=
  T.lit.full.stable

theorem Thermal.zero (T : Thermal o s τ t) :
    Kindling b hut 0 :=
  ⟨T.wave_met T.lit.wild_zero.wave, .zero⟩

theorem Thermal.pos (T : Thermal o s τ t) :
    0 < b.f :=
  T.y.pos

theorem Thermal.ice_zero (T : Thermal o s τ t) (a θ) :
    ice o t 0 a θ = o.oracle.venue a :=
  T.nominal.ice a θ

omit [Socket] in
theorem Pilot.arrow (h : Pilot o t) {p} (hp : Walk b p) (a) :
    arrow b (pour o.rig t 0).J a p = 0 :=
  h.eye hp _

theorem Thermal.ticket_nominal (T : Thermal o s τ (.mac none)) {p}
    (hp : Walk b p) (a) : ticket o 0 a p = 0 :=
  T.nominal.arrow hp a

theorem Thermal.frozen_zero (T : Thermal o s τ t)
    {v y F} (h : Frozen o s τ t 0 v y F) :
    F = libra o.rig (center v + y) := by
  funext a
  ext1 ⟨θ,x⟩
  exact congrFun (by simpa only [T.ice_zero] using h.lin a θ) x

theorem Rations.arrow (T : Rations o s τ t) (a) {p} (hp : Walk b p) (i) :
    Calorie b hut scalarSpec
      (fun u => arrow b (pour o.rig t u).J a p i)
      (fun _ _ u v S => ticketRet o t u v S a p i) :=
  T.eye _ hp i

theorem Product.flight {u} {v : σ → Packet b.page} {S}
    (h : Product o s τ t u v S) (hu : b.Moving u) (hv : ∀ i, b.Moving (v i)) :
    Flight b s.widths (ticketRet o t u v S) :=
  h.fletch.flight (h.pan hu hv)

theorem Thermal.refract_ticket (T : Thermal o s τ t)
    [Finite σ] {v : σ → Packet b.page} (hv : ∀ i, MetB hut (v i))
    {S : Finset σ} (hs : S.Nonempty) (a) {p} (hp : Walk b p)
    (h : ∀ S' ⊂ S, S'.Nonempty → ∀ z ∈ port, z.1 = b.ann.pocketChart p →
      (Kiln.mold o.rig t 0 v S').J (Sky.rest a) z = 0) :
    ticketRet o t 0 v S a p = bolt b (Kiln.mold o.rig t 0 v S).J a p :=
  T.refract hv hs _ hp h

theorem Thermal.eye_zero (T : Thermal o s τ t)
    [Finite σ] {v : σ → Packet b.page} (hv : ∀ i, MetB hut (v i))
    {S : Finset σ} (a) {p} (hp : Walk b p)
    (h : ∀ S' ⊆ S, S'.Nonempty → ∀ z ∈ port, z.1 = b.ann.pocketChart p →
      (Kiln.mold o.rig t 0 v S').J a z = 0) :
    eyeRet o t 0 v S a p = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [eyeRet_empty, T.nominal.eye hp]
  rw [T.refract hv hs a hp (fun _ hk => h _ hk.1)]
  exact T.quiver.straight_zero hp fun q hq =>
    h _ (Finset.Subset.refl S) hs _ ((T.quiver.aperture ..).mpr hq) rfl

theorem Thermal.ticket_zero (T : Thermal o s τ t)
    [Finite σ] {v : σ → Packet b.page} (hv : ∀ i, MetB hut (v i))
    {S : Finset σ} (a) {p} (hp : Walk b p)
    (h : ∀ S' ⊆ S, S'.Nonempty → ∀ z ∈ port, z.1 = b.ann.pocketChart p →
      (Kiln.mold o.rig t 0 v S').J (Sky.rest a) z = 0) :
    ticketRet o t 0 v S a p = 0 :=
  T.eye_zero hv _ hp h

omit [Socket] in section

variable {Y Y' : Output (Fin (G.dim b.page))} {A A' : AirJet b.page}

theorem Twins.ticket (h : Twins o Y Y' A A') (a) {p} (hp : Walk b p) :
    star (restJet A a p) = restJet A' a p :=
  h.eye _ hp

theorem Twins.fee (h : Twins o Y Y' A A') (a) {p} (hp : Walk b p) :
    star (feeZ b (restJet A) a p) = feeZ b (restJet A') a p := by
  change star (feeZ b (restJet A)) a p = _
  rw [← feeZ_star]
  exact feeZ_congr hp fun _ hq => h.ticket _ hq

theorem Twins.realWalk (h : Twins o Y Y' A A) :
    RealWalk b (restJet A) := by
  intro p hp a i
  have : (conj (restJet A a p i)).im = (restJet A a p i).im :=
    congrArg KC.im (congrFun (h.ticket a hp) i)
  rw [KC.conj_im] at this
  exact neg_eq_self.mp this

end

/-! ### Families -/

variable {X R : Type} [Reps X R]

omit [Socket] in section

variable {Y : X → Output (Fin (G.dim b.page))} {A : X → AirJet b.page}

theorem Parade.ticket (h : Parade o Y A) :
    LiftsOn (fun z : X × K × _ => restJet (A z.1) z.2.1 z.2.2)
      {z | Walk b z.2.2} :=
  h.eye.comp (LiftsOn.id.fst.pair
    ((LiftsOn.id.snd.fst.post lift_rest).pair LiftsOn.id.snd.snd)) (fun _ => id)

theorem Parade.fee [IntegrationTheory] [GenericTheory]
    (h : Parade o Y A) :
    LiftsOn (fun z : X × K × _ => feeZ b (restJet (A z.1)) z.2.1 z.2.2)
      {z | Walk b z.2.2} :=
  lift_feeZ LiftsOn.id.snd.fst LiftsOn.id.snd.snd (fun _ => id)
    (h.ticket.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) (fun _ hz => hz.2))

end

/-! ### Zeroth order -/

theorem Rations.lifts_pour (T : Rations o s τ t)
    [Tabular X] {u : X → Packet b.page}
    (hu : ∀ x, Kindling b hut (u x)) (hl : LiftsPacket u) :
    Parade o (fun x => pour o.rig t (u x)) (fun x => sight b (pour o.rig t (u x)).J) := by
  simpa only [mold_empty, eyeRet_empty] using T.lifts hu hl
    (v := fun _ : Empty => 0) (fun i => nomatch i) ∅

theorem Thermal.moves (T : Thermal o s τ t)
    {u} (hu : Kindling b hut u) (hm : b.Moving u) :
    (pour o.rig t u).Moves b port := by
  simpa only [mold_empty] using
    (T.mold hu (v := fun _ : Empty => 0) (fun i => nomatch i) ∅).moves hm (fun i => nomatch i)

theorem Thermal.pan (T : Thermal o s τ t)
    {u} (hu : Kindling b hut u) (hm : b.Moving u) :
    Pan b (sight b (pour o.rig t u).J) :=
  T.quiver.pan (T.moves hu hm).J

theorem Thermal.companion_pour (T : Thermal o s τ t)
    {u u'} (hu : Kindling b hut u) (hu' : Kindling b hut u')
    (he : Kiln.companion u = u') :
    Twins o (pour o.rig t u) (pour o.rig t u')
      (sight b (pour o.rig t u).J) (sight b (pour o.rig t u').J) := by
  simpa only [mold_empty, eyeRet_empty] using T.companion hu hu'
    (fun _ : Unit => hu.metB) (fun _ => hu'.metB) he (fun _ => he) ∅

theorem Thermal.pour (T : Thermal o s τ t) {u} (hu : Kindling b hut u) :
    Yield o s τ t u.split.2 (pour o.rig t u) (sight b (pour o.rig t u).J) := by
  simpa only [mold_empty, eyeRet_empty, seedSlot, Butterfly.slot_empty, Packet.spill] using
    (T.mold hu (fun _ : Unit => hu.metB) ∅).toYield

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
