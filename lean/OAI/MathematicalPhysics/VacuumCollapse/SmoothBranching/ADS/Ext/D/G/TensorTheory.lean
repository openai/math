module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.TensorLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Nylon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core

/-!
# Transition kernels: tensor step

Compare ADS dann (using the transition engine for the pocket),
bchirp (effective kernels with ruling movements), F.C on
effective kernels and phase labels.

Here is the part of the calculation assembling scalar fields
for the whole packet, after analyzing single colors.
`Tensor` collects the interface.

* Closure for the transition oscillator operations. They act
  sectorwise (`Cipher`); in pure sectors we need invariance under
  transport, in others just certain mask operations and
  multipliers.
* Pulse transmission: earlier ruling integrations on active
  fields are harmless in the grammar (a nonstationary-phase
  argument, here allowing our full collection of colors and
  length scales).
* Twisting (extra clock at a single frequency), for combining the
  transition engine with axial reduction.
* Warm grammar assembly from one-color activations.
* Especially: inserting the transition packet into the stack,
  proving also the width and grammar achievements with movement
  tickets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Octave

open DSL ZoomCalc Lyre

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {m : Menu} {σ α β ρ : Type} {ι : α → Type}

abbrev MFields (β : Type) (ι : α → Type) (ρ : Type) :=
  β → Site ι ρ → KM

variable [LinearOrder α]

namespace Stop

variable (u : Stop m ι) (Kop : Axis.Kernel (Fin (dim m)))

/-- Kernel response at this stop. -/
def play (y : MFields β ι ρ) : MFields β ι ρ :=
  fun b z => Lyre.play Kop (u.focus y b z.1) (u.dialAt z.1, z.2)

/-- Fix also the spectators. -/
def view {B : Type} (y : β → Site ι ρ → B) (b : β) (θ : Clocks ι) (v : ρ → K) :
    Tone m × K4 → B :=
  fun z => y b (u.set θ z.1, v, z.2)

theorem view_play (y : MFields β ι ρ) (b θ v) :
    u.view (u.play Kop y) b θ v = Kop.play (u.view y b θ v) := by
  funext z
  unfold view Stop.play focus
  simp only [set_set, dialAt_set]
  rfl

end Stop

/-- Localized twist. -/
structure Dye (β ρ : Type) where
  zone : Set (β × (ρ → K) × K4)
  phase : Ground β ρ

namespace Console

variable (c : Console m β ρ) (u : Stop m ι)

/-- Active fields in a space. -/
abbrev On (V : FieldSpace β ι ρ) (y) := V y ∧ c.Active u y

abbrev Part (V : FieldSpace β ι ρ) (y : MFields β ι ρ) :=
  ∀ i j, c.On u V (fun b z => y b z i j)

/-- Joint liftability ingredients. -/
structure Wired : Prop where
  C : Nylon c.kit.harp.C
  T : Nylon c.kit.harp.T
  buzz : Nylon c.kit.buzz

/-- Credentials to use a twist. -/
structure CanDye (η : K) (d : Dye β ρ) : Prop where
  int : IntK η
  band : c.skin.band η
  zero : η = 0 → d.zone = Set.univ ∧ d.phase = 1
  lifts (b) : Lifts (d.phase b)
  hol (b z) : HolAt (d.phase b) z
  unit (b z) : (b, z) ∈ d.zone → d.phase b z * star (d.phase b z) = 1
  apron (b v x) : η ≠ 0 → x ∈ c.area → (b, v, x) ∈ d.zone → x ∈ c.skin.apron
  off (b v x) : (b, v, x) ∉ d.zone → NearZ x {t | (b, v, t) ∉ d.zone}
  width (b v x) : x ∈ c.area → Hol (fun t => d.phase b (v, t)) (disc c.cost x)
  dx (i) : ∃ r, c.air r ∧ ∀ b z, (b, z) ∈ d.zone →
    d.phase.dx i b z = r b z * d.phase b z

end Console

namespace Dye

variable (d : Dye β ρ) (u : Stop m ι) (η : K)

/-- Input supported in the zone. -/
def Admitted (y : Sheet β ι ρ) : Prop :=
  ∀ b z, y b z ≠ 0 → (b, z.2) ∈ d.zone

def color : Sheet β ι ρ :=
  fun b z => waveZ (Console.rest m η) (u.dialAt z.1) * d.phase b z.2

/-- Twist a space by acting on the supported fields. -/
def twist (V : FieldSpace β ι ρ) : FieldSpace β ι ρ :=
  fun y => ∃ w, V w ∧ d.Admitted w ∧ y = d.color u η * w

end Dye

/-! ## Assembly from single colors -/

namespace Console

variable (c : Console m β ρ) (u : Stop m ι)
  (l : Sleeve β ι ρ) (D : Set (MI σ))

/-- Inclusion on each grade. -/
abbrev Includes (G T : Grammar σ β ι ρ) : Prop :=
  ∀ ⦃d⦄, d ∈ D → ∀ ⦃f⦄, T d f → G d f

/-- A least grammar containing the initial and one-color ones. -/
structure Mixture (s : Set (Hue m))
    (T : Grammar σ β ι ρ) (J : Hue m → Grammar σ β ι ρ) (G : Grammar σ β ι ρ) :
    Prop where
  warm : c.Warm u l D s T G
  includes (h) : h ∈ s → Includes D G (J h)
  least (G') : Alg D G' → Includes D G' T →
    (∀ h ∈ s, Includes D G' (J h)) → Includes D G' G

/-- Assembly assertion. -/
def Mixer : Prop :=
  ∀ s T J, c.Cold u l D T → (∀ h ∈ s, c.Bulb u l D h T (J h)) →
    ∃ G, c.Mixture u l D s T J G

end Console

/-! ## Packet insertion with tickets -/

open Score Set

/-- Use in the stack. `p` is the packet we want to insert,
assumed to have the one note. We use a room reserved for the
width cost. -/
structure Station (m : Menu) (t : Tune) (β ρ : Type) where
  p : t.Packet
  room : Room β ρ
  console : Console m β ρ
  stop : Stop m t.key
  sleeve : Sleeve β t.key ρ
  live : Set (Hue m)
  color : Hue m → t.Color

namespace Station

variable {t : Tune}
  (s : Station m t β ρ) (B : Board t σ β ρ)

abbrev Cards := Ticket t.Color B.cap

/-- Refilled ticket. -/
def cool (q : Cards B) (d : MI σ) : Cards B :=
  Ticket.refill q {i | s.p ≤ i.packet} (B.count d)

def cooled (T : B.Page) : B.Page :=
  fun q d => T (s.cool B q d) d

/-- Cardinal compatibility. -/
structure Here : Prop where
  pre : s.p.pre = Iio s.stop.note
  post : s.p.post = Iic s.stop.note
  cut : s.sleeve.pre = s.p.pre
  fee : s.sleeve.fee ≤ s.room.fee
  shutter (b) : s.console.skin.shutter ⊆ s.room.area b
  color (h) : h ∈ s.live → s.p ≤ (s.color h).packet

structure Prepared : Prop where
  here : s.Here
  ok : B.OK
  room : B.RoomOK s.room
  framed : s.console.Framed
  calm : s.console.Calm s.stop s.sleeve
  earlier (i op) : op ∈ B.earlier (Iio s.p) i →
    ∃ e : Palette β ρ, s.console.Mate e ∧ op ∈ e.edges

/-- Hypotheses on the slower side. -/
structure Later (T : B.Page) : Prop where
  at_post : B.At (Iic s.p) T
  cold (q) : s.console.Cold s.stop s.sleeve B.D (T q)

/-- One-color grammars are needed at tickets that are active there.
Thus the ruling transport requirement naturally corresponds to
freely repeating a ruling move. -/
structure Bank (T : B.Page) (h : Hue m) (J : B.Page) : Prop where
  bulb (q : Cards B) : q.Active (s.color h) →
    s.console.Bulb s.stop s.sleeve B.D h (T q) (J q)
  mono (q q' : Cards B) : q.Active (s.color h) → q'.Active (s.color h) → q ≤ q' →
    B.sub (J q) (J q')

/-- The transition packet inserted, achieving one-color activations,
all at once (in particular generating products and derivatives). -/
structure Inserted (T : B.Page) (J : Hue m → B.Page) (G : B.Page) : Prop where
  at_pre : B.At (Iio s.p) G
  step : B.Step s.p s.room G T
  warm (q) : s.console.Warm s.stop s.sleeve B.D s.live (s.cooled B T q) (G q)
  achieve (q d h) : d ∈ B.D → h ∈ s.live → 0 < B.count d (s.color h) →
    ∀ y, J h ((s.cool B q d).step (s.color h)) d y → G q d y
  blue (q d) : d ∈ B.D → s.console.Blue s.stop 0 (G q d)

/-- Packet insertion assertion. -/
def Inserter : Prop :=
  ∀ T J, s.Later B T → (∀ h ∈ s.live, s.Bank B T h (J h)) →
    ∃ G, s.Inserted B T J G

end Station

/-! ## Interface -/

namespace Console

variable (c : Console m β ρ) (u : Stop m ι)

/-- Two fields agree on a sector. -/
def Agree (k : Tone m) (y w : Sheet β ι ρ) : Prop :=
  ∀ r, CartInt r → Like r k → u.coeff y r = u.coeff w r

/-- Properties of a slice. These do not require the pure ruling
stream criterion. -/
structure Partial (V : FieldSpace β ι ρ) : Prop where
  /-- Split off one sector. -/
  project {y} : V y → ∀ k, ∃ w, V w ∧ Sector u k w ∧ Agree u k w y
  /-- Membership can also be checked a sector at a time.
  Joint liftability is essential in this argument. -/
  decode {y} : Hull.Good y → u.Loop y →
    (∀ k, CartInt k → u.coeff y k ≠ 0 → ∃ w, V w ∧ Agree u k w y) → V y
  /-- Transmission through faster packets. -/
  pulse {e} : c.Mate e → ∀ {op}, op ∈ e.edges →
    ∀ {y}, c.On u V y → c.On u V (op y)
  /-- Vanishing for long moves, by nonstationary phase. -/
  pulse_long {e} : c.Mate e → ∀ {mve : Move}, mve.Legal e.band →
    Low (c.f * (db m * Design.c 7)) mve.scale →
    ∀ {y}, c.On u V y → e.apply mve y = 0
  buzz : c.Wired → ∀ {y}, c.Part u V y →
    c.Part u V (u.play c.kit.buzz y)

/-- Full oscillator responses. -/
structure Full (V : FieldSpace β ι ρ) : Prop where
  C {y} : c.Part u V y → c.Part u V (u.play c.kit.harp.C y)
  T {y} : c.Part u V y → c.Part u V (u.play c.kit.harp.T y)

structure Ready : Prop where
  pale {η V} : c.Pale u η V → c.Partial u V
  full : c.Wired → ∀ {η V}, c.Blue u η V → c.Full u V
  dye {η d} : c.CanDye η d → ∀ {V}, c.Pale u 0 V → c.Pale u η (d.twist u η V)

end Console
end Octave
end

section

open Octave ZoomCalc

/-- Tensor argument for transition kernels. -/
class Tensor : Prop where
  ready : ∀ [Request] [Design] [Forecast] [Zoom] [E.Size]
    {m : Menu} {α β ρ : Type} {ι : α → Type} [LinearOrder α]
    [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
    {c : Console m β ρ} (u : Stop m ι), c.Framed → c.Ready u
  mixer : ∀ [Request] [Design] [Forecast] [Zoom] [E.Size]
    {m : Menu} {σ α β ρ : Type} {ι : α → Type} [LinearOrder α]
    [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [Finite σ]
    {c : Console m β ρ} {u : Stop m ι} {l} (D : Set (MI σ)),
    c.Framed → c.Calm u l → c.Mixer u l D
  inserter : ∀ [Request] [Design] [Forecast] [Zoom] [E.Size]
    {m : Menu} {t : Tune} {σ β ρ : Type} [Finite ρ] [Finite σ]
    {s : Station m t β ρ} {B : Score.Board t σ β ρ},
    s.Prepared B → s.Inserter B

end

namespace Octave

open DSL ZoomCalc Lyre

variable [Request] [Design] [Forecast] [Zoom] [E.Size]
variable {m : Menu} {σ α β ρ : Type} {ι : α → Type}
variable [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]

namespace Console

variable {c : Console m β ρ} {u : Stop m ι}
  {V W : FieldSpace β ι ρ} {η : K}

section

variable {y : Sheet β ι ρ}

/-- An auxiliary spectral-invariance hypothesis: diagonal
operations whose result belongs to V will preserve W there. -/
def Diagonal (u : Stop m ι) (V W : FieldSpace β ι ρ) : Prop :=
  ∀ ⦃y z⦄, V y → W y → V z →
    (∀ k, CartInt k → ∃ r : KC, u.coeff z k = r • u.coeff y k) → W z

variable [FourierTheory] [IntegrationTheory] [HullTheory]
  [ArcTheory] [ChirpPair.CloudTheory]

theorem Pale.restrict' (v : c.Pale u η V)
    (w : Crew c.air (fun y => V y ∧ W y)) (d : Diagonal u V W) :
    c.Pale u η (fun y => V y ∧ W y) where
  crew := w
  coat h := v.coat h.1
  panel a :=
    { knot := by
        intro y h ξ
        have z := (v.panel a).knot h.1 ξ
        exact ⟨z, d h.1 h.2 z (fun _ hk => ⟨_, u.coeff_turn (v.crew.good h.1)
          (v.coat h.1).loop _ hk⟩)⟩
      mask := by
        intro T k y h b
        have z := (v.panel a).mask k h.1 b
        refine ⟨z, d h.1 h.2 z ?_⟩
        obtain ⟨_, e⟩ := k.multiplier
        exact fun _ hk => ⟨_, e y (v.crew.good h.1) (v.coat h.1).loop
          (v.crew.hol h.1) (v.crew.good z) _ hk⟩ }

/-- Intersect with another space, spectrally invariant. -/
theorem Pale.restrict (v : c.Pale u η V)
    (w : Crew c.air W) (d : Diagonal u V W) :
    c.Pale u η (fun y => V y ∧ W y) :=
  v.restrict'
    { toStable := v.crew.toStable.and w.toStable
      mul := fun hp h => ⟨v.crew.mul hp h.1, w.mul hp h.2⟩
      dx := fun h i => ⟨v.crew.dx h.1 i, w.dx h.2 i⟩
      hol := fun h => w.hol h.2 }
    d

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] [FourierTheory]
  [IntegrationTheory] [HullTheory] [ArcTheory] [ChirpPair.CloudTheory] in
theorem coeff_mul (p : Ground β ρ) (k) :
    u.coeff (p.inert * y) k = p.inert * u.coeff y k := by
  have h : u.Still p.inert := fun _ => rfl
  rw [mul_comm, h.coeff_mul, mul_comm]

/-- Can restrict to any spectral support. -/
theorem Pale.modes (v : c.Pale u η V) (P) :
    c.Pale u η (fun y => V y ∧ u.Modes y P) := by
  refine v.restrict'
    { toStable := u.stable_modes v.crew.toStable P
      mul := fun hp hy => ⟨v.crew.mul hp hy.1, fun _ hk n =>
        hy.2 _ hk fun e => n (by rw [coeff_mul, e, mul_zero])⟩
      dx := ?_
      hol := fun hy => v.crew.hol hy.1 }
    ?_
  · intro y hy i
    have d := v.crew.dx hy.1 i
    refine ⟨d, fun _ hk n => hy.2 _ hk fun e => n ?_⟩
    rw [u.coeff_dx (v.crew.good hy.1) (v.crew.hol hy.1) i (v.crew.good d), e]
    funext b z; simp [Sheet.dx]
  · intro _ _ _ a _ d k hk n
    obtain ⟨_, h⟩ := d k hk
    exact a k hk fun e => n (by rw [h, e, smul_zero])

theorem Pale.on (v : c.Pale u η V) : c.Pale u η (c.On u V) := v.modes _

end

omit [Finite α] [∀ a, Finite (ι a)] [Finite ρ] in
/-- The full criterion after twist, from the pale one. Indeed a
nonzero whistle means no pure keys, and the pure stream requirement
is vacuous. -/
theorem Ready.dye_blue (r : c.Ready u) {d} (cD : c.CanDye η d) (v : c.Blue u 0 V) :
    c.Blue u η (d.twist u η V) := by
  by_cases h : η = 0
  swap
  · exact blue_of_whistle (r.dye cD v.toPale) h
  subst η
  have all (y : Sheet β ι ρ) : d.Admitted y := by
    intro b z _
    rw [(cD.zero rfl).1]
    exact Set.mem_univ _
  have one : d.color u 0 = 1 := by
    funext b z
    simp [Dye.color, (cD.zero rfl).2]
  have e : d.twist u 0 V = V := by
    funext y
    simp [Dye.twist, one, all]
  rw [e]; exact v

end Console

namespace Station

omit [Finite ρ]

open Console Score Set

variable {t : Tune} {s : Station m t β ρ} {B : Board t σ β ρ} {T : B.Page}

/-- Later hypotheses from reaching width, containing ground,
and staying within the ambient algebra. -/
theorem Here.later (h : s.Here)
    (hf : s.room.entry ≤ s.sleeve.fee)
    (hb : B.w ≤ s.sleeve.bulk)
    (a : B.At (Iic s.p) T)
    (w : Reach B.D s.room.entry s.room.area (T ⊤))
    (base : ∀ p, s.console.air p → (T 0).base p)
    (g : ∀ ⦃d⦄, d ∈ B.D → ∀ ⦃y⦄, T ⊤ d y → s.sleeve.breeze y) :
    s.Later B T where
  at_post := a
  cold q :=
    let t := a.theory.sound q
    { sound := by
        rw [h.cut]
        exact { t with
          cut := s.p.lower_pre
          free := fun hd hy b => (t.free hd hy b).mono s.p.pre_post }
      base := fun p hp =>
        a.theory.mono (fun _ => Fin.zero_le _) t.down.zero (base p hp)
      still := by
        intro d y hd hy
        exact s.stop.still_iff.mpr (fun b =>
          t.free hd hy b _ (show s.stop.note ∈ s.p.post by simp [h.post]))
      mild := by
        intro d y hd hy
        have top := a.theory.mono le_top hd hy
        refine ⟨g hd top, fun b z hz => ?_, fun b => ?_⟩
        · exact (w hd top (b,z.2.1) z.1 _ (h.shutter _ hz)).mono (disc_anti hf)
        · have r := a.vigil.uniform hd top b
          exact ⟨r.lifts, fun z => (r.hol z).mono (disc_anti hb)⟩ }

theorem cool_read (s : Station m t β ρ) (B : Board t σ β ρ) (d : MI σ) :
    s.cool B (Ticket.fresh B.cap (B.count d)) d = Ticket.fresh B.cap (B.count d) :=
  Ticket.refill_fresh

theorem Here.active (h : s.Here) (a : B.OK)
    (q : Cards B) {d i} (hd : d ∈ B.D) (hi : i ∈ s.live)
    (pos : 0 < B.count d (s.color i)) :
    ((s.cool B q d).step (s.color i)).Active (s.color i) :=
  (Ticket.refill_enabled_of_mem (show s.color i ∈ {j | s.p ≤ j.packet}
    from h.color i hi) pos (a.counts.bound hd _)).active_step

/-- The read grammar (ticket from counts) achieves the same insertions. -/
theorem Inserted.achieve_read {J : Hue m → B.Page} {G : B.Page} (w : s.Inserted B T J G)
    {d h} (hd : d ∈ B.D) (hh : h ∈ s.live) (pos : 0 < B.count d (s.color h)) {y}
    (hy : J h ((Ticket.fresh B.cap (B.count d)).step (s.color h)) d y) :
    B.read G d y :=
  w.achieve _ _ _ hd hh pos y (by rw [cool_read]; exact hy)

end Station

namespace Console

variable {c : Console m β ρ} {u : Stop m ι}
  {V : FieldSpace β ι ρ} {η : K}
  {y : Sheet β ι ρ}

variable [FourierTheory] [IntegrationTheory] [HullTheory]
  [ChirpPair.CloudTheory]

/-- A mask harmonic reciprocal on a sector. -/
theorem Pale.recip (v : c.Pale u η V)
    (hy : V y) {k} (s : Sector u k y) {h} (n : h ∉ (score k).pegs) :
    ∃ w, V w ∧ Sector u k w ∧ ∀ r, CartInt r →
      u.coeff w r = (((score r).mask h : KC)⁻¹) • u.coeff y r := by
  let I : KC := KC.I * 2 * K.pi
  have ne : I ≠ 0 := by simp [I, KC.I_ne_zero, K.pi_ne_zero]
  let w := I • u.prim h y
  have e r (hr : CartInt r) :
      u.coeff w r = (((score r).mask h : KC)⁻¹) • u.coeff y r := by
    rw [Stop.coeff_smul, u.coeff_prim h (v.crew.good hy) (v.coat hy).loop hr,
      pin_mask (k := r), mul_inv, smul_smul, ← mul_assoc, mul_inv_cancel₀ ne, one_mul]
  have b := s.blank (v.crew.good hy) (v.coat hy).loop n
  refine ⟨w, v.crew.smul _ ((v.panel h).mask .prim hy b), ?_, e⟩
  intro r hr p
  exact s r hr (fun q => p (by rw [e r hr, q, smul_zero]))

/-- Multipliers for optics. -/
theorem Partial.multiply (p : c.Partial u V) (v : c.Pale u η V)
    (gy : Hull.Good y) (ly : u.Loop y)
    (ok : ∀ k, CartInt k → u.coeff y k ≠ 0 → ∃ w, V w ∧ (
      (∃ a : KC, ∀ r, CartInt r → Like r k →
        u.coeff y r = a • u.coeff w r) ∨
      (∃ (a : KC), ∃ h, h ∉ (score k).pegs ∧ ∀ r, CartInt r → Like r k →
        u.coeff y r = (a / (score r).mask h) • u.coeff w r))) :
    V y := by
  apply p.decode gy ly
  intro k hk n
  obtain ⟨w, hw, ⟨a, e⟩ | ⟨a, h, nh, e⟩⟩ := ok k hk n
  · exact ⟨_, v.crew.smul a hw, fun r hr q => by rw [e r hr q, Stop.coeff_smul]⟩
  · obtain ⟨s, hs, sk, se⟩ := p.project hw k
    obtain ⟨z, hz, _, ze⟩ := v.recip hs sk nh
    exact ⟨_, v.crew.smul a hz, fun r hr q => by
      rw [e r hr q, Stop.coeff_smul, ze r hr, se r hr q, smul_smul, div_eq_mul_inv]⟩

end Console

end Octave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
