module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Paint
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.SeedResponse
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-! ## Exact delivery at one label -/

lemma Packet.early {δ R f} (hf : Packet δ R f) {x} (hx : x < δ) :
    f x = 0 ∧ dirDerivWithin univ 1 f x = 0 := by
  have e : EqOn f (fun _ => 0) (Iio δ) :=
    fun _ hy => hf.compact _ fun h => not_le_of_gt hy h.1
  exact ⟨e hx, (dirDerivWithin_congr_open isOpen_Iio hx e _).trans (dirDerivWithin_const ..)⟩

lemma Pool.early {δ R f g} (hf : Packet δ R f) (hg : Packet δ R g) {p : Pool}
    (hx : p.s < δ) : p.bulletin (f p.s) (dirDerivWithin univ 1 g p.s) = 0 := by
  rw [(hf.early hx).1, (hg.early hx).2]
  simp [bulletin, channels]

namespace Scroll
variable (r : Scroll)

/-- One un-erased profile. -/
abbrev Seed := Packet r.delay (8 * r.reach)

/-- Address profile: with q the node and σ the sign,
up to quadrature weight it is precisely q f + σ l g,
except for applying the eraser to both seeds. -/
def letter (f g : 𝓡 → 𝓡) (i x : 𝓡) :=
  weight i * (node i * erase r.reach f x + sign i * r.l * erase r.reach g x)

/-- Evaluate at absolute slope p. -/
def post (s : Seat) (f g : 𝓡 → 𝓡) (i p : 𝓡) :=
  r.letter f g i (s.Address r.a (r.beats.rate i) p)

/-- Realized bulletin by the two seeds (even at arbitrary times in the history). -/
def report (s : Seat) (f g : 𝓡 → 𝓡) (t : 𝓡) : Triad :=
  let p := s.pool r.a t
  p.bulletin (f p.s) (dirDerivWithin univ 1 g p.s)

lemma post_zero (s) : r.post s (fun _ => 0) (fun _ => 0) = 0 := by
  funext i p
  simp [post, letter, erase_zero]

variable {r} {D : Set 𝓡} {s : Seat} {m : Mesh} {P : ℝ} {f g : 𝓡 → 𝓡} {t i : 𝓡}

namespace Stamp
variable (h : r.Stamp D s m P)
include h

lemma rates (hi : i ∈ r.beats.keys) :
    |r.beats.rate i| * (node i / r.l) = 1 ∧ r.beats.rate i * (node i / r.l) = sign i := by
  have e : r.l / node i * (node i / r.l) = 1 := by
    field_simp [h.l_pos.ne', (node_pos hi).ne']
  rw [rate, abs_mul, sign_abs, abs_of_pos (div_pos h.l_pos (node_pos hi)),
    one_mul, e, mul_assoc, e, mul_one]
  exact ⟨rfl, rfl⟩

lemma rate_ne (hi : i ∈ r.beats.keys) : r.beats.rate i ≠ 0 :=
  abs_ne_zero.mp (left_ne_zero_of_mul ((h.rates hi).1.trans_ne one_ne_zero))

variable (seat : s.Good D)

include seat in
lemma window (ht : t ∈ D) : (s.pool r.a t).s ≤ r.reach := by
  rcases le_total t r.a with e | e
  · exact (sub_nonpos.mpr (seat.time_mono ht h.a e)).trans h.reach_pos.le
  exact h.addresses _ ht e

include seat in
lemma height (ht : t ∈ D) (hi : i ∈ r.beats.keys) :
    (s.pool r.a t).ht (node i / r.l) ≠ 0 :=
  (mul_pos (div_pos (node_pos hi) h.l_pos) (seat.r_pos ht)).ne'

variable (hf : r.Seed f) (hg : r.Seed g)
include hf hg

include seat in
lemma early (ht : t ∈ D) (he : t ≤ r.a) : r.report s f g t = 0 :=
  Pool.early hf hg ((sub_nonpos.mpr (seat.time_mono ht h.a he)).trans_lt h.delay_pos)

lemma packet (i) : Packet r.delay (100 * r.reach) (r.letter f g i) :=
  (((hf.erased h.reach_pos).mul _).add ((hg.erased h.reach_pos).mul _)).mul _

lemma license {p : 𝓡} (hp : p ∉ r.licenses s i) : r.post s f g i p = 0 :=
  (h.packet hf hg i).limits h.delay_pos _ hp

include seat

lemma stamp_batch (ht : t ∈ D) (hi : i ∈ r.beats.keys) (T : Tap) :
    T.act (s.batch m (r.beats.rate i) (r.post s f g i) t) =
      weight i * (s.pool r.a t).code T (sign i) r.l (100 * r.reach)
        (erase r.reach f) (erase r.reach g) (node i) := by
  have w : P⁻¹ ^ 8 ≤ ‖r.delay‖ * ‖r.beats.rate i‖ := by
    have hd := norm_pos_iff.mpr h.delay_pos.ne'
    rw [show ‖r.beats.rate i‖ = ‖r.l‖ from norm_slowBeats hi]
    trop [h.prices, h.sizes.2.2, h.resolves.one_lt, hd]
  have pack := h.packet hf hg i
  obtain ⟨_, gl⟩ := pack.glide
  refine (Pool.response h.resolves hi (h.rates hi).1 (h.rates hi).2 ht
    (seat.D_pos ht).ne' (seat.r_pos ht).ne'
    (mul_nonneg (by norm_num) h.reach_pos.le) (fun _ hp => hp)
    w gl (pack.limits h.delay_pos) T).trans ?_
  exact Pool.debit (hf.erased h.reach_pos).ni (hg.erased h.reach_pos).ni
    (h.height seat ht hi) _ _ _ _

lemma far_batch (ht : t ∈ D) (hi : i ∈ r.beats.keys) (T : Tap)
    (hs : ‖r.l‖ * ‖r.reach‖ <
      max ‖s.peak (r.beats.rate i) t - s.peak (r.beats.rate i) r.a‖ ‖(s.shape t).r‖) :
    T.act (s.batch m (r.beats.rate i) (r.post s f g i) t) = 0 := by
  let p := s.pool r.a t
  have hh := h.height seat ht hi
  have hgap : ‖r.reach‖ < max ‖p.center (sign i) (node i / r.l)‖ ‖p.ht (node i / r.l)‖ := by
    rw [Seat.peak_shift (h.rates hi).1 (h.rates hi).2] at hs
    change _ < max ‖_ * p.center _ _‖ ‖p.r‖ at hs
    unfold Pool.ht
    have hn : ‖r.beats.rate i‖ = ‖r.l‖ := norm_slowBeats hi
    trop [hs, hn, node_norm hi, norm_pos_iff.mpr h.l_pos.ne']
  rw [h.stamp_batch seat hf hg ht hi, Pool.code,
    Pool.far hf h.delay_pos h.reach_pos hh hgap, Pool.far hg h.delay_pos h.reach_pos hh hgap]
  simp

variable (hn : NearlyInternalOn (fun q => r.post s f g q.1 q.2) (r.beats.keys ×ˢ univ))
include hn

/-- Compute against a tap. Near regime: the clock sum
is a quadrature, evaluating to the report. Far regime:
each clock vanishes, and it's still early so the report
vanishes too. -/
theorem raw (ht : t ∈ D) : s.raw m r.beats (r.post s f g) t = r.report s f g t := by
  refine tap_ext fun T => ?_
  have ni := (seat.ni_batch (m := m) (c := r.beats) (ni_slowBeats _) hn).holdLeft ht
  rw [Seat.raw, ← isum_map ni (NearlyInternalOn.id.clm T.act) T.act.map_sub]
  rcases h.regimes t ht with e | ⟨he, e⟩
  · let p := s.pool r.a t
    let test := fun σ => p.code T σ r.l (100 * r.reach) (erase r.reach f) (erase r.reach g)
    refine (extrapolate (r := r) (g := test) (ni.clm T.act)
      (fun _ hi => h.stamp_batch seat hf hg ht hi T)).trans ?_
    have low := h.window seat ht
    unfold test
    rw [Packet.near (p := p) (hf.erased h.reach_pos) (hg.erased h.reach_pos)
        h.l_pos h.delay_pos (seat.r_pos ht) e T,
      (hg.erased_same h.delay_pos h.reach_pos low).2,
      (hf.erased_same h.delay_pos h.reach_pos low).1]
    rfl
  rw [h.early seat hf hg ht he.le]
  change _ = T.act 0
  rw [map_zero]
  exact (isum_congr (g := fun _ => 0)
    (fun i hi => h.far_batch seat hf hg ht hi T (e i hi))).trans (isum_zero ..)

theorem sent (ht : t ∈ D) :
    s.deliver m r.beats (r.post s f g) t = s.fill r.a (fun u => (r.report s f g u).1) 0 t := by
  have beats : NearlyInternalOn r.beats.rate r.beats.keys := ni_slowBeats _
  exact seat.reset beats hn h.a ht h.launch
    (fun _ hu => congrArg Prod.fst (h.raw seat hf hg hn hu))
    (fun _ hu le => (h.raw seat hf hg hn hu).trans (h.early seat hf hg hu le))

end Stamp

end Scroll
/-! ## Label families -/

open Matrix
open scoped Matrix.Norms.Elementwise

namespace Scroll

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {k : Run X} {x : X} {a t : 𝓡}

variable {X₀ : ℕ → Type} [Model X X₀]

variable {r : Scroll} {D : Set 𝓡} {s : X → Seat} {m : Mesh} {P H : ℝ}

/-- The nonempty case; then global conditions such as positivity
can be read off a stamp. -/
structure Live (r : Scroll) (k : Run X) (D : Set 𝓡) (s : X → Seat)
    (m : Mesh) (P H : ℝ) : Prop extends Green r k D s m P H where
  alive : k.land.dom.Nonempty

/-- A seed profile charged also when evaluated in land, through
motions of its address under budget. -/
structure Roll (r : Scroll) (S : MovingDomain.Sheet X) (H : ℝ) (f : X → 𝓡 → 𝓡) (A : ℝ) : Prop where
  ni : NearlyInternalOn (fun p => f p.1 p.2) (S.dom ×ˢ univ)
  seed : ∀ x ∈ S.dom, r.Seed (f x)
  fee : ∀ z, NearlyInternalOn z S.dom → Shift S z (‖r.delay‖ / H) →
    MovingDomain.LineExtensionBound S (fun x => f x (z x)) A

def send (r : Scroll) (s : X → Seat) (f g : X → 𝓡 → 𝓡) (x : X) :=
  r.post (s x) (f x) (g x)

/-- Realized active column before energy completion. -/
def readback (r : Scroll) (s : X → Seat) (f g : X → 𝓡 → 𝓡) (p : 𝓡 × X) :=
  (r.report (s p.2) (f p.2) (g p.2) p.1).1

namespace Live

variable (h : r.Live k D s m P H)
include h

lemma stamp : r.Stamp D (s h.alive.some) m P := h.shape _ h.alive.some_mem

lemma one_lt : 1 < H := h.old.one_lt
lemma pos : 0 < H := zero_lt_one.trans h.one_lt

lemma small : ‖r.delay‖ < ‖r.reach‖ :=
  h.stamp.sizes.1.trans_le h.stamp.sizes.2.1

lemma shorter : r.delay < r.reach :=
  col_lt h.stamp.reach_pos.le h.small

lemma last : r.b ∈ k.time.dom := h.tail _ h.stamp.b h.stamp.end_le

/-- The Fiducial data are just about peak positions; two
opposite clocks at the anchor already recover T and η there. -/
lemma anchor : NearlyInternalOn (fun x => (s x).time r.a) k.land.dom ∧
    NearlyInternalOn (fun x => ((s x).shape r.a).η) k.land.dom := by
  obtain ⟨i, hp, j, hm, e⟩ := r.opposite
  have np := (h.here _ hp).position.ni
  have nm := (h.here _ hm).position.ni
  refine ⟨((np.sub nm).mul (.const (2 * r.beats.rate i)⁻¹)).congr ?_,
    ((np.add nm).mul (.const (2 : 𝓡)⁻¹)).congr ?_⟩
  · intro x _
    dsimp only [Seat.peak]
    rw [e]
    have en := h.stamp.rate_ne hp
    field_simp
    ring
  · intro x _
    dsimp only [Seat.peak]
    rw [e]; ring

lemma addresses :
    NearlyInternalOn (fun p : X × 𝓡 × 𝓡 => (s p.1).Address r.a (r.beats.rate p.2.1) p.2.2)
      (k.land.dom ×ˢ (r.beats.keys ×ˢ univ)) := by
  have hn : NearlyInternalOn r.beats.rate r.beats.keys := ni_slowBeats _
  have nz := hn.liftLeft (t := (univ : Set 𝓡)) |>.liftRight (s := k.land.dom)
  exact (NearlyInternalOn.id.snd.snd.sub
    (h.anchor.2.liftLeft.add (nz.mul h.anchor.1.liftLeft))).div nz
    (fun _ hp => h.stamp.rate_ne hp.2.1)

lemma wiggle {i} (hi : i ∈ r.beats.keys) (p y) :
    Shift k.land (fun x => (s x).Address r.a (r.beats.rate i) p - y) (‖r.delay‖ / H) := by
  intro x v hr
  have n : ‖r.beats.rate i‖ = ‖r.l‖ := norm_slowBeats hi
  have bound : (‖r.delay‖ * ‖r.l‖ / H) * ‖(-(r.beats.rate i)⁻¹)‖ ≤ ‖r.delay‖ / H := by
    trop [h.pos, n]
  refine (((h.here i hi).shift x v hr |>.mul (.const _ _)).mono bound).congr
    (fun _ _ => ?_)
  dsimp only [Seat.Address]
  ring

variable {f g : X → 𝓡 → 𝓡} {A : ℝ} (hf : r.Roll k.land H f A) (hg : r.Roll k.land H g A)
variable [ModelVectorSpace X X₀]
include hf

lemma fare {i} (hi : i ∈ r.beats.keys) (p) :
    MovingDomain.LineExtensionBound k.land
      (fun x => erase r.reach (f x) ((s x).Address r.a (r.beats.rate i) p)) A := by
  have n := h.addresses.holdRight (y := (i, p)) ⟨hi, trivial⟩
  exact erase_fee hf.ni n
    (fun y => hf.fee _ (n.sub (.const _)) (h.wiggle hi p y)) _

include hg

/-- The address variation estimated in `wiggle` is within
the seed width. `fare` pays for the eraser too; it's a weighted
sum at shifted addresses (same variation). -/
lemma supply {C} (hc : ‖r.l‖ * A ≤ C) :
    Supply k.land r.beats.keys (fun x => r.licenses (s x)) (r.send s f g) C where
  ni := by
    let pair := NearlyInternalOn.id.fst.prod h.addresses
    have nf := (erase_ni hf.ni r.reach).comp pair (fun _ hp => ⟨hp.1, trivial⟩)
    have ng := (erase_ni hg.ni r.reach).comp pair (fun _ hp => ⟨hp.1, trivial⟩)
    exact ni_weight.liftLeft.liftRight.mul
      ((ni_node.liftLeft.liftRight.mul nf).add ((ni_sign.liftLeft.liftRight.mul (.const _)).mul ng))
  lanes i hi p := by
    have ff := h.fare hf hi p
    have fg := h.fare hg hi p
    unfold send post letter
    jets
    refine le_trans ?_ hc
    trop [h.stamp.sizes.2.2, sign_norm i, weight_norm hi, node_norm hi, ff.nonneg]
  license x hx i _ _ hp := (h.shape x hx).license (hf.seed x hx) (hg.seed x hx) hp

lemma realized (hx : x ∈ k.land.dom) (ht : t ∈ D) :
    (s x).deliver m r.beats (r.send s f g x) t =
      (s x).fill r.a (fun u => r.readback s f g (u, x)) 0 t :=
  (h.shape x hx).sent (h.scene x hx) (hf.seed x hx) (hg.seed x hx)
    ((h.supply hf hg le_rfl).ni.holdLeft hx) ht

omit [ModelVectorSpace X X₀] in
lemma early (hx : x ∈ k.land.dom) (ht : t ∈ D) (he : t ≤ r.a) :
    r.readback s f g (t, x) = 0 :=
  congrArg Prod.fst ((h.shape x hx).early (h.scene x hx)
    (hf.seed x hx) (hg.seed x hx) ht he)

/-- Three checks suffice once we provide rolls: silence for their seeds,
silence at read-back during initial inactivity, and small read-back error. -/
theorem sale {col : 𝓡 × X → Components} {B C E : ℝ}
    (hc : ‖r.l‖ * A ≤ C) (he : H ^ 7 * B ≤ E)
    (hn : NearlyInternalOn col k.sheet.dom)
    (mute : ∀ x ∈ k.land.dom, (∀ t ∈ k.time.dom, col (t, x) = 0) → f x = 0 ∧ g x = 0)
    (wait : ∀ x ∈ k.land.dom, ∀ t ∈ k.time.dom,
      (∀ u ∈ k.time.dom, u ≤ t → col (u, x) = 0) → r.readback s f g (t, x) = 0)
    (fee : MovingDomain.LineExtensionBound k.sheet (fun p => r.readback s f g p - col p) B) :
    r.Sale k D s m col (r.send s f g) C E where
  volume := h.supply hf hg hc
  silent x hx hz := by rw [send, (mute x hx hz).1, (mute x hx hz).2]; exact post_zero ..
  causal x hx t ht hz := by
    rw [h.realized hf hg hx ht]
    refine (s x).fill_zero (fun u hu => ?_)
    have hD := (h.scene x hx).ord.uIcc_subset (h.active h.start) ht hu
    rcases le_or_gt u r.a with e | e
    · exact h.early hf hg hx hD e
    · have le : u ≤ t := (le_max_iff.mp hu.2).resolve_left e.not_ge
      exact wait x hx u (h.tail u hD e.le) (fun _ hi hy => hz _ hi (hy.trans le))
  error := by
    refine ((h.old.fill h.run h.start fee).mono he).congr (fun p hp => ?_)
    have ht := h.active hp.1
    rw [h.realized hf hg hp.2 ht]
    have map : MapsTo (fun t => (t, p.2)) (uIcc r.a p.1) k.sheet.dom :=
      fun _ hu => ⟨h.run.ord.uIcc_subset h.start hp.1 hu, hp.2⟩
    have read : NearlyInternalOn (r.readback s f g) k.sheet.dom :=
      (fee.ni.add hn).congr (fun _ _ => (sub_add_cancel ..).symm)
    exact ((h.scene _ hp.2).fill_sub (h.active h.start) ht
      (read.comp (by fun_prop) map) (hn.comp (by fun_prop) map)).symm

end Live

end Scroll
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
