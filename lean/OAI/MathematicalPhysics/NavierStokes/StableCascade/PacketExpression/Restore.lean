module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tape


open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PacketExpression
open LocalizedVorticity LocalizedVorticity.SDK Book Set
open scoped FastVector

/-!
## Restoration

Restore signs by iterating a cubic with attracting fixed points. A
one-round script induces a holomorphic bit-map, for both open and
closed proxy choices. The error relative to the ideal cubic is tiny,
so Schwarz lets us propagate *literal contraction*, not just contraction
plus additive error. Profiles can differ at the first inlet; after one
round they agree (learning nothing about private data).

Thus arbitrary latched values are forgotten (to order exponentially
small in the number of rounds) if the sign pattern agrees. This is for
a common environment and common proxy input (possibly both closed);
closed doesn't mean two runs give the same proxy!
-/

section
variable {Γ : Ctx} {X : Type} {c : LocalizedVorticity.Caps} {E : ℝ} {pos : X → R3}
  {tag : Γ.family.Slot ≃ X} {k : ℕ} {d P G : ℝ} {D : Restore X Γ}

theorem Restoration.latch (h : Restoration c E pos tag k d P G D) {e f q x}
    (hp : Pass c E D.score e f q) (hx : Latched x) : Latched (D.run e f q x).data.bits :=
  hx.imp (fun _ => h.tilt hp)

open scoped LocalizedVorticity.Finance in
theorem Restoration.play [c.Funds] (h : Restoration c E pos tag k d P G D) (hd : d ≤ 1)
    {e f q x} (hp : Pass c E D.score e f q) (hx : Latched x)
    {a b : ℕ} {s : Value Γ.s} (ha : 1 ≤ a) (hab : a < b) (hs : FitsBox (c.u a) s) :
    FitsBox (c.u b) ((D.run e f q x).data.play s) := by
  intro i j
  unfold Renew.play
  pay [norm_close ((h.gain hp hx i j).trans hd) norm_one.le, hs i j,
    c.u_compare hab, c.u_mono ha]

end

namespace Cubic
variable {Γ : Ctx} {F : Fam} {E : ℝ}

/-! ### Cubic and error: Lipschitz constants near signs -/

def ideal (x : ℂ) : ℂ := (3 * x - x ^ 3) / 2

theorem fixed {s : ℂ} (hs : s = 1 ∨ s = -1) : ideal s = s := by
  rcases hs with rfl | rfl <;> norm_num [ideal]

theorem lip {s x y : ℂ} (hs : s = 1 ∨ s = -1) (hx : ‖x - s‖ ≤ 0.1) (hy : ‖y - s‖ ≤ 0.1) :
    ‖ideal x - ideal y‖ ≤ 0.315 * ‖x - y‖ := by
  have h1 : s * s = 1 := by rcases hs with rfl | rfl <;> simp
  have h2 : ‖s‖ ≤ 1 := by rcases hs with rfl | rfl <;> simp
  have p {u v : ℂ} (hu : ‖u - s‖ ≤ 0.1) (hv : ‖v - s‖ ≤ 0.1) : ‖1 - u * v‖ ≤ 0.21 := by
    rw [← h1, norm_sub_rev]
    exact (mul_err hu hv (norm_close hu h2) h2).trans (by norm_num)
  rw [show ideal x - ideal y =
    (((1 - x * x) + (1 - y * y) + (1 - x * y)) / 2) * (x - y) by unfold ideal; ring]
  rw [norm_mul, norm_div, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_le_iff₀ (by norm_num)]
  exact ((norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (p hx hx) (p hy hy))) (p hx hy))).trans (by norm_num)

theorem hol_ideal {f : ℂ → ℂ} (hf : Test .hol f) :
    Test .hol (fun z => ideal (f z)) := by
  change DifferentiableOn ℂ f disk at hf
  exact ((hf.const_mul _).sub (hf.pow 3)).div_const _

theorem error_lip {err : Value F → ℂ} (bound : ∀ {x}, FitsBox 1.5 x → ‖err x‖ ≤ 0.01)
    (hol : ∀ {p}, TestValue .hol p → (∀ z ∈ disk, FitsBox 1.5 (p z)) →
      Test .hol (fun z => err (p z)))
    {x y : Value F} {d : ℝ} (hy : FitsBox 1.1 y) (hd : 0 < d) (hd' : d ≤ 0.2)
    (hxy : ApartBy d x y) :
    ‖err x - err y‖ ≤ 0.06 * d := by
  have hd3 : 0 < 3 * d := by positivity
  have hr : 3 * d ∈ Ico 0 1 := ⟨hd3.le, by linarith only [hd']⟩
  have : ApartBy (1 / 3 * (3 * d)) x y := by rwa [show 1 / 3 * (3 * d) = d by ring]
  obtain ⟨p, hx', hy', tp, near⟩ := apart_disk hd3 this
  have hp z (hz : z ∈ disk) : FitsBox 1.5 (p z) := fun i j =>
    (norm_close (near z hz i j) (hy i j)).trans (by norm_num)
  have h := schwarz hr (hol tp hp) (fun z hz => bound (hp z hz))
  rw [hx', hy'] at h
  linarith only [h]

/-! ### Approximate bit maps -/

/-- Accurate holomorphic perturbation of the ideal bit update. -/
structure Approx (E : ℝ) (b : Value F → Value F) : Prop where
  tiny : residue E ≤ 0.01
  bounds {x} : FitsBox 1.5 x → ∀ i j, ‖b x i j - ideal (x i j)‖ ≤ residue E / 2
  hol {p} : TestValue .hol p → (∀ z ∈ disk, FitsBox 1.5 (p z)) →
    TestValue .hol (fun z => b (p z))

variable {x y s : Value F} {b : Value F → Value F} {d : ℝ}

theorem Approx.pull (a : Cubic.Approx E b) (hx : Tilt s x) (hd : ApartBy d x s) :
    ApartBy (residue E / 2 + d / 2) (b x) s := by
  intro i j
  have h := lip (y := s i j) (hx.1 i j) (hx.2 i j) (by rw [sub_self, norm_zero]; norm_num)
  rw [fixed (hx.1 i j)] at h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ideal (x i j)) _).trans
    (add_le_add (a.bounds (Latched.inside ⟨s, hx⟩) i j) ?_)
  linarith only [hd i j, h, norm_nonneg (x i j - s i j)]

theorem Approx.step (a : Cubic.Approx E b) (hx : Tilt s x) : Tilt s (b x) :=
  ⟨hx.1, fun i j => (a.pull hx hx.2 i j).trans (by linarith only [a.tiny])⟩

theorem diameter (hx : Tilt s x) (hy : Tilt s y) : ApartBy 0.2 x y :=
  fun i j => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <|
    (add_le_add (hx.2 i j) ((norm_sub_rev ..).le.trans (hy.2 i j))).trans (by norm_num)

theorem Approx.contract (a : Cubic.Approx E b) (hx : Tilt s x) (hy : Tilt s y)
    (hd : 0 < d) (hxy : ApartBy d x y) :
    ApartBy (d / 2) (b x) (b y) := by
  intro i j
  -- Schwarz on the error map at a fixed slot. Use min d 0.2 as input difference bound.
  let err (p : Value F) := b p i j - ideal (p i j)
  have h : ‖err x - err y‖ ≤ 0.06 * d :=
    (Cubic.error_lip (fun h => (a.bounds h i j).trans (by linarith only [a.tiny]))
      (fun t g => (a.hol t g i j).sub (hol_ideal (t i j))) hy.small
      (lt_min hd (by norm_num)) (min_le_right _ _)
      (fun i j => le_min (hxy i j) (diameter hx hy i j))).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  dsimp [err] at h
  rw [sub_sub_sub_comm] at h
  exact (norm_close h (lip (hx.1 i j) (hx.2 i j) (hy.2 i j))).trans
    (by linarith only [hd, hxy i j])

/-! ### One restore round -/

def heal (i : Γ.b.I) : Expr Γ (Γ.b.P i) :=
  .mix (3 / 2) (-1 / 2) (.bit i) (.mul i (.mul i (.bit i)))

def recipe (Γ : Ctx) : Prog Γ Γ.family := Sum.rec heal Expr.src

theorem priced {w n : ℕ} (hn : (10 : ℝ) ^ 5 ≤ n)
    (hf : Γ.family.Fits (pages w)) (hc : Γ.family.count ≤ quota n) :
    Priced w n (recipe Γ) := by
  refine ⟨hc, ?_, ?_⟩
  · rintro (i | i)
    · have h := Expr.Fits.bit (Γ := Γ) (i := i) (hf (.inl i))
      exact .mix (by constructor <;> norm_num) (by constructor <;> norm_num) h (.mul (.mul h))
    · exact .src (hf (.inr i))
  · have : 5 ≤ quota n := by unfold quota; pay [hn]
    rintro (i | i)
    · change (heal i).cost ≤ _
      unfold heal
      refine (Expr.cost_mix ..).trans ?_
      linarith only [Expr.cost_mul i (.mul i (.bit i)), Expr.cost_mul i (.bit i),
        Expr.cost_bit i, this]
    · exact (Expr.cost_src i).le.trans ((by norm_num : (1 : ℝ) ≤ 5).trans this)

def readout (v : Voice Γ Γ.family) : Renew Γ where
  bits i j := v.post (.inl i) j * (heal i).eval v.vox 0 j
  gain i := v.post (.inr i)

theorem realize (v : Voice Γ Γ.family) (s : Value Γ.s) :
    v.reply (recipe Γ) s = Γ.vars (readout v).bits ((readout v).play s) := by
  funext i j
  cases i <;> rfl

theorem test {m} {v : ℂ → Voice Γ Γ.family} (h : Voice.Tested m v) :
    Renew.Tested m (fun z => readout (v z)) :=
  ⟨fun i j => (h.post (.inl i) j).mul
    (Expr.test_eval h.vox (s := fun _ => 0) (fun _ _ => Test.zero) (heal i) j),
    fun i j => h.post (.inr i) j⟩

set_option backward.isDefEq.respectTransparency false in
theorem locality {v w : Voice Γ Γ.family} {vis} (h : Voice.Same vis v w) :
    Renew.Same vis (readout v) (readout w) where
  gain := by simp only [readout, h.post]
  bits i hi := by
    funext j
    simp only [readout, heal, Expr.eval, h.post, h.air, h.bit i hi, h.multi i hi]

variable {c : LocalizedVorticity.Caps}
open scoped LocalizedVorticity.Finance

open scoped PayErrors in
theorem perturb [c.Funds] (he : c.Allows E)
    {x p l r m n : ℂ} (hx : ‖x‖ ≤ 1.5) (hp : ‖p - 1‖ ≤ tolerance E)
    (hl : ‖l - 1‖ ≤ tolerance E) (hr : ‖r - 1‖ ≤ tolerance E)
    (hm : ‖m - x‖ ≤ tolerance E) (hn : ‖n - x‖ ≤ tolerance E) :
    ‖p * (3 / 2 * l * x + -1 / 2 * r * (m * (n * x))) - ideal x‖ ≤ residue E / 2 := by
  rw [show ideal x = 1 * (3 / 2 * 1 * x + -1 / 2 * 1 * (x * (x * x))) by unfold ideal; ring]
  pay [he.1, hx, hp, hl, hr, hm, hn]

theorem close [c.Funds] (he : c.Allows E)
    {x : Value Γ.b} {v : Voice Γ Γ.family} (hx : FitsBox 1.5 x) (hv : v.Fresh E x) (i j) :
    ‖(readout v).bits i j - ideal (x i j)‖ ≤ residue E / 2 := by
  cases hv.bit
  simp only [readout, heal, Expr.eval, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  exact perturb he (hx i j) (hv.post _ _) (hv.close.gmix ..) (hv.close.gmix ..)
    (hv.close.multi ..) (hv.close.multi ..)

variable {X : Type} {pos : X → R3} {tag : Γ.family.Slot ≃ X}

/-- One-round restoration. Although it suffices to guarantee run and shadow
on latched inputs, the bit map at fixed environment, profiles and proxy
option is an accurate perturbation on the larger box. -/
structure Round (c : LocalizedVorticity.Caps) (E : ℝ) (pos : X → R3) (tag : Γ.family.Slot ≃ X)
    (D : Restore X Γ) : Prop extends Warm c E D Latched TestValue Renew.Tested where
  secure : Secure D SameBits Renew.Same
  approx {e f q} : Pass c E D.score e f q →
    Cubic.Approx E (fun x => (D.run e f q x).data.bits)
  gain {e f q x} : Pass c E D.score e f q → Latched x →
    ∀ i j, ‖(D.run e f q x).data.gain i j - 1‖ ≤ tolerance E
  shadow {e f x s} : Pass c E D.score e f none → Latched x → FitsBox (c.u 20) s →
    let r := D.run e f none x
    LocalizedVorticity.Shadow c D.score (c.cut E pos)
      (c.cut E pos) e (encode f (Γ.ports tag x s))
      (encode (D.profile e) (Γ.ports tag r.data.bits (r.data.play s)))
      r.J (c.u 1850) (c.u 65000)

theorem round [c.Funds] {D} (hd : Scripted c E pos pos tag tag (recipe Γ) D)
    (he : c.Allows E) :
    Cubic.Round c E pos tag (D.map id readout id) where
  toWarm := hd.toWarm.map Latched.inside (fun h => h) (fun h _ => test h)
  secure vis e f v _ _ h :=
    let p := hd.secure vis e f v h
    ⟨locality p.1, p.2⟩
  approx {e f q} h := by
    refine ⟨by pay [he.1], fun hx => close he hx (hd.fresh h hx), ?_⟩
    intro p tp hp
    exact (test (hd.toWarm.hol h tp hp).2).bits
  gain h hx i j := (hd.fresh h (Latched.inside hx)).post (.inr i) j
  shadow h hx hs := by
    have hh := hd.shadow h (Latched.inside hx) hs
    dsimp only at hh
    rw [realize] at hh
    exact hh

/-! ### Iteration -/

def drift (E : ℝ) (k : ℕ) := (k : ℝ) * (2 * tolerance E)

/-- Price gains and shadow more precisely within iteration. -/
abbrev Iteration (c : LocalizedVorticity.Caps) (E : ℝ)
    (pos : X → R3) (tag : Γ.family.Slot ≃ X) (k : ℕ) :=
  Restoration c E pos tag k (drift E k) (c.u 1850 ^ k) (c.u 65000 ^ k)

def chain (v w : Renew Γ) : Renew Γ where
  bits := w.bits
  gain := v.gain * w.gain

theorem play_chain (v w : Renew Γ) (s) : (chain v w).play s = w.play (v.play s) := by
  funext i j
  exact (congrArg (· * _) (mul_comm (v.gain i j) (w.gain i j))).trans (mul_assoc ..)

variable {k : ℕ} {L R : Restore X Γ}

variable [c.Funds]

theorem one (h : Cubic.Round c E pos tag L) (he : c.Allows E) :
    Iteration c E pos tag 1 L where
  toWarm := h.toWarm
  secure := h.secure
  tilt hp := (h.approx hp).step
  bits hp hx i j := ((h.approx hp).step hx).2 i j |>.trans (by
    rw [pow_one]; pay [he.1])
  -- First round: outlet profiles synchronize. Only need both outputs within .1 of signs.
  forget hp hp' hx hy i j :=
    (diameter ((h.approx hp).step hx) ((h.approx hp').step hy) i j).trans (by norm_num)
  gain hp hx i j := (h.gain hp hx i j).trans (by unfold drift; pay [he.1])
  shadow hp hx hs := by
    dsimp only; rw [pow_one, pow_one]
    exact h.shadow hp hx (fun i j => (hs i j).trans (c.u_mono (by decide)))

theorem more (l : Iteration c E pos tag k L) (r : Cubic.Round c E pos tag R)
    (j : Consecutive L.score R.score) (hd : drift E k ≤ 1) :
    Iteration c E pos tag (k + 1) (L.seq R Renew.bits chain) where
  toWarm := l.toWarm.seq j r.toWarm l.latch (fun h => h.bits)
    (fun h h' => ⟨h'.bits, fun i j => (h.gain i j).mul (h'.gain i j)⟩)
  secure := l.secure.seq r.secure (fun h => h.bits) (fun l r =>
    ⟨r.bits, congrArg₂ (· * ·) l.gain r.gain⟩)
  tilt h hx := (r.approx (Packet.Book.Consecutive.snd j l.toPolished h)).step
    (l.tilt (Packet.Book.Consecutive.fst j h) hx)
  bits h hx := by
    rw [show residue E + (1 / 2 : ℝ) ^ (k + 1) =
      residue E / 2 + (residue E + (1 / 2 : ℝ) ^ k) / 2 by rw [pow_succ]; ring]
    exact (r.approx (Packet.Book.Consecutive.snd j l.toPolished h)).pull
      (l.tilt (Packet.Book.Consecutive.fst j h) hx)
      (l.bits (Packet.Book.Consecutive.fst j h) hx)
  -- Subsequent round: profiles agree, apply contraction of same map to the pair.
  forget h h' hx hy := by
    rw [pow_succ, ← div_eq_mul_one_div]
    exact (r.approx (Packet.Book.Consecutive.snd j l.toPolished h)).contract
      (l.tilt (Packet.Book.Consecutive.fst j h) hx)
      (l.tilt (Packet.Book.Consecutive.fst j h') hy)
      (by positivity) (l.forget (Packet.Book.Consecutive.fst j h) (Packet.Book.Consecutive.fst j h') hx hy)
  gain h hx i t := by
    rw [show drift E (k + 1) = drift E k + 2 * tolerance E by
      unfold drift; rw [Nat.cast_add, Nat.cast_one]; ring]
    exact near_mul (l.gain (Packet.Book.Consecutive.fst j h) hx i t)
      (r.gain (Packet.Book.Consecutive.snd j l.toPolished h)
        (l.latch (Packet.Book.Consecutive.fst j h) hx) i t) hd
  shadow h hx hs := by
    have hp := Packet.Book.Consecutive.fst j h
    dsimp only [Desk.seq, Report.seq]
    rw [pow_succ, pow_succ, play_chain]
    exact (l.shadow hp hx hs).seq
      (r.shadow (Packet.Book.Consecutive.snd j l.toPolished h) (l.latch hp hx)
      (l.play hd hp hx (by decide) (by decide) hs)) j.eq

/-! ### Conclusion -/

theorem drift_residue (he : c.Allows E) (hk : Few c k) : drift E k ≤ residue E := by
  unfold drift; unfold Few at hk; pay [he.1, hk]

theorem Iteration.restored (h : Iteration c E pos tag k L)
    (he : c.Allows E) (hk : Few c k) :
    Restored c E pos tag k L where
  toWarm := h.toWarm
  secure := h.secure
  tilt := h.tilt
  bits := h.bits
  gain hp hx i j := (h.gain hp hx i j).trans (drift_residue he hk)
  forget := h.forget
  shadow hp hx hs := (h.shadow hp hx hs).mono (hk.price _ _ (by decide))
    (hk.price _ _ (by decide))

variable {A : Set R3} {a b : ℝ}

theorem iterate (he : c.Allows E)
    (supply : ∀ {a b}, b - a ∈ Icc (beat c) 1 →
      ∃ D, Cubic.Round c E pos tag D ∧ Paid c A a b D.score)
    (lo : 1 ≤ k) (few : Few c k) (len : Steps (beat c) k a b) :
    ∃ D, Iteration c E pos tag k D ∧ Paid c A a b D.score := by
  induction k, lo using Nat.le_induction generalizing b with
  | base =>
    obtain ⟨D, h, p⟩ := supply len.one
    exact ⟨_, one h he, p⟩
  | succ k hk ih =>
    have fk : Few c k := le_trans (Nat.cast_le.mpr k.le_succ) few
    have hd : drift E k ≤ 1 := (drift_residue he fk).trans (by pay [he.1])
    obtain ⟨t, l, r⟩ := len.split (by pay [])
    obtain ⟨L, h, p⟩ := ih fk l
    obtain ⟨R, h', p'⟩ := supply r.one
    exact ⟨_, more h h' (p.consecutive p') hd, p.seq p'⟩

/-- Script availability implies restoration too. -/
public theorem engine (tr : Translator c) : Engine c where
  script := tr
  restore {_ _ _ tag pos E A _ _ _ _ _ _} hb hl hp hr := by
    have supply {a b} (len : b - a ∈ Icc (beat c) 1) :
        ∃ D, Cubic.Round c E pos tag D ∧ Paid c A a b D.score := by
      obtain ⟨L, h, p⟩ := tr hb len hp hp (priced hb.base hr.fits hr.count)
      exact ⟨_, round h hb.allows, p⟩
    have few := hb.few (Nat.le_succ_of_le hr.rounds)
    obtain ⟨D, h, p⟩ := iterate hb.allows supply hr.pos few (few.beats hl)
    exact ⟨_, h.restored hb.allows few, p⟩

end Cubic

/-!
## Double restoration

Compose two restorations and a script, with data privacy,
contraction and erasure. `Record` gives the final voice and
the pair's through gain; `Playlist` is the desk specification.

* `forget`: actual emissions on the suffix (second restoration
  and script) nearly forget entrance bit perturbations. Indeed the
  first restoration contracts, and apply Schwarz on the suffix.
* `erase`: on open runs, allow the supplied proxy also to change,
  up to the suffix. Then on the script the voices are very near
  each other (in analytic disks, so also after bounded holomorphic
  readouts). Indeed the second restoration contracts.

Thus these claims can be used in tandem: roughly speaking (upon
passing to the quotient), one can vary perturbations on actual
runs and simultaneously preserve agreement of final private
observation menus computed at any hypothetical settings with the
actual proxies.
-/

open scoped LocalizedVorticity.Finance

variable {Γ : Ctx} {F : Fam} {E : ℝ}

variable {X Y : Type}

@[expose] public section

abbrev spot (k : ℕ) := (0.8 : ℝ) ^ k

structure Voice.Clean (E : ℝ) (s : Value Γ.b) (v : Voice Γ F) : Prop where
  bit : ApartBy (3 * residue E) v.vox.bit s
  close : v.vox.Close (tolerance E)
  post i j : ‖v.post i j - 1‖ ≤ tolerance E

/-- Very nearby in a disk of good voices. -/
def Blur (E : ℝ) (k : ℕ) (s : Value Γ.b) (v w : Voice Γ F) : Prop :=
  ∃ g, g (spot k : ℂ) = v ∧ g 0 = w ∧ Voice.Tested .hol g ∧
    ∀ z ∈ disk, (g z).Clean E s

structure Record (Γ : Ctx) (F : Fam) where
  voice : Voice Γ F
  gain : Value Γ.s

def Record.hear (r : Record Γ F) (s : Value Γ.s) : Value Γ.s :=
  fun i j => r.gain i j * s i j

structure Record.Clean (E : ℝ) (s : Value Γ.b) (r : Record Γ F) : Prop where
  voice : r.voice.Clean E s
  gain i j : ‖r.gain i j - 1‖ ≤ 3 * residue E

structure Record.Same (vis : Bulletin Γ → Prop) (r r' : Record Γ F) : Prop extends
    voice : Voice.Same vis r.voice r'.voice where
  gain : r.gain = r'.gain

structure Record.Tested (m : Mode) (r : ℂ → Record Γ F) : Prop where
  voice : Voice.Tested m (fun z => (r z).voice)
  gain : TestValue m (fun z => (r z).gain)

abbrev ConsoleDesk (X Y : Type) (Γ : Ctx) (F : Fam) :=
  Desk X Y (Bulletin Γ) (Value Γ.b) (Record Γ F)

/-- Playlist spec with erasure. Total slot from `a` to `b`;
`m` = start of suffix (second restoration, then script). -/
structure Playlist (c : LocalizedVorticity.Caps) (E : ℝ) (inlet : X → R3) (outlet : Y → R3)
    (tin : Γ.family.Slot ≃ X) (tout : F.Slot ≃ Y) (k : ℕ) (a m b : ℝ) (A : Set R3)
    (p : Prog Γ F) (D : ConsoleDesk X Y Γ F) : Prop extends
    Warm c E D Latched TestValue Record.Tested where
  secure : Secure D SameBits Record.Same
  paid : Paid c A a b D.score
  clean {e f q x s} : Pass c E D.score e f q → Tilt s x →
    (D.run e f q x).data.Clean E s
  erase {e f g v w x y s} : Pass c E D.score e f (some v) → Pass c E D.score e g (some w) →
    Tilt s x → Tilt s y → EqOn v w (Ico m b) →
    Blur E k s (D.run e f (some v) x).data.voice (D.run e g (some w) y).data.voice
  forget {e f g x y s} : Pass c E D.score e f none → Pass c E D.score e g none →
    Tilt s x → Tilt s y → ∀ t ∈ Icc m b,
    LocalizedVorticity.SupLe ((D.run e f none x).J t - (D.run e g none y).J t) (0.9 ^ k)
  shadow {e f x s} : Pass c E D.score e f none → Latched x → FitsBox c.high s →
    let r := D.run e f none x
    LocalizedVorticity.Shadow c D.score (c.cut E inlet)
      (c.cut E outlet) e (encode f (Γ.ports tin x s))
      (encode (D.profile e)
        (unroll tout (r.data.voice.reply p (r.data.hear s))))
      r.J (c.u 2000) (c.u 70000)

/-- Deep enough erasure for playlist. -/
structure Scrub (c : LocalizedVorticity.Caps) (E : ℝ) (k : ℕ) : Prop where
  allows : c.Allows E
  deep : c.V ≤ 1.001 ^ k

end

/-! ### Erasure scales -/

variable {c : LocalizedVorticity.Caps} [c.Funds] {k : ℕ}

namespace Scrub
variable {x y s : Value F}

public theorem spot_mem (h : Scrub c E k) : spot k ∈ Ico 0 1 := by
  have : 1 < (1.001 : ℝ) ^ k := by pay [h.deep]
  have hk : k ≠ 0 := by rintro rfl; simp at this
  unfold spot
  exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) hk⟩

public theorem bound (h : Scrub c E k) : (c.V + c.V) * spot k ≤ 0.9 ^ k := by
  have h1 : c.V + c.V ≤ ((1.001 : ℝ) ^ k) ^ 2 := by pay [h.deep]
  apply (mul_le_mul_of_nonneg_right h1 h.spot_mem.1).trans
  unfold spot; rw [pow_right_comm, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) k

theorem deep_cut (h : Scrub c E k) : (1 / 2 : ℝ) ^ k ≤ residue E * spot k := by
  have h1 : 1 ≤ residue E * 1.001 ^ k := by pay [h.allows.1, h.allows.2, h.deep]
  have h2 : (1.001 : ℝ) ^ k * (1 / 2) ^ k ≤ spot k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) k
  calc
    _ ≤ (residue E * 1.001 ^ k) * (1 / 2) ^ k := le_mul_of_one_le_left (by positivity) h1
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by pay [h.allows.1])

theorem cut (h : Scrub c E k) : (1 / 2 : ℝ) ^ k ≤ residue E :=
  h.deep_cut.trans (mul_le_of_le_one_right (by pay [h.allows.1]) h.spot_mem.2.le)

theorem tilt (h : Scrub c E k) (hs : Signed s) (hx : ApartBy (3 * residue E) x s) :
    Tilt s x :=
  ⟨hs, fun i j => (hx i j).trans (by pay [h.allows.1])⟩

/-- Through two very close post-restoration bit arrays, put a disk that still
stays near target signs. -/
theorem disk_pair (h : Scrub c E k)
    (hy : ApartBy (residue E + (1 / 2 : ℝ) ^ k) y s) (hxy : ApartBy ((1 / 2 : ℝ) ^ k) x y) :
    ∃ p, p (spot k : ℂ) = x ∧ p 0 = y ∧ TestValue .hol p ∧
      ∀ z ∈ disk, ApartBy (3 * residue E) (p z) s := by
  have hrad : ApartBy (residue E * spot k) x y := fun i j => (hxy i j).trans h.deep_cut
  obtain ⟨p, hx, hy', t, hp⟩ := apart_disk (by unfold spot; positivity) hrad
  refine ⟨_, hx, hy', t, fun z hz i j => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (hp z hz i j) (hy i j)).trans ?_)⟩
  linarith only [h.cut]

theorem near (h : Scrub c E k)
    (hy : ApartBy (residue E + (1 / 2 : ℝ) ^ k) y s) : ApartBy (3 * residue E) y s :=
  fun i j => (hy i j).trans (by pay [h.allows.1, h.cut])

end Scrub

/-! ### Rinse and play -/

namespace Rinse

def start (r : Renew Γ) (v : Voice Γ F) : Record Γ F := ⟨v, r.gain⟩
def pre (r : Renew Γ) (v : Record Γ F) : Record Γ F := ⟨v.voice, r.gain * v.gain⟩

variable {L R : Restore X Γ} {S : Script X Y Γ F}

def suffix (R : Restore X Γ) (S : Script X Y Γ F) : ConsoleDesk X Y Γ F :=
  R.seq S Renew.bits start

def play (L R : Restore X Γ) (S : Script X Y Γ F) : ConsoleDesk X Y Γ F :=
  L.seq (suffix R S) Renew.bits pre

variable {inlet : X → R3} {outlet : Y → R3}
  {tin : Γ.family.Slot ≃ X} {tout : F.Slot ≃ Y} {p : Prog Γ F}
variable (h : Scrub c E k) (l : Restored c E inlet tin k L) (r : Restored c E inlet tin k R)
  (s : Scripted c E inlet outlet tin tout p S)
  (j : Consecutive R.score S.score)
    (i : Consecutive L.score (suffix R S).score)

include r s j

theorem warm_suffix :
    Warm c E (suffix R S) Latched TestValue Record.Tested :=
  r.toWarm.seq j s.toWarm (fun hp hx => (r.latch hp hx).inside)
    (fun t => t.bits) (fun t u => ⟨u, t.gain⟩)

include h

/-- Erase even without closeness as of the start of the suffix. Open runs;
use post-restoration disk at script input. -/
theorem blur_suffix {e f v w x y sign}
    (hp : Pass c E (suffix R S).score e f (some v))
    (hx : Tilt sign x) (hy : Tilt sign y) (ha : EqOn v w (suffix R S).score.J) :
    Blur E k sign
      ((suffix R S).run e f (some v) x).data.voice
      ((suffix R S).run e f (some w) y).data.voice := by
  rw [(warm_suffix r s j).same ha.symm]
  have pr := Packet.Book.Consecutive.fst j hp
  have ps := Packet.Book.Consecutive.snd j r.toPolished hp
  obtain ⟨p, px, py, t, near⟩ := h.disk_pair (r.bits pr hy) (r.forget pr pr hx hy)
  have fits z hz := Latched.inside ⟨_, h.tilt hx.1 (near z hz)⟩
  refine ⟨_, by rw [px]; rfl, by rw [py]; rfl, (s.toWarm.hol ps t fits).2, ?_⟩
  intro z hz
  have fresh := s.fresh ps (fits z hz)
  exact ⟨by rw [fresh.bit]; exact near z hz, fresh.close, fresh.post⟩

/-- For emissions on closed runs: use post-restoration disk at suffix input. -/
theorem forget_suffix {e f x y sign}
    (hp : Pass c E (suffix R S).score e f none)
    (hs : Signed sign) (hy : ApartBy (residue E + (1 / 2 : ℝ) ^ k) y sign)
    (hxy : ApartBy ((1 / 2 : ℝ) ^ k) x y)
    (t : ℝ) (ht : t ∈ (suffix R S).score.I) :
    LocalizedVorticity.SupLe (((suffix R S).run e f none x).J t - ((suffix R S).run e f none y).J t)
      (0.9 ^ k) := by
  intro m
  rw [Pi.sub_apply]
  obtain ⟨p, rfl, rfl, tp, near⟩ := h.disk_pair hy hxy
  have w := warm_suffix r s j
  have good z hz : Latched (p z) := ⟨_, h.tilt hs (near z hz)⟩
  have hol := TestVF.hol_iff.mp ((w.hol hp tp good).1 t (mem_univ _)) m
  exact (schwarz h.spot_mem hol (fun z hz =>
    (((w.plain hp (good z hz)).through t ht).size m).trans (by pay [h.allows.1]))).trans h.bound

include l i

theorem result {a : ℝ} {A}
    (payOK : Paid c A a (suffix R S).score.b (play L R S).score) :
    Playlist c E inlet outlet tin tout k a
      (suffix R S).score.a (suffix R S).score.b A
      p (play L R S) where
  toWarm := l.toWarm.seq i (warm_suffix r s j)
    l.latch (fun t => t.bits)
    (fun t u => ⟨u.voice, fun i j => (t.gain i j).mul (u.gain i j)⟩)
  secure := by
    have both : Secure (suffix R S) SameBits Record.Same :=
      r.secure.seq s.secure (fun t => t.bits) (fun t u => ⟨u, t.gain⟩)
    exact l.secure.seq both (fun t => t.bits)
      (fun t u => ⟨u.voice, congrArg₂ (· * ·) t.gain u.gain⟩)
  paid := payOK
  clean hp hx := by
    have p' := Packet.Book.Consecutive.snd i l.toPolished hp
    have hx' := l.tilt (Packet.Book.Consecutive.fst i hp) hx
    have pr := Packet.Book.Consecutive.fst j p'
    have fresh := s.fresh (Packet.Book.Consecutive.snd j r.toPolished p')
      (r.latch pr ⟨_, hx'⟩).inside
    have good := fresh.bit.symm ▸ h.near (r.bits pr hx')
    refine ⟨⟨good, fresh.close, fresh.post⟩, fun n t => ?_⟩
    rw [show 3 * residue E = residue E + 2 * residue E by ring]
    exact near_mul (l.gain (Packet.Book.Consecutive.fst i hp) ⟨_, hx⟩ n t)
      (r.gain (Packet.Book.Consecutive.fst j p') ⟨_, hx'⟩ n t)
      (by pay [h.allows.1])
  erase hp hp' hx hy ha := blur_suffix h r s j
    (Packet.Book.Consecutive.snd i l.toPolished hp)
    (l.tilt (Packet.Book.Consecutive.fst i hp) hx)
      (l.tilt (Packet.Book.Consecutive.fst i hp') hy) ha
  forget hp hp' hx hy t ht := by
    have hb := (i.eq.le.trans ht.1).not_gt
    dsimp only [play, Desk.seq, Report.seq, LocalizedVorticity.splice]
    rw [ite_eq_right hb, ite_eq_right hb]
    exact forget_suffix h r s j (Packet.Book.Consecutive.snd i l.toPolished hp) hy.1
      (l.bits (Packet.Book.Consecutive.fst i hp') hy)
      (l.forget (Packet.Book.Consecutive.fst i hp)
        (Packet.Book.Consecutive.fst i hp') hx hy) t ht
  shadow {e f x input} hp hx hu := by
    have pl := Packet.Book.Consecutive.fst i hp
    have p' := Packet.Book.Consecutive.snd i l.toPolished hp
    have pr := Packet.Book.Consecutive.fst j p'
    have ps := Packet.Book.Consecutive.snd j r.toPolished p'
    let left := (L.run e f none x).data
    let right := (R.run e (L.profile e) none left.bits).data
    have hd : residue E ≤ 1 := by pay [h.allows.1]
    have hx' := l.latch pl hx
    have hx'' := (r.latch pr hx').inside
    have hv : FitsBox (c.u 10) (left.play input) :=
      l.play hd pl hx (by decide) (by decide) hu
    have hw : FitsBox (c.u 20) (right.play (left.play input)) :=
      r.play hd pr hx' (by decide) (by decide) hv
    have out := ((l.shadow pl hx (fun n t => (hu n t).trans (c.u_mono (by decide)))).seq
      ((r.shadow pr hx' hv).seq (s.shadow ps hx'' hw) j.eq) i.eq)
    have he : ((play L R S).run e f none x).data.hear input = right.play (left.play input) :=
      Cubic.play_chain left right input
    dsimp only; rw [he]
    exact out.mono (by finance []) (by finance [])

end Rinse

/-- Availability given three consecutive time slots. -/
public theorem Engine.playlist [Nonempty X] (en : Engine c)
    {p : Prog Γ F} {tin : Γ.family.Slot ≃ X} {tout : F.Slot ≃ Y}
    {a m t b w n z inlet outlet A}
    (h : Scrub c E k) (hb : Bench c E A z w n)
    (d : Duration c a m) (d' : Duration c m t) (d'' : Duration c t b)
    (hi : Placed c E z w n ⟨_, tin⟩ inlet) (ho : Placed c E z w n ⟨_, tout⟩ outlet)
    (hu : Budgeted w n Γ k) (hp : Priced w n p) :
    ∃ D, Playlist c E inlet outlet tin tout k a m b A p D := by
  obtain ⟨L, l, pl⟩ := en.restore hb d hi hu
  obtain ⟨R, r, pr⟩ := en.restore hb d' hi hu
  obtain ⟨S, s, ps⟩ := en.script hb d''.beat hi ho hp
  have p' : Paid c A m b (Rinse.suffix R S).score := pr.seq ps
  have i := pl.consecutive p'
  rcases p'.1 with rfl
  rcases p'.2.1 with rfl
  exact ⟨_, Rinse.result h l r s (pr.consecutive ps) i (pl.seq p')⟩

end StableCascade.PacketExpression

end

end OAI.MathematicalPhysics.NavierStokes
