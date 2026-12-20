module

public import OAI.NumberTheory.BSD.C08.Induce.Envelope
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C08.Induce.Leak
import OAI.NumberTheory.BSD.C08.Induce.Moment
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C03.Place.Loss

/-!
# Recovering prices in an envelope

Slot cuts `U`, their envelope `E`, and a target price `f`. The `U`s come from
evaluations of `Y`. At large width
the price of `U` (minus an evaluation defect) is at least `f` up to vanishing error. Show:
* `E` is good (at every width),
* price of `E` is at least `f`,
* in case of equality, price of `U` is asymptotic to `f` to o(1),
* in case of equality everywhere, crossings map specialized envelopes onto one
  another.

Assumptions include compatibility of `E` with restriction, and that `f`
is affine with slope calibrated to a rank bound on `E`.

Proof: pull `U` back to fixed width by a radix. To bound the price change,
use upper depth and subdivision; this lets us exploit semicontinuity.
Then `E` is good with price also calibrated (two radices + the previous
estimate), so we have a sharper bound on the price change.

For crossings: this means specialized envelopes are close to images of
specialized `Y` as width tends to infinity. But crossings relate these
images, and discrepancy of envelopes across a crossing is independent
of width by radix at another prime.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR Filter Topology

namespace OAI.NumberTheory.BSD.Induce
open AC

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}

public structure Recovery (V : PlaceEnv A pr) (x : RDiag A pr)
    (Y : ∀ w, (x.tape w).Cut)
    (U E : ∀ B w, (x.slot B w).Cut) (f : Box → ℝ → ℝ) (r : ℝ) : Prop where
  pre : x.Pre V
  nonneg : 0 ≤ r
  tape (w : ℝ) : (x.tape w).Good (Y w)
  image (B : Box) (w : ℝ) : U B w = (x.eval B w).fiber.map (Y w)
  growing (B : Box) : (x.slotRad B).Growing (U B)
  envelope (B : Box) : E B = (x.slotRad B).envelope (U B)
  res {B C : Box} (h : C ≤ B) (w : ℝ) : (x.res h w).fiber.map (E B w) ≤ E C w
  length (B : Box) (w : ℝ) : len (E B w) ≤ r * B.m
  affine (B : Box) (a b : ℝ) : f B b - f B a = (b - a) * (r * B.M)
  cost (B : Box) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in atTop, f B w - ε ≤
      (x.tape w).price (Y w) -
        (x.tape w).price (Y w ⊓ (x.eval B w).fiber.ker)

namespace Recovery

variable {V : PlaceEnv A pr} {x : RDiag A pr} {Y : ∀ w, (x.tape w).Cut}
    {U E : ∀ B w, (x.slot B w).Cut}
    {f : Box → ℝ → ℝ} {r : ℝ}
    (d : Recovery V x Y U E f r) {B : Box} {a b : ℝ}

include d

theorem good_u (B : Box) (w : ℝ) : (x.slot B w).Good (U B w) := by
  rw [d.image]
  exact (d.tape w).map _

theorem lower (B : Box) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in atTop, f B w - ε ≤ (x.slot B w).price (U B w) := by
  filter_upwards [d.cost B ε he] with w hw
  rw [d.image]
  exact hw.trans (sub_le_iff_le_add'.mpr ((x.eval B w).price_le _ (d.tape w)))

theorem follows (B : Box) (p : pr) : (x.slotRad B).Follows p (E B) := by
  rw [d.envelope]
  exact (d.growing B).rad p

theorem limit (B : Box) (p : pr) (a : ℝ) :
    Tendsto ((x.slotRad B).earlier (U B) p a) atTop (𝓝 (E B a)) := by
  rw [d.envelope]
  exact (d.growing B).tendsto_earlier p a

/-- Bound the gain by slope times log-width plus additive `k`. -/
def Bounded (x : RDiag A pr) (B : Box) (p : pr) (a : ℝ)
    (Z : (x.slot B a).Cut) (r k : ℝ) : Prop :=
  ∀ {b : ℝ} (h : a ≤ b) {X : (x.slot B a).Cut}, X ≤ Z → (x.slot B a).Good X →
    (x.srad B p h).gain X ≤ (b - a) * (r * B.M) + k

theorem pull {p : pr} {k : ℝ} (bd : Bounded x B p a (E B a) r k)
    (h : a ≤ b) {c : ℝ} (hc : c ≤ f B a - k + ((x.slot B b).price (U B b) - f B b)) :
    ↑c ≤ (x.slot B a).deg ((x.slotRad B).earlier (U B) p a b) := by
  let X := (x.slotRad B).earlier (U B) p a b
  have le : X ≤ E B a := by rw [d.envelope]; exact (x.slotRad B).earlier_le _ p a b
  have good : (x.slot B a).Good X := by
    unfold X
    rw [BDiag.earlier_of_le _ _ p h]
    exact (d.good_u B b).comap _
  have bound := bd h le good
  have map : (x.srad B p h).fiber.map X = U B b := (d.growing B).map_earlier p h
  rw [Bundle.Hom.gain, map, ← d.affine] at bound
  refine ((x.slot B a).coe_le_deg).mpr ⟨good, ?_⟩
  change c ≤ (x.slot B a).price X
  linarith only [hc, bound]

theorem use_bound {p : pr} {k : ℝ} (bd : Bounded x B p a (E B a) r k) :
    (x.slot B a).Good (E B a) ∧ f B a - k ≤ (x.slot B a).price (E B a) := by
  have step (ε : ℝ) (he : 0 < ε) :
      (x.slot B a).Good (E B a) ∧ f B a - k - ε ≤ (x.slot B a).price (E B a) := by
    refine ((x.slot B a).coe_le_deg).mp
      (((x.slot B a).deg_closed _).mem_of_tendsto (d.limit B p a) ?_)
    filter_upwards [eventually_ge_atTop a, d.lower B ε he] with b hab low
    exact d.pull bd hab (by linarith only [low])
  exact ⟨(step 1 zero_lt_one).1, le_of_forall_pos_le_add (fun ε he =>
    sub_le_iff_le_add.mp (step ε he).2)⟩

variable [SlotAPI] [SharpAPI] [A.TorsionComplete]

theorem gain_small (p : pr) (h : a ≤ b)
    {ε : ℝ} (he : 0 < ε)
    {X : (x.slot B a).Cut} (hx : X ≤ E B a) (good : (x.slot B a).Good X) :
    (x.srad B p h).gain X ≤
      (b - a + B.h * logp p) * (r * (B.M + ε * B.m)) := by
  induction B using Box.induct_freq he with
  | small B hB =>
    have g := ((d.pre.depth B p h).gain_bounds good).2
    rw [V.wt_one, one_mul, Box.depthHi] at g
    have l := (len_mono hx).trans (d.length B a)
    have g0 : 0 ≤ b - a + B.h * logp p :=
      add_nonneg (sub_nonneg.mpr h) (mul_nonneg B.pos.le (logp_pos p).le)
    refine g.trans ((mul_le_mul_of_nonneg_left l (mul_nonneg g0 B.band.upper_pos.le)).trans ?_)
    rw [mul_assoc, mul_left_comm B.band.upper]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ d.nonneg) g0
    linarith only [mul_le_mul_of_nonneg_right hB B.m_pos.le, B.m_mul_lower]
  | step B C D c ihc ihd =>
    have mapped {J : Box} (j : J ≤ B) : (x.res j a).fiber.map X ≤ E J a :=
      ((x.res j a).fiber.map_mono hx).trans (d.res j a)
    calc
      _ ≤ _ := c.gain_le d.pre p h good
      _ ≤ _ := add_le_add (ihc (mapped c.left) (good.map _)) (ihd (mapped c.right) (good.map _))
      _ = _ := by rw [c.left_h, c.right_h, ← c.M_add, ← c.m_add]; ring

theorem crude (B : Box) (p : pr) (a : ℝ) :
    Bounded x B p a (E B a) r (B.h * logp p * (r * B.M)) := by
  intro b h X hx good
  refine le_eps ((b - a + B.h * logp p) * r * B.m) fun ε he =>
    (d.gain_small p h he hx good).trans ?_
  exact le_of_eq (by ring)

public theorem good (B : Box) (w : ℝ) : (x.slot B w).Good (E B w) := by
  obtain ⟨p⟩ := V.exists_prime
  exact (d.use_bound (d.crude B p w)).1

theorem price_affine (B : Box) (a b : ℝ) :
    (x.slot B b).price (E B b) - (x.slot B a).price (E B a) =
    (b - a) * (r * B.M) := by
  obtain ⟨p⟩ := V.exists_prime
  obtain ⟨q, hqp⟩ := V.exists_ne p
  have eqn (w : ℝ) : (x.slot B w).price (E B w) - (x.slot B a).price (E B a) =
      (w - a) * (x.slotRad B).rate (E B) :=
    (d.pre.isSharp B).price_affine hqp (d.good B) (d.follows B q) (d.follows B p) a w
  rw [eqn]
  congr 1
  by_contra hn
  let c := B.h * logp p * (r * B.M)
  let y := f B a - c - (x.slot B a).price (E B a) - 1
  let w := a + y / ((x.slotRad B).rate (E B) - r * B.M)
  have e : (w - a) * ((x.slotRad B).rate (E B) - r * B.M) = y := by
    rw [show w - a = _ from add_sub_cancel_left a _, div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]
  have h : f B w - c ≤ (x.slot B w).price (E B w) :=
    (d.use_bound (d.crude B p w)).2
  unfold y at e
  linarith only [e, h, eqn w, d.affine B a w]

theorem sharp (B : Box) (p : pr) (a : ℝ) :
    Bounded x B p a (E B a) r 0 := by
  intro b h X hx good
  have g := ((d.pre.depth B p h).gain_sub_gain_bounds good (d.good B a) hx).1
  rw [V.wt_one, one_mul] at g
  have m := sub_nonneg.mp ((mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (len_mono hx))).trans g)
  refine m.trans ?_
  have map : (x.srad B p h).fiber.map (E B a) = E B b := d.follows B p h
  rw [Bundle.Hom.gain, map, d.price_affine, add_zero]

public theorem bound (B : Box) (w : ℝ) :
    f B w ≤ (x.slot B w).price (E B w) := by
  obtain ⟨p⟩ := V.exists_prime
  simpa only [sub_zero] using (d.use_bound (d.sharp B p w)).2

public theorem upper (h : (x.slot B a).price (E B a) ≤ f B a)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ w in atTop, (x.slot B w).price (U B w) < f B w + ε := by
  obtain ⟨p⟩ := V.exists_prime
  have s := (x.slot B a).deg_closed (f B a + ε)
  filter_upwards [eventually_ge_atTop a, (d.limit B p a).eventually
      (s.isOpen_compl.mem_nhds fun e =>
        (not_le_of_gt (h.trans_lt (lt_add_of_pos_right _ he)))
          (((x.slot B a).coe_le_deg).mp e).2)] with w hw low
  by_contra! g
  exact low (d.pull (d.sharp B p a) hw (by linarith only [g]))

/-! ## Recovering crossings -/

section
omit d [A.Tensor] [SlotAPI] [SharpAPI] [A.TorsionComplete]

variable {X Z : A.C.Obj}

public theorem mapped_increment_le (hx : X.vol = 0) (g : X ⟶ₒ Z)
    {L N : X.Cut} (h : L ≤ N) :
    A.dlen (g.map N) - A.dlen (g.map L) ≤ A.dlen N - A.dlen L := by
  rw [A.dlen_map, A.dlen_map]
  linarith only [A.dlen_mono hx (inf_le_inf h (le_refl g.ker))]

private theorem diff_map {g : X ⟶ₒ Z} (hg : Function.Injective g) (L N : X.Cut) :
    A.ddist (g.map L) (g.map N) = A.ddist L N := by
  rw [AC.ddist, ← Obj.Hom.map_sup, ← Obj.Hom.map_inf_comap,
    Obj.Hom.comap_map_of_injective hg, A.dlen_map_of_injective hg, A.dlen_map_of_injective hg]
  rfl

private theorem eq_of_diff (hx : X.vol = 0) {L N : X.Cut} (h : A.ddist L N ≤ 0) : L = N := by
  have le : L ⊓ N ≤ L ⊔ N := inf_le_left.trans le_sup_left
  have eq := le.eq_or_lt.resolve_right (fun lt =>
    (A.dlen_strictMono hx lt).not_ge (sub_nonpos.mp h))
  exact le_antisymm
    (le_sup_left.trans (eq.ge.trans inf_le_right))
    (le_sup_right.trans (eq.ge.trans inf_le_left))

private theorem diff_le (hx : X.vol = 0) (hz : Z.vol = 0)
    (g : X ⟶ₒ Z) {L N : X.Cut} {L' N' : Z.Cut}
    (h : L ≤ N) (h' : L' ≤ N') (e : g.map L = L') :
    A.ddist (g.map N) N' ≤ (A.dlen N - A.dlen L) + (A.dlen N' - A.dlen L') := by
  subst L'
  unfold AC.ddist
  linarith only [mapped_increment_le hx g h, A.dlen_mod (g.map N) N',
    A.dlen_mono hz (le_inf (g.map_mono h) h')]

end

variable (p : pr) {t : ℝ}

omit [SharpAPI] [A.TorsionComplete] in
private theorem invariant {B C : Box} (hc : x.HasCross (V.place p) t B C)
    (h : a ≤ b) :
    A.ddist ((x.cross (V.place p) t B C a).map ((V.place p).spec t (x.slot _ _) (E B a)))
      ((V.place p).spec t (x.slot _ _) (E C a)) =
    A.ddist ((x.cross (V.place p) t B C b).map ((V.place p).spec t (x.slot _ _) (E B b)))
      ((V.place p).spec t (x.slot _ _) (E C b)) := by
  obtain ⟨q, hq⟩ := V.exists_ne p
  have m (J : Box) :
      ((x.srad J q h).red (V.place p) t).map ((V.place p).spec t (x.slot J a) (E J a)) =
        (V.place p).spec t (x.slot J b) (E J b) := by
    rw [← d.follows J q h]
    exact ((V.place p).spec_map_of_injective t (x.srad J q h)
      (d.pre.sharp J q h).bijective.1
      (d.pre.srad_red_bijective J hq h t).1 (E J a)).symm
  rw [← diff_map (d.pre.srad_red_bijective C hq h t).1, m,
    ← Obj.Hom.comp_map, ← hc.rad q h, Obj.Hom.comp_map, m]

private abbrev through (x : RDiag A pr) (v : A.Place) (t : ℝ)
    (Y : ∀ w, (x.tape w).Cut) (B : Box) (w : ℝ) :=
  ((x.eval B w).red v t).map (v.spec t (x.tape w) (Y w))

omit [SlotAPI] [SharpAPI] [A.TorsionComplete] in
private theorem through_le (t : ℝ) (B : Box) (w : ℝ) :
    through x (V.place p) t Y B w ≤ (V.place p).spec t (x.slot B w) (E B w) := by
  refine (V.place p).map_spec_le t (x.eval B w) ?_
  rw [← d.image, d.envelope]
  exact (d.growing B).le_envelope _

omit d [SlotAPI] [SharpAPI] [A.TorsionComplete] in
private theorem loss (v : A.Place) (t : ℝ) {B D : A.Bundle} (f : B ⟶ᵦ D)
    {X : B.Cut} (hx : B.Good X) :
    A.dlen (v.spec t D (f.fiber.map X)) - A.dlen ((f.red v t).map (v.spec t B X)) ≤
      D.price (f.fiber.map X) + B.price (X ⊓ f.fiber.ker) - B.price X := by
  rw [v.spec_eq_sp t (hx.map f), v.spec_eq_sp t hx]
  have h := v.altLoss_le f hx D.good_bot t
  rw [BarePlace.altLoss, Bundle.Hom.regret, bot_sup_eq, v.sp_bot, bot_sup_eq,
    Obj.Hom.comap_bot, Bundle.price_bot, sub_zero] at h
  exact h

private theorem through_gap (hp : (x.slot B a).price (E B a) ≤ f B a) (t : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in atTop, A.dlen ((V.place p).spec t (x.slot B w) (E B w)) -
      A.dlen (through x (V.place p) t Y B w) ≤ ε := by
  have g := d.growing B
  have lenE (w : ℝ) : len (E B w) = len (E B a) := by
    rw [d.envelope]
    exact tendsto_nhds_unique (g.tendsto_len w) (g.tendsto_len a)
  have lim : Tendsto
      (fun w => A.dlen ((V.place p).spec t (x.slot B w) (E B w)) -
        A.dlen ((V.place p).spec t (x.slot B w) (U B w)))
      atTop (𝓝 0) := by
    simp_rw [Place.dlen_spec, lenE]
    have lu := g.tendsto_len a
    rw [← d.envelope] at lu
    simpa using (tendsto_const_nhds (x := len (E B a)) |>.const_mul ((V.place p).n * max t 0)).sub
      (lu.const_mul ((V.place p).n * max t 0))
  have e : 0 < ε / 3 := by positivity
  filter_upwards [lim.eventually (ge_mem_nhds e), d.upper hp _ e, d.cost B _ e]
    with w near hi lo
  have l := loss (V.place p) t (x.eval B w) (d.tape w)
  rw [← d.image] at l
  unfold through
  linarith only [near, hi, lo, l]

public theorem cross {B C : Box} (hc : x.HasCross (V.place p) t B C)
    (hb : ∀ B a, (x.slot B a).price (E B a) ≤ f B a) (a : ℝ) :
    (x.cross (V.place p) t B C a).map ((V.place p).spec t (x.slot B a) (E B a)) =
      (V.place p).spec t (x.slot C a) (E C a) := by
  apply eq_of_diff ((V.place p).vol_R ..)
  refine le_eps 2 fun ε he => ?_
  obtain ⟨w, hw, hl, hr⟩ :=
    ((eventually_ge_atTop a).and ((d.through_gap p (hb B a) t he).and
      (d.through_gap p (hb C a) t he))).exists
  rw [d.invariant p hc hw, zero_add, mul_two]
  refine (diff_le ((V.place p).vol_R ..) ((V.place p).vol_R ..) _
    (d.through_le p t B w) (d.through_le p t C w) ?_).trans (add_le_add hl hr)
  unfold through
  rw [← Obj.Hom.comp_map, hc.eval]

end Recovery
end OAI.NumberTheory.BSD.Induce
