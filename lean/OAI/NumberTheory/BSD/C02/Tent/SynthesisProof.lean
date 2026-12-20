module
public import OAI.NumberTheory.BSD.C02.Tent.Synthesis
public import OAI.NumberTheory.BSD.C02.Chime.Tolls
public import OAI.NumberTheory.BSD.C02.Charge.Charge
public import OAI.NumberTheory.BSD.C02.Charge.RectStock
import OAI.NumberTheory.BSD.C02.Tent.Kite
import OAI.NumberTheory.BSD.C02.Tent.Slots
import OAI.NumberTheory.BSD.C02.Angle.Orthogonal
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent.Ghost
open RankCircuits Bell Polynomial

variable {p : Nat.Primes} {S T : Type} [CommRing S] [CommRing T]
variable [Algebra (Cp p) S] [Algebra (Cp p) T]
variable {y z : ℕ → S} {i k : ℕ}

local notation "q" => p.val

/-! ## Algebra -/

private def Whole (p : Nat.Primes) [Algebra (Cp p) S] (R : Subring S)
    (y : ℕ → S) : Prop :=
  ∀ i, coord p y i ∈ R

variable {R : Subring S}

private theorem Whole.sub (hy : Whole p R y) (hz : Whole p R z) :
    Whole p R (y-z) := by
  have c : Closed (fun _ x => x ∈ R) :=
    ⟨fun _ => R.zero_mem, R.one_mem, R.neg_mem, R.add_mem, R.mul_mem⟩
  exact fun _ => (c.cap p _).sub (h:=0) (fun i _ => hy i) (fun i _ => hz i)
    _ (Nat.lt_succ_self _)

local notation "Cₚ" => CAlgHom (R:=Cp p)

variable (p) in
private abbrev pulse (i : ℕ) (s : S) :=
  Ghost.lift p (fun j => if j = i then s else 0)

variable (p) in
private theorem pulse_ghost {j} (hj : j ≤ i) (s : S) :
    pulse p i s j = (q:S)^j * (if j = i then s else 0) := by
  rw [at_coord p (x:=pulse p i s), pulse, coord_lift]
  refine (coord_zero_iff p).mp fun _ h => ?_
  rw [pulse, coord_lift, ite_eq_right (h.trans_le hj).ne]

private theorem pulse_whole {s : S} (hs : s ∈ R) : Whole p R (pulse p i s) := by
  intro j; rw [coord_lift]; split
  · exact hs
  · exact R.zero_mem

variable (p) in
/-- The remainder after the current digit. -/
private def rest (i : ℕ) (y : ℕ → S) : ℕ → S[X] :=
  Cₚ ∘ y - pulse p i X - pulse p i (C (coord p y i) - X)

private theorem Whole.rest (h : Whole p R y) :
    Whole p (Plume.gauss R) (rest p i y) := by
  have hy : Whole p (Plume.gauss R) (Cₚ ∘ y) := by
    intro j
    rw [coord_map]
    exact Plume.C_mem (h j)
  exact (hy.sub (pulse_whole (Plume.X_mem R))).sub
    (pulse_whole ((Plume.gauss R).sub_mem (Plume.C_mem (h i)) (Plume.X_mem R)))

variable (p) in
private theorem rest_zero (hy : ∀ j < i, y j = 0) :
    ∀ j < i+1, rest p i y j = 0 := by
  intro j hj
  have h := Nat.le_of_lt_succ hj
  simp only [rest, Pi.sub_apply, Function.comp_apply, CAlgHom_apply, pulse_ghost p h]
  split
  · next e =>
      subst j
      rw [at_coord p hy, map_mul, map_pow, map_natCast, mul_sub]
      abel
  · next e => simp [hy j (h.lt_of_ne e)]

/-! ## Semantics -/

variable {b G : Bell p S} {x : Plane} {d w : ℝ} {g : Crest}

private theorem pulse_basket {s} (h : Has b x (q^i*d) s) :
    Basket b x d (pulse p i s) := by
  intro j
  rw [pulse, coord_lift]
  split
  · next e => subst j; exact h
  · exact has_closed.zero _

private theorem Has.send {s} (h : Has b x d s) (f : S →ₐ[Cp p] T) :
    Has (send f b) x d (f s) := by simpa using Bell.Absorbs.send h f

private theorem Basket.send (h : Basket b x d y) (f : S →ₐ[Cp p] T) :
    Basket (send f b) x d (f ∘ y) :=
  fun _ => by rw [coord_map]; exact (h _).send f

variable [Timbre]

/-- Representation invariant. -/
private structure Speaks (g : Crest) (x : Plane) (k : ℕ) (w : ℝ) (b G : Bell p S)
    (y : ℕ → S) : Prop where
  stock : G.Stock
  basket : Basket b x 0 y
  iff_send {T : Type} [CommRing T] [Algebra (Cp p) T] (f : S →ₐ[Cp p] T) (c) :
    (send f b * c).Absorbs (send f G) ↔ Pass (send f b * c) x k w g.song (f ∘ y)

private theorem Speaks.iff_extra (h : Speaks g x k w b G y) (c : Bell p S) :
    (b*c).Absorbs G ↔ Pass (b*c) x k w g.song y := by
  simpa only [send_id] using! h.iff_send (AlgHom.id ..) c

private theorem Speaks.full (h : Speaks g x k w b G y) :
    Pass (b*G) x k w g.song y :=
  (h.iff_extra _).mp (h.stock.absorbs.mul_left b)

private theorem Speaks.end (h : Speaks g x k w b G y) (hz : ∀ j < k, y j = 0) :
    b * G = b := by
  have t := h.iff_extra 1
  rw [mul_one] at t
  exact (t.mpr (pass_of_zero hz)).eq h.stock.pos

private theorem Speaks.send_mul (h : Speaks g x k w b G y)
    (f : S →ₐ[Cp p] T) (c : Bell p T) :
    Speaks g x k w (send f b * c) (send f G) (f ∘ y) where
  stock := h.stock.send _
  basket := (h.basket.send _).mul_right _
  iff_send _ _ := by
    rw [map_mul,mul_assoc,send_send,send_send]
    exact h.iff_send _ _

open scoped RealInnerProductSpace in
private theorem Speaks.sub (pw : 0 < w) (h : Speaks g x k w b G y)
    {v : Plane} {a : ℝ} (cover : ∀ t, 0 < g.song t → g.song t ≤ ⟪v,t⟫ + a)
    (hz : Basket b x 0 z) (hz' : Basket b (v+x) (w*a) z) :
    Speaks g x k w b G (y-z) where
  stock := h.stock
  basket := h.basket.sub hz
  iff_send f c := by
    have e : f ∘ (y-z) = f ∘ y - f ∘ z := funext fun _ => map_sub ..
    have m := (hz.send f).mul_right c
    rw [h.iff_send,e, sub_pass ((h.basket.send f).mul_right c) m
      (pass_wing pw m ((hz'.send f).mul_right c) cover)]

/-- The invariant in the split. -/
private theorem Speaks.rest (pw : 0 < w) (h : Speaks g x k w b G y) (i) :
    Speaks g x k w
      (send Cₚ b * Bell.split p (coord p y i) (g.hi x (q^i*w)) (g.lo x (q^i*w)))
      (send Cₚ G) (rest p i y) := by
  let e := coord p y i
  let b' := send Cₚ b * Bell.split p e (g.hi x (q^i*w)) (g.lo x (q^i*w))
  have hl : Has b' (g.v+x) (q^i*w*g.a) X :=
    ((stock_tap _ _ _).absorbs.mul_right _).mul_left _
  have hr : Has b' (-g.v+x) (q^i*w*g.d) (C e - X) :=
    ((stock_tap _ _ _).absorbs.mul_left _).mul_left _
  have h0 : Has b' x 0 (X + (C e - X)) := by
    rw [add_sub_cancel]
    exact ((basket_base.mp h.basket i).send Cₚ).mul_right _
  obtain ⟨cl,cr⟩ := g.center (mul_pos (pow_pos (W.q_pos p) i) pw) h0 hl hr
  exact ((h.send_mul Cₚ _).sub pw (fun _ hv => (g.below hv).1)
    (pulse_basket (by rwa [mul_zero])) (pulse_basket (by rwa [← mul_assoc]))).sub pw
    (fun _ hv => (g.below hv).2)
    (pulse_basket (by rwa [mul_zero])) (pulse_basket (by rwa [← mul_assoc]))

omit [Timbre] in
private theorem join_bind (u v : Shot) (e : S) (r : Bell p S[X])
    (h : send Cₚ b * Bell.split p e u v * r = send Cₚ b * Bell.split p e u v * send Cₚ G) :
    b * Bell.bind p e u v r = b * G * mask p e u v := by
  have t := congrArg (Bell.bind p e u v) h
  unfold Bell.bind Bell.split at t
  rw [mul_assoc, binds_mul, binds_splits, mul_assoc (send Cₚ b),
    binds_mul, binds_splits, binds_lift, ← mul_assoc] at t
  exact t

variable [Charges]

private theorem Speaks.mask (pw : 0 < w) (h : Speaks g x k w b G y)
    (hi : i < k) (hz : ∀ j < i, y j = 0) :
    b * G * mask p (coord p y i) (g.hi x (q^i*w)) (g.lo x (q^i*w)) = b * G :=
  (g.free pw (h.basket.mul_right G) h.full hi hz).eq <|
    (stock_mask _ (.inl (g.lt (mul_pos (pow_pos (W.q_pos p) i) pw)))).pos

/-! ## Recursion -/

private def Placed (D : Plume.Gap) (g : Crest) (x : Plane) (d r : ℝ) : Prop :=
  g.a = d*D.a ∧ g.d = d*D.b ∧ rho (loc (-g.v+x)) (loc (g.v+x)) = d*r

private def stepGap (D : Plume.Gap) {w : ℝ} (pw : 0 < w) : Plume.Gap :=
  ⟨w * D.a,w * D.b,mul_pos pw D.pos,mul_neg_of_pos_of_neg pw D.neg⟩

private abbrev sing (K : Plume S) (p : Nat.Primes) [Algebra (Cp p) S] (g : Crest)
    (x : Plane) (d r : ℝ) :=
  K.run p r (loc (g.v+x)) (loc (-g.v+x)) d

omit [Timbre] [Charges] in
private theorem sing_wrap {D : Plume.Gap} {r} (K : Plume S[X]) (e : S)
    (hp : Placed D g x d r) (pw : 0 < w) :
    sing (K.wrap e (stepGap D pw)) p g x d r =
      Bell.bind p e (g.hi x w) (g.lo x w) (sing K p g x d r) := by
  rw [sing, Plume.run_wrap _ _ _ _ hp.2.2, Crest.hi, Crest.lo, hp.1, hp.2.1,
    mul_left_comm w d, mul_left_comm w d]
  rfl

private theorem synth (D : Plume.Gap) (pw : 0 < w) (n : ℕ)
    (hy : Whole p R y) (hz : ∀ j < i, y j = 0) (hn : i+n=k) :
    ∃ K : Plume S, K.Good R ∧
      ∀ ⦃g x d r⦄, Placed D g x d r → ∀ ⦃b G⦄, Speaks g x k w b G y →
        b * sing K p g x d r = b * G := by
  induction n generalizing S i with
  | zero =>
    obtain rfl : i=k := hn
    refine ⟨_,Plume.good_unit R, fun _ _ _ _ _ _ _ h => ?_⟩
    rw [sing,Plume.run_unit,mul_one,h.end hz]
  | succ n ih =>
    obtain ⟨K,hk,eq⟩ := ih hy.rest (rest_zero p hz) (by omega)
    have pos := mul_pos (pow_pos (W.q_pos p) i) pw
    refine ⟨_,hk.wrap (hy i) (stepGap D pos), ?_⟩
    intro g x d r hp b G h
    rw [sing_wrap _ _ hp,join_bind _ _ _ _ (eq hp (h.rest pw i)),
      h.mask pw (by omega) hz]

variable [RunFacts] [SenseFacts] {α : Type} [Finite α]

private def unitBall (p : Nat.Primes) (α : Type) : Subring (α → Cp p) where
  carrier := {f | ∀ a, ‖f a‖ ≤ 1}
  zero_mem' a := by simp
  one_mem' a := by simp
  neg_mem' h a := by simpa using h a
  add_mem' h i a := (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h a) (i a))
  mul_mem' h i a := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (h a)).trans (i a))

omit [Charges] in
private theorem start (f : α → Ainf p) {j} (hc : Costed g.song)
    (hj : ∀ t, Early p j k (g.song t)) :
    Speaks g x k ((q:ℝ)^j) (record p id (loc x)) (digit x f k g.song).run (tape f j) where
  stock := RunFacts.stock _
  basket :=
    tape_basket (φ:=AlgHom.id ..) (by rw [Retains, send_id]; exact (stock_record ..).absorbs)
  iff_send φ c := digit_test
    (Bell.Absorbs.mul_right ((stock_record p id _).absorbs.send φ) c)
    hc g.continuous hj

/-- A single plume for every placement (center and wing sites), scale
and crest satisfying the listed conditions. The first two conditions
scale the intercepts. The next scales the distance between wings
from the distance used for rebate at scale one. -/
private theorem plume (f : α → Ainf p) (D : Plume.Gap) (k : ℕ) (B : ℝ) :
    ∃ K : Plume (α → Cp p), K.Integral ∧
      ∀ (g : Crest) (x : Plane) (d r : ℝ), g.a = d*D.a → g.d = d*D.b →
        rho (loc (-g.v+x)) (loc (g.v+x)) = d*r →
        Costed g.song → (∀ t, g.song t ≤ B) →
        record p id (loc x) * K.run p r (loc (g.v+x)) (loc (-g.v+x)) d =
          record p id (loc x) * (digit x f k g.song).run := by
  obtain ⟨j,hj⟩ := exists_early p k B
  have h : Whole p (unitBall p α) (tape f j) := fun i a => tape_norm i a
  obtain ⟨K,hk,eq⟩ := synth D (W.qpow_pos p j) k h (i:=0)
    (fun _ h => by omega) (zero_add k)
  exact ⟨K, ⟨hk.mem,hk.one⟩, fun _ _ _ _ ha hd hr hc hb =>
    eq ⟨ha,hd,hr⟩ (start f hc (fun t => hj.mono (hb t)))⟩

end OAI.NumberTheory.BSD.C02.Tent.Ghost
end

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open RankCircuits Transcendence.Tensor Bell

variable {p : Nat.Primes} {A : Slot}

/-! ## Plume to pouch -/

namespace Plume

variable (K : Plume (A → Cp p)) (v w : Plane)

private abbrev alph {I : Wing} (c : I.Cut) : Slot where
  carrier := c.s
  ne := ⟨⟨_,c.mem⟩⟩

private abbrev edge (t : ℕ+) (m : ℝ) : Silk Plane (A → Cp p) :=
  (Silk.atom v (fun i : alph (K.box t).l => m * K.l.w i) id).join
    (Silk.atom w (fun j : alph (K.box t).r => m * K.r.w j) id) (fun i j => K.val i j)

private theorem edge_dev (t : ℕ+) (m : ℝ) :
    (K.edge v w t m).dev = (K.clip (K.box t)).dev (loc v) (loc w) m := by
  simp only [Silk.dev, edge, Silk.send_join, Silk.send_atom]
  rfl

private abbrev pouch : Pouch p A :=
  fun t => (Silk.record (Cp p) A 0).prod
    ((K.edge v w t (1/t)).bonus (K.rebate (dist w v) t))

private theorem fits_pouch (hk : K.Integral) {B : ℝ} (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    (K.pouch v w).Fits B where
  free t := (Silk.free_record _ _).prod_of fun _ =>
    ⟨(⟨_, (K.box t).l.mem⟩, ⟨_, (K.box t).r.mem⟩), congrFun hk.one _⟩
  holds _ := (Silk.holds_record ..).prod_left _
  radius t s hs := by
    rcases Layout.supp_prod (Layout.atom (0:Plane) A) (K.edge v w t (1/t)).loc hs with h|h
    · rw [show s = 0 from Layout.supp_atom _ _ h, norm_zero]
      exact (norm_nonneg _).trans hv
    · rcases Layout.supp_prod (Layout.atom v (alph (K.box t).l))
        (Layout.atom w (alph (K.box t).r)) h with h|h
      · rwa [show s = v from Layout.supp_atom _ _ h]
      · rwa [show s = w from Layout.supp_atom _ _ h]

private theorem pose_pouch (d : ℝ) (R : Turn) (x : Plane) :
    Pouch.pose (K.pouch v w) d R x =
      fun t => (Silk.record (Cp p) A x).prod
        ((K.edge (R (d • v) + x) (R (d • w) + x) t (d/t)).bonus
          (d * K.rebate (dist w v) t)) := by
  funext t
  simp only [Pouch.pose, pouch, edge, Silk.dilate_prod, Silk.record, Silk.dilate_bonus,
    Silk.dilate_join, Silk.dilate_atom, Silk.send_prod, mul_zero, smul_zero, map_zero,
    zero_add, Silk.send_bonus, Silk.send_join, Silk.send_atom, ← mul_assoc, mul_one_div]

private theorem can (hk : K.Integral) {B H : ℝ} (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    Can p A B H (fun d R x => record p id (loc x) *
      run p K (dist w v) (loc (R (d • v) + x)) (loc (R (d • w) + x)) d) := by
  refine ⟨_, K.fits_pouch v w hk hv hw, fun d hd _ R x => ?_⟩
  rw [Pouch.bell, pose_pouch, Silk.bell_prod, Silk.bell_record, Silk.bell_bonuses,
    Silk.bell, ← mul_assoc]
  simp only [edge_dev]
  rw [K.clip_box hk hd _ _ _ (by rintro rfl; simp), mul_assoc, mk_mul_cashes]
  rfl

end Plume

/-! ## Pouch language for carts -/

variable {B H : ℝ}

open MeasureTheory Momentum in
public theorem wave_costed {f : ℝ → ℝ} (hf : IsTent B f) (d : ℝ) (R : Turn) :
    Costed (wave f d R) := by
  have h := hf.integrable_fst
  rw [← Plane.lambda_map_orthogonal R.symm] at h
  have i : Integrable (wave f d R) (Λ Plane) :=
    (h.comp_measurable R.symm.continuous.measurable).const_mul d
  exact i.pos_part

variable [Timbre]

public abbrev held (x : Plane) (C : Cart p A) :=
  record p id (loc x) * C.run

/-- Synthesize a family of carts with central record. -/
@[expose] public def Plays (p : Nat.Primes) (A : Slot) (B H : ℝ)
    (C : ℝ → Turn → Plane → Cart p A) : Prop :=
  Can p A B H (fun d R x => held x (C d R x))

variable {C D : ℝ → Turn → Plane → Cart p A}

public theorem Plays.congr (h : Plays p A B H C)
    (e : ∀ d, 0 ≤ d → d ≤ H → ∀ R x, (C d R x).Equiv (D d R x)) :
    Plays p A B H D :=
  Can.congr h fun _ hd hH _ _ => congrArg (_ * ·) (e _ hd hH _ _)

variable [RunFacts]

public theorem Plays.add (h : Plays p A B H C) (j : Plays p A B H D) :
    Plays p A B H (fun d R x => C d R x + D d R x) := by
  refine (Can.mul h j).congr fun _ _ _ _ _ => ?_
  unfold held
  rw [mul_mul_mul_comm, (stock_record ..).idem, Cart.run_add]

public theorem Plays.zero (hb : 0 ≤ B) :
    Plays p A B H (fun _ _ _ => 0) :=
  (Can.record hb).congr fun _ _ _ _ _ => by rw [held,Cart.run_zero,mul_one]

public theorem Plays.sum {ι : Type*} {C : ι → ℝ → Turn → Plane → Cart p A}
    (h : ∀ i, Plays p A B H (C i)) (hb : 0 ≤ B) (s : Finset ι) :
    Plays p A B H (fun d R x => ∑ i ∈ s, C i d R x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero hb
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

public theorem held_hold {α : Type} (f : A → α) (x : Plane) :
    held x (hold p x f) = record p id (loc x) := by
  rw [held,Cart.run_hold]
  exact ((stock_record ..).absorbs.mono
    (record_le p _ (fun _ _ => congrArg f))).eq (stock_record ..).pos

public theorem Plays.hold (hb : 0 ≤ B) {α : Type} (f : A → α) :
    Plays p A B H (fun _ _ x => hold p x f) :=
  (Can.record hb).congr fun _ _ _ _ _ => (held_hold ..).symm

/-! ## Profiles -/

variable [Charge]

private theorem held_zero_digit (f : A → Ainf p) (k) (x : Plane) :
    held x (digit x f k 0) = record p id (loc x) := by
  have e := Charge.digit_zero x f k
  unfold Cart.Equiv at e
  rw [held,e]
  exact held_hold f x

open scoped RealInnerProductSpace

omit [Timbre] [RunFacts] [Charge] in
private theorem formula (R : Turn) {d c h} (hd : 0 < d) (hb : 0 < B) (t : Plane) :
    let v := R (d • vert (-B))
    max (min (⟪v,t⟫ + d*(h+B*c)) (⟪-v,t⟫ + d*(h-B*c))) 0 =
      wave (tentPeak B c h) d R t := by
  obtain ⟨t,rfl⟩ := R.surjective t
  have a : ⟪vert (-B),t⟫ = t.fst * -B := by simp [vert]
  dsimp only
  rw [inner_neg_left,R.inner_map_map,real_inner_smul_left,a,
    wave,tentPeak,R.symm_apply_apply]
  have e (x y : ℝ) : h - max x y = min (h-x) (h-y) := by cash
  rw [abs_eq_max_neg, mul_max_of_nonneg _ _ hb.le, e,
      mul_max_of_nonneg _ _ hd.le,mul_min_of_nonneg _ _ hd.le,mul_zero,max_comm]
  ring_nf

variable [Charges] [SenseFacts]

private theorem peak (y : A → Ainf p) (k : ℕ) {c h} (hb : 0 < B) (hh : 0 < h) (hc : h < B*c) :
    Plays p A B H (fun d R x => digit x y k (wave (tentPeak B c h) d R)) := by
  let v := vert (-B)
  let D : Plume.Gap := ⟨h+B*c, h-B*c, by cash, by cash⟩
  have hv : ‖v‖ ≤ B := by simp [v,abs_of_pos hb]
  obtain ⟨K,hk,run⟩ := Ghost.plume y D k (H*h)
  refine (Plume.can K v (-v) hk hv (by rwa [norm_neg])).congr fun d hd hH R x => ?_
  beta_reduce
  rcases hd.eq_or_lt with e|hd
  · subst d
    rw [show wave _ 0 R = 0 from funext (fun _ => zero_mul _), held_zero_digit]
    simp [Plume.collapse K hk]
  let g : Ghost.Crest := ⟨R (d • v), d*(h+B*c), d*(h-B*c), by cash, by cash⟩
  have song : g.song = wave (tentPeak B c h) d R := funext (formula R hd hb)
  rw [← song, smul_neg, map_neg]
  apply run g _ d _ rfl rfl
  · rw [rho_loc,dist_add_right]
    dsimp only [g]
    rw [← map_neg,← smul_neg,R.dist_map,dist_smul₀,Real.norm_of_nonneg hd.le]
  · rw [song]
    exact wave_costed (IsTent.one hb hh hc) _ _
  · rw [song]
    intro t
    unfold wave tentPeak
    cash only [hb, hh, hd, hH]

private theorem play_digit (y : A → Ainf p) (k : ℕ) (hb : 0 ≤ B)
    {f : ℝ → ℝ} (hf : IsTent B f) :
    Plays p A B H (fun d R x => digit x y k (wave f d R)) := by
  induction hf with
  | zero =>
    refine (Can.record hb).congr fun d _ _ R x => ?_
    beta_reduce
    rw [show wave (fun _ => 0) d R = 0 from funext (fun _ => mul_zero _), held_zero_digit]
  | one hb hh hc => exact peak _ _ hb hh hc
  | @join f g hf hg ih jh =>
    refine (ih.add jh).congr fun d hd _ R x => ?_
    have e : wave (fun r => max (f r) (g r)) d R = wave f d R ⊔ wave g d R :=
      funext fun _ => mul_max_of_nonneg _ _ hd
    rw [e]
    exact Eq.symm (Charge.digit_sup x y k (wave_costed hf _ _) (wave_costed hg _ _))

variable [LegacyPrism] [BoxFacts]

open NumberField

private theorem play_branch {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (v : FinEmb K p) (j : ℤ) (y : A → 𝓞 K) (m : ℕ)
    (hb : 0 ≤ B) {f : ℝ → ℝ} (hf : IsTent B f) :
    Plays p A B H (fun d R x => branch x v j y m (wave f d R)) := by
  obtain ⟨M,hM⟩ := hf.bounded
  obtain ⟨P,r,hj,k,N,c,hc,bd⟩ := exists_branchRect v j m (H*M)
  let b := RingOfIntegers.basis K
  let z := fun l a => P.map ((Over.coord b l) (c * Over.ofR P.R (y a)))
  refine ((Plays.hold hb y).add
    (Plays.sum (fun l => play_digit (z l) k hb hf) hb Finset.univ)).congr fun d hd hH R x => ?_
  have pos := (hf.nonneg 0).trans (hM 0)
  have le (t) : wave f d R t ≤ N * P.μ :=
    (mul_le_mul_of_nonneg_left (hM _) hd).trans
      ((mul_le_mul_of_nonneg_right hH pos).trans bd)
  exact Eq.symm (Charge.branch_rect x r hc y b _ (Filter.Eventually.of_forall le))

public theorem synthesisProof : Synthesis where
  can_digit _ y k _ _ hb _ _ hf := play_digit y k hb hf
  can_branch _ _ _ _ _ v j y k _ _ hb _ _ hf := play_branch v j y k hb hf

end OAI.NumberTheory.BSD.C02.Tent
