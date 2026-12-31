module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Troupe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Eval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Sharp regularity through a troupe

The agency solve preserves a grammar at the terminal cut which admits
joint arcs at cost `S + tiny`. This is much more regularity than the
cost of the full wave fields prior to averaging. Moreover, the ether
allows a finer angular cost along rays around the characteristic shell;
passing through `Lucid.tint` doesn't lose this. These sharper bounds are
needed e.g. when crafting the angular response *using the solution*,
not approximations that accumulate errors after many corrections.

* `Head.Sharp`: regularity at a rating through evaluated fields.
* `Cast.Rays`: sharp through each coefficient; plus charge rule.
* `Troupe.Badge.rays`: proof for any installed booked solution.
* `Venue.Campaign.bed_sound`: health through a campaign.
* `Cast.Spins`, `Cast.Dilation`: symmetries of the score,
  formulated using a concrete permutation of stamps.
  Implies e.g. reality of the evaluated fields.
* Geometry inputs for these symmetries.

See `Theory` for these statements in combination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

namespace Head

/-- Sharp coefficients, on the momentum `zone`. -/
structure Sharp (e : Venue) (l : Lease) (r : Head) : Prop where
  symm (v x) : (r.1 v x).IsSymm
  width : UniformZ (l.width e.y) (Function.uncurry r.1)
  lifts : LiftsOn (Function.uncurry r.2) {z | z.2 ∈ zone}
  hol {z} : z.2 ∈ zone → Hol (Function.uncurry r.2) (disc (l.width e.y) z)
  probe {γ} : e.Probe (l.width e.y) (e.angularTip l) γ →
    Arc (Function.uncurry r.2 ∘ γ)

variable {e : Venue} {l : Lease} {r s : Head}

theorem Sharp.zero : Sharp e l 0 where
  symm _ _ := rfl
  width := .const 0
  lifts := .const 0
  hol _ := .const 0
  probe _ := .const 0

theorem Sharp.add (h : Sharp e l r) (k : Sharp e l s) : Sharp e l (r + s) where
  symm v x := (h.symm v x).add (k.symm v x)
  width := ⟨h.width.lifts.add k.width.lifts, fun x => (h.width.hol x).add (k.width.hol x)⟩
  lifts := h.lifts.add k.lifts
  hol hz := (h.hol hz).add (k.hol hz)
  probe hp := (h.probe hp).add (k.probe hp)

theorem Sharp.sum {ι : Type} {s : Finset ι} {f : ι → Head}
    (h : ∀ i ∈ s, Sharp e l (f i)) : Sharp e l (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Head

open Crown Lucid DSL

theorem Lease.Good.angular {e : Venue} {l : Lease} (hl : l.Good e.y e.j) :
    e.angularEntry ≤ l.width e.y :=
  (e.y.width_mono _ (by decide : 130000 ≤ 150000)).trans (hl.S_lo.trans (l.le_width e.y))

section

variable {t : Tune}

def rawHead (f : Parcel.Case → GM t.key) (g : Parcel.Case → GO t.key) : Head :=
  (fun v x => f (Parcel.point v) (0,x),
   fun v z => g (Parcel.point v) (0,z))

theorem sharp_raw [ArcTheory] [LucidTheory]
    {e : Venue} {l} (he : e.OK) (hl : l.Good e.y e.j)
    (hb : Bandwidth Venue.zones e.angularEntry (e.ether l))
    {P : Sheet ℕ t.key Unit → Prop}
    (hp : ∀ s, P s → UniformZ (l.width e.y) (s 0))
    {f : Parcel.Case → GM t.key} {g : Parcel.Case → GO t.key}
    (hf : ∀ i j, P (Sheet.gather (fun p x => f p x i j)))
    (hs : ∀ p x, (f p x).IsSymm)
    (hg : tint (e.ether l) P Venue.zones g) :
    Head.Sharp e l (rawHead f g) where
  symm _ _ := hs _ _
  width := by
    refine UniformZ.matrix fun i j => unspec
      (f := fun z => f (0,z.1) (0,z.2) i j) ?_
    have hw := hp _ (hf i j)
    exact ⟨hw.lifts.comp ((LiftsOn.const 0).pair LiftsOn.id) (Set.mapsTo_univ ..),
      fun z => (hw.hol (0,z)).comp ((Hol.const 0).pair Hol.id)
        (fun _ hy => High.pair mem_disc_self hy)⟩
  lifts :=
    (hg.lifts 0).comp
      ((LiftsOn.const 0).pair ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd))
      (fun _ hy => hy)
  hol {z} hz := by
    intro γ hγ hm
    have ha : Arc (fun t => Venue.screen (γ t)) := Arc.pair (fun _ => hγ.fst) hγ.snd
    have hw : 0 ≤ l.width e.y := (e.y.width_pos ..).le.trans hl.angular
    refine hg.arc (b := 0) ((Arc.const 0).pair ha) ?_ ?_ ?_
    · intro t ht
      exact wide_zone hw _ hz (High.snd (hm ht))
    · intro c hc
      exact hb.broad c hc (Parcel.point z.1) z.2 hz ha (fun t ht =>
        have h := High.mono (hm ht) hl.angular
        High.pair (high_pi_iff.mpr fun _ => h.fst) h.snd)
    · intro s hs
      exact ((hp s hs).hol (0,(Venue.screen z).1,z.2.1))
        ((Arc.const 0).pair (ha.fst.pair ha.snd.fst))
        (fun t ht =>
          High.pair mem_disc_self
            (High.pair (high_pi_iff.mpr fun _ => High.fst (hm ht)) (High.snd (hm ht)).fst))
  probe {γ} h := by
    have ha : Arc (fun t => Venue.screen (γ t)) := Arc.pair (fun _ => h.arc.fst) h.arc.snd
    refine hg.arc (b := 0) ((Arc.const 0).pair ha) (fun _ ht => (h.glint ht).1) ?_ ?_
    · intro c hc
      exact Venue.Test.ether (h.mono hl.angular le_rfl) he hc
    · intro s hs
      exact ((hp s hs).hol (0,(Venue.screen (γ 0)).1,(γ 0).2.1))
        ((Arc.const 0).pair (ha.fst.pair ha.snd.fst))
        (fun _ ht =>
          High.pair mem_disc_self (High.pair (high_pi_iff.mpr fun _ => h.v ht) (h.x ht)))

end

variable {e : Venue} {b : Board e.toParcel} {l : Lease}
variable {s : OrderSheet e.y} {w : ℝ}

theorem Board.Buys.symmetric (h : b.Buys e l w s) (v n x) :
    (e.series s v n x).IsSymm := by
  by_cases hn : n = 0
  · rw [hn, Parcel.series_zero]
    exact (h.now.healthy v x).symm.map _
  by_cases hg : ∃ i, n = MI.basis (.soft i)
  · obtain ⟨i,rfl⟩ := hg
    rw [Parcel.series_soft]
    exact ((h.soft i).symm v x).map _
  rw [Parcel.series_off _ _ _ hn (not_exists.mp hg)]
  rfl

omit [Request] [Design] [Forecast] in
theorem score_e_symm {t : Tune} {σ : Type} [Finite σ]
    {s : Score t} {k : Score.Ink t σ} {n}
    (h : ∀ z, (s.dens k n z).IsSymm) (U z) :
    (s.e k U n z).IsSymm :=
  (Clocks.before_map_congr (f := s.dens k n) (k := s.dens k n)
    (x := z.2) (y := z.2) (θ := z.1) (s := U)
    (Matrix.transposeLinearEquiv _ _ K KC).toLinearMap
    (fun _ _ => (h _).symm)).symm

open Pen

variable [Press] [Chief]

/-- Sharp statements through full effective coefficients, with
the charge rule. -/
structure Cast.Rays (f : Cast e b) (l : Lease) (s : OrderSheet e.y) : Prop where
  sharp {n} : n.size ≤ e.y.depth → Head.Sharp e l (f.coeff s n)
  null {n} : n.size ≤ e.y.depth → e.charge n ≠ 0 →
    (∀ v x, (f.coeff s n).1 v x = 0) ∧ (∀ v z, z ∈ zone → (f.coeff s n).2 v z = 0)

variable {f : Cast e b}

theorem Cast.Rays.reply (h : f.Rays l s) : Head.Sharp e l (f.reply s) :=
  Head.Sharp.sum (fun _ hn => h.sharp (MI.mem_cap.mp hn))

namespace Troupe

open Set

variable {t : Troupe e b l} {plus : (e.agent b l).Plus} {G : (e.agent b l).board.Stack}

abbrev fitted (t : Troupe e b l) (p : Parcel.Case) : Score b.plan.tune :=
  (e.agent b l).hall.score (t.user.lines 0) p

abbrev input (t : Troupe e b l) (s : OrderSheet e.y) :=
  t.user.ink 0 (b.plays s)

theorem Badge.fitted (ht : t.Badge f) (hi : t.user.Installed plus 0 G) (p) :
    t.fitted p = f.score (p.2 ()) :=
  (hi.score p).trans (ht.assigned.score _)

theorem Badge.input (ht : t.Badge f) (s p) :
    t.input s p = f.ink s (p.2 ()) :=
  ht.assigned.ink _ _

abbrev density (t : Troupe e b l) (s : OrderSheet e.y) (n : e.Index) (p : Parcel.Case) :
    GM b.plan.tune.key :=
  (t.fitted p).e (t.input s p) univ n

abbrev action (t : Troupe e b l) (s : OrderSheet e.y) (n : e.Index) (p : Parcel.Case) :
    GO b.plan.tune.key :=
  (t.fitted p).ham (t.input s p) univ n

theorem Badge.coeff (ht : t.Badge f) (hi : t.user.Installed plus 0 G) (s n) :
    f.coeff s n = rawHead (t.density s n) (t.action s n) := by
  apply Prod.ext
  · funext v x
    change _ = t.density s n _ _
    rw [density, ht.fitted hi, ht.input]
    rfl
  · funext v z
    change _ = t.action s n _ _
    rw [action, ht.fitted hi, ht.input]
    rfl

theorem final_mem [Score.Theory]
    (hi : t.user.Installed plus 0 G) (hu : t.user.Use (b.plays s))
    {n} (hn : n ∈ (e.agent b l).D) :
    Logic.OK (t.post ⊤).sliced n (t.density s n) ∧
    tint (e.ether l) (t.post ⊤ n) Venue.zones (t.action s n) := by
  have hc := (hi.played hu).correct
  rw [← post_eq hi]
  have htop := (hi.stack.valid isLowerSet_univ).read_top
  exact ⟨fun i j => htop hn (hc.e isLowerSet_univ isLowerSet_univ (subset_univ _) hn i j),
    tint.mono ((hc.ham isLowerSet_univ isLowerSet_univ (subset_univ _)).ok n hn)
      (fun _ hg => htop hn hg)⟩

theorem final_symm [Score.Theory]
    (hi : t.user.Installed plus 0 G) (hu : t.user.Use (b.plays s))
    (hs : b.Buys e l w s) {n} (hn : n ∈ (e.agent b l).D) (p z) :
    (t.density s n p z).IsSymm :=
  score_e_symm ((hi.played hu).correct.dens_symm (fun _ _ => hs.symmetric _ _) n hn) _ _

theorem Badge.rays [Score.Theory] [ArcTheory] [LucidTheory]
    (ht : t.Badge f)
    (hi : t.user.Installed plus 0 G) (hu : t.user.Use (b.plays s))
    (hs : b.Buys e l w s) :
    f.Rays l s where
  sharp hn := by
    rw [ht.coeff hi]
    obtain ⟨hd,ha⟩ := final_mem hi hu hn
    exact sharp_raw ht.ok ht.lease ht.licensed.aperture.bandwidth
      (fun _ hg => ht.post_width hn hg _) hd (final_symm hi hu hs hn) ha
  null {n} hn h := by
    rw [ht.coeff hi]
    obtain ⟨hd,ha⟩ := final_mem hi hu hn
    constructor
    · intro v x
      ext i j : 1
      exact congrFun (congrFun (post_zero (hd i j) h) 0) (0,(fun _ => v),x)
    · intro v z hz
      exact ha.zeroAt hz (fun g hg => by rw [post_zero hg h]; rfl)

end Troupe

/-! ## Health of the effective bed -/

omit [Press] [Chief]
variable [Silo.Warden.LowTheory]

/-- Movement of a bed by a tiny amount; useful both in dosing
and in peeling. No recovery claim. -/
theorem Parcel.Sound.update {p : Parcel} {g g' : Film} {w'}
    (h : p.Sound w g) (hh : p.Horizon)
    (hs : ∀ v x, (g' v x).IsSymm)
    (hw : UniformZ w' (Function.uncurry g'))
    (ht : Film.Turns p.group g')
    (hp : ∀ v x, Price (minimum p.y) (g' v x - g v x)) :
    p.Sound w' g' where
  healthy v x := (h.healthy v x).transfer (hs v x) ((hp v x).high (by yearprice []))
  width := hw
  turns := ht
  now v x := ((hp v x).mono (by yearprice [])).sub_trans (h.now v x)
  ahead v x := ((hp v x).mono (by unfold Year.tol; rw [hh.x]; yearprice [])).sub_trans
    (h.ahead v x)

/-- The evaluated bed at the very end of the score's cuts. -/
theorem Venue.Campaign.bed_sound {r} (h : e.Campaign r l s) : e.Sound l.S s.bed := by
  have hsm := Soft.sum (s := Finset.univ) (fun i _ => h.paying.soft i)
  refine h.sound.update h.ok.toHorizon ?_ ?_ ?_ ?_
  · intro v x
    exact (h.sound.healthy v x).symm.add (hsm.symm v x)
  · exact ⟨h.sound.width.lifts.add hsm.uniform.lifts,
      fun z => (h.sound.width.hol z).add (hsm.uniform.hol z)⟩
  · intro v v' t z hj x
    simp only [OrderSheet.bed, Pi.add_apply, h.sound.turns hj, hsm.turns hj, mul_add, add_mul]
  · intro v x
    simpa only [OrderSheet.bed, Pi.add_apply, add_sub_cancel_left] using hsm.price v x

end

/-! ## Periods

Axial/time jumps, reality and momentum scaling. The full solver
respects them *throughout*, not just at the final sharp coefficients.
When there's a visitor the joint rotation may flip that axis and
permute the visitor's payments. For conjugation we flip signs
on each pen wallet by `Parcel.twist`.
-/

section

open Pen Rotate ZoomCalc Set
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

/-- Axial map as in a jump. -/
abbrev jumpMap (t z : K) : Map := ⟨.az t z, false⟩

/-- Conjugation map. -/
abbrev starMap : Map := ⟨.ident,true⟩

namespace Parcel

abbrev GuestPerm (p : Parcel) := Equiv.Perm (Fin p.guest.colors)

variable {p : Parcel}

def twistStamp (φ : Map) (g : p.GuestPerm) : Stamp p → Stamp p
  | .now c k => .now c (coinPerm φ k)
  | .ahead c k => .ahead c (coinPerm φ k)
  | .soft i => .soft i
  | .guest i => .guest (g i)

theorem twist_inv (φ : Map) (g : p.GuestPerm) :
    Function.LeftInverse (twistStamp φ g.symm) (twistStamp φ g) := by
  intro k
  cases k with
  | guest i => simp [twistStamp]
  | soft _ => rfl
  | now c k => exact congrArg (Stamp.now c) ((coinPerm φ).symm_apply_apply k)
  | ahead c k => exact congrArg (Stamp.ahead c) ((coinPerm φ).symm_apply_apply k)

def twist (p : Parcel) (φ : Map) (g : p.GuestPerm) : Equiv.Perm (Stamp p) where
  toFun := twistStamp φ g
  invFun := twistStamp φ g.symm
  left_inv := twist_inv φ g
  right_inv := twist_inv φ g.symm

theorem twist_false (p : Parcel) (φ : Map) (h : φ.star = false) :
    p.twist φ (.refl _) = .refl _ := by
  ext k
  change twistStamp .. = k
  cases k <;> simp [twistStamp,coinPerm_apply,h]

theorem twist_now (p : Parcel) (φ : Map) (g : p.GuestPerm) (c k) :
    p.twist φ g (.now c k) = .now c (bif φ.star then k.flip else k) := rfl

theorem twist_degree (p : Parcel) (φ : Map) (g : p.GuestPerm) (c a neg) :
    perm (p.twist φ g) (p.degree c a neg) = p.degree c a (xor neg φ.star) := by
  have sum {ι : Type} (s : Finset ι) (f : ι → p.Index) :
      perm (p.twist φ g) (∑ i ∈ s, f i) = ∑ i ∈ s, perm (p.twist φ g) (f i) :=
    map_sum (⟨⟨_,perm_zero _⟩,perm_add _⟩ : p.Index →+ p.Index) f s
  unfold degree
  obtain ⟨_|_,i⟩ := a.batch
  · simp only [billHead,txnHead,perm_add,perm_basis,sum,twist_now]
    cases φ.star <;> simp [Coin.flip]
  · simp only [billHead,soloHead,perm_add,perm_basis,twist_now]
    cases φ.star <;> simp [Coin.flip, add_comm]

end Parcel

variable {e : Venue} {b : Board e.toParcel}

/-- Switch flipping at most the guest. -/
def Board.switch {p : Parcel} (b : Board p) (flip : Bool) : Switch b.plan := {guest := flip}

variable [Press] [Chief]

namespace Cast

variable (f : Cast e b) (s : OrderSheet e.y)

/-- Momentum dilation. Requires visitor dilation synchronization. -/
def Dilation : Prop :=
  ∀ v c, 0 < c → ExactPrice 0 c →
    ScoreSync .ident univ zone c (fun _ => false) (.refl _) {n | n.size ≤ e.y.depth}
      (f.score v) (f.score v) (f.ink s v) (f.ink s v)

/-- Synchronization with jump or conjugation. -/
abbrev PairSync (φ : Map) (v v' : K) : Prop :=
  ∃ flip g, (¬ b.plan.visits → flip = false ∧ g = .refl _) ∧
    ScoreSync φ univ zone 1 (b.switch flip).note (e.twist φ g)
      {n | n.size ≤ e.y.depth}
      (f.score v) (f.score v') (f.ink s v) (f.ink s v')

structure Spins : Prop where
  jump : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → f.PairSync s (jumpMap t z) v v'
  star : ∀ v, f.PairSync s starMap v v

variable {f s}

theorem PairSync.short {φ v v'} (h : f.PairSync s φ v v')
    (hn : ¬ b.plan.visits) :
    ScoreSync φ univ zone 1 (fun _ => false) (e.twist φ (.refl _)) {n | n.size ≤ e.y.depth}
      (f.score v) (f.score v') (f.ink s v) (f.ink s v') := by
  obtain ⟨flip,g,he,hs⟩ := h
  obtain ⟨rfl,rfl⟩ := he hn
  have off : (b.switch false).note = fun _ => false := funext Switch.note_off
  rwa [off] at hs

theorem PairSync.eval {φ v v'} (h : f.PairSync s φ v v') :
    ∃ flip, EvalMatch φ univ zone 1 flip e.y.depth
      (f.score v) (f.score v') (f.ink s v) (f.ink s v') := by
  obtain ⟨_,_,_,hs⟩ := h
  exact ⟨_,hs.eval (fun _ h => h)⟩

theorem PairSync.reply_e {φ v v'} (h : f.PairSync s φ v v') (x) :
    (f.reply s).1 v' (φ.iso.pos x) = φ.mat ((f.reply s).1 v x) := by
  rw [reply_fst,reply_fst]
  obtain ⟨_,hs⟩ := h.eval
  exact hs.e _ (Mirrors.zero _) (mem_univ _)

theorem PairSync.reply_ham {φ v v'} (h : f.PairSync s φ v v') {z} (hz : z ∈ zone) :
    (f.reply s).2 v' (φ.lift 1 z) = φ.scalar ((f.reply s).2 v z) := by
  rw [reply_snd,reply_snd]
  obtain ⟨_,hs⟩ := h.eval
  rw [hs.ham isLowerSet_univ (Mirrors.zero _) hz, one_pow, one_smul]

end Cast

namespace Head

/-- Reality and periods at the response. -/
structure Turns (e : Venue) (r : Head) : Prop where
  real_e (v x i j) : (r.1 v x i j).im = 0
  real_ham (v) {y} : y ∈ zone → (r.2 v y).im = 0
  jump_e : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → ∀ x,
    r.1 v' ((Iso.az t z).pos x) = (Iso.az t z).mat (r.1 v x)
  jump_ham : ∀ ⦃v v' t z⦄, e.group.Jump v v' t z → ∀ {y}, y ∈ zone →
    r.2 v' ((Iso.az t z).pos y.1, (Iso.az t z).m *ᵥ y.2) = r.2 v y

end Head

omit [Request] [Design] [Forecast] [Press] [Chief] in
private theorem real_of_conj {z : KC} (h : z = conj z) : z.im = 0 := by
  have hi : z.im = -z.im := (congrArg KC.im h).trans (KC.conj_im _)
  exact neg_eq_self.mp hi.symm

theorem Cast.Spins.turns {f : Cast e b} {s} (h : f.Spins s) :
    Head.Turns e (f.reply s) where
  real_e v x i j := by
    have he := (h.star v).reply_e x
    rw [Map.mat_apply] at he
    simp only [starMap,Iso.pos_ident,Iso.mat_ident] at he
    exact real_of_conj ((congrArg (· i j) he).trans (Map.scalar_apply _ _))
  real_ham v y hy := by
    have he := (h.star v).reply_ham hy
    have h₁ : starMap.lift 1 y = y := Map.lift_ident y
    rw [h₁,Map.scalar_apply] at he
    exact real_of_conj he
  jump_e {v v' t z} hj x := by
    have hid (m : KM) : m.map (jumpMap t z).scalar = m :=
      Matrix.ext fun _ _ => Map.scalar_apply _ _
    have he := (h.jump hj).reply_e x
    rw [Map.mat_apply, hid] at he
    exact he
  jump_ham _ _ _ _ hj _ hy := by
    have he := (h.jump hj).reply_ham hy
    rw [Map.lift, one_smul, Map.scalar_apply] at he
    exact he

end

/-! ## Inputs for rotating solves -/

open Pen Rotate ZoomCalc Set
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

section
omit [Request] [Design] [Forecast]

theorem price_iso (i : Iso) : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  calc
    _ ≤ ∑ l, (i.m j l)^2 := Finset.single_le_sum (f := fun l => (i.m j l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    _ = 1^2 := by simpa [Matrix.mul_apply,sq] using congrArg (fun A => A j j) i.orth'

theorem exact_iso (i : Iso) {v : K4} (hv : ExactPrice 0 v) :
    ExactPrice 0 (i.m *ᵥ v) where
  price := by simpa only [zero_add] using (price_iso i).mulVec hv.price
  low := by
    rintro ⟨w,hw,h⟩
    refine hv.low ⟨w,hw,?_⟩
    have ht : Price 0 i.mᵀ := price_iso i.symm
    simpa only [zero_add, Matrix.mulVec_mulVec, i.orth, Matrix.one_mulVec] using ht.mulVec h

theorem zone_phase (φ : Map) {c : K} (hc : ExactPrice 0 c) :
    PhaseDomain φ zone c zone zone where
  ne_zero := hc.ne_zero
  near _ hz := ⟨0, wide_zone le_rfl _ hz⟩
  sub := subset_rfl
  mapsTo z hz := by
    have := hc.smul (exact_iso φ.iso (v := z.2) hz)
    rw [zero_add] at this
    exact this

theorem zone_domains (φ : Map) {c : K} (hc : ExactPrice 0 c) :
    Domains φ univ zone c zone zone :=
  ⟨fun _ _ => ⟨0,subset_univ _⟩, zone_phase φ hc, mapsTo_univ ..⟩

end

namespace Venue

variable {e : Venue}

theorem OK.map_der [ArcTheory] (he : e.OK) {v v' t z}
    (hj : e.group.Jump v v' t z) (x u) :
    difZ e.map ((Iso.az t z).pos x) ((Iso.az t z).m *ᵥ u) = difZ e.map x u := by
  rw [difZ_match (x := x) (v := u) _ LinearMap.id
    ((he.map.holAt x).add (.const ![t,0,0,0]))
    (Filter.Eventually.of_forall (fun y => he.map_jump hj y)),
    (he.map.holAt x).difZ_add (.const _)]
  · simp
  · intro r
    rw [Iso.pos_add, Matrix.mulVec_smul]

theorem OK.symmetry [ArcTheory] (he : e.OK) {v v' t z} (hj : e.group.Jump v v' t z) :
    Tuning.Symmetry (e.tone v) (e.tone v') (jumpMap t z) univ where
  scale := rfl
  time_eq := by
    change Iso.azMat z *ᵥ _ = _
    unfold Tuning.time
    rw [Matrix.mulVec_single_one]
    ext i
    fin_cases i <;> simp [Iso.azMat]
  nom x _ := he.nom.turns hj x
  map x _ := by
    let m := Iso.az t z
    have hw := he.map.holAt (m.pos x)
    apply Matrix.ext
    intro i j
    have hu : ∑ k, m.m k j • (Pi.single k (1 : K)) = m.m *ᵥ Pi.single j 1 := by
      rw [Matrix.mulVec_single_one]
      ext k; simp [Pi.single_apply]
    change ∑ k, difZ e.map (m.pos x) (Pi.single k 1) i * m.m k j = difZ e.map x (Pi.single j 1) i
    rw [← he.map_der hj, ← hu, hw.difZ_dir_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hw.difZ_dir_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem OK.proper [Tuning.Theory] (he : e.OK) (v) : Tuning.Proper e.page (e.tone v) :=
  Tuning.Theory.snapshot he.suit (fun _ => v)

theorem pilot_match [Tuning.Theory] (he : e.OK) {U Y φ v v' c}
    (h : Tuning.Symmetry (e.tone v) (e.tone v') φ U)
    (hd : Domains φ U Y c zone zone) :
    PilotMatch φ U Y c false zone zone (e.pilot v) (e.pilot v') :=
  Tuning.Theory.rotate (he.proper v) (he.proper v') e.see e.see hd.phase.sub
    hd.phase.mapsTo hd.proj h hd.phase.ne_zero

theorem symmetry_self (e : Venue) (v) {φ : Map} (hi : φ.iso = .ident) (U) :
    Tuning.Symmetry (e.tone v) (e.tone v) φ U where
  scale := rfl
  time_eq := by simp [hi]
  nom x _ := by simp [hi]
  map x _ := by simp [hi]

inductive Motion (e : Venue) : Map → K → K → Prop
  | jump {v v' t z} (h : e.group.Jump v v' t z) : Motion e (jumpMap t z) v v'
  | star (v) : Motion e starMap v v

namespace Motion

variable {φ : Map} {v v' : K} {b : Board e.toParcel}
variable (h : e.Motion φ v v')
include h

theorem tone [Tuning.Theory] [ArcTheory] (he : e.OK) :
    PilotMatch φ univ zone 1 false zone zone (e.pilot v) (e.pilot v') := by
  refine pilot_match he ?_ (zone_domains φ .one)
  cases h with
  | jump hj => exact he.symmetry hj
  | star => exact symmetry_self _ _ rfl _

theorem pairs {r : Visitor e.toParcel} (hr : r.Ready) : r.Pairs φ v v' := by
  cases h with
  | jump hj => exact hr.jump hj
  | star => exact hr.star _

theorem film {g : Film} (ht : Film.Turns e.group g) :
    FieldMatch φ univ (g.cx v) (g.cx v') := by
  intro x _
  have hg : g v' (φ.iso.pos x) = φ.iso.m * g v x * φ.iso.mᵀ := by
    cases h with
    | jump hj => exact ht hj x
    | star => simp
  have hf : (g.cx v x).map φ.scalar = g.cx v x :=
    Matrix.ext fun _ _ => φ.scalar_ofK _
  rw [Map.mat_apply, hf]
  change (g v' _).map (algebraMap K KC) = _
  rw [hg, Matrix.map_mul, Matrix.map_mul]
  rfl

theorem bed {l w s} (hs : b.Buys e l w s) (g D) :
    InSync (e.twist φ g) D (FieldMatch φ univ) (e.series s v) (e.series s v') := by
  intro n _
  have hp (i) : perm (e.twist φ g) (MI.basis (.soft i)) = MI.basis (.soft i) := perm_basis _ _
  by_cases hn : n = 0
  · rw [hn, perm_zero, Parcel.series_zero, Parcel.series_zero]
    exact h.film hs.now.turns
  by_cases hi : ∃ i, n = MI.basis (.soft i)
  · obtain ⟨i,rfl⟩ := hi
    rw [hp, Parcel.series_soft, Parcel.series_soft]
    exact h.film (hs.soft i).turns
  have hi := not_exists.mp hi
  rw [Parcel.series_off _ _ _ hn hi, Parcel.series_off _ _ _
    (by rw [← perm_zero (e.twist φ g), Ne, perm_inj]; exact hn)
    (fun i => by rw [← hp, Ne, perm_inj]; exact hi i)]
  intro x _
  exact (map_zero φ.mat).symm

theorem cell (he : e.OK) (hb : b.OK) (i : b.plan.Leaf) :
    CellMatch φ univ zone 1 (i.year b.mileage) (e.scene i.stand).leaflet i.cell false true
      (e.lobby i.stand v) (e.lobby i.stand v') := by
  cases h with
  | jump hj =>
    rw [hb.year i]
    exact he.cell _ hj
  | star =>
    exact .of_ident_iso rfl (TrailSafe.univ _)

theorem sample {F} (hf : Reflected e.group F) (X z x neg) :
    F (xor neg φ.star) v' X (z, φ.iso.pos x) = φ.scalar (F neg v X (z,x)) := by
  rw [Map.scalar_apply]
  cases h with
  | jump hj => simpa [jumpMap] using hf.turns neg hj X z x
  | star => simpa [starMap] using (hf.conj_eq neg _ X (z,x)).symm

theorem ink {s} (hs : b.Reflects e s) (i : b.plan.Leaf)
    {q θ θ'} (ht : Mirrors (b.switch q).note θ θ') (pitch s₁ s₂) :
    InkMatch φ univ pitch false true s₁ s₂ (i.staff b.mileage)
      ((b.play s v).pen i θ) ((b.play s v').pen i θ') := by
  have hn : θ' b.note = θ b.note := ht.tone _ _
  rcases i with ⟨_|_,c,hi⟩
  · exact .zero _
  · apply InkMatch.global
    intro l wing neg z x
    change s.ink c v' (θ' b.note) _ _ _ _ = _
    rw [hn,Bool.xor_false]
    exact h.sample (hs c hi l wing) (θ b.note) z x neg

end Motion
end Venue

namespace Board
variable {p : Parcel}

def pg (b : Board p) (g : p.GuestPerm) : Equiv.Perm (Fin b.plan.cameo.colors) :=
  match b with
  | .short _ => .refl _
  | .long .. => g

theorem token (b : Board p) (φ : Map) (g : p.GuestPerm) :
    TokenMatch φ (b.pg g) (p.twist φ g) b.stamps b.stamps where
  pen := by
    rintro ⟨_|_,c,h⟩ k
    · cases b with
      | long => rfl
      | short => exact (Finset.notMem_empty _ h).elim
    · rfl
  guest j := by
    cases b with
    | long => rfl
    | short => exact Fin.elim0 j

end Board

namespace Cast
variable {e : Venue} {b : Board e.toParcel} {l : Lease} {f : Cast e b}

structure GuestMatch (f : Cast e b) (φ : Map) (v v' : K) (q : Bool)
    (g : e.GuestPerm) : Prop where
  off : ¬ b.plan.visits → q = false ∧ g = .refl _
  seed (hv) : GuestSeedMatch φ univ q (b.pg g) (f.single v hv) (f.single v' hv)
  pilot (hv) : PilotMatch φ univ zone 1 q zone zone (f.pilot v hv) (f.pilot v' hv)

theorem Legal.guest_match (h : f.Legal l) {φ v v'} (hm : e.Motion φ v v') :
    ∃ q g, f.GuestMatch φ v v' q g := by
  cases b with
  | short => exact ⟨false,.refl _,fun _ => ⟨rfl,rfl⟩, (by intro hv; cases hv), by intro hv; cases hv⟩
  | long =>
    obtain ⟨q,g,hs,hp⟩ := hm.pairs (h.ready rfl)
    exact ⟨q,g,fun hv => (hv rfl).elim, fun _ => hs, fun _ => hp⟩

def Sun (f : Cast e b) : Prop := ∀ hv, (f.guest hv).Sun

theorem Sun.pilot (h : f.Sun) (v) {c : K} (hpos : 0 < c) (hc : ExactPrice 0 c) (hv) :
    PilotMatch .ident univ zone c false zone zone (f.pilot v hv) (f.pilot v hv) := by
  cases b with
  | short => cases hv
  | long => exact h hv _ _ hpos hc

end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
