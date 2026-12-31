module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.VM
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Buyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Raid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor.BHardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerEquations

/-!
# A single at the sales desk

Connecting the vacuum coupon calculation to orders at an
installation in the packet stack.

Here the inputs to the proof are the installation with its insertion
bonus and some static certification including a monochrome property
of individual strikes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Pen

theorem Purse.bill_eq {k : ℕ} {σ : Type} (p : Purse k σ) :
    p.bill = singleHead p.stamp p.book p.neg := by
  rcases p with ⟨⟨_|_, b⟩, n, u⟩
  · simp [bill, wallet, cost, wave, mark, waveCoin, markCoin, Leaf.species,
      Leaf.sign, Coin.leaf, Coin.marker, tints, muted, singleHead, txnHead,
      Finset.sum_add_distrib]
  · let p : Purse k σ := ⟨(true, b), n, u⟩
    change (∑ i : Fin 2, p.cost i) = singleHead u (true, b) n
    have e : p.cost 0 = MI.basis (u (.solo b n)) + MI.basis (u (.drive b n)) := by
      unfold cost
      rw [ite_eq_left (by simp [tints])]
      rfl
    have f : p.cost (1 : Fin 2) =
        MI.basis (u (.solo b (!n))) +
        if muted (true, b) then MI.basis (u (.drive b (!n))) else 0 := by
      have et : p.tints (1 : Fin 2) = muted (true, b) := Bool.or_false _
      rw [cost, et]; rfl
    rw [Fin.sum_univ_two, e, f, singleHead]
    cases n <;> split <;> simp [muteHead, soloHead] <;> ac_rfl

section
variable [Zoom] [Chief] {s : Staff} (k : Key) (p : Snap s K)

/-- Static ingredients for the single calculation. -/
structure Audible : Prop where
  snap : p.Ready k
  landed : Landed k p
  C (ct cm) :
    let a := (p.device k).hard ct cm
    Follows p ct a.zone.saneY a.ops.C
  T (ct cm) :
    let a := (p.device k).hard ct cm
    Follows p ct a.zone.saneF a.ops.T
  strike (l : Slip s) : l.k = k → l.snap = p → p.Periodic l.ink →
    ∀ cm i j, s.batch j = l.book → ∀ e, SoloMode (l.label {i}) (l.strike cm i j e)
end

namespace Order
open Crown VM Clocks

variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β ρ : Type}
    {a : Agency p σ β ρ} {u : User a} (o : Order u)

abbrev staff := o.i.staff a.m
abbrev seat := o.i.seat
abbrev key := o.i.key a.m
abbrev purse : Purse o.staff.size σ where
  stamp := a.stamps.pen o.i
  book := o.book
  neg := o.neg

theorem bill_eq : o.purse.bill = o.d := o.purse.bill_eq

variable [Press]

abbrev snap := a.snap o.i o.b
abbrev rig := a.rig 0 o.i
abbrev setup := a.setup u.book o.i

/-- Set up the single at the specified background. -/
abbrev single (g : MF) : VM.Single o.staff p.tune σ where
  seat := o.seat
  stamp := a.stamps.pen o.i
  l := {
    k := o.key
    snap := o.snap
    Λ := a.Λ
    venue := g
    solo := o.book.1
    batch := o.book.2
    neg := o.neg
    drum := o.rig.drum

    ct := 0
    ink := 0 }

theorem single_bill (g) : (o.single g).bill = o.d := o.bill_eq

variable [Chief] (G : a.board.Stack)

def offer (k : Plays p σ β ρ) : VM.Offer p.tune σ β ρ where
  H := a.hall
  L := u.lines 0
  G := a.board.cuts G
  k := u.ink 0 k
  b := o.b
  fluid := o.ink k

variable [Finite σ]

/-- What we use from a stack installation. -/
structure Open : Prop where
  licensed : a.Licensed
  booking : u.Booking
  plays {k} : u.Use k → (o.offer G k).Plays
  member : o.d ∈ a.D
  bonus : o.rig.Bonus o.setup a.board
    (G (Set.Iio o.seat.packet)) (G (Set.Iic o.seat.packet))
  audible : Audible o.key o.snap
  tests : arity o.book.1 ≤ o.snap.mill.tests

variable {o G} {k : Plays p σ β ρ}

namespace Open
variable (h : o.Open G)
include h

theorem sound : o.purse.Sound := h.licensed.stamps.pen o.i

theorem ne : o.d ≠ 0 := singleHead_ne_zero h.sound _ _

theorem ready (g : MF) : (o.single g).Ready where
  sound := h.sound
  snap := h.audible.snap
  landed := h.audible.landed
  C := h.audible.C
  T := h.audible.T

theorem score (k) : (o.offer G k).score = u.score o.b := h.booking.score 0 o.b

/-- No other seeds at a degree using only these stamps. -/
theorem quiet {m} (hs : Function.support m ⊆ Set.range o.rig.stamp)
    (ht : ∀ w j, (k o.b).tone w j m = 0)
    (b) (hb : b ≠ o.seat.hard) :
    (u.ink 0 k o.b).seed b m = 0 := by
  have pay (x : σ) (hx : MI.basis x ≤ m) : x ∈ Set.range o.rig.stamp := by
    have hp : 1 ≤ m x := (MI.basis_self x).ge.trans (hx x)
    exact hs (Nat.ne_zero_of_lt hp)
  cases b using p.noteCases with
  | tone w j =>
    rw [User.seed_tone]
    exact ht w j
  | guest w =>
    rw [User.seed_guest]
    have e : ((u.guest w).single o.b).emit a.stamps.guest m = 0 :=
      Crown.Single.emit_of_ne _ _ fun j e =>
        let ⟨c, hc⟩ := pay _ e.le
        h.licensed.stamps.ne o.i c j hc
    unfold Agency.Guest.thread Crown.Single.thread
    simp only [e]; rfl
  | pen i j =>
    rw [User.seed_pen]
    rcases show j = 0 ∨ j = 1 ∨ j = 2 from by omega with rfl|rfl|rfl
    · have hoff (n : Nib (i.staff a.m)) : ¬ n.On (a.rig 0 i).stamp m := by
        intro hon
        obtain ⟨c, e⟩ := pay _ ((n.basis_le_degree _ _).trans hon.1.le)
        have ei : i = o.i := h.licensed.stamps.sep e.symm
        subst i; exact hb rfl
      rw [Rig.seed_hard]
      funext z
      simp [Rig.emit, Device.hardSeed, Device.emit_eq, hoff]
    · rfl
    · rfl

end Open

section
omit [Finite σ]
variable (o)

omit [Chief] in
theorem periodic (hk : u.Use k) (θ) :
    o.snap.Periodic (o.ink k θ) := by
  rw [← Snap.periodic_free]
  rw [show o.snap.free = (o.rig.snap o.b).free from rfl, Snap.periodic_free]
  exact (hk.pen o.i).permit.legible.periodic o.b θ

theorem seed (hk : u.Use k) (g) (θ) (cm) (m) :
    focus o.seat.hard ((u.ink 0 k o.b).seed o.seat.hard m)
      ((o.single g).run θ cm) =
    (o.snap.device o.key).emit ((o.single g).ct θ) cm 0 o.rig.drum
      (o.ink k θ) o.rig.stamp m := by
  have hp := (hk.pen o.i).permit.legible
  have hm : o.rig.seat.mask ∈ o.rig.seat.packet.post := le_refl o.rig.seat.packet
  let s := o.single g
  let η := s.run θ cm
  have he : (o.ink k η).Same o.staff (o.ink k θ) :=
    hp.skip o.b θ _ hm _
  have e : (u.ink 0 k o.b).seed o.seat.hard = o.rig.emit (k.pen o.i) o.b :=
    u.seed_pen 0 k o.b o.i 0
  rw [e]
  refine (hp.focus_emit (a.allows_zero _) _ η _).trans ?_
  rw [a.rig_device]
  change (o.snap.device o.key).emit (s.run θ cm s.tile 0) (s.run θ cm s.mask 0) 0
      o.rig.drum (o.ink k η) o.rig.stamp m = _
  rw [VM.Single.run_tile, VM.Single.run_mask]
  exact Device.emit_same _ _ _ (.refl _) he ..

theorem pilot (G) (k) (g) (θ cm) :
    let s := o.single g
    (o.offer G k).pilot s.hard (s.run θ cm) = s.pilot (s.ct θ) cm := by
  intro s
  refine (congrFun (u.pilot_pen 0 o.i 0 o.b) (s.run θ cm)).trans ?_
  change (o.snap.device o.key).hard (s.run θ cm s.tile 0) (s.run θ cm s.mask 0) = _
  rw [s.run_tile, s.run_mask]

end

theorem Open.holds (h : o.Open G) (hk : o.Isolated k) {g} (he : o.venue k = g) :
    (o.single g).Holds (o.offer G k) where
  ready := h.ready g
  plays := h.plays hk.use
  lambda := rfl
  venue := he
  member := by rw [o.single_bill]; exact h.member
  bed hm := hk.bed (hm.trans (o.single_bill g).le)
  quiet hm := h.quiet (o.purse.within hm)
    (fun w j => hk.tone w j (hm.trans (o.single_bill g).le))
  pilot := o.pilot G k g
  seed θ cm _ _ := o.seed hk.use g θ cm _
  periodic := o.periodic hk.use
  strike θ cm i j hb e := h.audible.strike ((o.single g).slip (o.offer G k) θ)
    rfl rfl (o.periodic hk.use θ) cm i j hb e

/-! ### Transferring peel badges -/

omit [Request] [Design] [Forecast] [Finite σ] [Chief] [Press] in
private theorem reads_free {s : Staff} (k : Key) (p : Snap s K) (ct h f) :
    p.free.HReads k ct h f ↔ p.HReads k ct h f := by
  have e (t i) : p.free.HPeel k t i h ct f = p.HPeel k t i h ct f := by
    unfold Snap.HPeel
    rw [Snap.live_free]
    rfl
  constructor
  · exact fun h => ⟨h.periodic, fun t i hi => (e t i) ▸ h.peel t i hi⟩
  · exact fun h => ⟨h.periodic, fun t i hi => (e t i).symm ▸ h.peel t i hi⟩

variable [Finite ρ] [Score.Theory]

namespace Open
variable (h : o.Open G)
include h

omit [Press] [Chief] [Finite σ] [Finite ρ] [Score.Theory] h in
private theorem pre : p.tune.cut (Set.Iio o.seat.packet) = Set.Iio o.seat.hard :=
  o.seat.pre_hard

theorem badge (hk : u.Use k) (g) : (o.single g).Badge (o.offer G k) where
  hard he hf θ l := by
    obtain ⟨m, hm, F, hF, ho, rfl⟩ := (h.plays hk).lower_only he hf
      (isLowerSet_Iio o.seat.packet) (pre (o := o)).subset
    have e : o.snap.free = (o.rig.snap o.b).free := rfl
    change o.snap.HReads o.key _ _ _
    rw [← reads_free, e, reads_free]
    exact h.bonus.peel.hard hm hF ho o.b θ l
  hardP he hf := by
    obtain ⟨m, hm, F, hF, ho, rfl⟩ := (h.plays hk).lower_only he hf
      (isLowerSet_Iio o.seat.packet) (pre (o := o)).subset
    intro θ x t z hz
    exact h.bonus.peel.period hm hF ho o.b θ x (fun _ => t) (fun _ => z)
      (fun i => hz i.2)
  maskP he hf := by
    obtain ⟨m, hm, F, hF, ho, rfl⟩ := (h.plays hk).lower_only he hf
      (isLowerSet_Iio o.seat.packet) ((pre (o := o)).subset.trans
        (Set.Iio_subset_Iio o.seat.hard_lt_mask.le))
    intro θ x t z hz
    exact congrFun ((h.bonus.peel.mask hm hF ho o.b θ).periodic t z hz) x

omit [Finite ρ] [Score.Theory] in
theorem dry (ht : (a.terrain.soil o.i).tiled = false) (b x) :
    ¬(o.setup.mast b).Afloat x := by
  have e : (o.setup.mast b).mark = 0 :=
    (((h.licensed.firm.soil o.i).mast b.1).legal b.2).untiled ht
  intro ha
  have k := ha (1/2) (by norm_num)
  rw [e, Pi.zero_apply] at k
  rw [map_div₀, map_one, map_ofNat] at k
  norm_num at k

theorem calm (hk : u.Use k) (ht : (a.terrain.soil o.i).tiled = false) (g) :
    (o.single g).Calm (o.offer G k) := by
  intro f he hf
  obtain ⟨m, hm, F, hF, rfl⟩ := (h.plays hk).lower he (isLowerSet_Iio o.seat.packet)
    (by rw [pre]; exact hf)
  exact fun θ r x => h.bonus.calm hm hF (h.dry ht o.b x) θ r

end Open

/-! ### The response -/

omit [Finite ρ] [Score.Theory] in
theorem Open.reaction (h : o.Open G) (g k) :
    (o.offer G k).score.reaction (o.offer G k).ink (Set.Iio (o.single g).tile)
      (o.single g).bill = o.reaction k := by
  rw [h.score, o.single_bill]
  rfl

def coupon (o : Order u) (G : a.board.Stack)
    (k : Plays p σ β ρ) (θ) : Coupon (o.slip k θ) :=
  (o.single (o.venue k)).coupon (o.offer G k) θ

namespace Open
variable [RawTheory]
variable (h : o.Open G) (hk : o.Isolated k)
include h hk

theorem wide : ∃ w : ℝ, UniformZ w (o.reaction k) := by
  have hs := h.holds hk rfl
  rw [← h.reaction (o.venue k)]
  exact ⟨_, hs.plays.reaction_wide hs.member hs.ne _⟩

theorem final : o.finalE k = before Set.univ (o.reaction k) := by
  have e := (h.plays hk.use).final h.member h.ne (isLowerSet_Iio o.seat.tile)
    (hk.bed le_rfl h.ne)
  rw [h.score] at e
  exact e

theorem skip (ht : (a.terrain.soil o.i).tiled = false) :
    Skip o.seat.tile (o.reaction k) := by
  rw [← h.reaction (o.venue k)]
  exact (h.holds hk rfl).calm (h.calm hk.use ht _)

end Open

abbrev family (o : Order u) (G : a.board.Stack)
    {I : Type} (c : I → KC) (k : I → Plays p σ β ρ) (θ : I → Clocks p.tune.key)
    (ct : K) : VM.Single.Family p.tune σ β ρ I where
  o i := o.offer G (k i)
  θ := θ
  ct := ct
  weight := c

omit [Finite ρ] [Score.Theory] in
theorem Open.aligned (h : o.Open G) {I : Type} [Fintype I] {c k θ g ct}
    (hk : ∀ i : I, o.Isolated (k i))
    (hv : ∀ i, o.venue (k i) = g)
    (ht : ∀ i, θ i o.seat.tile 0 = ct)
    (hl : o.Linearity c k θ) :
    (o.single g).Aligned (o.family G c k θ ct) where
  holds i := h.holds (hk i) (hv i)
  ct := ht
  tuned := {
    chord := by
      intro j hb e z
      have u := congrFun (hl.sum j hb e) z
      rw [Finset.sum_apply] at u
      exact u
    same := fun hm _ _ _ hb _ => hl.other hm _ hb _ _ _ }

variable [RawTheory] [ArcTheory] [SpotTheory] [Stave.ShadeTheory] [FourierTheory]

namespace Open
variable (h : o.Open G)
include h

theorem good [Logic.Theory] (hk : o.Isolated k) (θ) :
    (o.coupon G k θ).Good :=
  (h.holds hk rfl).good (h.badge hk.use _) h.tests (hk.use.accepts.pen o.i o.b) θ

theorem vac (hk : o.Isolated k) (θ) :
    (o.coupon G k θ).vac = freeze (o.reaction k) θ := by
  rw [← h.reaction (o.venue k)]
  exact (h.holds hk rfl).vac_eq θ

theorem linear {I : Type} [Fintype I] {c k θ} (hk : ∀ i : I, o.Isolated (k i))
    (hv : ∀ i j, o.venue (k i) = o.venue (k j))
    (ht : ∀ i j, θ i o.seat.tile = θ j o.seat.tile)
    (hl : o.Linearity c k θ) :
    ∑ i, c i • freeze (o.reaction (k i)) (θ i) = 0 := by
  cases isEmpty_or_nonempty I
  · exact Finset.sum_eq_zero fun i => isEmptyElim i
  · let i := Classical.arbitrary I
    have ha := h.aligned hk (fun j => hv j i) (fun j => congrFun (ht j i) 0) hl
    simp only [← h.reaction (o.venue (k i))]
    exact ha.linear

theorem linear_final {I : Type} [Fintype I] {c k} (hk : ∀ i : I, o.Isolated (k i))
    (hv : ∀ i j, o.venue (k i) = o.venue (k j))
    (hl : ∀ θ, o.Linearity c k (fun _ => θ)) :
    ∑ i, c i • o.finalE (k i) = 0 := by
  have e (c : KC) (f : GM p.tune.key) :
      c • before Set.univ f = before Set.univ (c • f) :=
    (before_map (l := fun _ => c • LinearMap.id) (fun _ _ _ _ _ => rfl) f).symm
  simp only [h.final (hk _), e, ← before_sum]
  refine (congrArg (before Set.univ) ?_).trans (before_zero _)
  funext ⟨θ, x⟩
  rw [Finset.sum_apply]
  have u := congrFun (h.linear hk hv (fun _ _ => rfl) (hl θ)) x
  rw [Finset.sum_apply] at u
  exact u

variable (hk : o.Isolated k)
include hk

theorem eq (θ η) (ht : θ o.seat.tile = η o.seat.tile) (hi : o.ink k θ = o.ink k η) :
    freeze (o.reaction k) θ = freeze (o.reaction k) η := by
  let f (i : Bool) := if i then η else θ
  have e (i) : o.ink k (f i) = o.ink k η := by cases i; exact hi; rfl
  have u := h.linear (θ := f) (c := fun i => if i then -1 else 1)
    (fun _ => hk) (fun _ _ => rfl)
    (by rintro (_|_) (_|_) <;> simp [f, ht])
    ⟨by intros; simp [e], by intros; rw [e, e]⟩
  rw [← sub_eq_zero, sub_eq_add_neg, add_comm]
  simpa [f] using u

theorem tile (ht : o.TileOnly k) :
    o.finalE k = mean o.seat.tile (o.reaction k) := by
  have sk (i) (hi : i ≠ o.seat.tile) : Skip i (o.reaction k) := by
    intro θ c x
    have e := Function.update_of_ne hi.symm c θ
    exact congrFun (h.eq hk _ _ e (ht _ _ e)) x
  have fr : Free (Set.Iio o.seat.tile) (o.reaction k) :=
    fun i hi => sk i (ne_of_lt hi)
  have fm : Free Set.univ (mean o.seat.tile (o.reaction k)) := by
    intro i _
    by_cases hi : i = o.seat.tile
    · subst i; exact skip_mean _ _
    · exact (sk i hi).mean _
  rw [h.final hk, ← before_before_left (isLowerSet_Iic o.seat.tile) (Set.subset_univ _),
    before_Iic, fr.before_eq, fm.before_eq]

theorem untiled (ht : o.TileOnly k) (hu : (a.terrain.soil o.i).tiled = false) :
    o.finalE k = o.reaction k :=
  (h.tile hk ht).trans (h.skip hk hu).mean_eq

omit hk in
theorem sold [Logic.Theory] : o.Sold where
  coupon hk θ := ⟨_, h.good hk θ, (h.vac hk θ).symm⟩
  wide := h.wide
  final := h.final
  tile := h.tile
  untiled := h.untiled
  linear := h.linear
  linear_final := h.linear_final

end Open
end Order
end

section

open ZoomCalc Pen
section
open Axis
variable [Zoom]

private theorem carrier (h : Label) (t : Hard) :
    KC.wave (h.band ⬝ᵥ t) = waveZ h.band t := by
  simp [waveZ, pairZ_pi, pairZ_k, dotProduct]

theorem SoloMode.play [FourierTheory] {h : Label} {f : MP (Fin 23)}
    (hf : SoloMode h f) {u : Kernel (Fin 23)}
    (hu : ∀ k, CartInt k → IsLinearMap KC (u k)) :
    SoloMode h (u.play f) := by
  intro t x
  rw [carrier]
  let g := fun k => u k (Clock.mode f k) x
  change synthZ g t = waveZ _ _ • synthZ g 0
  have e := synthZ_modulate g t 0
  rw [zero_add] at e
  rw [← e, ← synthZ_smul]
  refine congrFun (synthZ_congr fun k hk => ?_) _
  by_cases he : k = h.band
  · rw [he]
  have hm : Clock.mode f k = 0 := by
    funext y
    have e (r) : f (r, y) = waveZ h.band r • f (0, y) := by rw [hf r y, carrier]
    rw [Clock.mode_apply, funext e, fourierCoeffZ_waveZ_smul _ h.whole_band hk, ite_eq_right he]
    rfl
  simp [g, hm, (hu k hk).map_zero]

variable [Chief] [Equations] {s : Staff}

theorem Slip.strike_solo (l : Slip s) (cm i j e) :
    SoloMode (l.label {i}) (l.strike cm i j e) := by
  intro t x
  unfold strike device
  rw [Equations.write, ← l.nib_label i j e, carrier]
  exact Armor.write_pure t x

theorem audible [Armor.Theory] [FourierTheory] {p : Snap s K} {k}
    (hp : p.Ready k) (hs : Static k p (p.device k)) :
    Audible k p where
  snap := hp
  landed _ _ _ _ _ ha hg :=
    let ⟨q, hf, hl⟩ := hs.foot ha hg
    ⟨q, hf, hl, hs.record ha hf hl _⟩
  C ct cm := {
    read hf h hx := ((hs.hard ct cm).local_op ((hs.hard ct cm).sane hf) h hx).1
    wave _ h := by
      rw [Equations.hard]
      exact h.play ((Armor.Theory.jacket hp).h_primed ct cm).cal.C_safe.linear }
  T ct cm := {
    read hf h hx := ((hs.hard ct cm).local_op hf h hx).2
    wave _ h := by
      rw [Equations.hard]
      exact h.play ((Armor.Theory.jacket hp).h_primed ct cm).cal.T_safe.linear }
  strike l _ _ _ cm i j _ e := l.strike_solo cm i j e

end

open Crown

variable [Request] [Design] [Forecast] [Press] [Chief]
    [Equations] [Armor.Theory] [FourierTheory]

theorem Order.opened [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ β ρ} {u : User a} {G}
    (o : Order u) (h : u.Built 0 G) (hm : o.d ∈ a.D) :
    o.Open G where
  licensed := h.licensed
  booking := h.booking
  plays hu := h.played hu
  member := hm
  bonus := h.bonus _
  audible := audible (h.approved.ready _ _) (h.approved.static _ _)
  tests := by
    have e : o.snap.mill = o.setup.mill := (h.approved.prepared o.i o.b.1).mill o.b.2
    have hs : o.purse.Sound := h.licensed.stamps.pen o.i
    change arity o.purse.book.1 ≤ _
    rw [e, ← hs.waves_bill, o.bill_eq]
    exact (h.eligible o.i).sound.tests hm

theorem distributor [Crown.Theory] [Score.Theory] [RawTheory]
    [ArcTheory] [SpotTheory] [Stave.ShadeTheory] [Logic.Theory] :
    BuyerTheory where
  sold o ha hu hm := by
    obtain ⟨G, h⟩ := hu.build ha (Agency.allows_zero _)
    exact (o.opened h hm).sold
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.WZ.distributor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
