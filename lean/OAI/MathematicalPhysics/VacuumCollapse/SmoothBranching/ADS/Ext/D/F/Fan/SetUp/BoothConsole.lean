module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothSector
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothBilling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Soft.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Console

Part of ADS demit (final splitting). Work with taped band-fields
(`Concert`); they include soft fields issued by the radial solver
as well as the hard sectors. We use these fields for both solve and
recovery, allowing global Fourier projections (means, hard projectors)
without having to extend residual identities from the positive band.

* Console sectors: nonzero axial (`loud`), clocks (`tolling`),
  soft (`calm`).
* Mean fields still on tape. Besides covariance, pay attention to
  which sheet is used: in extracting the soft field, we integrate
  in *shifted* clocks (`pocket_dusk`).
* Soft solver: the solver's variable endpoint probes retrieve the
  full cone width (`hol_soft`).
* Aggregate linear solve and the joint validity predicate. See
  `Console.Tuned` for tape, price, and recovery certificate properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

open scoped XPay

variable {p : SetUp}

abbrev StageFloor (p : SetUp) : Set K4 := p.t.b.pocketChart '' {q | p.Shelf q}

/-- Qualified field at a given badge. -/
structure Concert (p : SetUp) (A : p.Badge) (f : Braid) : Prop where
  uses : p.Uses A f
  fresh : Fresh p.scene f
  floor {X} : X ∉ p.StageFloor → ∀ k, f k X = 0
  symm : Symm f
  sync : Pict.Sync p.scene f
  bounded : ∃ q, Price q f

variable {A : p.Badge} {f g : Braid} {X Y q : K4} {n : Spot}

theorem OK.not_floor [ArcTheory] [ElemTheory] (h : p.OK) (b : X ∉ p.StageFloor)
    (d : Y ∈ disc p.t.F75 X) : Y ∉ p.StageFloor := by
  rintro ⟨q, (c : p.Shelf q), rfl⟩
  have e : X ∈ disc p.t.F75 (p.t.b.pocketChart q) := (disc_eq d).symm ▸ mem_disc_self
  exact b ⟨_, (h.shelf_patch c e).1, by simpa using! (h.tiny_patch c e).1⟩

theorem Tone.concert (t : p.Tone f) (h : p.OK) (u : p.Uses A f) :
    p.Concert A f :=
  ⟨u, t.fresh h, fun b => t.off (by
    rintro ⟨q, (c : p.Core q), rfl⟩; exact b ⟨q, c.shelf, rfl⟩), t.symm, t.sync, t.bounded⟩

namespace Concert

theorem mono (t : p.Concert A f) {B} (m : A ⊆ B) : p.Concert B f :=
  { t with uses := t.uses.mono m }

theorem width [ArcTheory] [ElemTheory] [FourierTheory] (t : p.Concert A f) (h : p.OK) :
    Width p.t.F75 f where
  lifts := t.uses.lifts
  hol := by
    rintro ⟨k, X⟩
    by_cases b : X ∈ p.StageFloor
    · obtain ⟨q, (c : p.Shelf q), rfl⟩ := b
      exact fun _ a m i j => (t.uses i j).width h c k a m
    exact (Hol.const _).congr fun y d => (t.floor (h.not_floor b (High.snd d)) y.1).symm

theorem lifts (t : p.Concert A f) : Lifts (Function.uncurry f) := t.uses.lifts

theorem period (t : p.Concert A f) (a r) {u} (i : CartInt u) :
    f (Pict.key (r+u) a) = f (Pict.key r a) := by
  funext X
  by_cases b : X ∈ p.StageFloor
  · obtain ⟨_, c, rfl⟩ := b
    exact Matrix.ext fun j l => (t.uses j l).period c a r i
  rw [t.floor b, t.floor b]

variable [ArcTheory] [IntegrationTheory] [HullTheory]

theorem zero : p.Concert A 0 := ⟨.zero, .zero, fun _ _ => rfl, .zero, .zero, 0, .zero⟩

theorem add (t : p.Concert A f) (s : p.Concert A g) : p.Concert A (f+g) :=
  ⟨t.uses.add s.uses, t.fresh.add s.fresh, fun b _ => by simp [t.floor b, s.floor b],
   t.symm.add s.symm, t.sync.add s.sync,
   let ⟨_, u⟩ := t.bounded
   let ⟨_, v⟩ := s.bounded
   ⟨_, (u.mono (min_le_left ..)).add (v.mono (min_le_right ..))⟩⟩

theorem sub (t : p.Concert A f) (s : p.Concert A g) : p.Concert A (f-g) :=
  ⟨t.uses.sub s.uses, t.fresh.sub s.fresh, fun b _ => by simp [t.floor b, s.floor b],
   t.symm.sub s.symm, t.sync.sub s.sync,
   let ⟨_, u⟩ := t.bounded
   let ⟨_, v⟩ := s.bounded
   ⟨_, (u.mono (min_le_left ..)).sub (v.mono (min_le_right ..))⟩⟩

theorem lin [RawTheory] [ElemTheory] [FourierTheory] (t : p.Concert Set.univ f)
    (h : p.OK) (w : p.Wireless) : p.Concert Set.univ (p.L f) := by
  have u := (t.width h).mono h.width_le
  have a := h.uses_lin w t.uses (t.width h) t.bounded t.symm t.sync
  rw [← h.L_eq_lin u t.bounded t.fresh] at a
  refine ⟨a.1, ?_, fun b k => h.L_zero _ (u.freeze k) fun _ d =>
    t.floor (h.not_floor b (High.mono d h.width_le)) _, a.2.1, a.2.2,
    let ⟨_, b⟩ := t.bounded; ⟨_, h.L_price u b⟩⟩
  exact fun k X nz => by_contra fun b => nz (h.L_zero _ (u.freeze k) fun Y d =>
    t.fresh.out _ fun m => b (p.scene.work_wide h.valid m (High.mono
      (show X ∈ disc _ Y from (disc_eq d).symm ▸ mem_disc_self)
      ((p.b.wcart_width .fan).trans h.width_le))))

end Concert

/-! ### Switches -/

namespace Desk

section
omit [Request] [Design] [Forecast]

/-- Reduction to zero axial. -/
def low (f : Braid) : Braid :=
  fun k => orbit f (sky k 0) (sky k 2) (pass k) 0

/-- Passive mean. -/
def dusk (f : Braid) : Braid := fun k => zmode f (sky k) 0

/-- Soft projector. -/
abbrev calm (f : Braid) := dusk (low f)

/-- Clock projector. -/
def tolling (f : Braid) := low f - calm f

/-- Nonzero axial projector. -/
def loud (f : Braid) := f - low f

/-- Constant passive readout. -/
def Flat (f : Braid) : Prop :=
  ∀ a r r', f (Pict.key r a) = f (Pict.key r' a)

theorem mix (f : Braid) :
    loud f + tolling f + calm f = f := by unfold loud tolling; abel

theorem low_still (f) : Still (low f) := fun _ _ _ _ _ => rfl

theorem dusk_flat (f) : Flat (dusk f) := fun _ _ _ => rfl

theorem dusk_still (s : Still f) : Still (dusk f) := by
  intro τ v ζ ζ' r; funext X
  exact congrArg (fourierCoeffZ · (0 : KV 2)) (funext fun _ => congrFun (s ..) X)

theorem calm_still (f) : Still (calm f) := dusk_still (low_still f)

theorem sky_three (a : Sky) : ![a 0, a 1, a 2] = a := by
  funext i; fin_cases i <;> rfl

theorem low_fixed [FourierTheory] (s : Still f) : low f = f := by
  funext k
  unfold low
  rw [s.orbit _ _ (sky k 1) _ IntK.zero, ite_eq_left rfl, sky_three, key_eta]

theorem dusk_fixed [FourierTheory] (s : Flat f) : dusk f = f := by
  funext k X
  change fourierCoeffZ (fun r => f (Pict.key r (sky k)) X) 0 = _
  rw [show (fun r => f (Pict.key r (sky k)) X) = fun _ => f k X from funext fun r => by
    rw [s _ _ (pass k), key_eta], fourierCoeffZ_const _ CartInt.zero, ite_eq_left rfl]

@[simp] theorem low_zero : low 0 = 0 := funext fun _ => orbit_zero ..
@[simp] theorem dusk_zero : dusk 0 = 0 := funext fun _ => zmode_zero ..
@[simp] theorem calm_zero : calm 0 = 0 := by simp [calm]
@[simp] theorem loud_zero : loud 0 = 0 := by simp [loud]
@[simp] theorem tolling_zero : tolling 0 = 0 := by simp [tolling]

theorem low_add (f g) : low (f+g) = low f + low g := funext fun _ => orbit_add ..
theorem dusk_add (f g) : dusk (f+g) = dusk f + dusk g := funext fun _ => zmode_add ..
theorem calm_add (f g) : calm (f+g) = calm f + calm g := by rw [calm, low_add, dusk_add]
theorem loud_add (f g) : loud (f+g) = loud f + loud g := by unfold loud; rw [low_add]; abel

theorem tolling_add (f g) : tolling (f+g) = tolling f + tolling g := by
  unfold tolling; rw [low_add, calm_add]; abel

theorem low_sub (f g) : low (f-g) = low f - low g := funext fun _ => orbit_sub ..
theorem dusk_sub (f g) : dusk (f-g) = dusk f - dusk g := funext fun _ => zmode_sub ..

theorem low_loud [FourierTheory] (f) : low (loud f) = 0 := by
  rw [loud, low_sub, low_fixed (low_still f), sub_self]
theorem still_tolling (f) : Still (tolling f) :=
  fun _ _ _ _ _ => congrArg₂ (· - ·) (low_still ..) (calm_still ..)
theorem dusk_tolling [FourierTheory] (f) : dusk (tolling f) = 0 := by
  rw [tolling, dusk_sub, dusk_fixed (dusk_flat _), sub_self]

end

section
omit [Request] [Design] [Forecast]

theorem low_pair (s : Pict.Pair f g) : Pict.Pair (low f) (low g) := by
  intro k X i j
  unfold Pict.Pair at s
  simp only [low, orbit, Matrix.of_apply, conj_fourierCoeffZ, s, neg_zero]

theorem dusk_pair (s : Pict.Pair f g) : Pict.Pair (dusk f) (dusk g) := by
  intro k X i j
  unfold Pict.Pair at s
  simp only [dusk, zmode_entry, conj_fourierCoeffZ, s, neg_zero]

private theorem unmat_coeff {V} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    (i : Rotate.Iso) (g : V → KM) (j) :
    i.unmat (fourierCoeffZ g j) = fourierCoeffZ (fun x => i.unmat (g x)) j :=
  map_fourierCoeffZ (show KM →ₗ[KC] KM from
    ⟨⟨i.unmat, fun _ _ => by simp [Rotate.Iso.unmat, mul_add, add_mul]⟩,
      fun _ _ => by simp [Rotate.Iso.unmat]⟩) _ _

theorem low_off (z : ∀ k, f k X = 0) (k) : low f k X = 0 := by
  simp [low, orbit_mat, z, fourierCoeffZ_zero]

theorem dusk_off (z : ∀ k, f k X = 0) (k) : dusk f k X = 0 := by
  simp [dusk, zmode, z, fourierCoeffZ_zero]

variable [FourierTheory] {r : ℝ}

theorem lower_price (l : Lifts (Function.uncurry f)) (b : Price r f) : Price r (low f) :=
  fun _ _ => orbit_price_at l (fun _ => b _ _) _ _ _ _

theorem dusk_price (l : Lifts (Function.uncurry f)) (b : Price r f) : Price r (dusk f) :=
  fun _ _ => zmode_price_at l (fun _ => b _ _) _ _

theorem low_lifts (l : Lifts (Function.uncurry f)) :
    Lifts (Function.uncurry (low f)) :=
  let k := LiftsOn.id.fst.post lift_sky
  lift_orbit l (k.apply 0) (k.apply 2) (LiftsOn.id.fst.post lift_pass) (.const _) LiftsOn.id.snd

theorem dusk_lifts (l : Lifts (Function.uncurry f)) :
    Lifts (Function.uncurry (dusk f)) :=
  liftsOn_fourierCoeffZ
    (((lifts_key LiftsOn.id.snd (LiftsOn.id.fst.fst.post lift_sky)).pair
      LiftsOn.id.fst.snd).post l) (.const _)

end

omit [Request] [Design] [Forecast] in
private theorem dusk_key (r a) : dusk f (Pict.key r a) = zmode f a 0 := rfl

theorem dusk_sync (s : Sync p.scene f) : Sync p.scene (dusk f) where
  turn r a b := funext fun X => by
    simp only [dusk_key, Rotate.Iso.pull, zmode, s.turn, unmat_coeff]
  beat e r b := funext fun X => by simp only [dusk_key, zmode, s.beat e]

variable [FourierTheory]

theorem low_shift (t : p.Concert A f) (h : p.OK) (r a X) :
    low f (Pict.key r a) X =
      fourierCoeffZ (fun u => f (Pict.key r (a + ![0, 2*K.pi*u, 0])) X) 0 := by
  let g : K → KM := fun u => f (strand (a 0) (a 2) r u) X
  have l : Lifts g := ((lifts_strand _ _ _).pair (.const _)).post t.lifts
  have nz : 2*K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'
  have m : PeriodicZ g := by
    intro u z i
    unfold g strand
    have b : Turn (2*K.pi*z) := by
      rw [Turn, mul_div_cancel_left₀ _ nz]
      exact cartInt_k.mp i
    rw [show ![a 0, 2*K.pi*(u+z), a 2] =
      ![0, 2*K.pi*z, 0] + ![a 0, 2*K.pi*u, a 2] by
        funext j; fin_cases j <;> simp [mul_add, add_comm],
      t.sync.beat (h.beat_turn b)]
  rw [low, orbit_mat, show (fun u => f (Pict.key r (a + ![0, 2*K.pi*u, 0])) X) =
    fun u => g (u+a 1 / (2*K.pi)) from funext fun u => by
      unfold g strand
      rw [mul_add, mul_div_cancel₀ _ nz,
        show a+![0, 2*K.pi*u, 0] = ![a 0, 2*K.pi*u+a 1, a 2] by
          funext j; fin_cases j <;> simp [add_comm]],
    fourierCoeffZ_translate l m _ CartInt.zero]
  change fourierCoeffZ g 0 = _
  simp [waveZ]

theorem low_sync (t : p.Concert A f) (h : p.OK) : Sync p.scene (low f) where
  turn r a b := funext fun X => by
    simp only [low_shift t h, Rotate.Iso.pull, add_assoc, t.sync.turn, unmat_coeff]
  beat e r b := funext fun X => by simp only [low_shift t h, add_assoc, t.sync.beat e]

end Desk

open SetUp.Desk

namespace Concert
variable [FourierTheory]

theorem lower (t : p.Concert A f) (h : p.OK) : p.Concert A (low f) := by
  have m := low_sync t h
  refine ⟨?_, fun k Y z => by_contra fun b => z (low_off (fun _ => t.fresh.out _ b) k),
    fun b => low_off (t.floor b), ?_, m,
    let ⟨_, r⟩ := t.bounded; ⟨_, lower_price t.lifts r⟩⟩
  · intro i l
    have E (n : Spot) {j} (int : IntK j) :
        p.color (entry (low f) i l) j n =
          if j=0 then p.color (entry f i l) 0 n else 0 := by
      rw [← orbit_color, (low_still f).orbit _ _ 0 _ int]
      split <;> rfl
    have u := t.uses i l
    have link {y} {r r'} (z : ∀ a, entry f i l (Pict.key r a, y) =
        entry f i l (Pict.key r' a, y)) (a) :
        entry (low f) i l (Pict.key r a, y) = entry (low f) i l (Pict.key r' a, y) :=
      congrArg (fourierCoeffZ · (0 : K)) (funext fun _ => z _)
    refine ⟨(low_lifts t.lifts).entry i l,
      fun s _ _ _ j => link (fun _ => u.period s _ _ j) _,
      fun _ _ j _ _ => congrArg (fun F : MF => F _ i l) (m.beat j _ _),
      fun s o _ _ _ => link (fun _ => u.outer s o _ _ _) _, ?_, ?_⟩
    · intro n j s int nz
      rw [E n int] at nz
      split at nz
      · subst j; exact u.allowed s int nz
      · exact (nz rfl).elim
    · intro n a s e
      by_cases z : a.ax = 0
      · refine (u.hol s e).congr fun _ _ => ?_
        rw [strip, strip, E _ (h.index _), ite_eq_left z, z]
      · exact (Hol.const 0).congr fun _ _ => by
          rw [strip, E _ (h.index _), ite_eq_right z, mul_zero]
  · exact fun _ Y => Matrix.ext fun i j =>
      congrArg (fourierCoeffZ · (0 : K)) (funext fun _ => (t.symm _ Y).apply i j)

theorem null_of_still (t : p.Concert A f) (h : p.OK) (s : Still f) (z : (0 : p.S.Letter) ∉ A) :
    f = 0 := by
  funext k X
  by_cases b : X ∈ p.StageFloor
  · obtain ⟨q, c, rfl⟩ := b
    let n := p.pose (pass k) ![sky k 0, sky k 2] q
    have e : Pict.key (p.shift n) ![n.τ, sky k 1, n.v] = k := by
      rw [pose_shift]
      change Pict.key (pass k) ![sky k 0, sky k 1, sky k 2] = k
      rw [sky_three, key_eta]
    refine Matrix.ext fun i j => ?_
    have y : p.color (entry f i j) 0 n = 0 := by
      by_contra nz
      obtain ⟨a, m, l, -⟩ := (t.uses i j).allowed (n := n) c IntK.zero nz
      exact z ((h.book.zero.mp l) ▸ m)
    rw [← orbit_color, s.orbit _ _ (sky k 1) _ IntK.zero, ite_eq_left rfl, e] at y
    exact y
  exact t.floor b _

theorem pocket_hol (t : p.Concert A f) (s : Still f) (c : p.Shelf n.q) :
    Hol (p.pocket f) (p.cone n) := by
  refine fun _ u v i j => Hol.congr (g := fun m => p.pocket f m i j)
    ((t.uses i j).hol c (here_zero ..)) ?_ u v
  intro m _
  rw [strip, sound_zero, neg_zero, KC.wave_zero, one_mul]
  exact color_zero s m i j

/-- Calm criterion for tape. -/
theorem uses_soft [ArcTheory] [ElemTheory] (h : p.OK) (s : Still f) (e : Flat f)
    (z : (0 : p.S.Letter) ∈ A)
    (sync : Sync p.scene f) (l : Lifts (Function.uncurry f))
    (m : ∀ {n : Spot}, p.Shelf n.q → Hol (p.pocket f) (p.cone n)) : p.Uses A f :=
  fun i j => trail_still h (l.entry i j) z
    (fun {_} _ _ _ {_} _ => congrArg (fun g : MF => g _ i j) (e ..))
    (fun {_} _ {_} u _ _ => congrArg (fun g : MF => g _ i j) (sync.beat u ..))
    (fun {_} _ _ _ _ _ => congrArg (fun g : MF => g _ i j) (e ..))
    (g := fun n => p.pocket f n i j)
    (fun {_} _ _ => congrArg (fun g : MF => g _ i j) (s ..))
    (fun {_} c _ u v => m c u v i j)

/-- To test the passive mean, integrate in *shifted* clocks;
the shift varies along the arc. -/
private theorem pocket_dusk (t : p.Concert A f) (n : Spot) :
    p.pocket (dusk f) n =
      fourierCoeffZ (fun u => p.pocket f (u+n.1, n.2)) 0 := by
  let g := fun u => f (Pict.key u (sky (p.keyAt n 0))) (p.t.b.pocketChart n.q)
  have l : Lifts g := ((lifts_key .id (.const _)).pair (.const _)).post t.lifts
  have pg : PeriodicZ g := fun _ _ i => congrFun (t.period _ _ i) _
  rw [show (fun u => p.pocket f (u+n.1, n.2)) = fun u => g (u+p.shift n)
    from funext fun u => by
      rw [pocket, keyAt, shift, add_sub_assoc]
      rfl,
    fourierCoeffZ_translate l pg _ CartInt.zero]
  change fourierCoeffZ g 0 = _
  simp [waveZ]

private theorem dusk_hol [IntegrationTheory] (t : p.Concert A f) (s : Still f)
    (c : p.Shelf n.q) : Hol (p.pocket (dusk f)) (p.cone n) := by
  rw [funext t.pocket_dusk]
  simp [fourierCoeffZ_apply, waveZ]
  apply hol_integralZ
  · intro u _
    refine (t.pocket_hol (n := (u+n.1, n.2)) s c).comp
      (((Hol.const _).add Hol.id.fst).pair Hol.id.snd) ?_
    intro m d
    refine ⟨fun i => ?_, d.2⟩
    simpa using! d.1 i
  · intro m _
    apply Lifts.integrableZ
    exact ((lifts_key ((LiftsOn.id.add (.const m.1)).sub (.const (p.clock (p.starPt m))))
      (.const (sky (p.keyAt m 0)))).pair (.const (p.t.b.pocketChart m.q))).post t.lifts

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory]

theorem sunset (t : p.Concert A f) (h : p.OK) (s : Still f) :
    p.Concert A (dusk f) := by
  by_cases z : (0 : p.S.Letter) ∈ A
  · refine ⟨uses_soft h (dusk_still s) (dusk_flat _) z (dusk_sync t.sync)
        (dusk_lifts t.lifts) (fun c => t.dusk_hol s c),
      fun k _ nz => by_contra fun b => nz (dusk_off (fun _ => t.fresh.out _ b) k),
      fun b => dusk_off (t.floor b), fun _ X => Matrix.ext fun i j => by
        rw [Matrix.transpose_apply, dusk, zmode_entry, zmode_entry]
        exact congrArg (fourierCoeffZ · (0 : KV 2)) (funext fun _ => (t.symm _ X).apply i j),
      dusk_sync t.sync,
      let ⟨_, r⟩ := t.bounded; ⟨_, dusk_price t.lifts r⟩⟩
  rw [t.null_of_still h s z, dusk_zero]
  exact .zero

theorem calmer (t : p.Concert A f) (h : p.OK) : p.Concert A (calm f) :=
  (t.lower h).sunset h (low_still _)

omit [ElemTheory] in
theorem louder (t : p.Concert A f) (h : p.OK) : p.Concert A (loud f) :=
  t.sub (t.lower h)

theorem tolls (t : p.Concert A f) (h : p.OK) : p.Concert A (tolling f) :=
  (t.lower h).sub (t.calmer h)

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory]

theorem outer (t : p.Concert A f) (h : p.OK) (c : p.Shelf q) (o : ¬ p.Porch q) (k) :
    f k (p.t.b.pocketChart q) = calm f k (p.t.b.pocketChart q) := by
  let X := p.t.b.pocketChart q
  have M : calm f k X = low f k X := by
    unfold calm dusk zmode
    rw [show (fun u => low f (Pict.key u (sky k)) X) = fun _ => low f k X
      from funext fun u => (show _ = low f (Pict.key (pass k) (sky k)) X from
        Matrix.ext fun i j => ((t.lower h).uses i j).outer c o ..).trans
        (by rw [key_eta]), fourierCoeffZ_const _ CartInt.zero, ite_eq_left rfl]
  refine Eq.trans (Matrix.ext fun i j => ?_) M.symm
  let n := p.pose (pass k) ![sky k 0, sky k 2] q
  have e : Pict.key (p.shift n) ![n.τ, sky k 1, n.v] = k := by
    rw [pose_shift]
    change Pict.key (pass k) ![sky k 0, sky k 1, sky k 2] = k
    rw [sky_three, key_eta]
  have g : p.listen (entry f i j) n = fun _ => p.color (entry f i j) 0 n := by
    apply ((t.uses i j).regular h c).unique (.const _)
    intro x hx
    rw [Card.coeff_const _ hx]
    split
    · subst x; rfl
    · rename_i ne
      by_contra nz
      obtain ⟨a, -, e', i', v, m, l, z⟩ := (t.uses i j).allowed (n := n) c hx nz
      cases a
      · exact ne e'.symm
      · exact o ((show p.Also n _ from ⟨_, _, m, l, rfl⟩).symm.porch (h.here_porch z))
  rw [← e]
  exact congrFun g _

theorem tone (t : p.Concert A f) (h : p.OK) (z : calm f = 0) : p.Tone f where
  lifts := t.lifts
  bounded := t.bounded
  symm := t.symm
  sync := t.sync
  period := t.period
  support k X nz := by
    obtain ⟨q, c, rfl⟩ : X ∈ p.StageFloor := by_contra fun b => nz (t.floor b _)
    exact ⟨q, ⟨(h.work c).mp (t.fresh k nz), c.1, by_contra fun o => nz (by
      rw [t.outer h c o, z]; rfl)⟩, rfl⟩

theorem ax (t : p.Concert A f) (h : p.OK) (z : low f = 0) : p.AxHard f where
  toTone := t.tone h (by rw [calm, z, dusk_zero])
  mean τ v r := congrFun z (Pict.key r ![τ, 0, v])
  uses := t.uses.mono (Set.subset_univ _)

theorem clock (t : p.Concert A f) (h : p.OK) (s : Still f) (z : dusk f = 0) :
    p.ClockHard f :=
  clock_hard h (t.tone h (by rw [calm, low_fixed s, z])) t.uses s
    (fun a => congrFun z (Pict.key 0 a))

end

theorem tolls_clock (t : p.Concert A f) (h : p.OK) : p.ClockHard (tolling f) :=
  (t.tolls h).clock h (still_tolling f) (dusk_tolling f)

omit [ElemTheory] in
theorem louder_ax (t : p.Concert A f) (h : p.OK) : p.AxHard (loud f) :=
  (t.louder h).ax h (low_loud f)

end Concert

/-! ## Soft channel

Inherit the tape width at zero frequency; send this to and
through the soft solver.
-/

theorem shelf_of_work (s : p.scene.workX (q 2)) (w : p.scene.wake (q 2) (q 3)) :
    p.Shelf q := by
  refine ⟨w, (Frame.within_iff (mul_nonneg (by norm_num) p.t.L_pos.le)).mpr (.of_le ?_)⟩
  refine (le_abs_self _).trans ((p.scene.workX_bound s).trans ?_)
  gcongr
  norm_num

namespace OK
variable (h : p.OK)
include h

theorem on_work (s : X ∈ p.scene.work) :
    ∃ q, p.scene.workX (q 2) ∧ p.t.b.pocketChart q = X := by
  obtain ⟨q, c, rfl⟩ := Door.exists_pocket h.regular (h.valid.halo_tube (p.scene.work_halo s))
  exact ⟨q, (Door.level_chart h.regular c) ▸
    (show p.scene.workX (p.t.b.level (p.t.b.pocketChart q)) from s), rfl⟩

theorem wake_neg (s : -(p.scene.neg (q 3)) ≤ q 2) : p.scene.wake (q 2) (q 3) := by
  rw [p.scene.wake_iff h.valid]
  refine .of_le ((neg_le.mp s).trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) (p.scene.floor_pos h.valid _).le

end OK

abbrev radial (p : SetUp) (q : K4) := p.bandFee q + width p.t.y
abbrev aisle (p : SetUp) (q : K4) : Fin 4 → ℝ :=
  ![time p.t.y, time p.t.y, p.radial q, p.t.db + width p.t.y]

theorem aisle_iff (p : SetUp) (q q' : K4) {i} (ne : i ≠ 2) : p.aisle q i = p.aisle q' i := by
  fin_cases i <;> first | rfl | exact (ne rfl).elim

theorem aisle_tang (p : SetUp) (q : K4) {i} (ne : i ≠ 2) :
    p.aisle q i ≤ p.scene.tang := by
  change _ ≤ p.t.db*1.99
  fin_cases i
  · change time p.t.y ≤ _; xpay p.t.y.pos []
  · change time p.t.y ≤ _; xpay p.t.y.pos []
  · exact (ne rfl).elim
  · change p.t.db + width p.t.y ≤ _; xpay p.t.y.pos []

namespace OK

variable (h : p.OK)
include h

theorem radial_lo (c : p.Shelf q) :
    p.scene.wfee ≤ p.radial q :=
  le_trans (show 2*p.t.db ≤ _ from h.bandFee_lo c)
    (le_add_of_nonneg_right p.width_pos.le)

theorem radial_hi (q) : p.radial q ≤ Soft.cap p.scene :=
  (add_le_add_left (h.bandFee_hi q) _).trans (by
    unfold Soft.cap
    xpay p.t.y.pos [])

theorem aisle_lo (c : p.Shelf q) (i) : 2*p.scene.dfee ≤ p.aisle q i := by
  fin_cases i
  · change _ ≤ time p.t.y; xpay p.t.y.pos []
  · change _ ≤ time p.t.y; xpay p.t.y.pos []
  · exact (by xpay p.t.y.pos [] : _ ≤ 2*p.t.db).trans (h.radial_lo c)
  · change _ ≤ p.t.db + _; xpay p.t.y.pos []

theorem neg_low (q) :
    Low (p.bandFee q) (max |q 2| (p.scene.neg (q 3))) := by
  have r := h.radius_exact q
  unfold radius at r
  rcases max_choice (q 2) (p.scene.floor p.scene.span (q 3)) with e|e <;> rw [e] at r
  · exact r.low.of_abs_le ((le_max_left ..).trans (le_abs_self _))
  · have j : Low (p.bandFee q) (p.scene.neg (q 3)) := by
      unfold Frame.neg; zprice [r]
    exact j.of_abs_le (by
      rw [abs_of_pos (p.scene.neg_pos h.valid _)]
      exact (le_max_right ..).trans (le_abs_self _))

theorem probe {u : K → K4} (a : Arc u) (w : p.scene.workX (u 0 2)) (c : p.Shelf (u 0))
    (m : ∀ t ∈ delta, u t ∈ box (p.aisle (u 0)) (u 0)) :
    Soft.Probe p.scene u (p.radial (u 0)) where
  arc := a
  work := w
  wake := c.1
  high t d := high_pi_iff.mpr fun i => High.mono (m t d i) (h.aisle_lo c i)
  radial t d := m t d 2
  edge := p.scene.width_exact.low.mono (h.radial_lo c)
  endpt := (h.neg_low _).mono (le_add_of_nonneg_right p.width_pos.le)

end OK

namespace Concert

variable [FourierTheory]

private abbrev plainRead (f : Braid) (n : Spot) :=
  f (Pict.key 0 ![n.τ, 0, n.v]) (p.t.b.pocketChart n.q)

omit [FourierTheory] in
private theorem pocket_flat (s : Still f) (e : Flat f) (n : Spot) :
    p.pocket f n = plainRead (p := p) f n := by
  rw [pocket, keyAt, e _ _ 0, s _ _ _ 0]

theorem fits (t : p.Concert A f) (h : p.OK) (s : Still f) (e : Flat f) (k) :
    Soft.Fits p.scene (f k) where
  symm := t.symm k
  supp := t.fresh k
  bounded := let ⟨_, b⟩ := t.bounded; ⟨_, b k⟩
  lifts := ((LiftsOn.const k).pair .id).post t.lifts
  wide q w wake := by
    let N (x) : Spot := (0, ![sky k 0, sky k 2], x)
    refine ((t.pocket_hol (n := N q) s (shelf_of_work w wake)).comp (f := N)
      ((Hol.const _).pair ((Hol.const _).pair .id)) ?_).congr ?_
    · intro x d
      refine ⟨mem_box_self, mem_box_self, fun i => High.mono (d i) ?_⟩
      change p.aisle q i ≤ _
      dsimp only
      split
      · subst i; exact h.radial_hi q
      · exact p.aisle_tang q ‹_›
    · intro x _
      dsimp only
      rw [pocket_flat s e]
      change f (Pict.key 0 ![sky k 0, 0, sky k 2]) _ = _
      rw [e _ _ (pass k), s _ _ _ (sky k 1), sky_three, key_eta]
      rfl

private theorem sends (t : p.Concert A f) (s : Still f) (e : Flat f)
    {m : K → Spot} (a : Arc m) (c : p.Shelf (m 0).q)
    (l : ∀ z ∈ delta, m z ∈ p.cone (m 0)) :
    Soft.Sends p.scene (fun z => (m z).q) (p.radial (m 0).q)
      (fun z => f (p.keyAt (m z) 0)) := by
  intro v av tr path
  let n := m 0
  let u (z) : Spot := ((m z).1, (m z).2.1, v z)
  suffices ∃ q, p.Shelf q ∧ ∀ z ∈ delta, v z ∈ box (p.aisle q) q by
    obtain ⟨q, cq, d⟩ := this
    refine (t.pocket_hol (n := (n.1, n.2.1, q)) s cq (g := u)
      (a.fst.pair (a.snd.fst.pair av))
      (fun z hz => ⟨(l z hz).1, (l z hz).2.1, d z hz⟩)).congr fun z _ => ?_
    change p.pocket f _ = f (p.keyAt (m z) 0) _
    rw [pocket, keyAt, keyAt, e _ _ (p.shift (m z))]
  have step z (hz : z ∈ delta) i (ne : i ≠ 2) :
      High (p.aisle n.q i) (v z i - n.q i) := by
    rw [← sub_add_sub_cancel (v z i) ((m z).q i)]
    exact ((tr z hz i ne).mono (p.aisle_tang _ ne)).add ((l z hz).2.2 i)
  rcases path with ⟨x, w, b, r⟩|d
  · let q := Function.update n.q 2 x
    have xq : q 2 = x := Function.update_self ..
    refine ⟨q, shelf_of_work (xq.symm ▸ w) ?_, ?_⟩
    · rw [xq, show q 3 = n.q 3 by simp [q]]
      exact fun ε i => (neg_le_neg b).trans (c.1 ε i)
    · intro z hz i
      by_cases j : i=2
      · subst i
        rw [xq, r z hz, sub_self]
        exact .zero
      · rw [p.aisle_iff _ n.q j, show q i = n.q i by simp [q, j]]
        exact step z hz i j
  · exact ⟨n.q, c, fun z hz i => if h : i=2 then by subst i; exact d z hz else step z hz i h⟩

variable {sub : MF → MF}
variable [ElemTheory]

private theorem hol_soft [ArcTheory] (t : p.Concert A f) (h : p.OK) (s : Still f) (e : Flat f)
    (r : Soft.Works p.scene p.s.Λ sub) (c : p.Shelf n.q) :
    Hol (p.pocket (sub ∘ f)) (p.cone n) := by
  intro m a l
  replace l : ∀ z ∈ delta, m z ∈ p.cone n := fun _ hz => l hz
  have k := l 0 zero_mem_delta
  have d := h.cone_shelf c k
  rw [← h.cone_move k] at l
  by_cases w : p.scene.workX ((m 0).q 2)
  · exact r.arc (fun _ _ => t.fits h s e _)
      (h.probe a.snd.snd w d (fun z hz => (l z hz).2.2)) (t.sends s e a d l)
      (let ⟨_, b⟩ := t.bounded; ⟨_, fun _ _ => b _⟩)
  · refine (Arc.const 0).congr fun z hz => Eq.symm (by_contra fun nz => ?_)
    have cz := h.cone_shelf d (l z hz)
    have b := (r.fits (t.fits h s e (p.keyAt (m z) 0))).supp nz
    have j : High p.scene.wfee ((m z).q 2 - (m 0).q 2) :=
      High.mono (l z hz |>.2.2 2) (h.radial_lo d)
    exact w (p.scene.workX_perturb ((h.work cz).mp b) (by simpa using j.neg))

omit [ElemTheory] in
theorem soft_price (t : p.Concert A f) (h : p.OK) (s : Still f) (e : Flat f)
    (r : Soft.Works p.scene p.s.Λ sub) {b} (w : Price b f) :
    Price b (sub ∘ f) :=
  fun _ => r.price (t.fits h s e _) (w _)

theorem soft [ArcTheory] [IntegrationTheory] [HullTheory]
    (t : p.Concert A f) (h : p.OK) (s : Still f) (e : Flat f)
    (r : Soft.Works p.scene p.s.Λ sub) :
    p.Concert A (sub ∘ f) := by
  by_cases z : (0 : p.S.Letter) ∈ A
  · have m := t.fits h s e
    have l := r.joint m t.bounded t.lifts
    have a : Sync p.scene (sub ∘ f) :=
      ⟨fun _ _ _ => r.turn (m _) (m _) _ (t.sync.turn ..),
       fun w _ _ => congrArg sub (t.sync.beat w ..)⟩
    refine ⟨uses_soft h (fun _ _ _ _ _ => congrArg sub (s ..))
        (fun _ _ _ => congrArg sub (e ..)) z a l (fun b => t.hol_soft h s e r b),
      fun _ => (r.fits (m _)).supp,
      fun {X} b k => by_contra fun nz => b ?_,
      fun _ => (r.fits (m _)).symm, a,
      let ⟨_, u⟩ := t.bounded; ⟨_, t.soft_price h s e r u⟩⟩
    obtain ⟨q, w, rfl⟩ := h.on_work ((r.fits (m k)).supp nz)
    exact ⟨q, shelf_of_work w (h.wake_neg (le_of_not_ge fun i =>
      nz (r.taper (m k) w i))), rfl⟩
  · have g : sub ∘ f = 0 := zero_of_price fun _ => t.soft_price h s e r
      (by rw [t.null_of_still h s z]; exact .zero)
    exact g.symm ▸ Concert.zero

end Concert

/-! ## Assembled solve on the tape -/

structure Console (p : SetUp) where
  aux : MF → MF
  x : p.Ax
  y : p.Radio

namespace Console

variable (c : p.Console)

/-- Also include standing geometry/tape assumptions. -/
structure Tuned : Prop where
  ok : p.OK
  echo : p.Wireless
  lib : p.Library
  soft : Soft.Works p.scene p.s.Λ c.aux
  ax : c.x.Good
  clock : c.y.Good

def solve (f : Braid) (a : p.Launch) : Braid :=
  c.x.solve (loud f) a + c.y.solve (tolling f) + c.aux ∘ calm f

/-- Recovery certificate. -/
structure Valid (f : Braid) (s : p.Seal) : Prop where
  tape : p.Concert Set.univ f
  ax : c.x.Valid (loud f) s
  clock : c.y.Valid (tolling f)
  calm (k q) : p.scene.workX (q 2) → 0 ≤ q 2 → Soft.test p.scene (calm f k) q = 0

variable {c}

private theorem test_zero (q) : Soft.test p.scene 0 q = 0 := by
  refine Matrix.ext fun i j => ?_
  simp [Soft.test, Soft.tt, Pouch.pullDen, Pouch.den]

private theorem test_add (f g : MF) (q) :
    Soft.test p.scene (f+g) q = Soft.test p.scene f q + Soft.test p.scene g q := by
  refine Matrix.ext fun i j => ?_
  simp [Soft.test, Soft.tt, Pouch.pullDen, Pouch.den, mul_add, add_mul]
  split <;> simp

namespace Tuned

variable [ArcTheory] [IntegrationTheory] [HullTheory] (r : c.Tuned)
include r

theorem zero : c.Valid 0 0 where
  tape := .zero
  ax := by rw [loud_zero]; exact r.ax.zero
  clock := by rw [tolling_zero]; exact r.clock.zero
  calm _ _ _ _ := by rw [calm_zero]; exact test_zero _

theorem add {s t} (a : c.Valid f s) (b : c.Valid g t) : c.Valid (f+g) (s+t) where
  tape := a.tape.add b.tape
  ax := by rw [loud_add]; exact r.ax.add a.ax b.ax
  clock := by rw [tolling_add]; exact r.clock.add a.clock b.clock
  calm _ _ w z := by rw [calm_add, Pi.add_apply, test_add, a.calm _ _ w z, b.calm _ _ w z, add_zero]

theorem sum {ι : Type*} {I : Finset ι} {f : ι → Braid} {s : ι → p.Seal}
    (a : ∀ i ∈ I, c.Valid (f i) (s i)) :
    c.Valid (∑ i ∈ I, f i) (∑ i ∈ I, s i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact r.zero
  | insert i I n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n]
    exact r.add (a i (Finset.mem_insert_self ..))
      (ih fun j t => a j (Finset.mem_insert_of_mem t))

variable [FourierTheory] [ElemTheory] {a : p.Launch}

section
omit [IntegrationTheory] [HullTheory]

private theorem hardClock (t : p.ClockHard f) : p.Concert Set.univ f :=
  t.concert r.ok (t.uses r.ok (Set.mem_univ _))

omit [ArcTheory] [FourierTheory] [ElemTheory] in
private theorem hardAx (t : p.AxHard f) : p.Concert Set.univ f :=
  t.concert r.ok t.uses

omit [ArcTheory] [FourierTheory] [ElemTheory] in
private theorem axValid (t : p.AxHard f) {s} (g : c.x.Valid f s) : c.Valid f s := by
  have e : low f = 0 := funext fun _ => t.mean ..
  have d : calm f = 0 := by rw [calm, e, dusk_zero]
  exact ⟨r.hardAx t, by rw [loud, e, sub_zero]; exact g,
    by rw [tolling, e, d, sub_zero]; exact r.clock.zero,
    fun _ _ _ _ => by rw [d]; exact test_zero _⟩

private theorem clockValid (t : p.ClockHard f) (g : c.y.Valid f) : c.Valid f 0 := by
  have e : low f = f := low_fixed t.still
  have d : calm f = 0 := by rw [calm, e]; exact funext fun _ => t.zmean _
  exact ⟨r.hardClock t, by rw [loud, e, sub_self]; exact r.ax.zero,
    by rw [tolling, e, d, sub_zero]; exact g,
    fun _ _ _ _ => by rw [d]; exact test_zero _⟩

omit [ArcTheory] [ElemTheory] in
private theorem softValid (t : p.Concert Set.univ f) (s : Still f) (e : Flat f)
    (m : ∀ k q, p.scene.workX (q 2) → 0 ≤ q 2 → Soft.test p.scene (f k) q = 0) :
    c.Valid f 0 := by
  have d : calm f = f := by rw [calm, low_fixed s, dusk_fixed e]
  exact ⟨t, by rw [loud, low_fixed s, sub_self]; exact r.ax.zero,
    by rw [tolling, low_fixed s, d, sub_self]; exact r.clock.zero,
    fun k q w z => by rw [d]; exact m k q w z⟩

end

private theorem auxTape (t : p.Concert A f) : p.Concert A (c.aux ∘ calm f) :=
  (t.calmer r.ok).soft r.ok (calm_still f) (dusk_flat _) r.soft

theorem empty (t : p.Concert A f) (z : (0 : p.S.Letter) ∉ A) :
    c.solve f a = c.x.solve (loud f) a := by
  have y : c.aux ∘ calm f = 0 :=
    (r.auxTape t).null_of_still r.ok
      (fun _ _ _ _ _ => congrArg c.aux (calm_still ..)) z
  rw [solve, y, (t.tolls r.ok).null_of_still r.ok (still_tolling f) z,
    r.clock.zero_solve .zero, add_zero, add_zero]

theorem concert (t : p.Concert A f) (u : p.Launched a)
    (k : ∀ c, Stage.Letter.ink c ∉ A → p.Quiet a c) :
    p.Concert A (c.solve f a) := by
  have hard := t.louder_ax r.ok
  have s := r.ax.sale hard u
  have I : p.Concert A (c.x.solve (loud f) a) := by
    refine s.hard.concert r.ok (((r.lib.law .metric).targets s.hard).mp (fun d n => ?_))
    have g := ((r.lib.law .source).targets hard).mpr (t.louder r.ok).uses
    exact by_contra fun z => n (s.quiet (by_contra fun w => z (g d w)) (k d z)).1
  by_cases z : (0 : p.S.Letter) ∈ A
  · have y := r.clock.hard (t.tolls_clock r.ok)
    exact (I.add (y.concert r.ok (y.uses r.ok z))).add (r.auxTape t)
  · rw [r.empty t z]; exact I

theorem pair {B} (t : p.Concert A f) (s : p.Concert B g) (u : p.Launched a) (b : Pict.Pair f g) :
    Pict.Pair (c.solve f a) (c.solve g a) := by
  have j := low_pair b
  have i := dusk_pair j
  refine ((r.ax.pair (t.louder_ax r.ok) (s.louder_ax r.ok) u (b.sub j)).1.add
    (r.clock.pair (t.tolls_clock r.ok) (s.tolls_clock r.ok) (j.sub i))).add ?_
  exact fun k => r.soft.pair ((t.calmer r.ok).fits r.ok (calm_still _) (dusk_flat _) k)
    ((s.calmer r.ok).fits r.ok (calm_still _) (dusk_flat _) k) (i k)

theorem price (t : p.Concert A f) (u : p.Launched a) {b} (m : Price b f) (e : Price b a) :
    Price (b-p.tariff) (c.solve f a) := by
  have j := lower_price t.lifts m
  have i := dusk_price (t.lower r.ok).lifts j
  exact (((r.ax.sale (t.louder_ax r.ok) u).price (m.sub j) e).1.add
    (r.clock.price (t.tolls_clock r.ok) (j.sub i))).add
    (((t.calmer r.ok).soft_price r.ok (calm_still _) (dusk_flat _) r.soft i).mono
      (sub_le_self _ (by xpay p.t.y.pos [])))

theorem solve_zero : c.solve 0 0 = 0 := by
  apply zero_of_price; intro b
  rw [← add_sub_cancel_right b p.tariff]
  exact r.price (A := Set.univ) .zero .zero .zero .zero

end Tuned
end Console

theorem OK.cart (h : p.OK) (w : X ∈ p.scene.work) :
    p.house X = Soft.venue p.scene X :=
  h.lawful.venue_carriage (p.b.work_carriage .fan w) _

private theorem Concert.L_cart [RawTheory] [ArcTheory] [ElemTheory] [FourierTheory]
    (t : p.Concert A f) (h : p.OK) (w : X ∈ p.scene.work) (k) :
    p.L f k X = Raw.L p.s.Λ (Soft.venue p.scene) (f k) X := by
  have a := h.venue_patch 0 X
  have m (Y) (d : Y ∈ disc p.s.w X) :=
    h.cart (p.scene.work_wide h.valid w
      (High.mono d ((p.b.wcart_width .fan).trans h.width_le)))
  have v : Raw.Patch p.s.w (Soft.venue p.scene) X :=
    ⟨a.nonneg, a.hol.congr m, fun Y d => m Y d ▸ a.price Y d,
      fun Y d => m Y d ▸ a.symm Y d, by rw [← h.cart w]; exact a.pos,
      by rw [← h.cart w]; exact a.low⟩
  obtain ⟨q, b⟩ := t.bounded
  apply eq_of_price; intro r
  have z : Raw.PriceOn (disc p.s.w X) (r+10000*p.s.w-q) (p.house - Soft.venue p.scene) :=
    fun Y d => by rw [Pi.sub_apply, m Y d, sub_self]; exact .zero
  simpa using! RawTheory.L_change a v h.mint.price_Λ z
    ((((t.width h).mono h.width_le).freeze k).hol X) (q := q) (fun _ _ => b k _)

namespace Console.Tuned

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [HullTheory] [RawTheory]
  {c : p.Console} (r : c.Tuned)
include r

private theorem auxValid (t : p.Concert Set.univ f) :
    c.Valid (calm f + p.L (c.aux ∘ calm f)) 0 := by
  have u := r.auxTape t
  have b := t.calmer r.ok
  refine r.softValid (b.add (u.lin r.ok r.echo)) ?_ ?_ ?_
  · intro τ v ζ ζ' d; simp only [Pi.add_apply, L, Function.comp_apply]
    rw [calm_still _ τ v ζ ζ']
  · intro a d d'; simp only [Pi.add_apply, L, Function.comp_apply, calm]
    rw [dusk_flat _ _ d d']
  · intro k q w z
    have m : -(p.scene.neg (q 3)/2) ≤ q 2 :=
      (neg_nonpos.mpr (half_pos (p.scene.neg_pos r.ok.valid _)).le).trans z
    have s := shelf_of_work w (r.ok.wake_neg
      ((neg_nonpos.mpr (p.scene.neg_pos r.ok.valid _).le).trans z))
    have g := r.soft.eqn (b.fits r.ok (calm_still _) (dusk_flat _) k) w m
    rw [Pi.add_apply, add_comm, Soft.test, Pouch.pullDen, Pi.add_apply,
      u.L_cart r.ok ((r.ok.work s).mpr w)]
    exact g

omit [IntegrationTheory] [HullTheory] in
private theorem lin_add (t : p.Concert A f) (s : p.Concert A g) :
    p.L (f+g) = p.L f + p.L g :=
  funext fun _ => RawTheory.L_add ((t.width r.ok).freeze _) ((s.width r.ok).freeze _) _ _

theorem valid {a} (t : p.Concert A f) (u : p.Launched a) :
    c.Valid (f+p.L (c.solve f a)) (c.x.seal (loud f) a) := by
  have l := t.louder_ax r.ok
  have x := (r.ax.sale l u).hard
  have d := t.tolls_clock r.ok
  have y := r.clock.hard d
  have z := t.mono (Set.subset_univ _)
  have e := r.add (r.add (r.axValid (l.add (r.lib.ax.lin x)) (r.ax.valid l u))
    (r.clockValid (d.add (r.lib.clock.lin y)) (r.clock.valid d))) (r.auxValid z)
  rw [add_zero, add_zero] at e
  refine (show _ = f+p.L (c.solve f a) from ?_) ▸ e
  rw [solve, r.lin_add ((r.hardAx x).add (r.hardClock y)) (r.auxTape z),
    r.lin_add (r.hardAx x) (r.hardClock y)]
  unfold loud tolling
  abel

end Console.Tuned

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
