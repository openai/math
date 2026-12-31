module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Comparing paid and unpaid studios

This file sets up the analytic interface (`Treaty`) between
two kinds of effective equations in a current+next year pair, in the era
of low projection. In particular, the numerical promise in `Treaty.gap`.
See ADS dann, dstations, demit. We also collect conventions about the
periods and minimal regularity of the station winds.

Typically:
* active studio `s` includes transaction programs and both surviving
  layers L and A;
* blank studio `b` allows no programs, only layer L.

This file has no geometry of the domains, or the transactions. The
treaty only remembers:
* central domain `door`, where recovery works at a lower cutoff;
* an exterior domain `outer` with high recovery;
* prices of one year `z` (the **next** one).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open Studio (hot)
open scoped ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

/-- Width convention for asking a treaty to recover on a set. -/
def doorWide (z : Year) (U : Set K4) : Prop :=
  ∀ x ∈ U, disc (z.x * c 75) x ⊆ U

structure Treaty (z : Year) (s b : Studio) (door outer : Set K4) : Prop where
  active : s.Mint z 0 ∅
  blank : b.Mint z 0 ∅
  silent : b.Silent
  venue : b.venue = s.venue
  lambda : b.Λ = s.Λ
  blank_window (a f U) : U ⊆ door → doorWide z U →
    b.Window z 0 a f U (110 * z.p 0)
  window (a f U) : U ⊆ door → doorWide z U →
    s.Window z 0 a f U (110 * z.p 0)
  outer_window (a f U) : U ⊆ outer → doorWide z U →
    s.Window z 0 a f U (100 * z.P 31)
  /-- Gap between a blank call and the surrogate on an ordinary
  single active one, at equal evaluated slow metric. -/
  gap {σ : Type} [Finite σ] (a g f) (t : ℝ) (vm : b.Take σ) :
    13 ≤ t → t ≤ 30 →
    (s.single a g f).Fine → Price (hot z) (g - s.venue a) →
    (∀ i, Price (t * z.p 0) (f i)) → (∀ x, (g x).IsSymm) →
    vm.Fine → b.Symm vm.g → vm.Warm z →
    vm.sky = a → vm.g0 = g →
    Price ((t + 23.95) * z.p 0) (vm.F - (s.single a g f).F1)
  /-- Comparing two active calls with equal slow bed and no program. -/
  reheat {σ : Type} [Finite σ] (a g) (vm : s.Take σ) :
    (s.single a g 0).Fine → Price (hot z) (g - s.venue a) →
    (∀ x, (g x).IsSymm) →
    vm.Fine → s.Symm vm.g → vm.Warm z →
    vm.sky = a → vm.g0 = g → vm.f = 0 →
    Price (100 * z.P 31) (vm.F - (s.single a g 0).F)

/-! ## Eligible station wind -/

variable {s b : Studio}

/-- Low regularity and price floor; doesn't remember the sharper widths,
or geometric support. -/
structure Prudent (z : Year) (π : Sky → Sky) (t : ℝ) (w : Wind s) : Prop where
  lo : 13 ≤ t
  hi : t ≤ 30
  g_symm (a x) : (w.metric (π a) x).IsSymm
  g_real (a x i j) : conj (w.metric (π a) x i j) = w.metric (π a) x i j
  paired (a) : s.PairedProgram (w.program (π a)) (w.program (π a))
  g_price (a) : Price (hot z) (w.metric (π a) - s.venue (π a))
  f_price (a i) : Price (t * z.p 0) (w.program (π a) i)
  g_joint : UniformZ s.room (fun q : Sky × K4 => w.metric (π q.1) q.2)
  f_joint (i) : UniformZ s.room (fun q : Sky × K4 => w.program (π q.1) i q.2)

/-! ## Cadences -/

/-- Clock type at a station boundary. -/
inductive Cadence
  | entered | refinement | merged

def Cadence.project : Cadence → Sky → Sky
| .entered | .refinement => id
| .merged => still

def Cadence.RoundAt (sp : Spacing K) (a : Sky) : Cadence → Prop
| .entered => Round sp.inherited sp.slow (a 2) (a 0)
| .refinement => Round sp.fine sp.slow (a 2) (a 0)
| .merged => a 2 = 0 ∧ IntK (sp.merged * a 0 / (2*K.pi))

structure Beat (c : Cadence) (sp : Spacing K) (m : K) (a : Sky) : Prop where
  spin : IntK (m * a 1 / (2*K.pi))
  round : c.RoundAt sp a

def Wind.Beats (c : Cadence) (sp : Spacing K) (m : K) (w : Wind s) : Prop :=
  ∀ a, Beat c sp m a → ∀ b,
    w.metric (a + c.project b) = w.metric (c.project b) ∧
    w.program (a + c.project b) = w.program (c.project b)

/-! ## Using a prudent wind -/

namespace Prudent

variable {z : Year} {π : Sky → Sky} {t : ℝ} {w : Wind s}
  (h : Prudent z π t w) (m : s.Mint z 0 ∅)

include h

omit [Zoom] h in
private theorem nonneg : 0 ≤ z.p 0 := by
  linarith only [Studio.slope_p z 0, Studio.slope_pos z]

theorem mono {t'} (lo : 13 ≤ t') (le : t' ≤ t) :
    Prudent z π t' w :=
  { h with
    lo := lo
    hi := le.trans h.hi
    f_price := fun a i => (h.f_price a i).mono (mul_le_mul_of_nonneg_right le nonneg) }

theorem g_uniform (a) : UniformZ s.room (w.metric (π a)) :=
  Studio.uniform_freeze h.g_joint a

theorem f_uniform (a i) : UniformZ s.room (w.program (π a) i) :=
  Studio.uniform_freeze (h.f_joint i) a

theorem bid (a) : s.Bid z 0 ∅ (π a) (w.metric (π a)) (w.program (π a)) where
  g := h.g_price a
  f i := by
    rw [Studio.offer, ite_eq_right (Set.notMem_empty _)]
    exact (h.mono le_rfl h.lo).f_price a i

theorem warm (a) : (w.take (π a)).Warm z := (h.bid a).warm

include m

theorem symm (a) : s.Symm (w.take (π a)).g :=
  m.symm_single (h.g_symm a)

theorem pair (a) : (w.take (π a)).Pair (w.take (π a)) :=
  m.pair_single (h.g_real a) (h.paired a)

variable [RawTheory]

theorem fine (a) : (w.take (π a)).Fine :=
  m.fine_bid (h.bid a) (h.g_uniform a) (h.f_uniform a)

theorem drop [Logic.Theory] (a) :
    Price (60 * z.p 0) ((w.take (π a)).F - (w.take (π a)).F1) :=
  m.price_drop m.fancy (h.fine m a) (h.bid a)

theorem scene (mild : Mild (fun i : Unit × Sky => π i.2)) :
    (w.scene π).Fine where
  head _ := Studio.single_head ..
  g_uniform {d} _ j := by
    simp only [Wind.scene_apply, Wind.take]
    by_cases hd : d = 0
    · simp only [hd, Studio.single_head]
      exact m.venue_joint mild j
    by_cases he : d = MI.basis (.inl ())
    · simp only [he, Studio.single_entry]
      exact h.g_joint.sub (m.venue_joint mild j)
    simp only [Studio.single_other _ _ _ _ hd he]
    exact UniformZ.zero
  f_uniform i _ := h.f_joint i
  g_bounded {d} _ := by
    simp only [Wind.scene_apply, Wind.take]
    by_cases hd : d = 0
    · simp only [hd, Studio.single_head]
      exact ⟨_, fun _ => m.venue_price _⟩
    by_cases he : d = MI.basis (.inl ())
    · simp only [he, Studio.single_entry]
      exact ⟨_, fun i => h.g_price i.2⟩
    simp only [Studio.single_other _ _ _ _ hd he]
    exact ⟨0, fun _ => Price.zero⟩
  f_bounded i := ⟨_, fun a => h.f_price a.2 i⟩

end Prudent

section
omit [Request] [Design] [Forecast]

namespace Cadence

variable (c : Cadence)

theorem mild {β : Type} : Mild (fun i : β × Sky => c.project i.2) := by
  cases c
  · exact mild_sky
  · exact mild_sky
  · exact mild_still

@[simp] theorem project_project (a) : c.project (c.project a) = c.project a := by
  cases c
  · rfl
  · rfl
  · exact still_still _

@[simp] theorem project_still (a) : c.project (still a) = still a := by
  cases c
  · rfl
  · rfl
  · exact still_still _

@[simp] theorem project_zero : c.project 0 = 0 := by
  simpa only [still_zero] using project_still c 0

theorem project_add (a b) : c.project (a+b) = c.project a + c.project b := by
  cases c
  · rfl
  · rfl
  · funext i
    simp only [project, still, Pi.add_apply]
    split
    · exact (zero_add _).symm
    · rfl

end Cadence

namespace Beat

variable {c : Cadence} {sp : Spacing K} {m : K} {a : Sky}

theorem project (h : Beat c sp m a) : c.project a = a := by
  cases c
  · rfl
  · rfl
  · funext i
    simp only [Cadence.project, still]
    split
    · subst i; exact h.round.1.symm
    · rfl

end Beat

end

/-! ## Exact comparison on the rear

An important concern is that actual, un-clipped, WKB solves can sample
a changed program, even when prescribed fields are unchanged on a rear
region. The remedy is to use the **surrogate** to remember the earnings.
In the surrogate the terms are recorded on a tape.

For a wide rear region preserved by the studio moves, use the tape
"agrees there across two calls". This gives exact surrogate agreement.
-/

/-- A wide test region preserved by the moves (in the sense that
agreement on the region determines agreement of outputs there). -/
structure Track.Locality {A : Type} (r : Track A) (U : Set K4) : Prop where
  wide : WideZ U
  echo {E} : E ∈ r.move → ∀ (a) {f g : K4 → KC}, Lifts f → Lifts g → U.EqOn f g →
    U.EqOn (E a f) (E a g)

namespace Dish

open Hull Set
open Studio

variable {A σ : Type} {r : Track A} {U : Set K4} {a : A}

def tape (U : Set K4) : Tape σ Bool Empty :=
  fun _ f => Good f ∧ ∀ x ∈ U, f false (0, x) = f true (0, x)

section
omit [Request] [Design] [Forecast]

theorem stable [HullTheory] (d : MI σ) : Stable (tape U d) := by
  unfold tape
  apply stable_good.forall_of_and
  intro x
  apply stable_good.forall_of_and
  intro
  exact stable_eqAt ..

theorem one (d : MI σ) : tape U d 1 :=
  ⟨fun _ => LiftsOn.const 1, fun _ _ => rfl⟩

theorem sound [HullTheory] (hu : r.Locality U)
    (clr : r.Clear (fun _ : Seat Bool Empty => a))
    {D : Set (MI σ)} (hd : MI.Down D) :
    r.Sound (fun _ => a) D (tape U) where
  down := hd
  stable _ := stable _
  one := one _
  mul _ hf hg := ⟨fun i => (hf.1 i).mul (hg.1 i), fun x hx =>
    congrArg₂ (· * ·) (hf.2 x hx) (hg.2 x hx)⟩
  signal h := ⟨clr.1 _ h, fun _ _ => rfl⟩
  echo {E _ f} he _ hf := by
    refine ⟨(clr.2 _ he).good hf.1, fun _ hx => ?_⟩
    have lif i : Lifts (fun x => f i (0, x)) :=
      (hf.1 i).comp ((LiftsOn.const 0).pair LiftsOn.id) (mapsTo_univ ..)
    exact hu.echo he a (lif false) (lif true) (fun _ => hf.2 _) hx
  translate := by
    obtain ⟨p, hp⟩ := hu.wide
    refine ⟨p+1, fun _ hf h hh => ⟨fun i => ?_, fun x hx => hf.2 _ (hp x hx ?_)⟩⟩
    · exact (hf.1 i).comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (LiftsOn.const h)))
        (mapsTo_univ ..)
    rw [mem_disc, add_sub_cancel_left]
    exact hh.high (lt_add_one p)

def scene (t t' : s.Take σ) : s.Scene σ Bool Empty where
  run i := cond i.1 t' t

variable [Finite σ] {t t' : s.Take σ}

theorem scene_fine (ht : t.Fine) (ht' : t'.Fine) : (scene t t').Fine where
  head := by
    rintro ⟨_|_, _⟩
    · exact ht.head
    · exact ht'.head
  g_uniform hd := by
    rintro (_|_)
    · exact uniform_inert (ht.g_uniform hd)
    · exact uniform_inert (ht'.g_uniform hd)
  f_uniform i := by
    rintro (_|_)
    · exact uniform_inert (ht.f_uniform i)
    · exact uniform_inert (ht'.f_uniform i)
  g_bounded hd := by
    obtain ⟨p, hp⟩ := ht.g_bounded hd
    obtain ⟨q, hq⟩ := ht'.g_bounded hd
    refine ⟨min p q, ?_⟩
    rintro ⟨_|_, _⟩
    · exact hp.mono (min_le_left ..)
    · exact hq.mono (min_le_right ..)
  f_bounded i := by
    obtain ⟨p, hp⟩ := ht.f_bounded i
    obtain ⟨q, hq⟩ := ht'.f_bounded i
    refine ⟨min p q, ?_⟩
    rintro ⟨_|_, _⟩
    · exact hp.mono (min_le_left ..)
    · exact hq.mono (min_le_right ..)

theorem script [RawTheory] {a : Sky} (ht : t.Fine) (ht' : t'.Fine)
    (hs : t.sky = a) (hs' : t'.sky = a)
    (hg : ∀ ⦃d⦄, d.size ≤ s.cap → U.EqOn (t.g d) (t'.g d))
    (hf : ∀ i, U.EqOn (t.f i) (t'.f i)) :
    (scene t t').Script (fun _ => a) (tape U) where
  fine := scene_fine ht ht'
  sky := by
    rintro ⟨_|_, _⟩
    · exact hs
    · exact hs'
  g hd i j := ⟨fun b =>
    (RawTheory.uniform_matrix.mp ((scene_fine ht ht').g_uniform hd b) i j).lifts,
    fun _ hx => congrArg (· i j) (hg hd hx)⟩
  f i := ⟨fun b => ((scene_fine ht ht').f_uniform i b).lifts, fun _ hx => hf i hx⟩

end

variable {a : Sky} {g g' : MF} {f f' : s.Program}

omit [Request] [Design] [Forecast] in
theorem script_single [RawTheory]
    (ht : (s.single a g f).Fine) (ht' : (s.single a g' f').Fine)
    (hg : U.EqOn g g') (hf : ∀ i, U.EqOn (f i) (f' i)) :
    (scene (s.single a g f) (s.single a g' f')).Script (fun _ => a) (tape U) := by
  apply script ht ht' rfl rfl _ hf
  intro d _
  by_cases hd : d = 0
  · rw [hd, single_head, single_head]; exact fun _ _ => rfl
  by_cases he : d = MI.basis (.inl ())
  · rw [he, single_entry, single_entry]
    exact fun _ hx => congrArg₂ (· - ·) (hg hx) rfl
  rw [single_other _ _ _ _ hd he, single_other _ _ _ _ hd he]
  exact fun _ _ => rfl

variable [HullTheory] {z : Year} {k : Year.Rank} {drive : Set s.Stamp}

theorem deck [Finite σ] (m : s.Mint z k drive) (hu : s.air.Locality U) (a : Sky) :
    s.Deck (σ := σ) (fun _ => a) (tape U) := by
  have mild : Mild (fun _ : Seat Bool Empty => a) :=
    fun _ i => ⟨a i, 0, Price.zero, by simp⟩
  exact ⟨mild, sound hu (m.clear mild) (MI.down_size _), fun _ => one _⟩

/-- Compare surrogate vacuum **exactly** in a region of locality. -/
theorem eqOn_F1 [Logic.Theory] [RawTheory]
    (m : s.Mint z k drive) (hu : s.air.Locality U)
    (ht : (s.single a g f).Fine) (ht' : (s.single a g' f').Fine)
    (hg : U.EqOn g g') (hf : ∀ i, U.EqOn (f i) (f' i)) :
    U.EqOn (s.single a g f).F1 (s.single a g' f').F1 := by
  rw [m.single_F1 ht, m.single_F1 ht']
  intro x hx
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  split
  next hk =>
    apply Matrix.ext
    intro i j
    exact (m.eff (deck m hu a) (script_single ht ht' hg hf)
      (d := d) ⟨MI.mem_cap.mp hd, hk⟩ i j).2 x hx
  rfl

end Dish

/-! ## Period refinement -/

section
omit [Request] [Design] [Forecast]

namespace Cadence

/-- Passing from an early cadence to a later one. -/
structure Refine (sp : Spacing K) (m : K) (c d : Cadence) : Prop where
  back {a} : Beat d sp m a → Beat c sp m a
  project (a) : c.project (d.project a) = d.project a

variable {sp : Spacing K} {m : K} {c d e : Cadence}

theorem Refine.refl : Refine sp m c c := ⟨id, project_project c⟩

theorem Refine.trans (h : Refine sp m c d) (k : Refine sp m d e) :
    Refine sp m c e :=
  ⟨fun ha => h.back (k.back ha), fun a =>
    by conv_lhs => rw [← k.project, h.project, k.project]⟩

theorem Refine.uniform {p : ℝ} {B R : Type} [Arcs B] [Reps B R]
    (h : Refine sp m c d) {f : Sky → K4 → B}
    (hf : UniformZ p (fun q : Sky × K4 => f (c.project q.1) q.2)) :
    UniformZ p (fun q : Sky × K4 => f (d.project q.1) q.2) := by
  let g := fun q : Sky × K4 => f (c.project q.1) q.2
  suffices UniformZ p (fun q : Sky × K4 => g (d.project q.1, q.2)) by
    simpa only [g, h.project] using this
  cases d
  · exact hf
  · exact hf
  refine ⟨?_, ?_⟩
  · have hl : Lifts (fun q : Sky × K4 => still q.1) := by
      apply LiftsOn.pi
      intro i
      unfold still; split
      · exact LiftsOn.const 0
      · exact LiftsOn.id.fst.apply i
    exact hf.lifts.comp (hl.pair LiftsOn.id.snd) (Set.mapsTo_univ ..)
  · intro z a ha hd
    have h1 : Arc (fun t => still (a t).1) := by
      intro i
      simp only [still]; split
      · exact Arc.const 0
      · exact ha.fst.apply i
    apply hf.hol (still z.1, z.2) (h1.pair ha.snd)
    intro t ht
    obtain ⟨u, v⟩ := high_prod_iff.mp (hd ht)
    apply high_prod_iff.mpr
    refine ⟨high_pi_iff.mpr (fun i => ?_), v⟩
    change High p (still (a t).1 i - still z.1 i)
    unfold still; split
    · rw [sub_self]; exact High.zero
    · exact high_pi_iff.mp u i

end Cadence

namespace Wind.Beats

variable {sp : Spacing K} {m : K} {c d : Cadence} {w : Wind s}

theorem refine (h : w.Beats c sp m) (g : Cadence.Refine sp m c d) :
    w.Beats d sp m :=
  fun a ha b => by simpa only [g.project] using h a (g.back ha) (d.project b)

theorem metric (h : w.Beats c sp m) {a} (ha : Beat c sp m a) :
    a.turn.pull (w.g (a 2)) = w.g 0 :=
  show w.metric a = w.g 0 by simpa using (h a ha 0).1

theorem program (h : w.Beats c sp m) {a} (ha : Beat c sp m a) (i x) :
    w.f (a 2) i (a.turn.pos x) = w.f 0 i x :=
  have E : w.program a = w.f 0 := by simpa using (h a ha 0).2
  congrFun (congrFun E i) x

theorem spectator (h : w.Beats c sp m) {a} (ha : Beat c sp m a)
    (v : K) (hv : c.project (Sky.rest v) = Sky.rest v) :
    a.turn.pull (w.g (a 2 + v)) = w.g v ∧
    ∀ i x, w.f (a 2 + v) i (a.turn.pos x) = w.f v i x := by
  have E := h a ha (.rest v)
  rw [hv, metric_rest, program_rest] at E
  obtain ⟨g, f⟩ := E
  have e : Sky.turn (a + Sky.rest v) = a.turn := by simp [Sky.turn]
  rw [Wind.metric, e] at g
  refine ⟨g, fun i x => ?_⟩
  have j := congrFun (congrFun f i) x
  rw [Wind.program, e] at j
  exact j

theorem of_spectator
    (hs : ∀ a, Beat c sp m a → ∀ v, c.project (Sky.rest v) = Sky.rest v →
      a.turn.pull (w.g (a 2 + v)) = w.g v ∧
      ∀ i x, w.f (a 2 + v) i (a.turn.pos x) = w.f v i x) :
    w.Beats c sp m := by
  intro a ha b
  have hv : c.project (.rest (c.project b 2)) = .rest (c.project b 2) := by
    cases c
    · rfl
    · rfl
    · simp [Cadence.project]
  obtain ⟨g, f⟩ := hs a ha _ hv
  have r : Sky.turn (a + c.project b) = (c.project b).turn.trans a.turn := by
    rw [add_comm, Sky.turn_add]
  constructor
  · rw [Wind.metric, Wind.metric, r, Rotate.Iso.pull_trans, Pi.add_apply, g]
  funext i x
  rw [Wind.program, Wind.program, r, Rotate.Iso.pos_trans, Pi.add_apply, f]

theorem merged
    (hs : ∀ a, Beat .merged sp m a →
      a.turn.pull (w.g 0) = w.g 0 ∧ ∀ i x, w.f 0 i (a.turn.pos x) = w.f 0 i x) :
    w.Beats .merged sp m := by
  apply of_spectator
  intro a ha v hv
  have E : (0 : K) = v := congrFun hv 2
  rw [ha.round.1, zero_add, ← E]
  exact hs a ha

end Wind.Beats
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
