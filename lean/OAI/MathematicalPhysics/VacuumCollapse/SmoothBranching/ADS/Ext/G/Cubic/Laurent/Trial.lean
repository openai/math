module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Penrose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.API

/-!
# Plane trials and launch slopes

One leg, now a full gauge-adjusted suite. Its lower modes solve the
projected equations; pass these to the Penrose limit. By
`Feather.regular` there are no poles in the lower modes on the
nonnegative apertures. Read off the screen of the cubic stress and
the `Played` data (modulo the launch slope computation).

Then with the second leg also in hand: compute those individual
slopes from the sum jets. Key step: gauge invariance of the screen
trace-free grade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd

open ZoomCalc

variable [Zoom]

open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast
open Set
variable {d : Day} {p : Packet d} {s : Bool} {r : Ruling d}

open WAction Tint
variable {x : KV 4}

/-! ### Bare Einstein variations

The variation notation on the plane uses generic variations of the
Einstein tensor (without cosmological term). Need to interface with
`dB` and friends.
-/

namespace Bare
open Einstein Cal Filter
variable [Cal.ZoomTheory]
variable {g h k l : KV 4 → Sq 4 K}

private def tensor (x) (g : KV 4 → Sq 4 K) := EE.Spot.einstein 0 g x
variable [ArcTheory]

private theorem step {p : K → KV 4 → Sq 4 K} {w} (c : Change x p w) :
    HasDifZ (fun t => p t x) 0 1 (w x) := by
  rw [← c.step, WAction.vel, dotM_zoom c.joint.time]
  exact (niceAtM_zoom.mp c.joint.time).hasDifZ 1

variable (g₀ : HolAt g x) (det : (g x).det ≠ 0)
include g₀ det

private theorem diff (a : HolAt h x) :
    difZ (tensor x) g h = dB 1 g h x + (3 : K) • h x := by
  have f := step (change_B g₀ det a (.const 1))
  have b : HasDifZ (fun t : K => g x + t • h x) 0 1 (h x) := by
    simpa using (HasDifZ.const (g x)).add
      ((HasDifZ.id (x := 0) (v := (1 : K))).smul (.const (h x)))
  rw [← difZ_line]
  refine ((f.add (b.const_smul 3)).congr (.of_forall fun t => ?_)).difZ
  exact (Magnify.bare ..).symm

private theorem diff2 (a : HolAt h x) (b : HolAt k x) :
    difZ (fun u => difZ (tensor x) u k) g h = d2B 1 g h k x := by
  have f := (step (change_dB g₀ det a b (.const 1))).add (.const ((3 : K) • k x))
  rw [add_zero] at f
  rw [← difZ_line]
  exact (f.congr ((eventually_line g₀ det a).mono fun _ y =>
    (diff y.1 y.2 b).symm)).difZ

private theorem diff3 (a : HolAt h x) (b : HolAt k x) (c : HolAt l x) :
    difZ (fun v => difZ (fun u => difZ (tensor x) u l) v k) g h = d3B 1 g h k l x := by
  have f := step (change_d2B g₀ det a b c (.const 1))
  rw [← difZ_line]
  exact (f.congr ((eventually_line g₀ det a).mono fun _ y =>
    (diff2 y.1 y.2 b c).symm)).difZ

open Magnify
variable {u v w : Field4}

private theorem first (a : HolAt u x) :
    var1 (tensor x) g u = dB 1 (wash g) u x + (3 : KC) • u x := by
  have k := dB_slot 1 (wash g) x
  have p : Slot x (fun u => dB 1 (wash g) u x + (3 : KC) • u x) :=
    { congr := fun {u v} h e =>
        congrArg₂ (· + ·) (k.congr h e)
          (congrArg ((3 : KC) • ·) (mem_of_mem_nhdsZ (S := {y | u y = v y}) e))
      add := fun a b => by rw [k.add a b, Pi.add_apply, smul_add, add_add_add_comm]
      smul := fun c _ a => by rw [k.smul c a, Pi.smul_apply, smul_comm _ c, smul_add] }
  refine tint_slot p a (fun h b => ?_)
  have d := wash_dB g₀ b (z := 1) (.const 1)
  rw [diff g₀ det b, ← d]
  change _ = _ + (3 : KC) • (wash (h x))
  simp only [wash_mat]
  ext1
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat]
  rfl

private theorem second (a : HolAt u x) (b : HolAt v x) :
    var2 (tensor x) g u v = d2B 1 (wash g) u v x := by
  refine tint2_slot (p := fun a b => d2B 1 (wash g) a b x)
    (d2B_slot1 1 _ x) (d2B_slot2 1 _ x) a b ?_
  intro _ _ m n
  rw [diff2 g₀ det m n]
  exact wash_d2B g₀ m n (.const 1)

private theorem third (a : HolAt u x) (b : HolAt v x) (c : HolAt w x) :
    var3 (tensor x) g u v w = d3B 1 (wash g) u v w x := by
  refine tint3_slot (p := fun a b c => d3B 1 (wash g) a b c x)
    (d3B_slot1 1 _ x) (d3B_slot2 1 _ x) (d3B_slot3 1 _ x) a b c ?_
  intro _ _ _ m n t
  rw [diff3 g₀ det m n t]
  exact wash_d3B g₀ m n t (.const 1)

end Bare

/-! ### Einstein convergence for flights -/

open Magnify
variable {h : K}

theorem Blow.Valid.det_ne {b : Blow} (k : b.Valid) {j} (hj : j ∈ b.S.set) :
    (b.base j b.x).det ≠ 0 := by
  change (b.rho j b.x ^ 2 • frame (Cal.Jac (b.f j) b.x) (b.g (b.f j b.x))).det ≠ 0
  rw [Matrix.det_smul_of_tower, det_frame]
  exact smul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (k.ne_rho hj)))
    (smul_ne_zero (pow_ne_zero _ (k.invert _ hj)) (k.metric _ hj).det_ne)

section
variable [ArcTheory] [Catalyst.Theory]

theorem Samples.nonempty (S : Samples) : S.set.Nonempty := by
  by_contra e
  exact (zero_ne_one (α := K)) ((PointShows.const (S := S) _).eq (.const _) fun _ hj =>
    (e ⟨_, hj⟩).elim)

theorem Blow.Converges.det_ne {b : Blow} {M G} (k : b.Converges M (wash G)) :
    (G b.x).det ≠ 0 := by
  obtain ⟨_, e⟩ := k.det
  obtain ⟨_, hj⟩ := b.S.nonempty
  have t := (limit_det (k.base.point k.mem)).eq (.const _) e
  apply (map_ne_zero (algebraMap K KC)).mp
  change ((G b.x).det : KC) ≠ 0
  rw [← castM_det, castM_wash]
  change (wash G b.x).det ≠ 0
  rw [t, ← e _ hj]
  exact k.toValid.det_ne hj

end

theorem Blow.Converges.hol {b : Blow} {M G} (k : b.Converges M (wash G)) :
    HolAt G b.x :=
  (re_wash G) ▸ Einstein.hol_re (k.base.holAt k.cozy k.mem)

/-- A Penrose limit of a field, evaluated at the zoom center. -/
def Sees (p : Packet d) (r : Ruling d) (h : K) (m : ℤ)
    (φ : Signal d K) (u : Part d) (v : Form) :=
  PointShows p.S m ((blow p r h).watch (cue r (φ p)) (u p)) v

section
variable {m n : ℤ} {φ : Signal d K} {u t : Part d} {v w : Form}

theorem Sees.lower (a : Sees p r h m φ u v) (l : n < m) :
    Sees p r h n φ u 0 :=
  (PointShows.order a).lower l

theorem Sees.add (a : Sees p r h m φ u v) (b : Sees p r h m φ t w) :
    Sees p r h m φ (u+t) (v+w) := by
  rw [Sees, Pi.add_apply, Blow.watch_add]
  exact Shows.add a b

theorem Sees.sum {u : Fin 3 → Part d} {v : Fin 3 → Form}
    (a : ∀ i, Sees p r h m φ (u i) (v i)) :
    Sees p r h m φ (∑ i, u i) (∑ i, v i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  exact ((a 0).add (a 1)).add (a 2)

end

namespace Orbit

variable [ArcTheory] [Catalyst.Theory] [SpoolTheory] [Bell.WindowTheory]
variable [ElemTheory] [RulingTheory] [WAction.Theory] [Cal.ZoomTheory]
variable (o : Orbit p s r) (b : Inside d h) (e : Bedrock d)
include o b e
variable {u v w : Mode d} {m : ℤ}

theorem first (F : Flight p s u m) :
    Sees p r h m u.φ (e1 u.u)
      (Plane.e₁ r.thread (u.plane p r m) h) := by
  have k := o.converges b e
  have f := F.window o b
  change PointShows _ _ _ (var1 (Bare.tensor (blow p r h).x) _ _)
  rw [Bare.first k.hol k.det_ne (f.holAt k.cozy k.mem)]
  exact k.first (o.sym b F.tuned.plays) f

theorem second (F : Flight p s u 0) (G : Flight p s v 0) :
    Sees p r h 0 (u.φ + v.φ) (e2 u.u v.u)
      (Plane.e₂ r.thread (u.plane p r 0) (v.plane p r 0) h) := by
  have k := o.converges b e
  have f := F.window o b
  have g := G.window o b
  rw [Sees, Pi.add_apply]
  change PointShows _ _ _ (var2 (Bare.tensor (blow p r h).x) _ _ _)
  rw [Bare.second k.hol k.det_ne (f.holAt k.cozy k.mem) (g.holAt k.cozy k.mem), cue_add]
  exact k.second (o.sym b F.tuned.plays) (o.sym b G.tuned.plays) f g

theorem third (F : Flight p s u 0) (G : Flight p s v 0) (H : Flight p s w 0) :
    Sees p r h 0 (u.φ + v.φ + w.φ) (e3 u.u v.u w.u)
      (Plane.e₃ r.thread (u.plane p r 0) (v.plane p r 0) (w.plane p r 0) h) := by
  have k := o.converges b e
  have f := F.window o b
  have g := G.window o b
  have a := H.window o b
  rw [Sees, Pi.add_apply, Pi.add_apply]
  change PointShows _ _ _ (var3 (Bare.tensor (blow p r h).x) _ _ _ _)
  rw [Bare.third k.hol k.det_ne (f.holAt k.cozy k.mem) (g.holAt k.cozy k.mem)
    (a.holAt k.cozy k.mem), cue_add, cue_add]
  exact k.third (o.sym b F.tuned.plays) (o.sym b G.tuned.plays) (o.sym b H.tuned.plays) f g a

end Orbit

/-! ### One suite -/

def BlindPart (u : Part d) : Prop :=
  ∀ ⦃p : Packet d⦄ ⦃j x⦄, j ∈ p.S.set → x ∈ stage d → Blind (flatFork d x) (u p j x)

theorem BlindPart.unison {u v : Part d} (h : BlindPart u) (e : Unison v u) :
    BlindPart v := by
  intro _ _ _ j x
  rw [e j x]
  exact h j x

theorem BlindPart.transverse [Catalyst.Theory] [ArcTheory] [RulingTheory]
    [Bell.WindowTheory] [SpoolTheory]
    {u : Part d} (a : BlindPart u) (o : Orbit p s r) (b : Inside d h)
    {φ m v} (k : Sees p r h m φ u v) :
    Transverse v :=
  (o.anchor b).transverse k (slice_normal (o.point b.mem))
    (fun _ hj => a hj (o.point b.mem).ice)

namespace Suite

def soloMode (s : Bool) (A : Suite d) (i : Fin 3) : Mode d :=
  ⟨1, A.u i, φ1 d s i, fun p r => frequency p r i, fun p r => offset p s r i⟩

def pairMode (s : Bool) (A : Suite d) (i : Fin 3) : Mode d :=
  ⟨2, A.v i, φ2 d s i, fun p r => -frequency p r i, fun p r => sideOffset p s r i⟩

private theorem solo_u (s : Bool) (A : Suite d) (i) : (A.soloMode s i).u = A.u i := rfl
private theorem pair_u (s : Bool) (A : Suite d) (i) : (A.pairMode s i).u = A.v i := rfl

structure Solves (A : Suite d) : Prop where
  blind1 (i) : BlindPart (A.E1 i)
  blind2 (i) : BlindPart (A.E2 i)

structure Aligned (s : Bool) (A : Suite d) : Prop extends Fixed s A, Solves A where
  tuning : Tuning d s

section
variable (A : Suite d) (s : Bool) (p : Packet d) (r : Ruling d)

abbrev wing1 (i) := (A.soloMode s i).ribbon p r 0
abbrev wing2 (i) := (A.pairMode s i).ribbon p r 0

def Launches :=
  ∀ i, Plane.slopeAt (A.wing1 s p r i) = Tint.wash (r.slotSlope p.m i)

private theorem singles_eq :
    Plane.singles (r.screenTilt p.m.tilt) p.κ (A.wing1 s p r) =
      fun i => (A.soloMode s i).plane p r 0 := rfl

private theorem pairs_eq :
    Plane.pairs (r.screenTilt p.m.tilt) p.κ (A.wing2 s p r) =
      fun i => (A.pairMode s i).plane p r 0 := rfl

end

variable {A B : Suite d}

theorem Adjusts.solves (h : Adjusts s A B) (a : Solves A) : Solves B where
  blind1 i := (a.blind1 i).unison (h.e1 i)
  blind2 i := (a.blind2 i).unison (h.e2 i)

namespace Aligned

variable (a : Aligned s A)
include a
variable [ArcTheory] [Catalyst.Theory] [SpoolTheory] [Bell.WindowTheory]
variable [ElemTheory] [RulingTheory] [Clef]

theorem feather1 (p : Packet d) (i) : Feather p s (A.soloMode s i) :=
  ⟨Int.one_pos, a.first i, (a.tuning.first i).tone, a.straight1 i,
    fun _ o => o.relative i, fun _ => ⟨i, .inl rfl⟩⟩

theorem feather2 (p : Packet d) (i) : Feather p s (A.pairMode s i) :=
  ⟨show (0:ℤ) < 2 by decide, a.second i, (a.tuning.second i).tone, a.straight2 i,
    fun _ o => o.relative_pair i, fun _ => ⟨i, .inr rfl⟩⟩

variable [WAction.Theory] [Cal.ZoomTheory]

omit [Clef] in
private theorem trial1 {i m} (F : Flight p s (A.soloMode s i) m) :
    Free p s (A.soloMode s i) m :=
  fun _ o _ b =>
    have e : BlindPart (e1 (A.soloMode s i).u) := by
      rw [show (A.soloMode s i).u = A.u i from rfl]
      exact a.blind1 i
    e.transverse o b (o.first b a.tuning.toBedrock F)

variable [Plane.ZeroTheory]

theorem fly1 (p : Packet d) (i) : Flight p s (A.soloMode s i) 0 :=
  (a.feather1 p i).regular (fun _ _ => a.trial1)

theorem free (p : Packet d) (i) : Free p s (A.soloMode s i) 0 :=
  a.trial1 (a.fly1 p i)

private theorem accompany (o : Orbit p s r) (b : Inside d h) (i) :
    Sees p r h 0 (A.pairMode s i).φ (e2 (A.u (i+1)) (A.u (i+2)))
      (Plane.e₂ r.thread
        ((A.soloMode s (i+1)).plane p r 0)
        ((A.soloMode s (i+2)).plane p r 0) h) := by
  rw [← solo_u s A (i+1), ← solo_u s A (i+2)]
  rw [show (A.pairMode s i).φ =
    (A.soloMode s (i+1)).φ + (A.soloMode s (i+2)).φ from rfl]
  exact o.second b a.tuning.toBedrock (a.fly1 p _) (a.fly1 p _)

/-- The pair fields also have no poles: the quadratic forcing
    from singles is already regular at this scale. -/
theorem fly2 (p : Packet d) (i) : Flight p s (A.pairMode s i) 0 := by
  refine (a.feather2 p i).regular ?_
  intro m l F r o h b
  have k := o.first b a.tuning.toBedrock F
  rw [pair_u] at k
  have t := k.add ((a.accompany o b i).lower l)
  rw [add_zero, ← E2] at t
  exact (a.blind2 i).transverse o b t

theorem played (o : Orbit p s r) {Z} (hz : Z ∈ Zs d) (l : A.Launches s p r) :
    Plane.Played r.thread Z (r.screenTilt p.m.tilt) p.κ (r.slotSlope p.m)
      (A.wing1 s p r) (A.wing2 s p r) where
  sfair i := (a.fly1 p i).fair o hz
  pfair i := (a.fly2 p i).fair o hz
  sslope := l
  pslope i := (a.fly2 p i).slope_zero o (show (0:ℤ)+2 < 2*2 by decide)
  sTrial i := by rw [singles_eq]; exact (a.free p i).trial o hz
  pTrial i := by
    rw [singles_eq, pairs_eq]
    refine trial_all p.sound (fun h b => ?_) hz
    have k := (o.first b a.tuning.toBedrock (a.fly2 p i)).add (a.accompany o b i)
    rw [pair_u, ← E2] at k
    exact (a.blind2 i).transverse o b k

private theorem cubic (o : Orbit p s r) (b : Inside d h) :
    Sees p r h 0 (φ3 d s) A.stress
      (Plane.trio r.thread (fun i => (A.soloMode s i).plane p r 0)
        (fun i => (A.pairMode s i).plane p r 0) h) := by
  have e {i} : (A.soloMode s i).φ + (A.pairMode s i).φ = φ3 d s :=
    φ12 i
  have g : (A.soloMode s 0).φ + (A.soloMode s 1).φ + (A.soloMode s 2).φ = φ3 d s := by
    rw [add_assoc]
    exact e
  unfold stress Plane.trio
  refine Sees.add ?_ (Sees.sum (fun i => ?_))
  · have k := o.third b a.tuning.toBedrock (a.fly1 p 0) (a.fly1 p 1) (a.fly1 p 2)
    rw [solo_u, solo_u, solo_u, g] at k
    exact k
  · have k := o.second b a.tuning.toBedrock (a.fly1 p i) (a.fly2 p i)
    rw [solo_u, pair_u, e] at k
    exact k

end Aligned
end Suite

section
variable {U : Type} [AddCommGroup U] [Module K U] [Prices U] [Arcs U] [Cart U]

/-- Take the Laurent coefficient at −2 (the operator, defined even
on inputs where we don't have such an expansion). -/
def mix {X : Type} (S : Samples) (f : K → X → U) (x : X) :=
  peek S (-2) (fun j => f j x)

variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

theorem map_peek (S : Samples) (m) (f) (L : U →ₗ[K] V) :
    L (peek S m f) = peek S m (fun j => L (f j)) := by
  simp only [peek, map_smul, map_integralZ]

end

def Suite.color (A : Suite d) (p : Packet d) :=
  mix p.S (A.stress p)

/-! ### Reading off the screen -/

/-- Constant phase of the cubic cross-term at the launch point. -/
def fire (p : Packet d) (r : Ruling d) :=
  p.m.launchPhase 1 (d.booth.u r.q) r.n

theorem Orbit.fire [SpoolTheory] [RulingTheory] (o : Orbit p s r) :
    p.total s (r.x 0) = fire p r := by
  have w : p.W s (r.x 0) = 0 := by
    obtain ⟨Z, b⟩ := exists_inside p.sound
    rw [Packet.W, o.pen, ← o.leg]
    exact (o.line.lens b.mem b.pos p.m.tilt).zero
  rw [Packet.total, w, mul_zero, add_zero, Packet.launch, Packet.U,
    o.q (Zs.zero p.sound), o.y (Zs.zero p.sound)]
  rfl

namespace Sees

variable [ArcTheory] [Catalyst.Theory] [SpoolTheory] [Bell.WindowTheory] [RulingTheory]
variable {u : Part d} {v : Form}

omit [Catalyst.Theory] in
private theorem read (a : Sees p r h 0 (φ3 d s) u v)
    (o : Orbit p s r) (b : Inside d h) (i k) :
    PointShows p.S (-(wt i + wt k))
      (fun j => frame (r.J h) (u p j (r.x h)) i k)
      (h.sin ^ 2 • KC.wave (fire p r) • v i k) := by
  have e := (o.anchor b).read_weight (o.interior b) a i k
  rw [omega_eq, (o.point b.mem).z_eq, zero_sub] at e
  have t := (PointShows.const (KC.wave (fire p r))).smul e
  rw [zero_add, smul_comm] at t
  refine PointShows.congr t (fun j _ => ?_)
  beta_reduce
  rw [cue, smul_eq_mul, ← mul_assoc, ← KC.wave_add, φ3, o.fire,
    add_neg_cancel, KC.wave_zero, one_mul]

theorem panel_read (a : Sees p r h 0 (φ3 d s) u v)
    (o : Orbit p s r) (b : Inside d h) :
    (∀ i, i ≠ 0 → panel r (mix p.S (u p)) h 1 i = 0) ∧
    yy (panel r (mix p.S (u p)) h) =
      h.sin ^ 2 • KC.wave (fire p r) • yy v := by
  have e i k :
      panel r (mix p.S (u p)) h i k =
        peek p.S (-2) (fun j => frame (r.J h) (u p j (r.x h)) i k) := by
    let L : Form →ₗ[K] KC := ⟨⟨fun m => m i k, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    unfold panel
    rw [← castM_wash]
    exact map_peek p.S _ _ (L.comp ((frameL _).restrictScalars K))
  constructor
  · intro i hi
    rw [e]
    exact ((a.read o b 1 i).order.lower (by unfold wt; split_ifs <;> omega)).peek_eq
      (mem_univ ())
  · ext1 i k
    have c := a.read o b (yyIx i) (yyIx k)
    have t j : wt (yyIx j) = 1 := by fin_cases j <;> rfl
    rw [t, t] at c
    exact (e _ _).trans (c.peek_eq (mem_univ ()))

end Sees

namespace Suite.Aligned

variable [ArcTheory] [Catalyst.Theory] [SpoolTheory] [Bell.WindowTheory]
variable [ElemTheory] [RulingTheory] [Clef]
variable [WAction.Theory] [Cal.ZoomTheory]
variable [Plane.ZeroTheory]

/-- Gauge-adjusted cubic stress coefficient realizes the plane
stress screen (assuming the launch slope). -/
theorem screen {A : Suite d} (a : Aligned s A) (o : Orbit p s r)
    {Z} (hz : Z ∈ Zs d) (l : A.Launches s p r) :
    Screen d r Z p.m (A.color p) := by
  refine ⟨_, _, a.played o hz l, fun h hh => ?_⟩
  have b : Inside d h := ⟨p.sound, Zs.Icc p.sound hz ⟨hh.1.le, hh.2⟩, hh.1⟩
  rw [Plane.stress]
  rw [← Packet.κ, singles_eq, pairs_eq]
  exact (a.cubic o b).panel_read o b

end Suite.Aligned

/-! ## Launch slopes

At the wall we know jet data for the *sum* of the two legs before
the gauge adjustment. We need the individual slopes afterwards.

1. Gauge invariance of the screen TF part in the wall grade.
2. For the adjusted fields the grade has an affine amplitude; its
   derivative reads off the slope.
3. The sum jet conditions thus determine the TF slopes via an
   annihilator with root multiplicities 1 and 2. The slopes are TF
   by plane transport.
-/

namespace Launch

open AxK Filter

/-! ### Screen directions -/

def Sideways (θ : KV 4 → K) (x v : KV 4) : Prop :=
  HasDifZ atWall x v v ∧ difZ (θ ∘ atWall) x v = 0

/-- Screen column at height zero. -/
def column (r : Ruling d) (k : Fin 2) : KV 4 :=
  r.J 0 *ᵥ Pi.single (yyIx k) 1

/-- These are tangent to the wall and annihilate the principal phase
of *either* leg. -/
theorem sideways [Catalyst.Theory] [SpoolTheory] [ArcTheory] [RulingTheory]
    [Bell.WindowTheory] [Clef] (o : Orbit p s r) (i k t) :
    Sideways (p.A i t) (r.x 0) (column r k) := by
  let v : KV 4 := Pi.single (yyIx k) 1
  have v0 : v 0 = 0 := by fin_cases k <;> rfl
  have v1 : v 1 = 0 := by fin_cases k <;> rfl
  have c : HasDifZ r.chart (r.pt 0) v (column r k) :=
    show HasDifZ _ _ _ (r.J 0 *ᵥ v) from o.base.dif v ▸ o.base.holAt.hasDifZ v
  have Z := Zs.zero p.sound
  have hz := p.beltIce.fringe_z.holAt p.beltIce.cozy o.base.ice
  have hr := p.beltIce.fringe_dr.holAt p.beltIce.cozy o.base.ice
  have hu := (p.pitch.U s).holAt p.beltIce.cozy o.base.ice
  have D i := (HasDifZ.id (x := r.pt 0) (v := v)).apply i
  have e : difZ z (r.x 0) (column r k) = 0 := by
    have j := (c.comp hz).congr (g := fun w => w 1)
      (eventually_of_mem (disc_mem_nhdsZ wallFee) (fun _ h => (o.ok.near p.sound Z h).1))
    exact (j.difZ.symm.trans (D 1).difZ).trans v1
  have b : difZ (p.U s) (r.x 0) (column r k) = 0 := by
    have j := (c.comp hu).congr
      (eventually_of_mem (disc_mem_nhdsZ wallFee) (fun _ h => o.U_near Z h))
    have l := (HasDifZ.const (p.U s (r.x 0))).add ((D 0).sub (.const r.q))
    rw [v0, sub_zero, zero_add] at l
    exact j.difZ.symm.trans l.difZ
  have w : HasDifZ atWall (r.x 0) (column r k) (column r k) := by
    have j := HasDifZ.id.add (((hz.hasDifZ (column r k)).sub (.const 0)).smul (hr.hasDifZ _))
    rw [o.wall, e, sub_zero, zero_smul, zero_smul, add_zero, add_zero] at j
    exact j
  have j := w.comp ((wall_fixed o.wall).symm ▸ hu)
  rw [wall_fixed o.wall, b] at j
  refine ⟨w, ?_⟩
  have k := j.const_smul (lambda i)
  rw [smul_zero] at k
  refine (k.congr (eventually_of_mem (stage_near p o.base.ice) (fun _ h => ?_))).difZ
  beta_reduce
  rw [p.pitch.wall_U (p.wall_stage h) s t]
  rfl

variable {M : Mask d} {φ : Signal d K} {m : ℤ} {c : ℝ} {D : Drive d}
variable {θ : KV 4 → K} {v ξ : KV 4}

/-- The leading wall derivative in such a direction vanishes.
Pull X and the phase back to the zoom around a variable wall point.
The amplitude has order 4 jointly (not just pointwise), so we can
differentiate in the wall point; the phase symbol vanishes. -/
theorem tangent_zero [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]
    (b : Drives M φ m 2 c D)
    (t : Shows p.S p.ice.pad (-2) (φ p) θ)
    (hx : z x = 0) (hξ : ξ ∈ lensMesh.s) (k : Sideways θ x v) :
    PointShows p.S 2
      (fun j => amp (φ p) (fun j y => difZ (D.X p j) y v) j (zoom p.S x j ξ)) 0 := by
  let z j y := zoom p.S (atWall y) j ξ
  let dX j y := D.X p j (z j y)
  let ψ j y := φ p j (z j y)
  have map : p.yard.pad.Map (film p.ice.pad) (fun y => (atWall y, ξ)) :=
    ((Pad.Map.of_le (Mesh.pad_mono p.yard_le)).comp p.map_wall).pair (.const hξ)
  have f : Order p.S p.yard.pad 4 (amp ψ dX) :=
    (((b.x.sings p).order.on_film p.wideIce).comp map).of_point fun _ hy =>
      (b.x.tie.zoom b.tone p (wall_land hy)).point hξ
  have g : Shows p.S p.yard.pad (-2) ψ (θ ∘ atWall) :=
    (t.on_film p.wideIce).comp map
  have u := (f.shows.amp_diff p.wideYard.cozy g v).point (yard_wall hx)
  rw [k.2, KC.ofK_zero, mul_zero, zero_smul] at u
  refine u.congr fun j hj => ?_
  have a : HasDifZ (z j) x v v := by
    simpa only [add_zero] using! k.1.add (.const (p.S.a j ^ 2 • ξ))
  have atX : z j x = zoom p.S x j ξ := by unfold z; rw [wall_fixed hx]
  have hz : z j x ∈ stage d :=
    atX.symm ▸ p.wideIce.zoom_mem (ice_of_wall hx) hj hξ
  have e : difZ (dX j) x v = difZ (D.X p j) (z j x) v :=
    (a.comp (b.x.holAt b.tone hj hz)).difZ
  unfold amp; beta_reduce
  rw [e, ← atX]

/-! ### Expanding the gauge shift -/

private def advect (v : Note) (g : Field4) (x : KV 4) : Form :=
  Matrix.of fun i k => ∑ l, v l * Cal.D l (fun y => g y i k) x

private def jac (X : KV 4 → Note) (x : KV 4) : Form :=
  Matrix.of fun i k => Cal.D k (fun y => X y i) x

section
variable {X : KV 4 → Note} (g : Field4)

private theorem jac_dif [ArcTheory] (k : HolAt X x) (v : KV 4) :
    jac X x *ᵥ castV v = difZ X x v := by
  have e : ∑ i, v i • (Pi.single i 1 : KV 4) = v := by
    ext; simp [Pi.single_apply]
  have h := k.difZ_dir_sum Finset.univ (fun i => v i • (Pi.single i 1 : KV 4))
  rw [e] at h
  rw [h]
  funext i
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [k.difZ_dir_smul, Pi.smul_apply, Algebra.smul_def, mul_comm, ← k.difZ_apply]
  rfl

private theorem expand (a) (w : KC) :
    w • wLie .ric X a g x =
      (advect (w • X x) g x - (2 * (w • a x)) • g x) +
        w • ((jac X x)ᵀ * g x + g x * jac X x) := by
  ext1 i k
  simp only [Matrix.smul_apply, smul_eq_mul, wLie_eq, advect, jac, Matrix.of_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Pi.smul_apply, Finset.sum_add_distrib]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [mul_comm (g x i _) (Cal.D k _ _)]
  ring

def block (r : Ruling d) : Form →ₗ[KC] Sq 2 KC :=
  (⟨⟨yy, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Form →ₗ[KC] Sq 2 KC).comp (frameL (r.J 0))

theorem block_apply (r : Ruling d) (g : Form) (i k) :
    block r g i k = castV (column r i) ⬝ᵥ g *ᵥ castV (column r k) := by
  simp only [column, Matrix.mulVec_single_one]
  change frame (r.J 0) g _ _ = _
  rw [frame, Matrix.mul_assoc, Matrix.mul_apply]
  rfl

private theorem screen_jac [ArcTheory] (k : HolAt X x) (w : KC) (r : Ruling d) (i j) :
    block r (w • ((jac X x)ᵀ * g x + g x * jac X x)) i j =
      (w • difZ X x (column r i)) ⬝ᵥ g x *ᵥ castV (column r j) +
      castV (column r i) ⬝ᵥ g x *ᵥ (w • difZ X x (column r j)) := by
  rw [map_smul, Matrix.smul_apply, block_apply, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ _ (_ *ᵥ _), Matrix.vecMul_transpose, jac_dif k, jac_dif k,
    smul_add, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul]

end

/-! ### Trace projection -/

def tf (r : Ruling d) : Sq 2 KC →ₗ[KC] Sq 2 KC where
  toFun g := g - ((wash ((r.H 0)⁻¹) * g).trace / 2) • wash (r.H 0)
  map_add' _ _ := by rw [mul_add, Matrix.trace_add, add_div, add_smul, add_sub_add_comm]
  map_smul' _ _ := by
    rw [RingHom.id_apply, smul_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      mul_div_assoc, mul_smul]

/-- Trace-free part of a screen block. -/
def project (r : Ruling d) : Form →ₗ[KC] Sq 2 KC := (tf r).comp (block r)

theorem tf_fix {g} (e : (wash ((r.H 0)⁻¹) * g).trace = 0) :
    tf r g = g := by
  change g - _ = g
  rw [e, zero_div, zero_smul, sub_zero]

theorem trace_wash (a b : Sq 2 K) :
    (wash a * wash b).trace = algebraMap K KC ((a * b).trace) := by
  rw [Einstein.wash_mat, Einstein.wash_mat, ← Matrix.map_mul]
  unfold Matrix.trace
  rw [map_sum]
  rfl

theorem block_wash (r : Ruling d) (g : Sq 4 K) :
    block r (wash g) = wash (yy ((r.J 0)ᵀ * g * r.J 0)) := by
  change yy (frame _ _) = _
  rw [← castM_wash, frame_cast, castM_wash]
  rfl

theorem wash_scale {n} (a : K) (g : Sq n K) :
    wash (a • g) = algebraMap K KC a • wash g := by
  rw [Einstein.wash_mat, Einstein.wash_mat]
  ext1 i k
  exact map_mul (algebraMap K KC) a (g i k)

theorem project_sheet [SpoolTheory] [RulingTheory] (o : Orbit p s r) :
    project r (sheet d (r.x 0)) = 0 := by
  obtain ⟨_, b⟩ := exists_inside p.sound
  have d : 0 < (r.H 0).det :=
    (o.line.span b.mem b.pos).hdet 0 ⟨le_rfl, b.pos.le⟩
  have t : tf r (wash (r.H 0)) = 0 := by
    change wash (r.H 0) - _ = _
    rw [trace_wash, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d.ne'), Matrix.trace_one]
    norm_num
  change tf r (block r (wash _)) = _
  rw [block_wash, ← Ruling.g, o.base.yy, wash_scale, map_smul, t, smul_zero]

private theorem jac_zero [ArcTheory]
    {S : Samples} {y : K → KV 4} {w : K → KC} {X : K → KV 4 → Note}
    (a : ∀ j ∈ S.set, HolAt (X j) (y j))
    (k : ∀ i, PointShows S 2 (fun j => w j • difZ (X j) (y j) (column r i)) 0)
    {g : Field4} {g₀} (b : PointShows S 0 (fun j => g (y j)) g₀) :
    PointShows S 2 (fun j =>
      project r (w j • ((jac (X j) (y j))ᵀ * g (y j) + g (y j) * jac (X j) (y j)))) 0 := by
  suffices h : PointShows S 2 (fun j =>
      block r (w j • ((jac (X j) (y j))ᵀ * g (y j) + g (y j) * jac (X j) (y j)))) 0 from
    (h.linear ((tf r).restrictScalars K)).congr_right (fun _ _ => map_zero _)
  refine Shows.matrix fun i l => ?_
  have c u := PointShows.const (S := S) (castV (column r u))
  have j := ((k i).dot (b.mulVec (c l))).add ((c i).dot (b.mulVec (k l)))
  refine j.congr (fun _ hj _ _ => (screen_jac g (a _ hj) _ r i l).symm) (fun _ _ => ?_)
  rw [zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero, add_zero, Matrix.zero_apply]

variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]
variable [RulingTheory] [Bell.WindowTheory] [Clef]

/-- Screen TF invariance: once projected, a single-field gauge
shift does not contribute in grade two. Its metric-derivative term
is higher order; the conformal term projects away. For derivatives
of X on the screen use `tangent_zero`. -/
theorem shift_zero (o : Orbit p s r) {t i}
    (b : Drives M (φ1 d t i) m 2 c D)
    (hξ : ξ ∈ lensMesh.s) :
    PointShows p.S 2 (fun j => project r
      (amp (p.legPhase i t) (D.shift p) j (zoom p.S (r.x 0) j ξ))) 0 := by
  let g := sheet d
  let y j := zoom p.S (r.x 0) j ξ
  let w j := KC.wave (-p.legPhase i t j (y j))
  have wy : PointShows p.S 4 (fun j => w j • D.X p j (y j))
      (peek p.S 4 (fun j => w j • D.X p j (y j))) :=
    ((b.x.tie.zoom b.tone p o.wall).point hξ).shows
  have v : PointShows p.S 2 (fun j => advect (w j • D.X p j (y j)) g (y j)) 0 := by
    apply PointOrder.lower (m := 4) _ (by decide)
    refine Order.matrix fun k l => ?_
    simp only [advect, Matrix.of_apply]
    refine Order.sum fun j _ => ?_
    have dg := ((Shows.fixed (S := p.S)
      ((p.fringe_sheet.entry k l).diff p.wideIce.cozy (price_axis j))).on_lens
        p.wideIce o.base.ice).point hξ
    exact ((wy.apply j).mul dg).order
  have q : PointShows p.S 2 (fun j => w j • D.a p j (y j))
      (peek p.S 2 (fun j => w j • D.a p j (y j))) :=
    ((b.a.tie.zoom b.tone p o.wall).point hξ).shows
  have gy : PointShows p.S 0 (fun j => g (y j)) (sheet d (r.x 0)) :=
    ((Shows.fixed p.fringe_sheet).on_lens p.wideIce o.base.ice).point hξ
  have zero k := tangent_zero b (p.leg_tempo i t).shows o.wall hξ (sideways o i k t)
  have dx := jac_zero (y := y) (w := w) (X := D.X p) (r := r)
    (fun _ hj => b.x.holAt b.tone hj (p.wideIce.zoom_mem o.base.ice hj hξ))
    zero gy
  have j := ((v.sub (((PointShows.const 2).mul q).smul gy)).linear
    ((project r).restrictScalars K)).add dx
  refine j.congr (fun j _ _ _ => ?_) (fun _ _ => ?_)
  · rw [LinearMap.restrictScalars_apply, ← map_add, ← expand]
    rfl
  · rw [LinearMap.restrictScalars_apply, map_sub, map_smul, project_sheet o, smul_zero,
      map_zero, sub_zero, add_zero]

end Launch

/-! ### Jets of affine-amplitude waves -/

namespace Launch

/-- Parameters of an affine-amplitude wave. -/
structure Tail where
  μ : KV 4 →ₗ[K] K
  A : Sq 2 KC
  B : KV 4 →ₗ[K] Sq 2 KC

namespace Tail

variable (t : Tail) (v : KV 4)

def run (ξ) := KC.wave (t.μ ξ) • (t.A + t.B ξ)
def rate := KC.I * (2 * K.pi) * t.μ v
def jet (k : ℕ) := iterZ k t.run 0 (fun _ => v)

def step : Tail :=
  ⟨t.μ, t.rate v • t.A + t.B v, t.rate v • t.B⟩

theorem at_zero : t.run 0 = t.A := by
  rw [run, map_zero, map_zero, KC.wave_zero, add_zero, one_smul]

variable [ElemTheory]

theorem diff (ξ) : difZ t.run ξ v = (t.step v).run ξ := by
  have a := HasDifZ.id (x := ξ) (v := v)
  have h := ((a.linear t.μ).wave.smul' ((HasDifZ.const t.A).add (a.linear t.B))).difZ
  change difZ t.run ξ v = _ at h
  rw [h, zero_add, run]
  change _ = KC.wave (t.μ ξ) • (t.rate v • t.A + t.B v + t.rate v • t.B ξ)
  rw [add_right_comm, ← smul_add, smul_add _ (_ • _), smul_smul, rate]
  simp only [mul_assoc]

theorem jet_step (k) : t.jet v (k+1) = (t.step v).jet v k := by
  suffices ∀ ξ, iterZ (k+1) t.run ξ (fun _ => v) =
      iterZ k (t.step v).run ξ (fun _ => v) from this 0
  induction k with
  | zero => intro; simp only [iterZ_succ, iterZ_zero, t.diff]
  | succ k ih =>
    intro
    rw [iterZ_succ]
    simp only [ih]
    exact (iterZ_succ k _ _ (fun _ => v)).symm

private abbrev Space := ℕ → Sq 2 KC

/-- Apply D−c at the level of a sequence of jets. -/
private def δ (c : KC) : Space →+ Space where
  toFun f k := f (k+1) - c • f k
  map_zero' := by ext1; simp
  map_add' f g := by ext1; simp only [Pi.add_apply, smul_add, add_sub_add_comm]

private theorem lower : δ (t.rate v) (t.jet v) = fun k => t.rate v ^ k • t.B v := by
  ext1 k
  change t.jet v (k+1) - t.rate v • t.jet v k = _
  induction k generalizing t with
  | zero =>
    rw [jet_step, jet, jet, iterZ_zero, iterZ_zero, at_zero, at_zero, pow_zero, one_smul]
    exact add_sub_cancel_left _ _
  | succ k ih =>
    rw [jet_step, t.jet_step, pow_succ, mul_smul]
    exact ih (t.step v)

omit [ElemTheory] in
private theorem commute (a b) (f) : δ a (δ b f) = δ b (δ a f) := by
  ext1 k
  change f (k+2) - b • _ - a • (_ - b • f k) = f (k+2) - a • _ - b • (_ - a • f k)
  rw [smul_sub, smul_sub, smul_comm a b]
  abel

omit [ElemTheory] in
private theorem eigen (a b) (M : Sq 2 KC) :
    δ a (fun k => b ^ k • M) = fun k => b ^ k • (b-a) • M := by
  ext1 k
  change b ^ (k+1) • M - a • b ^ k • M = _
  rw [pow_succ, mul_smul, smul_comm a, sub_smul, smul_sub]

/-- Recover the linear part using (D−b)²(D−a) on the sum. -/
theorem isolate (u : Tail) (e : ∀ k < 3, t.jet v k + u.jet v k = 0) :
    t.jet v 3 + u.jet v 3 = (t.rate v - u.rate v)^2 • t.B v := by
  let a := t.rate v
  let b := u.rate v
  have h : δ b (δ b (δ a (t.jet v + u.jet v))) 0 = t.jet v 3 + u.jet v 3 := by
    simp only [δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
      e 2 (by decide), e 1 (by decide), e 0 (by decide), smul_zero, sub_zero]
  have k : δ b (δ b (δ a (u.jet v))) = 0 := by
    rw [commute b a, commute b a]
    change δ a (δ (u.rate v) (δ (u.rate v) _)) = _
    rw [lower, eigen, sub_self]
    simp only [zero_smul, smul_zero]
    exact map_zero _
  rw [← h, map_add, map_add, map_add, k, add_zero]
  unfold a b
  rw [lower, eigen, eigen]
  beta_reduce
  rw [pow_zero, one_smul, sq, mul_smul]

end Tail
end Launch

section
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A] [ArcTheory]
variable {S : Samples} {m : ℤ} {φ : K → KV 4 → K}
variable {f : K → KV 4 → A} {g : KV 4 → A}

/-- Read physical jets from a wall zoom. -/
theorem Shows.wall_jet (h : Shows S lensMesh.pad m (rebase S x φ f) g)
    (k : ℕ) (v : Fin k → KV 4) :
    PointShows S (m - 2*k) (fun j => KC.wave (-φ j x) • iterZ k (f j) x v)
      (iterZ k g 0 v) := by
  suffices h : Shows S lensMesh.pad (m-2*k)
      (rebase S x φ (fun j y => iterZ k (f j) y v))
      (fun ξ => iterZ k g ξ v) by
    refine (h.point lens_zero).congr (fun _ _ => ?_)
    simp only [rebase, zoom_zero]
  induction k with
  | zero => simpa only [iterZ_zero, Nat.cast_zero, mul_zero, sub_zero]
  | succ k ih =>
    rw [show m - 2*↑(k+1) = m - 2*k - 2 by omega]
    simp only [iterZ_succ]
    exact (ih _).rebase_diff_lower (v 0)

end

namespace Launch

open Filter

/-- At the wall zoom, the projected leading term in grade 2 is t. -/
def Image (S : Samples) (r : Ruling d) (x : KV 4) (φ) (f : K → Field4) (t : Tail) :=
  ∃ g, Shows S lensMesh.pad 2 (rebase S x φ f) g ∧
    t.run =ᶠ[nhdsZ 0] fun ξ => project r (g ξ)

def Jet (S : Samples) (x v : KV 4) (φ : K → KV 4 → K) (f : K → Field4) (h : Form) :=
  ∀ k : ℕ, k ≤ 3 →
    PointShows S (2 - 2*k)
      (fun j => KC.wave (-φ j x) • iterZ k (f j) x (fun _ => v))
      (if k = 3 then h else 0)

theorem isolate [ElemTheory] [ArcTheory] [Catalyst.Theory] {S x v φ f g h t u}
    (a : Image S r x φ f t) (b : Image S r x φ g u)
    (e : Jet S x v φ (f+g) h) :
    project r h = (t.rate v - u.rate v)^2 • t.B v := by
  obtain ⟨F, f₁, f₂⟩ := a
  obtain ⟨G, g₁, g₂⟩ := b
  have hf := f₁.holAt lensCozy lens_zero
  have hg := g₁.holAt lensCozy lens_zero
  have s : Shows S lensMesh.pad 2 (rebase S x φ (f+g)) (fun ξ => F ξ + G ξ) :=
    (f₁.add g₁).congr_left (fun _ _ _ _ => (smul_add ..).symm)
  have add k (l : k ≤ 3) : t.jet v k + u.jet v k = project r (if k = 3 then h else 0) := by
    rw [(e k l).eq (s.wall_jet k _) (fun _ _ => rfl), hf.iterZ_add hg, map_add]
    rw [Tail.jet, Tail.jet, iterZ_congr f₂, iterZ_congr g₂]
    let L := (project r).restrictScalars K
    exact congrArg₂ (· + ·) (hf.iterZ_linear L ..) (hg.iterZ_linear L ..)
  exact (add _ le_rfl).symm.trans (t.isolate v u (fun k l => by
    rw [add k l.le, ite_eq_right l.ne, map_zero]))

/-! ### Identifying one tail -/

variable [ArcTheory] [Catalyst.Theory] [SpoolTheory] [Bell.WindowTheory]
variable [ElemTheory] [RulingTheory]

/-- Because the field is actually regular, its leading wall grade
amplitude is affine. The linear part is just the derivative of
the ordinary leading term. -/
theorem affine {f : Mode d} (F : Flight p s f 0) (e : f.n = 1)
    (hx : z x = 0) :
    ∃ (a : Form) (L : KV 4 →ₗ[K] Form),
      (∀ v, L v = difZ (f.lead p 0) x v) ∧
      ∀ ξ ∈ lensMesh.s, PointShows p.S 2
        (fun j => f.amplitude p j (zoom p.S x j ξ)) (a + L ξ) := by
  have w := wide_land p.sound
  have h := F.ordinary.holAt w.cozy (wall_land' hx)
  have k := (F.high_wall hx).shows.point lens_zero
  rw [e] at k
  simp only [zoom_zero] at k
  refine ⟨peek p.S 2 (fun j => f.amplitude p j x),
    ⟨⟨_, h.difZ_dir_add⟩, h.difZ_dir_smul⟩, fun _ => rfl, fun ξ hξ => ?_⟩
  have u := (F.ordinary.lens_sub w (wall_land' hx)).point hξ
  exact (k.add u).congr_left fun _ _ _ _ => add_sub_cancel _ _

variable [Clef]

/-- The projected tail for a pre-gauge field, computed from post-gauge
data. Use either leg; keep a single frame and a single base-point phase. -/
theorem one (o : Orbit p s r) {t : Bool} {A B : Suite d} (a : A.Good t)
    (e : Suite.Adjusts t A B) (i) (F : Flight p t (B.soloMode t i) 0) :
    ∃ u : Tail,
      Image p.S r (r.x 0) (p.legPhase i s) (A.u i p) u ∧
      (∀ v, u.μ v = difZ (p.A i t) (r.x 0) v) ∧
      ∀ v, u.B v = project r (difZ ((B.soloMode t i).lead p 0) (r.x 0) v) := by
  obtain ⟨c, L, dL, k⟩ := affine F rfl o.wall
  change ∀ ξ ∈ lensMesh.s, PointShows p.S 2
    (fun j => amp (p.legPhase i t) (B.u i p) j (zoom p.S (r.x 0) j ξ)) (c + L ξ) at k
  have θ := p.leg_tempo i t
  have hx := o.base.ice
  have h := θ.shows.holAt p.wideIce.cozy hx
  let μ : KV 4 →ₗ[K] K := ⟨⟨_, h.difZ_dir_add⟩, h.difZ_dir_smul⟩
  let P := (project r).restrictScalars K
  refine ⟨⟨μ, P c, P.comp L⟩, ?_, fun _ => rfl, fun v => by rw [← dL]; rfl⟩
  obtain ⟨g, G⟩ : ∃ g, Shows p.S lensMesh.pad 2
      (fun j ξ => amp (p.legPhase i t) (A.u i p) j (zoom p.S (r.x 0) j ξ)) g :=
    ⟨_, ((a.first i).rings.tie.zoom F.tone p o.wall).shows⟩
  refine ⟨_, (G.rebased p.wideIce hx θ).congr_left (fun j hj _ _ => ?_), ?_⟩
  · rw [rebase, rebase, p.pitch.wall_leg hj o.wall i t s]
  obtain ⟨D, b, q⟩ := e.drive i
  refine eventually_of_mem (show lensMesh.s ∈ nhdsZ 0 from disc_mem_nhdsZ _) fun ξ hξ => ?_
  have d := ((G.point hξ).linear P).add (shift_zero o b hξ)
  have m := (k ξ hξ).linear P
  have l : P (c + L ξ) = P (g ξ) + 0 := by
    refine PointShows.eq m d fun j hj => ?_
    beta_reduce
    unfold amp
    rw [q hj (p.wideIce.zoom_mem hx hj hξ)]
    simp only [Pi.add_apply, smul_add, map_add]
    rfl
  rw [map_add, add_zero] at l
  change KC.wave (μ ξ) • (P c + P (L ξ)) = project r (KC.wave (μ ξ) • g ξ)
  rw [l, map_smul]
  rfl

end Launch

/-! ### The single slope -/

open AxK Launch

structure Chosen (p : Packet d) (s : Bool) (r : Ruling d) : Prop extends Orbit p s r where
  chord : r.chord = p.m.chord

/-- Target leading rebased third derivative of a single-field
leg sum before gauge adjustment. -/
def shock (p : Packet d) (r : Ruling d) (i : Fin 3) : Form :=
  (6 : KC) • wash ((2 * K.pi * lambda i)^3 •
    Silk.symbol d.seed.drum (r.x 0) (r.dq 0) (d.booth.silk p.m i (r.x 0)))

/-- Squared difference of the complex normal phase rates. -/
def factor (r : Ruling d) (i) :=
  -(2 * K.pi * lambda i * r.gap) ^ 2

namespace Chosen

variable (o : Chosen p s r)
include o

theorem flip : Chosen p (!s) r.flip := ⟨o.toOrbit.flip, o.chord⟩

variable [RulingTheory]

theorem window : d.booth.Opal p.m.chord (3/4) (p.pen.q s (r.x 0)) := by
  rw [o.q (Zs.zero p.sound), ← o.chord]
  exact o.ok.window

private theorem block_shock (i) :
    block r (shock p r i) = algebraMap K KC (factor r i) • wash (r.slotSlope p.m i) := by
  have h : factor r i * r.scale i = 6 * (2 * K.pi * lambda i)^3 := by
    have g := o.line.gap.ne_zero
    unfold factor Ruling.scale
    field_simp
  rw [shock, wash_scale, map_smul, map_smul, block_wash, Ruling.slotSlope, Ruling.slope, wash_scale,
    smul_smul, smul_smul, ← map_mul, h, map_mul, map_ofNat]

theorem project_shock (i) :
    project r (shock p r i) = algebraMap K KC (factor r i) • wash (r.slotSlope p.m i) := by
  rw [project, LinearMap.comp_apply, o.block_shock, map_smul, tf_fix]
  rw [trace_wash, Ruling.slotSlope, o.line.trace, map_zero]

variable [Catalyst.Theory]

theorem factor_ne (i) : factor r i ≠ 0 :=
  neg_ne_zero.mpr <| pow_ne_zero _ <| mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero K.pi_pos.ne')
      (Catalyst.Theory.triad.lambda_price i).ne_zero) o.line.gap.ne_zero

variable [ArcTheory] [SpoolTheory] [Clef]

theorem dA (i v) :
    difZ (p.A i s) (r.x 0) v = lambda i * (v ⬝ᵥ r.dq 0) := by
  rw [p.dA i s o.base.ice o.window, dotProduct_comm, o.pen, ← o.leg]
  rfl

theorem gap {t u : Tail} {i}
    (a : ∀ v, t.μ v = difZ (p.A i s) (r.x 0) v)
    (b : ∀ v, u.μ v = difZ (p.A i (!s)) (r.x 0) v) :
    (t.rate (-dr (r.x 0)) - u.rate (-dr (r.x 0))) ^ 2 = algebraMap K KC (factor r i) := by
  have b' v : u.μ v = lambda i * (v ⬝ᵥ r.flip.dq 0) := by
    rw [b, o.line.flip, o.flip.dA]
  rw [Tail.rate, Tail.rate, a, o.dA, b', ← mul_sub, ← KC.ofK_sub, ← mul_sub, ← dotProduct_sub,
    ← Ruling.gap]
  rw [mul_assoc, mul_pow, KC.I_sq, neg_one_mul, factor, map_neg, map_pow,
    mul_assoc (2 * K.pi), map_mul, map_mul, map_ofNat]
  rfl

end Chosen

def Cued (A : Bool → Suite d) :=
  ∀ (p : Packet d) (s : Bool) (r : Ruling d), Chosen p s r → ∀ i,
    Jet p.S (r.x 0) (-dr (r.x 0)) (p.legPhase i s)
      ((A s).u i p + (A (!s)).u i p) (shock p r i)

variable [ArcTheory] [Catalyst.Theory] [SpoolTheory] [Bell.WindowTheory]
variable [ElemTheory] [RulingTheory] [Clef]
variable [WAction.Theory] [Cal.ZoomTheory]
variable [Plane.ZeroTheory]

theorem Suite.Aligned.projected {B : Suite d} (b : Aligned s B)
    (o : Orbit p s r) (i) :
    project r (difZ ((B.soloMode s i).lead p 0) (r.x 0) (-dr (r.x 0))) =
      Plane.slopeAt (B.wing1 s p r i) := by
  have f := b.fly1 p i
  have e := f.trace (b.free p i) o
  change tf r (yy (frame (r.J 0) _)) = _
  rw [← f.slope o, tf_fix e]

/-- Individual single-field launch slopes from the sum data.
The `Cued` hypothesis will follow from the incoming jets determined
by the wall stress. -/
theorem Cued.launches {A B : Bool → Suite d} (h : Cued A)
    (a : ∀ s, (A s).Good s) (b : ∀ s, (B s).Aligned s)
    (e : ∀ s, Suite.Adjusts s (A s) (B s)) (o : Chosen p s r) :
    (B s).Launches s p r := by
  intro i
  obtain ⟨t, ti, tμ, l⟩ := one o.toOrbit (a s) (e s) i ((b s).fly1 p i)
  obtain ⟨u, ui, uμ, _⟩ := one o.toOrbit (a (!s)) (e _) i ((b _).fly1 p i)
  have k := isolate ti ui (h p s r o i)
  rw [o.project_shock, o.gap tμ uμ, l, (b s).projected o.toOrbit] at k
  exact smul_right_injective _ ((map_ne_zero _).mpr (o.factor_ne i)) k.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
