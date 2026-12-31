module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer.Retail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Symmetries, projections and heating

Variation of the engine's matching law (ADS axial solve).
Under rotation and conjugation, including possible translations,
match the solutions as the input varies. At any affine base/directions
satisfying a match these comparison laws can be read coefficient by
coefficient: comparison on a small germ of knob settings suffices.

Used here at unit scale, without localization, for moving and conjugate
inputs to the kiln. The base and the directions have identical
transformation rules. This includes anti-linear matches:
we adjust knobs in `K`, so the match extends to whole families
and we read mixed derivatives of the comparison. Further, by
finite stencils and approximation, we also take a broad-weather
rule for the zero-order optical output and extend that to mixed
orders.

`Broad.thermal`: this completes the `Thermal` proof given checks
on the hearth, symmetries, geometry, broad weather and projection.

Second half: heating across valid calendars.

On the era rig, towards `Broad` and thus `Thermal`.
The axial wax (broad widths of the sight) is addressed separately.
Here we focus on the metric oscillator projection (`Buzzer`)
and installing the `Frame`, linking the sky jet calculus
with the rig and legacy oracle across all valid calendars.

Continued below: Some weights on the linear scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc
open Butterfly Rotate Place Aurora
open scoped Matrix ComplexConjugate

variable [Zoom] {ι σ : Type} [Finite ι] [Finite σ]

/-! ## Match at response level -/

/-- Base and directions verified at a hearth. -/
structure Sequence (H : Hearth ι) (f : Furnace ι) (l : Load)
    (k : Fuel ι) (v : σ → Fuel ι) : Prop where
  lit : H.Lit f l
  paid : H.Paid f l k
  wild (i) : H.Wild (v i)

namespace Sequence

variable {H H' : Hearth ι} {f : Furnace ι} {l : Load}
variable {k k' : Fuel ι} {v v' : σ → Fuel ι}
variable [Axis.Theory] (h : Sequence H f l k v)
include h

theorem eventually_paid :
    ∀ᶠ z in nhdsZ 0, H.Paid f l (affine k v z) := by
  obtain ⟨p, hp⟩ := (h.lit.scale_all h.wild).exists
  exact (Filter.eventually_mem_set.mpr (disc_mem_nhdsZ p)).mono (fun _ => h.lit.paid_disc h.paid hp)

theorem symm [BoilerTheory] (S) (a z) :
    ((f.response l k v S).F a z).IsSymm := by
  have he {u} (hu : H.Paid f l u) : ((f.solve l u).F a z).IsSymm := by
    rw [Furnace.solve_F]
    exact h.lit.valid.symm ((h.lit.ticket hu).ready a z.1) z.2
  ext1 i j
  let g (u) := (f.solve l u).F a z
  change variation (fun u => g u j i) k v S = variation (fun u => g u i j) k v S
  rw [variation_eq_mixed, variation_eq_mixed]
  exact mixed_congr (h.eventually_paid.mono fun _ hp => (he hp).apply i j) _

variable [ArcTheory] [ButterflyTheory]

/-- Variation transforms like the reading itself. -/
theorem scalar {r r' : Fuel ι → KC} (L : Module.End K KC)
    (hr : Spark H f l r)
    (he : ∀ᶠ z in nhdsZ 0, r' (affine k' v' z) = L (r (affine k v z))) (S) :
    variation r' k' v' S = L (variation r k v S) := by
  rw [variation_eq_mixed, variation_eq_mixed,
    ← mixed_linear (hr.holAt h.lit h.paid h.wild)]
  exact mixed_congr he S

theorem matrix {r r' : Fuel ι → KM} {A A' : KM} {S}
    (φ : Rotate.Map)
    (ha : ∀ i j, A i j = variation (fun u => r u i j) k v S)
    (ha' : ∀ i j, A' i j = variation (fun u => r' u i j) k' v' S)
    (hr : ∀ i j, Spark H f l (fun u => r u i j))
    (he : ∀ᶠ z in nhdsZ 0, r' (affine k' v' z) = φ.mat (r (affine k v z))) :
    A' = φ.mat A := by
  have hm : HolAt (fun z => r (affine k v z)) 0 := by
    obtain ⟨p, hp⟩ := (h.lit.scale_all h.wild).exists
    exact ⟨p, fun _ hx hd i j => (hr i j).hol_disc h.lit h.paid hp hx hd⟩
  have e : A = mixed S (fun z => r (affine k v z)) := by
    ext1 i j
    rw [ha, variation_eq_mixed]
    exact mixed_linear hm (Matrix.entryLinearMap K KC i j) S
  rw [e]
  ext1 i j
  rw [ha', variation_eq_mixed]
  refine Eq.trans ?_ (mixed_linear hm
    ((Matrix.entryLinearMap K KC i j).comp φ.mat.toLinearMap) S)
  exact mixed_congr (he.mono fun _ e => congrArg (fun M : KM => M i j) e) S

theorem phase {r r' : Fuel ι → KC} (φ : Rotate.Map) (d : K)
    (hr : Spark H f l r)
    (he : ∀ᶠ z in nhdsZ 0, r' (affine k' v' z) = d • φ.scalar (r (affine k v z))) (S) :
    variation r' k' v' S = d • φ.scalar (variation r k v S) :=
  h.scalar (d • φ.scalar.toLinearMap) hr he S

omit [ArcTheory] [ButterflyTheory] [Axis.Theory] h in
private theorem spark_eff (g : Fuel ι → Air → MF) (i j)
    (hg : Plume H f l Set.univ (fun k (z : Site ι) => g k z.1 z.2.2 i j)) (a x) :
    Spark H f l (fun k => g k a x i j) :=
  hg.spark (Set.mem_univ (a,0,x))

/-- Transport the output match on small perturbations to a full
match for every squarefree variation. -/
theorem transport (h' : Sequence H' f l k' v') {a a' φ U Y c t}
    (hy : Y ⊆ f.oracle.Ω)
    (hm : ∀ᶠ z in nhdsZ 0, (f.solve l (affine k v z)).Match
      (f.solve l (affine k' v' z)) a a' φ U Y c t)
    (S) :
    (f.response l k v S).Match (f.response l k' v' S) a a' φ U Y c t where
  y {θ θ'} hs {x} hx :=
    h.matrix (k' := k') (v' := v') (S := S)
      (r := fun u => (f.solve l u).y a (θ,x))
      (r' := fun u => (f.solve l u).y a' (θ',φ.iso.pos x))
      φ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i j => (h.lit.plume_y i j).spark (Set.mem_univ (a,θ,x)))
      (hm.mono fun _ m => m.y hs hx)
  F {θ θ'} hs {x} hx :=
    h.matrix (k' := k') (v' := v') (S := S)
      (r := fun u => (f.solve l u).F a (θ,x))
      (r' := fun u => (f.solve l u).F a' (θ',φ.iso.pos x))
      φ (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i j => (h.lit.plume_F i j).spark (Set.mem_univ (a,θ,x)))
      (hm.mono fun _ m => m.F hs hx)
  eff {x} hx := h.matrix (k' := k') (v' := v') (S := S)
    (r := fun u => (f.solve l u).eff a x)
    (r' := fun u => (f.solve l u).eff a' (φ.iso.pos x))
    φ ((h.lit.burn h.paid h.wild S).eff a x)
    ((h'.lit.burn h'.paid h'.wild S).eff a' (φ.iso.pos x))
    (fun i j => spark_eff (fun k => (f.solve l k).eff) i j (h.lit.plume_eff i j) a x)
    (hm.mono fun _ m => m.eff hx)
  H {θ θ'} hs {x} hx :=
    h.phase (k' := k') (v' := v')
      (r := fun u => (f.solve l u).H a (θ,x))
      (r' := fun u => (f.solve l u).H a' (θ',φ.lift c x))
      φ (c^2)
      ((h.lit.plume_H).spark (x := (a,θ,x)) (hy hx))
      (hm.mono fun _ m => m.H hs hx) S
  J {x} hx :=
    h.phase (k' := k') (v' := v')
      (r := fun u => (f.solve l u).J a x)
      (r' := fun u => (f.solve l u).J a' (φ.lift c x))
      φ (c^2)
      ((h.lit.plume_J).spark (x := (a,0,x)) (hy hx))
      (hm.mono fun _ m => m.J hx) S
  G ℓ {θ θ'} hs {x} hx :=
    h.phase (k' := k') (v' := v')
      (r := fun u => (f.solve l u).G ℓ a (θ,x))
      (r' := fun u => (f.solve l u).G ℓ a' (θ',φ.lift c x))
      φ (c^1)
      ((h.lit.plume_G ℓ).spark (x := (a,θ,x)) (hy hx))
      (hm.mono fun _ m => m.G ℓ hs hx) S
  V ℓ {x} hx :=
    h.phase (k' := k') (v' := v')
      (r := fun u => (f.solve l u).V ℓ a x)
      (r' := fun u => (f.solve l u).V ℓ a' (φ.lift c x))
      φ (c^2)
      ((h.lit.plume_V ℓ).spark (x := (a,0,x)) (hy hx))
      (hm.mono fun _ m => m.V ℓ hx) S

end Sequence

/-! ## Input matching -/

omit [Finite ι] in
private theorem shift_refl (θ : Clock ι) : Shift 0 θ θ :=
  (add_zero θ).symm

omit [Finite ι] in
private theorem refl_shift {θ θ' : Clock ι} (e : Shift 0 θ θ') : θ = θ' :=
  (e.trans (add_zero _)).symm

/-- Pair of engine fuels related by a global symmetry.
Here we only need the unshifted case. -/
structure Pairing (φ : Rotate.Map) (a a' : Air) (k k' : Fuel ι) : Prop where
  met : FieldMatch φ Set.univ (k.1 a) (k'.1 a')
  seed : ProfileMatch φ Set.univ (Shift 0) (k.2 a) (k'.2 a')

variable {φ : Rotate.Map} {a a' : Air}

omit [Finite ι] in
theorem Pairing.roll {k k' : Fuel ι} {v v' : σ → Fuel ι}
    (hk : Pairing φ a a' k k') (hv : ∀ i, Pairing φ a a' (v i) (v' i)) (z) :
    Pairing φ a a' (affine k v z) (affine k' v' z) := by
  let := Fintype.ofFinite σ
  rw [affine_eq, affine_eq]
  constructor
  · intro x hx
    simp [Finset.sum_apply, Prod.fst_sum, hk.met hx, fun i => (hv i).met hx]
  · intro θ θ' e x hx
    simp [Finset.sum_apply, Prod.snd_sum, hk.seed e hx, fun i => (hv i).seed e hx]

private theorem move_opt {r Y d} {J J' : OH}
    (he : PhaseMatch ⟨r,false⟩ Y 1 d J J') (z) (hz : z ∈ Y) :
    J' (r.pos z.1, r.m *ᵥ z.2) = J z := by
  simpa [Map.lift, Map.scalar_apply] using he hz

private def conjugation : Module.End K KC where
  toFun := conj
  map_add' := map_add _
  map_smul' := by
    intro c x
    simp [KC.smul_def]

private theorem twin_opt {Y d} {J J' : OH}
    (he : PhaseMatch .real Y 1 d J J') (z) (hz : z ∈ Y) :
    conj (J z) = J' z := by
  simpa using (he hz).symm

variable [Request] [Design] [Forecast] [Size] {b : Book}

section

variable {u u' : Packet b.page} (hu : ProfileMatch φ Set.univ Eq (u a) (u' a'))
include hu

theorem pairing_split : Pairing φ a a' u.split u'.split := by
  have hg : FieldMatch φ Set.univ (Clock.mean (u a)) (Clock.mean (u' a')) := by
    intro x hx
    unfold Clock.mean
    refine Eq.trans ?_ (map_integralZ _ _ φ.mat.toLinearMap).symm
    exact integralZ_congr fun _ _ => hu rfl hx
  refine ⟨hg, ?_⟩
  intro θ θ' e x hx
  change _ - Clock.mean (u' a') _ = φ.mat (_ - Clock.mean (u a) x)
  rw [hu (refl_shift e) hx, hg hx, map_sub]

theorem pairing_spill {g} (hg : FieldMatch φ Set.univ (g a) (g a')) :
    Pairing φ a a' (u.spill g) (u'.spill g) := by
  refine ⟨?_, (pairing_split hu).seed⟩
  intro x hx
  change g a' _ + u'.split.1 a' _ = φ.mat (_ + _)
  rw [hg hx, (pairing_split hu).met hx, map_add]

end

/-! ## Application to the kiln -/

variable [Socket] {o : Office b}

/-- Firing with symmetry checks. -/
structure Rotation (o : Office b) (s : Show o.toJar) (τ : Season) (t : Ret) :
    Prop extends Firing o (o.house s τ) t where
  tour : o.Tour
  venue_flows : b.Flowing o.oracle.venue
  venue_real (a : Air) : FieldMatch .real Set.univ (o.oracle.venue a) (o.oracle.venue a)
  sound : o.rig.Sound
  place : o.rig.Place .bare (o.house s τ).ether (o.house s τ).space t

omit [Socket] in section

theorem companion_match {p q : Packet b.page} (he : companion p = q) (a) :
    ProfileMatch .real Set.univ Eq (p a) (q a) := by
  subst q
  rintro θ _ rfl x _
  rw [Map.iso_real, Iso.pos_ident, Map.mat_real]
  rfl

theorem companion_of_match {p q : Packet b.page}
    (he : ∀ a, ProfileMatch .real Set.univ (Shift 0) (p a) (q a)) :
    companion p = q := by
  funext a
  ext1 ⟨θ,x⟩
  have e := (he a (shift_refl θ) (Set.mem_univ x)).symm
  rw [Map.iso_real, Iso.pos_ident, Map.mat_real] at e
  exact e

end

namespace Rotation

variable {s : Show o.toJar} {τ : Season} {t : Ret}
local notation "R" => o.house s τ
local notation "f" => o.rig.furnace t
local notation "sol" => Furnace.solve f Load.bare
local notation "Paid" => Hearth.Paid R f Load.bare
local notation "venue₀" => o.oracle.venue
local notation "port" => o.oracle.Ω
variable (h : Rotation o s τ t)
include h

theorem step [VentTheory] [Axis.Theory]
    {k k'} (hk : Paid k) (hk' : Paid k')
    (e : Dance b a a' φ.iso)
    (hm : Pairing φ a a' k k') :
    (sol k).Match (sol k') a a' φ Set.univ port 1 0 :=
  h.sound.solve_match h.place h.place (h.tour.servo e one_pos .one _)
    (Rig.check_of_opsLink ((h.tour.turns (φ := φ) e.axial).opsLink ..)) hk hk' hm.met hm.seed

variable [GenericTheory] [IntegrationTheory]
variable {u : Packet b.page} {v : σ → Packet b.page}
variable (hu : Kindling b (o.house s τ) u) (hv : ∀ i, MetB (o.house s τ) (v i))
local notation "k₀" => u.spill venue₀
local notation "vs" => fun i => Packet.split (v i)
include hu hv

omit [Finite σ] in
theorem sequence : Sequence R f .bare k₀ vs :=
  ⟨h.lit,h.paid hu, fun i => h.wild (hv i)⟩

variable [VentTheory] [Axis.Theory]

section Moves

variable (mu : b.Moving u) (mv : ∀ i, b.Moving (v i))
include mu mv

omit [GenericTheory] [IntegrationTheory] hu hv in
theorem step_moves {z} (hp : Paid (affine k₀ vs z))
    {r} (e : Dance b a a' r) :
    (sol (affine k₀ vs z)).Match (sol (affine k₀ vs z)) a a'
      ⟨r,false⟩ Set.univ port 1 0 :=
  h.step hp hp e ((pairing_spill (mu e) (h.venue_flows e)).roll
    (fun i => pairing_split (mv i e)) z)

theorem moves [ButterflyTheory] [ArcTheory] (S) :
    (mold o.rig t u v S).Moves b port := by
  have seq := h.sequence hu hv
  have m {a a' r} (e : Dance b a a' r) :=
    seq.transport seq (Set.Subset.refl port) (seq.eventually_paid.mono
      (fun _ hp => h.step_moves mu mv hp e)) S
  exact {
    y := fun _ _ _ e θ _ h => by cases h; exact (m e).y (shift_refl θ)
    F := fun _ _ _ e θ _ h => by cases h; exact (m e).F (shift_refl θ)
    eff := fun _ _ _ e => (m e).eff
    H _ _ _ e θ := move_opt ((m e).H.freeze (shift_refl θ))
    J _ _ _ e := move_opt (m e).J
    G ℓ _ _ _ e θ := move_opt (((m e).G ℓ).freeze (shift_refl θ))
    V ℓ _ _ _ e := move_opt ((m e).V ℓ)
  }

theorem pan [Geo.StaffTheory] [Ark.RootTheorem] (S) :
    Pan b (eyeRet o t u v S) := by
  have m {z} (hp : Paid (affine k₀ vs z)) :
      Pan b (sight b (sol (affine k₀ vs z)).J) :=
    h.toFrame.pan fun _ _ _ e => move_opt (h.step_moves mu mv hp e).J
  have near := (h.sequence hu hv).eventually_paid
  constructor
  · intro _ hw a t z
    funext i
    rw [eyeRet, eyeRet, variation_eq_mixed, variation_eq_mixed]
    exact mixed_congr (near.mono fun _ hp => congrFun ((m hp).slide hw a t z) i) _
  · intro _ _ hw hd a
    funext i
    rw [eyeRet, eyeRet, variation_eq_mixed, variation_eq_mixed]
    exact mixed_congr (near.mono fun _ hp => congrFun ((m hp).beat hw hd a) i) _

end Moves

theorem twins [ButterflyTheory] [ArcTheory] [Geo.StaffTheory] [Ark.RootTheorem]
    {u' : Packet b.page} {v' : σ → Packet b.page}
    (hu' : Kindling b R u') (hv' : ∀ i, MetB R (v' i))
    (cu : companion u = u') (cv : ∀ i, companion (v i) = v' i) (S) :
    Twins o (mold o.rig t u v S) (mold o.rig t u' v' S)
      (eyeRet o t u v S) (eyeRet o t u' v' S) := by
  have seq := h.sequence hu hv
  have seq' := h.sequence hu' hv'
  have m₀ (a : Air) := (seq.eventually_paid.and seq'.eventually_paid).mono fun z hp =>
    h.step (φ := .real) hp.1 hp.2 .refl
      ((pairing_spill (companion_match cu a) (h.venue_real a)).roll
        (fun i => pairing_split (companion_match (cv i) a)) z)
  have m (a) := seq.transport seq' (Set.Subset.refl port) (m₀ a) S
  refine {
    y := companion_of_match fun a => (m a).y
    F := companion_of_match fun a => (m a).F
    H a θ := twin_opt ((m a).H.freeze (shift_refl θ))
    J a := twin_opt (m a).J
    G ℓ a θ := twin_opt (((m a).G ℓ).freeze (shift_refl θ))
    V ℓ a := twin_opt ((m a).V ℓ)
    eye := ?_
  }
  intro a p hp
  funext i
  let r := fun k => sight b (sol k).J a p i
  exact (seq.scalar (k' := u'.spill venue₀) (v' := fun j => (v' j).split) (r := r) (r' := r)
    conjugation (h.spark_eye a hp i) ((m₀ a).mono fun _ e =>
      (congrFun (h.star_sight hp (twin_opt e.J)) i).symm) S).symm

end Rotation

/-! ## The thermal law

We can now assemble it given the symmetries, broad weather action
on optical fields, and the projection laws.
-/

/-- The last checks for the thermal law. -/
structure Broad (o : Office b) (s : Show o.toJar) (τ : Season) (t : Ret) :
    Prop extends Rotation o s τ t where
  wx : 0 ≤ s.widths.x
  arrow {J : Air → OH} :
    (o.house s τ).Nice (o.rig.furnace t) (fun a => inert (J a)) →
    Fletch b s.widths (sight b J)
  buzzer (r) : Buzzer o s τ r

omit [Socket] in
private theorem eye_lifts {Y} {A : AirJet b.page} (p : Parade o (fun _ : Unit => Y) (fun _ => A)) :
    LiftsOn (Function.uncurry A) {z | Walk b z.2} :=
  p.eye.comp ((LiftsOn.const ()).pair .id) (fun _ => id)

namespace Broad

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [Geo.StaffTheory] [BoilerTheory]
variable {s : Show o.toJar} {τ : Season} {t : Ret}
variable (h : Broad o s τ t)
local notation "R" => o.house s τ
variable {u : Packet b.page} {v : σ → Packet b.page}

include h

/-- Keep broad widths when taking jet responses:
write an arbitrary coefficient to arbitrary precision by probing
the zeroth-order output. Stencil points and weights do not depend
on where we're observing the jet, so this is still a broad-width
jet. -/
theorem fletch (r : Rations o s τ t)
    (hu : Kindling b R u) (hv : ∀ i, MetB R (v i)) (S) :
    Fletch b s.widths (eyeRet o t u v S) where
  lift := by
    have m := r.lifts (X := Unit) (fun _ => hu) (Bunch.const h.stable hu.metB).lift
      (fun i => Bunch.const h.stable (hv i)) S
    exact eye_lifts m
  period hy hp a := by
    funext i
    rw [eyeRet, eyeRet]
    simp only [h.period hy hp]
  hol hp a := by
    choose p pw using fun i => (hv i).2
    obtain ⟨w, hw⟩ := (Set.finite_range p).bddBelow
    have g (i) : Price w (v i) := (pw i).mono (hw ⟨_, rfl⟩)
    intro x hx hm i
    apply arc_of_approx
    intro r₀ hr q
    obtain ⟨D, hd, -⟩ := probe b w q S 0
    refine ⟨fun y => D.eval (fun z => sight b (pour o.rig t (affine u v z)).J
      (Sky.rest (x y).1) (x y).2 i), ?_, ?_⟩
    · refine Arc.sum fun j _ => Arc.smul (.const _) ?_
      have hp' := h.paid (hd.kindling h.stable hu (fun i => (hv i).1) g j)
      exact (h.arrow (h.lit.ticket hp').graded.J).hol hp a hx hm i
    · intro y hy
      have hx' := walk_box r.y.pos h.wx (walk_of_shutter hp) (hm (hy.high hr)).2
      exact ((r.eye _ hx' i).stencil hd hu (fun i => (hv i).1) g).sub_symm

variable [Axis.Theory]

omit [GenericTheory] [IntegrationTheory] [ArcTheory] [Geo.StaffTheory] [BoilerTheory] in
theorem wave_met {y} (hy : (R).Wave y) : Packet.Met R y where
  has := hy.has
  symm := h.lit.wave_symm hy
  sliced a := by
    have : Clock.osc (y a) = y a := by simp [Clock.osc, hy.mean]
    rw [this]
    exact hy.sliced a

variable [Ark.RootTheorem] [VentTheory] [ButterflyTheory]

theorem product (r : Rations o s τ t)
    (hu : Kindling b R u) (hv : ∀ i, MetB R (v i)) (S) :
    Product o s τ t u v S := by
  have seq := h.sequence hu hv
  have burn := h.lit.burn seq.paid seq.wild S
  exact {
    graded := burn.graded
    feedback := burn.feedback
    met := h.wave_met burn.feedback.wave
    lock := (h.buzzer t).lock burn.feedback
    symm := seq.symm S
    fletch := h.fletch r hu hv S
    moves := fun mu mv => h.moves hu hv mu mv S
    pan := fun mu mv => h.toRotation.pan hu hv mu mv S
  }

theorem thermal [RawTheory] [AfterTheory] [Cal.ZoomTheory] :
    Thermal o s τ t := by
  have r := h.rations
  exact {
    toRations := r
    lit := h.lit
    wild := h.wild
    wave_met := h.wave_met
    paid := h.paid
    buzzer := h.buzzer
    quiver := h.quiver
    fletch := h.arrow
    nominal := h.origin
    refract := fun g => h.refract (fun i => h.wild (g i))
    frozen := h.frozen r
    frozen_unique := fun hu hv d => h.unique hu hv d (h.frozen r hu hv)
    fee := Toll.fee r
    companion := fun hu hu' hv hv' => h.twins hu hv hu' hv'
    mold := h.product r
  }

end Broad

end

section
open ZoomCalc
open Place Aurora

variable [Zoom]

/-! ## Retention projection on metric waves

We have no assumption of global bounds on line families in the
arc rule; use Fourier characterization instead. On each line
the projection multiplier acts pointwise. Its cost estimate is
an immediate consequence of calibration via trimming.
-/

theorem arc_of_band [FourierTheory] {i : Type} [Finite i] {S} {f : K → MP i}
    (h : ∀ t ∈ delta, Clock.Band S (f t)) (x) :
    (∀ θ, Arc (fun t => f t (θ,x))) ↔ ∀ k, CartInt k → Arc (fun t => Clock.mode (f t) k x) :=
  arc_iff_fourierCoeffZ (fun t ht => ((LiftsOn.id.pair (.const x)).post (h t ht).lifts))
    (fun t ht => (h t ht).periodic x)

variable [Request] [Design] [Forecast] [Size] [Socket] {b : Book}

structure Mill (o : Office b) (s : Show o.toJar) (τ : Season) (t : Ret) : Prop where
  hot : o.Hot
  tour : o.Tour
  schedule : s.Valid
  season : τ.Valid
  cheap : o.oracle.w ≤ b.f
  lit : (o.house s τ).Lit (o.rig.furnace t) .bare

namespace Mill

variable {o : Office b} {s : Show o.toJar} {τ : Season} {t : Ret}
variable (h : Mill o s τ t)
include h
local notation "R" => o.house s τ
local notation "deck" => o.rig.dock
local notation "noise" => buzz o.rig
variable {y : Packet b.page}

theorem safe : (deck).Safe := h.hot.sound.safe

theorem linear (r) : IsLinearMap KC ((deck).buzz r).play :=
  Axis.Kernel.play_linear (h.safe.buzz r).linear

variable [Axis.Theory]

theorem basic (hy : (R).Wave y) (a) : o.plan.Basic (y a) := by
  simpa only [hy.osc] using! (h.lit.fine hy.has a).fineM_basic

theorem lift [ClockTheory] (r)
    {X D : Type} [Reps X D] {y : X → Packet b.page}
    (hy : ∀ x, (R).Wave (y x)) (hl : LiftsPacket y) :
    LiftsPacket (fun x => noise r (y x)) := by
  let grid : Clock _ × (X × Air) × K4 → KM :=
    fun z => y z.2.1.1 z.2.1.2 (z.1,z.2.2)
  have band : Clock.Band o.plan.range grid := {
    lifts := (LiftsOn.id.snd.fst.fst.pair
      (LiftsOn.id.snd.fst.snd.pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd))).post hl
    periodic z := (h.basic (hy z.1.1) z.1.2).periodic z.2
    spectrum k hk he := funext fun z =>
      congrFun ((h.basic (hy z.1.1) z.1.2).spectrum k hk he) z.2 }
  have ob := (h.safe.buzz r).band band h.safe.calibrated.bounded
  exact (LiftsOn.id.snd.snd.fst.pair
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd.snd)).post ob.lifts

variable [GraftTheory]

theorem wave (r) (hy : (R).Wave y) : (R).Wave (noise r y) where
  has := by
    have := h.hot.buzz h.schedule h.season r hy.has
    simpa only [hy.osc] using! this
  mean a := by
    rw [← Clock.mode_DC]
    exact (h.safe.basic_buzz r (h.basic hy a)).spectrum _ .zero h.safe.dc
  sliced a := by
    simpa only [Dock.trim, sub_sub_cancel] using!
      (hy.sliced a).sub (h.safe.sliced_trim r (h.basic hy a) (hy.sliced a))

theorem price (r) (hy : (R).Wave y) {q} (hp : Price q y) :
    Price (q-b.f) (noise r y) := by
  intro a
  have C := h.lit.contracts a
  have w := C.of_pay (p := q-b.f) ((hp a).mono <| by
    change q-b.f+o.oracle.w ≤ q
    linarith [h.cheap])
  have B := h.basic hy a
  have wr := h.safe.calibrated.trim_wt (h.safe.stable_all h.hot.sound.solid)
    B (h.safe.basic_trim r B) (h.safe.trimmed r B) w
  simpa only [Dock.trim, sub_sub_cancel] using! C.pay (C.sub w wr)

theorem lock (r) {k F}
    (hf : (R).Feedback (o.rig.furnace r) k y F) : noise r y = noise r k := by
  funext a
  let H := h.safe.calibrated
  have w := h.safe.buzz_trim r (H.C_response (h.basic hf.wave a)).1
  have u := h.safe.buzz_trim r (H.T_response (h.lit.fine hf.has a).fineM_basic).1
  rw [buzz, hf.fixed a, (h.linear r).map_sub, (h.linear r).map_add]
  change _ + ((deck).buzz r).play ((deck).trim r _) - ((deck).buzz r).play ((deck).trim r _) = _
  rw [w, u, add_zero, sub_zero]
  rfl

theorem point (r a) {k} (hk : CartInt k) (x) :
    ∃ L : KM →ₗ[K] KM, ∀ ⦃y⦄, (R).Wave y →
      Clock.mode (noise r y a) k x = L (Clock.mode (y a) k x) := by
  by_cases hr : k ∈ o.plan.range
  · have M := (h.safe.buzz r).linear k hk
    let L : KM →ₗ[KC] KM := {
      toFun A := (deck).buzz r k (fun _ => A) x
      map_add' A B := congrFun (M.map_add (fun _ => A) (fun _ => B)) x
      map_smul' c A := congrFun (M.map_smul c (fun _ => A)) x
    }
    refine ⟨L.restrictScalars K, fun y hy => ?_⟩
    rw [buzz, h.safe.mode_buzz r (h.basic hy a) hk]
    exact h.safe.local_eq _ _ ⟨hk,hr⟩ _ _ _ rfl
  · exact ⟨0, fun _ hy => congrFun ((h.basic (h.wave r hy) a).spectrum k hk hr) x⟩

theorem arc [FourierTheory] (r) {f}
    (hf : ∀ z ∈ delta, (R).Wave (f z)) (a : Arc f) :
    Arc (fun z => noise r (f z)) := by
  rintro p ⟨θ,x⟩
  refine (arc_of_band (fun z hz => (h.basic (h.wave r (hf z hz)) p).toBand) x).mpr ?_ θ
  intro k hk
  obtain ⟨L, e⟩ := h.point r p hk x
  exact (((arc_of_band (fun z hz => (h.basic (hf z hz) p).toBand) x).mp (fun _ => a p _) k hk).linear
    L).congr (fun z hz => (e (hf z hz)).symm)

omit [GraftTheory] in
theorem moving (r) (hy : (R).Wave y) (hm : b.Moving y) : b.Moving (noise r y) := by
  rintro a a' φ d θ θ' e
  exact (h.tour.turns (φ := ⟨φ,false⟩) d.axial).buzz r (h := 0)
    (h.basic hy a) (h.basic hy a')
    (fun _ _ hs => hm d (hs.trans (add_zero _)).symm)
    ((add_zero θ).trans e).symm

omit [GraftTheory] in
theorem twin (r) (hy : (R).Wave y) (hc : (R).Wave (companion y)) :
    companion (noise r y) = noise r (companion y) :=
  companion_of_match fun a =>
    (h.tour.turns (φ := .real) (Dance.refl (b := b) (a := a)).axial).buzz r
      (h.basic hy a) (h.basic hc a)
      (fun _ _ hs => companion_match rfl a (hs.trans (add_zero _)).symm)

variable [ClockTheory] [IntegrationTheory] [GenericTheory]

theorem sum (r)
    {X D : Type} [Reps X D] [Tabular X] {y : X → Packet b.page}
    (hy : ∀ x, (R).Wave (y x)) (hl : LiftsPacket y) :
    noise r (packetSum y) = packetSum (fun x => noise r (y x)) := by
  funext a
  have ll := h.lift r hy hl
  have W := wave_packetSum h.lit.full.stable hy hl
  have i := h.basic (h.wave r W) a
  have j := h.basic (wave_packetSum h.lit.full.stable (fun x => h.wave r (hy x)) ll) a
  refine Clock.ext_mode i.lifts i.periodic j.lifts j.periodic fun k hk => funext fun x => ?_
  obtain ⟨L, e⟩ := h.point r a hk x
  rw [e W, mode_packetSum hl, mode_packetSum ll, map_integralZ]
  exact congrArg _ (funext fun z => (e (hy z)).symm)

theorem buzzer [FourierTheory] (r) : Buzzer o s τ r where
  linear := ⟨fun f g => funext fun a => (h.linear r).map_add (f a) (g a),
    fun c f => funext fun a => (h.linear r).map_smul c (f a)⟩
  wave := h.wave r
  price hy := h.price r hy
  arc := h.arc r
  lifts := h.lift r
  moving := h.moving r
  lock := h.lock r
  companion hy hc := (h.twin r hy hc).symm
  packetSum := h.sum r

end Mill

/-! ## Installing the frame

Here are all the broad thermal checks except the axial wax
(widths for the sight). These checks apply at any eligible schedule,
not just those for the scales. They use the legacy (earlier oracle
issued in a program satisfying the geometric prerequisites) and
basic hot and symmetry certificates.
-/

open Rotate

structure Forge (o : Office b) : Prop extends Frame o where
  hot : o.Hot
  tour : o.Tour
  venue_flows : b.Flowing o.oracle.venue
  venue_real (a : Air) : FieldMatch .real Set.univ (o.oracle.venue a) (o.oracle.venue a)
  call (i j) : (fun a x => o.oracle.venue a x i j) ∈ (o.oracle.cue .bare).cue
  lambda : o.oracle.Λ = b.lam

namespace Forge

variable {o : Office b} (h : Forge o) {s : Show o.toJar} {τ : Season} {t : Ret}
include h

variable (hs : s.Valid) (hτ : τ.Valid) (ht : t ≠ .full)
include hs hτ

theorem accepts : (o.house s τ).Accepts (o.rig.furnace t) .bare o.oracle.venue :=
  ⟨fun i j => (h.hot.room hs hτ (l := .bare)).heard.signal (h.call i j), h.ready⟩

include ht
variable [VentTheory]

theorem lit : (o.house s τ).Lit (o.rig.furnace t) .bare :=
  h.hot.sound.lit (h.hot.place hs hτ (fun e => (ht e).elim))

theorem rotation : Rotation o s τ t where
  toFrame := h.toFrame
  lit := h.lit hs hτ ht
  room := h.hot.room hs hτ
  venue := h.accepts hs hτ
  tour := h.tour
  venue_flows := h.venue_flows
  venue_real := h.venue_real
  sound := h.hot.sound
  place := h.hot.place hs hτ (fun e => (ht e).elim)

theorem mill : Mill o s τ t :=
  ⟨h.hot, h.tour, hs, hτ, by linarith [h.plenty, h.valid.pos], h.lit hs hτ ht⟩

end Forge

omit [Request] [Design] [Forecast] [Size] [Socket] in
theorem mat_sym (φ : Iso) (A) : (Map.mk φ false).mat A = φ.mat A := by
  rw [Map.mat_apply]
  exact congrArg φ.mat (Matrix.ext fun _ _ => Map.scalar_apply (Map.mk φ false) _)

section Install
open Elastic Elastic.Symbol G.Head Cal EE.Spot

omit [Request] [Design] [Forecast] [Size] [Socket] in
theorem wide {U : Set K4} (hu : WideZ U) {x} (hx : x ∈ U) : U ∈ hood x := by
  obtain ⟨p, h⟩ := hu
  exact ⟨p, h _ hx⟩

variable [Touch.Battery] [FrameTheory] [Flute] [Boards] [Quill] [Wicket] [Ingot]
variable [RawTheory] {i : G.Issue} {z : Slip} {o : Office (.openSet i.y i.h)}

omit [Socket] in
private theorem venue_width (g : Guide i z o.oracle o.toJar) (a) :
    UniformZ o.oracle.w (o.oracle.venue a) :=
  (g.legacy.venue_width.freeze a).mono (by
    rw [g.legacy.width]
    unfold Campaign.width
    eprice [i.y.pos])

theorem install [Cal.ZoomTheory] (g : Guide i z o.oracle o.toJar)
    (hot : o.Hot) (tour : o.Tour) : Forge o where
  roof := ⟨by obtain ⟨_, -, A⟩ := g.sprite; exact A.toFieldOK, g.ready.width, g.ready.regular⟩
  valid := g.legacy.valid
  width := g.legacy.width
  ready a := ⟨g.legacy.venue_symm a, venue_width g a, by rw [sub_self]; exact .zero⟩
  port x p := by rw [g.legacy.aperture]; exact Iff.rfl
  cart := g.price _
  nominal hx a := g.legacy.venue_exact a _ hx
  vac {x} hx a := by
    have germ : o.oracle.venue a =ᶠ[hood x] (fun y => (i.ann.gCart y).map (algebraMap K KC)) := by
      filter_upwards [wide (Frame.wide_halo g.ready.regular) hx] with y hy
      exact Matrix.ext (g.legacy.venue_exact a y hy)
    have n := nice (venue_width g a) x
    rw [g.legacy.lambda]
    refine Eq.trans ?_ (g.vac x hx)
    unfold Raw.E density Raw.vol
    rw [dm_congr n germ, ddm_congr n germ, hood_self germ]
  hot := hot
  tour := tour
  venue_flows := by
    intro a a' φ d x _
    have e : Campaign.Dance i a a' φ :=
      ⟨_, (sub_add_cancel a a').symm, by cases d with
        | beat h e => exact .inl ⟨h,e⟩
        | rest h e => exact .inr ⟨h,e⟩⟩
    rw [mat_sym]
    exact (φ.pull_eq_iff ..).mp (g.legacy.venue_dance e).symm x
  venue_real a := by
    intro x _
    rw [Map.iso_real, Iso.pos_ident, Map.mat_real]
    exact Matrix.ext fun j k => (g.legacy.venue_real ..).symm
  call := g.legacy.venue .bare
  lambda := g.legacy.lambda

end Install

end

/-!
# Some weights on the linear scales

Every packet in a cabin has some price. Return to compact
sets using symmetries (including translation in the time
coordinate, with its compensating sky shift).

Also:
* completion of the thermal proof with arc regularity for reading
  the optical fields (up to `Wax`);
* symmetry, support, Bianchi, prices, tablet sums etc. at the
  raw linear level. In particular `libra` preserves the cabin.
-/

open ZoomCalc
open Place Rotate Aurora
open G.Wx

variable [Zoom]

private theorem roll_int (k : K) {p} (hp : Price p (k⁻¹)) (x : K) :
    ∃ y, Price p y ∧ IntK (k*(x-y)) := by
  by_cases h : k = 0
  · exact ⟨0, .zero, by simp [h]⟩
  obtain ⟨n, hn, w⟩ := IntK.exists_nearest (k*x)
  have v : Price 0 (k*x-n) := Price.one.of_abs_le (w.trans (by norm_num))
  exact ⟨k⁻¹*(k*x-n), by simpa using hp.mul v,
    by rwa [mul_sub, mul_inv_cancel_left₀ h, sub_sub_cancel]⟩

theorem roll_clock {i : Type} [Finite i] (θ : Clock i) :
    ∃ θ', Price 0 θ' ∧ CartInt (θ-θ') := by
  choose θ' p e using fun j => roll_int 1 (by rw [inv_one]; exact Price.one) (θ j)
  exact ⟨θ', p, cartInt_pi.mpr fun j => cartInt_k.mpr (by simpa using e j)⟩

variable [Request] [Design] [Forecast] {b : Book}

theorem roll_sky (b : Book) :
    ∃ p, ∀ a, ∃ a', Price p a' ∧ Dance b a a' .ident := by
  obtain ⟨p,h⟩ := exists_price ((b.yr.time.inherited / (2*K.pi))⁻¹,
    (b.mz/(2*K.pi))⁻¹, ((2*K.pi)⁻¹)⁻¹)
  refine ⟨p, fun a => ?_⟩
  obtain ⟨t, pt, fast⟩ := roll_int _ h.1 (a 0)
  obtain ⟨z, pz, spin⟩ := roll_int _ h.2.1 (a 1)
  obtain ⟨v, pv, slow⟩ := roll_int _ h.2.2 (a 2+b.yr.time.slow*(a 0-t))
  refine ⟨![t,z,v], ?_, .beat ⟨?_, ⟨?_,?_⟩⟩ rfl⟩
  · intro i
    fin_cases i
    · exact pt
    · exact pz
    · exact pv
  · rwa [div_mul_eq_mul_div] at spin
  · rwa [div_mul_eq_mul_div] at fast
  · change IntK (((a 2-v) + b.yr.time.slow*(a 0-t)) / _)
    rwa [inv_mul_eq_div, add_sub_right_comm] at slow

theorem roll_time (b : Book) (a) (x : K4) :
    ∃ a' φ, Dance b a a' φ ∧ φ.pos x 0 = 0 ∧ φ.mat = Iso.ident.mat := by
  let v : Air := ![-x 0,0,0]
  refine ⟨a-v, Iso.az (-x 0) 0, .rest ?_ ?_, ?_, ?_⟩
  · rw [sub_sub_cancel]; rfl
  · rw [sub_sub_cancel]; rfl
  · simp [Iso.pos, Iso.az, Iso.azMat_zero]
  · unfold Iso.mat Iso.mc
    simp only [Iso.az, Iso.azMat_zero, Iso.ident]

variable {A : Atlas b}

theorem lit_tube (H : E.Band.Shelter A) {x} (hx : b.Lit x) :
    x ∈ b.ann.tube := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine H.tube ?_
  rw [H.shutter_level hp]
  exact hp.depth.mono (E.Band.small_cost b)

theorem lit_price (H : E.Band.Shelter A) {x} (hx : b.Lit x) (ht : x 0 = 0) :
    Price 0 x := by
  have g := H.regular
  obtain ⟨q, h, rfl⟩ := g.onto (lit_tube H hx)
  obtain ⟨r,z⟩ := g.locus (lit_tube H hx)
  have v := (Price.one.of_abs_le (r.le.trans (by norm_num))).add (Price.ofNat 3)
  rw [sub_add_cancel] at v
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [ht]; exact .zero
  · rw [(g.longitude h).1]; simpa using v.mul (.cos (q 1))
  · rw [(g.longitude h).2]; simpa using v.mul (.sin (q 1))
  · exact Price.one.of_abs_le (z.le.trans (by norm_num))

variable [Size] [Socket] {o : Office b} {e : Age}

namespace Forge
variable (h : Forge o) (he : e.Valid b)
include h he
local notation "H" => o.hearth e

omit h [Socket] in
theorem showing : (e.showing o.toJar).Valid :=
  he.showing (E.Band.f_pos _) _

theorem cabinRoom : o.rig.Room .bare (H).ether (H).space :=
  h.hot.room (showing he) Season.warm_valid

theorem periodic {f} (hf : (H).Has f) (a) : Clock.Periodic (f a) :=
  fun _ _ _ hz => Matrix.ext fun i j =>
    (h.cabinRoom he).periodic (hf i j) a _ _ _ hz

variable [IntegrationTheory] [GenericTheory]

theorem bdTab {X D : Type} [Reps X D] [Tabular X] {f : X → Packet b.page}
    (hf : ∀ x, Cabin o e (f x)) (hl : LiftsPacket f) : ∃ p, Price p f := by
  classical
  obtain ⟨p,hp⟩ := roll_sky b
  let k := min p 0
  let I (z : Site (Fin (G.dim b.page))) := if Price k z then (1 : ℕ) else 0
  have w : BoundSupportZ I := ⟨k, fun _ hz => by_contra fun n => hz (ite_eq_right n)⟩
  obtain ⟨_, K, -, C⟩ := hasCompactSupportZ_iff_bound.mpr w
  obtain ⟨q,U⟩ := ((tabZ X).compact_set.prod K).exists_price_image
    (LiftsOn.mono hl (Set.subset_univ _))
  refine ⟨q, ?_⟩
  rintro x a ⟨θ,y⟩
  by_cases ez : f x a (θ,y) = 0
  · rw [ez]; exact .zero
  obtain ⟨θ',pw,ew⟩ := roll_clock θ
  obtain ⟨a',φ,d,et,em⟩ := roll_time b a y
  obtain ⟨v,pv,de⟩ := hp a'
  have ew' : f x a (θ,y) = f x v (θ',φ.pos y) := by
    calc
      _ = f x a (θ',y) := by simpa using h.periodic he (hf x).has a y θ' _ ew
      _ = f x a' (θ',φ.pos y) := by
        simpa only [mat_sym, em, Iso.mat_ident] using
          ((hf x).move d (Eq.refl θ') (Set.mem_univ y)).symm
      _ = _ := by simpa [mat_sym] using ((hf x).move de (Eq.refl θ') (Set.mem_univ (φ.pos y))).symm
  rw [ew'] at ez ⊢
  have px := lit_price h.roof ((hf x).vault ez).1 et
  have pk : Price k (v, θ', φ.pos y) :=
    .pair (pv.mono (min_le_left ..)) ((pw.pair px).mono (min_le_right ..))
  exact U (x,v,θ',φ.pos y) ⟨trivial, C _ trivial (by simp [I,pk])⟩

theorem bd {f} (hf : Cabin o e f) : ∃ p, Price p f := by
  obtain ⟨p,hp⟩ := h.bdTab he (fun _ : Unit => hf)
    (LiftsOn.id.snd.post (hf.has.lifts_uncurry (h.cabinRoom he).full.stable))
  exact ⟨p,hp ()⟩

end Forge

/-! ## Wax

Through the meridian aperture we read broad weather of
the axial jet. Each knot for the bow rides a slant, so
it suffices to check arc continuation of the optical field on
such probes in the current scope.
-/

structure Wax (o : Office b) (s : Show o.toJar) (τ : Season) : Prop where
  cover : Covers (o.scopes s τ) {s.day}
  lift {t} {J : Air → OH} :
    (o.house s τ).Nice (o.rig.furnace t) (fun a => inert (J a)) →
    LiftsOn (Function.uncurry J) {z | z.2 ∈ o.oracle.Ω}
  arc {t} {J : Air → OH} :
    (o.house s τ).Nice (o.rig.furnace t) (fun a => inert (J a)) →
    ∀ ⦃sc⦄, sc ∈ o.scopes s τ → ∀ ⦃a p⦄, G.Wx.Probe b.ann sc a p →
      (∀ u ∈ delta, Walk b (p u)) → ∀ ⦃P⦄, Arc P →
      (∀ u ∈ delta, Ark.Slant b.yr b.ann (p u) (P u)) →
      Arc (fun u => J (a u) (b.ann.pocketChart (p u),P u))

namespace Forge

variable {s : Show o.toJar} {τ : Season}
variable (h : Forge o) (hs : s.Valid)
include hs

omit [Socket] in
theorem wx : 0 ≤ s.widths.x :=
  (E.Band.blank_pos b).le.trans hs.sound.x.1

include h in
theorem meridian_box (p : KV 4) :
    box (s.widths.pocket b) p ⊆ disc (1000*b.w) p := by
  have hx : 0 ≤ s.x := wx hs
  have hd : 1000*b.w ≤ b.d := by linarith only [h.roof.w_d, h.roof.w_pos]
  have ht : 1000*b.w ≤ s.time := by
    apply le_trans _ hs.sound.time.1
    linarith only [h.roof.w_large, E.Band.large_pos b, (E.Band.fee_order b).2.2.2.2.1]
  rw [← box_const]
  refine box_anti (fun i => ?_)
  fin_cases i
  · exact ht
  · exact ht
  · change _ ≤ 2*b.d+s.x
    linarith only [hd,hx,E.Band.d_pos b]
  · exact hd.trans (le_add_of_nonneg_right hx)

omit hs [Socket] in
theorem field_zone {p} (hp : Walk b p) : p ∈ s.day.zone := by
  have m := b.yr.nextScale
  have g := (Frame.large hp.2).abs_lt m.Hdiam.low
  rw [abs_of_pos m.Hdiam_pos] at g
  exact Fuzzy.of_le (g.le.trans (le_mul_of_one_le_left m.Hdiam_pos.le (by norm_num)))

omit hs [Socket] in
theorem field_width (p) :
    s.day.width p ≤ s.widths.pocket b := by
  intro i
  fin_cases i
  · exact le_rfl
  · exact le_rfl
  · change b.d+s.x + kappa b.yr (p 2)/2 ≤ 2*b.d+s.x
    have : kappa b.yr (p 2) ≤ 2*b.d := kappa_le ..
    linarith
  · exact le_rfl

omit hs [Socket] in
theorem field_fair {a : K → K} {v} (ha : Arc a)
    (hm : Set.MapsTo a delta (disc s.widths.pass v)) :
    Fair b.ann s.day.toGauge (fun u => Sky.rest (a u)) where
  arc := by
    intro i
    fin_cases i
    · exact Arc.const 0
    · exact Arc.const 0
    · exact ha
  time _ := by
    change High _ ((0-0)/_/_)
    rw [sub_self, zero_div, zero_div]; exact .zero
  axis _ _ := by
    change High _ ((0-0)*3/_)
    rw [sub_self, zero_mul, zero_div]; exact .zero
  pass hu := by
    change a _ ∈ disc s.widths.pass (a 0)
    rw [disc_eq (hm zero_mem_delta)]
    exact hm hu

include h
variable [ArcTheory] [Geo.StaffTheory] [Ark.RootTheorem]

theorem arrow (w : Wax o s τ) {t} {J : Air → OH}
    (hj : (o.house s τ).Nice (o.rig.furnace t) (fun a => inert (J a))) :
    Fletch b s.widths (sight b J) where
  period hy hp := h.period hy hp J
  lift := by
    have a := h.lifts (X := Unit) (U := Set.univ) (J := fun _ => J)
      ((w.lift hj).comp LiftsOn.id.snd (fun _ hz => hz.2))
    have i := a.comp ((LiftsOn.const ()).pair
      (LiftsOn.id (U := {z : Air × _ | Walk b z.2}))) (fun _ hz => ⟨trivial,hz⟩)
    exact i
  hol {p} hp v := by
    intro g hg hm
    have wp := walk_of_shutter hp
    have walk u (hu : u ∈ delta) := walk_box (E.Band.f_pos _) (wx hs) wp (hm hu).2
    have probe : G.Wx.Probe b.ann s.day (fun u => Sky.rest (g u).1) (fun u => (g u).2) := {
      fair := field_fair (s := s) (v := v) hg.fst (fun _ hu => (hm hu).1)
      arc := hg.snd
      zone := field_zone (s := s) (walk _ zero_mem_delta)
      move := fun _ hu => box_anti (field_width (s := s) _) (by
        rw [box_eq (hm zero_mem_delta).2]; exact (hm hu).2)
    }
    obtain ⟨_, hx, he⟩ := w.cover.probe rfl probe
    exact Ark.note_arc (s := b.yr) (b := b.ann) (u := fun t => (g t).2)
      (f := fun u q => J (Sky.rest (g u).1) (b.ann.pocketChart (g u).2,q))
      (fun u hu => h.setting (walk u hu))
      (h.line.hol (h.band wp) false hg.snd (fun _ hu =>
        ⟨h.meridian_box hs _ (hm hu).2, h.band (walk _ hu)⟩))
      (fun _ hp => w.arc hj hx he walk hp)

variable [GenericTheory] [IntegrationTheory] [BoilerTheory]
variable [Axis.Theory] [VentTheory] [ButterflyTheory] [RawTheory] [AfterTheory] [Cal.ZoomTheory]
variable [FourierTheory] [GraftTheory] [ClockTheory]

theorem thermal (hτ : τ.Valid) (w : Wax o s τ)
    {t} (ht : t ≠ .full) : Thermal o s τ t :=
  Broad.thermal {
    toRotation := h.rotation hs hτ ht
    wx := wx hs
    buzzer := (h.mill hs hτ ht).buzzer
    arrow := h.arrow hs w
  }

end Forge

/-! ## The light side of the linear scales -/

open Filter Ext.Raw Aurora.Raw Cal

section Geometry
omit [Request] [Design] [Forecast] [Size] [Socket]

variable {w : ℝ} {g Y : MF} {x : K4}

open EE.Spot (linDensity_linear IsSymmAt IsMetricAt)

theorem L_local [ZoomTheory] (Λ : KC) (g : MF) (hy : niceM Y x)
    {Z : MF} (e : Y =ᶠ[hood x] Z) :
    Raw.L Λ g Y x = Raw.L Λ g Z x :=
  (linDensity_linear ..).congr hy e

theorem L_g [ZoomTheory] (Λ : KC) (Y : MF) (hg : niceM g x)
    {g' : MF} (e : g =ᶠ[hood x] g') :
    Raw.L Λ g Y x = Raw.L Λ g' Y x := by
  unfold Raw.L EE.Spot.linDensity Raw.vol
  rw [EE.Spot.dm_congr hg e, EE.Spot.ddm_congr hg e, hood_self e]

theorem metric (hg : ∀ x, Patch w g x) (nw : UniformZ w g) (x) : IsMetricAt g x where
  nice := nice nw x
  eventually_isSymm := Eventually.of_forall fun y => (hg y).symm y (mem_disc_self ..)
  det_ne ex := by simpa [ex] using (hg x).pos

variable [ElemTheory]
theorem csqrt {z : KC} (hz : 0 < z.re) (hl : Low w z.re) :
    HolAt KC.sqrt z := by
  refine ⟨w, (hol_csqrt (fun e => hl e.re)).mono (fun y hy => ⟨hy,?_⟩)⟩
  have h : High w (y.re-z.re) := by simpa using High.re hy
  have e := h.abs_lt hl
  rw [abs_of_pos hz, abs_lt] at e
  show 0 < y.re
  linarith [e.1]

variable [ZoomTheory] [ArcTheory]

theorem L_div [EE.Theory] {Λ : KC} (hg : ∀ x, Patch w g x) (met : IsMetricAt g x)
    (hy : IsSymmAt Y x) (e : Raw.E Λ g x = 0 ∨ Y =ᶠ[hood x] 0) :
    Raw.div g (Raw.L Λ g Y) x = 0 := by
  have hv := met.isVolumeAt_of_sq_neg (μ := vol g)
    ((csqrt (hg x).pos (hg x).low).comp (f := fun y => -(g y).det) met.nice.det.neg)
    (Eventually.of_forall fun y => KC.sq_sqrt (hg y).pos)
  rw [Raw.div, Raw.L, met.divDen_linDensity Λ hv hy]
  unfold EE.Spot.varDivDen
  rcases e with e | e
  · unfold Raw.E at e
    rw [e]
    funext i; simp [EE.divDen]
  · have l := EE.Spot.linChrist_linear g
    have z : EE.Spot.linChrist g Y x = 0 := (l.congr hy.nice e).trans (l.zero _)
    rw [z]
    funext i; simp [EE.divDen]

end Geometry

section Symmetry

structure Loadable (o : Office b) (Y : MF) : Prop where
  width : UniformZ o.oracle.w Y
  symm (x) : (Y x).IsSymm
  bd : ∃ q, Price q Y

namespace Forge

variable (h : Forge o) {Y Y' : MF}
local notation "V" => o.oracle.venue
local notation "Λ" => o.oracle.Λ
include h
variable [RawTheory]

/-- Displace the venue by an admissible perturbation. -/
theorem displace (hy : Loadable o Y) (a) :
    ∀ᶠ p in atTop, o.oracle.Ready .bare a (V a + mon p • Y) := by
  obtain ⟨q,hq⟩ := hy.bd
  filter_upwards [eventually_ge_atTop (o.oracle.floor .bare - q)] with p hp
  refine {
    price := ?_
    symm := fun x => ((h.ready a).symm x).add ((hy.symm x).smul _)
    width := (h.ready a).width.add
      (hy.width.linear ((mon p) • LinearMap.id))
  }
  rw [add_sub_cancel_left]
  exact ((Price.mon p).smul hq).mono (by linarith)

variable [ZoomTheory]

/-- Recover `L` by bare stress comparisons. -/
theorem response (hy : Loadable o Y) (a x) :
    LimZ atTop (fun p => mon (-p) •
      (E Λ (V a + mon p • Y) x - E Λ (V a) x))
      (L Λ (V a) Y x) := by
  obtain ⟨q,hq⟩ := hy.bd
  intro r
  filter_upwards [h.displace hy a, eventually_gt_atTop (100*o.oracle.w-q),
    eventually_ge_atTop (r+10000*o.oracle.w-2*q)] with p d hp he
  have w := d.width.sub (h.ready a).width
  have z := density_lin (p := p+q) (h.valid.patch a) h.valid.lambda w w
    (by rw [add_sub_cancel_left]; exact (Price.mon p).smul hq)
    (by linarith) (by rw [sub_self]; exact .zero) le_rfl x
  rw [add_sub_cancel_left, ← algebraMap_smul KC, L_smul hy.width,
    algebraMap_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, algebraMap_smul] at z
  have v := (Price.mon (-p)).smul z
  rw [smul_sub, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul] at v
  exact v.mono (by linarith)

theorem spinning {φ : Map} {a a'} (hy : Loadable o Y) (hy' : Loadable o Y')
    (d : Dance b a a' φ.iso)
    (e : FieldMatch φ Set.univ (V a) (V a'))
    (t : FieldMatch φ Set.univ Y Y') :
    FieldMatch φ Set.univ (L Λ (V a) Y) (L Λ (V a') Y') := by
  intro x hx
  have servo := h.tour.servo (φ := φ) d one_pos .one .bare
  refine (h.response hy' a' _).uniq
    (((h.response hy a x).linear φ.mat.toLinearMap).congr ?_)
  have eq {g g'} (hg : o.oracle.Ready .bare a g) (hg' : o.oracle.Ready .bare a' g')
      (e : FieldMatch φ Set.univ g g') :=
    (servo.oracle g g' hg hg' e).1 hx
  filter_upwards [h.displace hy a, h.displace hy' a'] with p hg hg'
  have w := eq hg hg' (by
    intro x hx
    simp only [Pi.add_apply, Pi.smul_apply, e hx, t hx, map_add, map_smul])
  have z := eq (h.ready a) (h.ready a') e
  simp only [h.valid.bare] at z w
  rw [w,z,map_smul,map_sub]
  rfl

end Forge
end Symmetry

/-- Environment for the nominal linear analysis at one age. -/
structure Balance (o : Office b) (e : Age) : Prop extends Forge o where
  latch : Latch o e
  wide (x) : ∀ᶠ y in hood x, Vault o y ↔ Vault o x

omit [Socket] in
theorem Frame.cost (h : Frame o) : 10^16*o.oracle.w ≤ b.tiny := by
  rw [h.width]
  eprice [E.Band.f_pos b]

local notation "cabin" => Cabin o e
local notation "raw" => libra o.rig
local notation "V" => o.oracle.venue
local notation "Λ" => o.oracle.Λ
local notation "H" => o.hearth e
local notation "w" => o.oracle.w

namespace Balance
variable (h : Balance o e) {f g : Packet b.page}
include h

theorem vaulted {x} (hv : Vault o x) : Halo b x := by
  obtain ⟨p,hp,rfl⟩ := hv.1
  exact h.halo (walk_of_shutter hp)

theorem fixed {x} (hv : Vault o x) (a b) : V a =ᶠ[hood x] V b :=
  (h.wide x).mono fun _ he =>
    Matrix.ext fun _ _ =>
      (h.nominal (h.vaulted (he.mpr hv)) a ..).trans
        (h.nominal (h.vaulted (he.mpr hv)) b ..).symm

theorem metric (a x) : EE.Spot.IsMetricAt (V a) x :=
  Archer.metric (h.valid.patch a) (h.ready a).width x

theorem room : o.rig.Room .bare (H).ether (H).space :=
  h.cabinRoom h.latch.valid

theorem per (hf : cabin f) (a) : Clock.Periodic (f a) :=
  h.periodic h.latch.valid hf.has a

theorem uni (hf : cabin f) (a) : UniformZ w (f a) :=
  site_width h.room.full hf.has a

theorem away (hf : cabin f) {x} (hx : ¬Vault o x) (a θ) :
    freeze (f a) θ =ᶠ[hood x] 0 :=
  (h.wide x).mono fun _ he => by_contra fun ne => hx (he.mp (hf.vault ne))

theorem bounded [GenericTheory] [IntegrationTheory] (hf : cabin f) :
    ∃ q, Price q f := h.bd h.latch.valid hf

variable [RawTheory]

theorem slice (hf : cabin f) (a θ) : UniformZ w (freeze (f a) θ) :=
  (h.uni hf a).freeze θ

theorem smooth (hf : cabin f) (a θ x) : niceM (freeze (f a) θ) x :=
  nice (h.slice hf a θ) x

theorem sym (hf : cabin f) (a θ x) : EE.Spot.IsSymmAt (freeze (f a) θ) x :=
  ⟨h.smooth hf a θ x, Eventually.of_forall fun y => hf.symm a (θ,y)⟩

omit h [Socket] in
theorem raw_zero : raw 0 = 0 := funext fun _ => lin_zero ..

theorem raw_add (hf : cabin f) (hg : cabin g) : raw (f+g) = raw f + raw g :=
  funext fun a => (h.uni hf a).lin_add (h.uni hg a) ..

theorem raw_sub (hf : cabin f) (hg : cabin g) : raw (f-g) = raw f - raw g :=
  funext fun a => (h.uni hf a).lin_sub (h.uni hg a) ..

theorem center_raw (hf : cabin f) :
    center (raw f) = raw (center f) :=
  funext fun a => congrArg inert ((h.uni hf a).clockMean_lin ..)

theorem raw_price (hf : cabin f) {q} (hp : Price q f) :
    Price (q-b.tiny) (raw f) := by
  intro a ⟨θ,x⟩
  exact (L_price (h.valid.patch a x) h.valid.lambda ((h.slice hf a θ).hol x)
    (fun y _ => hp a (θ,y))).mono (by linarith only [h.cost,h.valid.pos])

variable [ZoomTheory]

theorem raw_smul (hf : cabin f) (c : KC) : raw (c • f) = c • raw f := by
  funext a ⟨θ,x⟩
  exact congrFun (L_smul (h.slice hf a θ) Λ (V a) c) x

omit h [Socket] [RawTheory] in
theorem div_zero : divNom o.rig 0 = 0 := by
  funext a ⟨θ,x⟩
  exact (EE.Spot.divDen_linear (V a)).zero x

theorem div_add (hf : cabin f) (hg : cabin g) :
    divNom o.rig (f+g) = divNom o.rig f + divNom o.rig g := by
  funext a ⟨θ,x⟩
  exact (EE.Spot.divDen_linear (V a)).add (h.smooth hf a θ x) (h.smooth hg a θ x)

theorem div_sub (hf : cabin f) (hg : cabin g) :
    divNom o.rig (f-g) = divNom o.rig f - divNom o.rig g := by
  funext a ⟨θ,x⟩
  exact (EE.Spot.divDen_linear (V a)).sub (h.smooth hf a θ x) (h.smooth hg a θ x)

theorem div_smul (hf : cabin f) (c : KC) :
    divNom o.rig (c • f) = c • divNom o.rig f := by
  funext a ⟨θ,x⟩
  exact (EE.Spot.divDen_linear (V a)).smul c (h.smooth hf a θ x)

theorem raw_sym (hf : cabin f) : (raw f).FSymm :=
  fun a z =>
    (h.metric a z.2).isSymmAt.linDensity_isSymm Λ _ (h.sym hf a z.1 z.2)

theorem bianchi [ArcTheory] [ElemTheory] [EE.Theory] (hf : cabin f) :
    divNom o.rig (raw f) = 0 := by
  funext a ⟨θ,x⟩
  refine L_div («Λ» := Λ) (h.valid.patch a) (h.metric a x) (h.sym hf a θ x) ?_
  by_cases hx : Vault o x
  · exact .inl (h.vac (h.vaulted hx) a)
  · exact .inr (h.away hf hx a θ)

theorem raw_local (hf : cabin f) {a θ x}
    (hx : freeze (f a) θ =ᶠ[hood x] 0) :
    raw f a (θ,x) = 0 :=
  (L_local Λ (V a) (h.smooth hf a θ x) hx).trans (congrFun (L_zero ..) x)

theorem raw_vault (hf : cabin f) {a z} (hz : raw f a z ≠ 0) :
    Vault o z.2 :=
  by_contra fun hx => hz (h.raw_local hf (h.away hf hx a z.1))

variable [IntegrationTheory] [GenericTheory]

omit [ZoomTheory] in
theorem loadable (hf : cabin f) (a θ) :
    Loadable o (freeze (f a) θ) where
  width := h.slice hf a θ
  symm x := hf.symm a (θ,x)
  bd := let ⟨q,hq⟩ := h.bounded hf; ⟨q, fun x => hq a (θ,x)⟩

omit h [RawTheory] [ZoomTheory] [IntegrationTheory] [GenericTheory] [Socket] in
theorem raw_apply (f : Packet b.page) (a θ x) :
    raw f a (θ,x) = L Λ (V a) (freeze (f a) θ) x := rfl

theorem raw_spin (hf : cabin f) :
    b.Moving (raw f) := by
  intro a a' φ d θ θ' eq x hx
  rw [raw_apply, raw_apply]
  exact h.spinning (φ := ⟨φ,false⟩) (h.loadable hf a θ)
    (h.loadable hf a' θ') d (h.venue_flows d) (hf.move d eq) hx

theorem raw_companion (hf : cabin f) :
    raw (companion f) = companion (raw f) := by
  refine (companion_of_match ?_).symm
  intro a θ θ' eq x hx
  have e : θ = θ' := by simpa [Shift] using eq.symm
  rw [raw_apply, raw_apply]
  exact h.spinning (φ := .real) (h.loadable hf a θ)
    (h.loadable (h.latch.companion_law.closed hf) a θ')
    .refl (h.venue_real a) (companion_match (p := f) rfl a e) hx

variable [VentTheory] [AfterTheory]

theorem raw_safe (hf : cabin f) :
    cabin (raw f) where
  symm := h.raw_sym hf
  move := h.raw_spin hf
  vault := h.raw_vault hf
  has := by
    obtain ⟨_, hp⟩ := h.bounded hf
    let d := h.rotation (Forge.showing h.latch.valid)
      Season.warm_valid (t := .mac none) (by nofun)
    exact d.lit.warm.has_driver d.venue hf.has hf.symm hp

end Balance

/-! ## Libra and tablet sums

Here is also the commuting lemma for sky integration (frozen background).
All we need is joint liftability of the family, with one cost for width.
Take spatial derivatives under integration; to pass from jets to densities,
use joint linearity. To prove liftability even with varying background we
use the polynomial relation calculus with liftability as the predicate.
-/

open EE.Spot (dm ddm)

section Trail
omit [Request] [Design] [Forecast] [Size] [Socket]

variable {X R : Type} [Reps X R]

structure Trail (r : ℝ) (Y : X → MF) : Prop where
  lift : Lifts (Function.uncurry Y)
  hol (a x) : Hol (Y a) (disc r x)

namespace Trail

variable {r : ℝ} {Y : X → MF}

theorem eval (hy : Trail r Y) {x} (hx : Lifts x) : Lifts (fun a => Y a (x a)) :=
  (LiftsOn.id.pair hx).post hy.lift

private def rel (X : Type) {R} [Reps X R] : EE.Rel KC (X → KC) where
  r _ _ := Lifts
  mono h _ := h
  add := LiftsOn.add
  mul := LiftsOn.mul
  neg := LiftsOn.neg
  zero := LiftsOn.const 0
  one := LiftsOn.const 1
  half := LiftsOn.const _

theorem smooth (hy : Trail r Y) (a x i j) :
    Hol (fun y => Y a y i j) (disc r x) :=
  fun _ h e => hy.hol a x h e i j

private theorem dm_apply (f : MF) (x i j k) :
    dm f x i j k = difZ (fun y => f y j k) x (Pi.single i 1) := rfl

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem step (hy : Trail r Y) (i) :
    Trail r (fun a x => dm (Y a) x i) where
  lift := LiftsOn.matrix fun j k => by
    simp only [Function.uncurry, dm_apply]
    have l := LiftsOn.difZ_family (A := K4) (B := KC) (U := Set.univ) (r := r) (a := Prod.snd)
      (v := fun _ : X × K4 => Pi.single i 1) (f := fun a y => Y a.1 y j k)
      (((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hy.lift).entry j k)
      (fun a _ => hy.smooth a.1 a.2 j k) LiftsOn.id.snd (.const (Pi.single i 1))
    exact l
  hol a x := fun _ h e j k => by
    simp only [dm_apply]
    exact Hol.hol_difZ_const (hy.smooth a x j k) (.disc ..) (Pi.single i 1) h e

theorem lifts_L {g : X → MF} (hy : Trail r Y) (hg : Trail r g) {x} (hx : Lifts x)
    (p : ∀ a, 0 < (-(g a (x a)).det).re) (c : KC) :
    Lifts (fun a => L c (g a) (Y a) (x a)) := by
  let P := rel X
  have v : P.mat_pi 0 0 (fun a => g a (x a)) := fun _ _ => (hg.eval hx).entry ..
  have d : Lifts (fun a => (g a (x a)).det) := P.det_pi v
  have u : Lifts (fun a => (g a (x a))⁻¹) := by
    have k := d.inv (fun a _ e => by simpa [e] using p a)
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact k.smul (.matrix (P.adjugate_pi v))
  unfold L EE.Spot.linDensity
  exact LiftsOn.matrix (P.linDensity_pi («Λ» := 0) (μ := 0)
    (u := 0) (dg := 0) (ddg := 0) (h := 0) (dh := 0) (ddh := 0)
    (LiftsOn.const c) (d.neg.csqrt (fun a _ => p a))
    v (fun _ _ => u.entry ..)
    (fun i _ _ => ((hg.step i).eval hx).entry ..)
    (fun i j _ _ => (((hg.step j).step i).eval hx).entry ..)
    (fun _ _ => (hy.eval hx).entry ..)
    (fun i _ _ => ((hy.step i).eval hx).entry ..)
    (fun i j _ _ => (((hy.step j).step i).eval hx).entry ..))

variable [IntegrationTheory] (μ : MeasureZ X) [μ.Finite]

omit [Reps X R] [ArcTheory] [IntegrationTheory] [μ.Finite] [TransferTheory] [FilterTheory] in
private theorem entry (z : X → KM) (i j) :
    integralZ μ z i j = ∫ᶻ x, z x i j ∂μ :=
  map_integralZ μ z (Matrix.entryLinearMap K KC i j)

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem integral_dm (hy : Trail r Y) (x) :
    dm (fun y => ∫ᶻ a, Y a y ∂μ) x = ∫ᶻ a, dm (Y a) x ∂μ := by
  funext i
  refine Matrix.ext fun j k => ?_
  rw [integralZ_apply, entry]
  simp only [dm_apply, entry]
  exact (hasDifZ_integralZ_finite_hol (μ := μ) (f := fun y a => Y a y j k)
    (fun a _ => hy.smooth a x j k)
    (fun y _ => ((hy.eval (.const y)).entry j k).mono (Set.subset_univ _))
    (.disc ..) (Pi.single i 1)).difZ

theorem integral_ddm (hy : Trail r Y) (x) :
    ddm (fun y => ∫ᶻ a, Y a y ∂μ) x = ∫ᶻ a, ddm (Y a) x ∂μ := by
  funext i j
  rw [integralZ_apply, integralZ_apply]
  simp only [ddm, integral_dm μ hy, integralZ_apply, integral_dm μ (step hy j)]

theorem integral_L (hy : Trail r Y) (c : KC) (g : MF) (x) :
    L c g (fun y => ∫ᶻ a, Y a y ∂μ) x = ∫ᶻ a, L c g (Y a) x ∂μ := by
  unfold L EE.Spot.linDensity
  rw [integral_dm μ hy, integral_ddm μ hy]
  have e := map_integralZ μ (fun a => (Y a x, dm (Y a) x, ddm (Y a) x))
    ((EE.linDensity_linear c (vol g x) (g x) (g x)⁻¹ (dm g x) (ddm g x)).toLinearMap.restrictScalars K)
  rw [integralZ_pair, integralZ_pair] at e
  exact e

end Trail

end Trail

namespace Balance
variable (h : Balance o e)
variable {X R : Type} [Reps X R]
include h

theorem venue_trail {a : X → Air} (ha : Lifts a) :
    Trail w (fun z => V (a z)) where
  hol _ := (h.ready _).width.hol
  lift := by
    have f := (h.accepts (t := .wall) (Forge.showing h.latch.valid) Season.warm_valid).1
    exact ((LiftsOn.id.fst.post ha).pair ((LiftsOn.const 0).pair LiftsOn.id.snd)).post
      (Hearth.Has.lifts_uncurry h.room.full.stable f)

variable [RawTheory] [ArcTheory] [TransferTheory] [FilterTheory] {f : X → Packet b.page}
variable (hf : ∀ t, Cabin o e (f t)) (hl : LiftsPacket f)
include hf hl

theorem raw_lifts : LiftsPacket (fun t => raw (f t)) := by
  have p : Trail w (fun z : X × Site _ => freeze (f z.1 z.2.1) z.2.2.1) := {
    lift := (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair
      (LiftsOn.id.fst.snd.snd.fst.pair LiftsOn.id.snd))).post hl
    hol z := (h.slice (hf z.1) _ _).hol
  }
  exact p.lifts_L (h.venue_trail LiftsOn.id.snd.fst) LiftsOn.id.snd.snd.snd
    (fun _ => (h.valid.patch _ _).pos) Λ

theorem raw_sum [GenericTheory] [IntegrationTheory] [Tabular X] :
    raw (packetSum f) = packetSum (fun t => raw (f t)) := by
  funext a ⟨θ,x⟩
  have p : Trail w (fun t => freeze (f t a) θ) := {
    lift := (LiftsOn.id.fst.pair ((LiftsOn.const a).pair
      ((LiftsOn.const θ).pair LiftsOn.id.snd))).post hl
    hol t := (h.slice (hf t) a θ).hol
  }
  exact Trail.integral_L (tabZ X) p Λ (V a) x

end Balance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer
