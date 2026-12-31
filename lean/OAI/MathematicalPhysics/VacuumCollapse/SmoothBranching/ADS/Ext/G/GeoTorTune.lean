module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorSlope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Calm calculus on discs

Finite-order regularity at price 0. The estimates are
pointwise and for discs; composition works keeping
the disc rate.

`Quiet n f x` says f is analytic at x and its derivatives through
order n (excluding order zero) have price 0 there.

`Tune S r n f` says f is
* light at rate r for the mesh of discs of rate r on S (in
  particular it lifts there);
* quiet through order **n+1** on S.

`Melody S r n f` also says f has price 0. Thus e.g. spatial
momentum coordinates throughout our optical region are a Melody;
time and longitude are only a Tune (no bound required).

If S consists of whole discs (the mesh is cozy), Tunes can also be
constructed (`of_disc`) without checking the light variation:
indeed this follows from holomorphy on discs and quietness.

At the end: optical formulas for `rehom`, `clean`, etc.; estimates in
a stage from the seed's Calm conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

namespace Tor

/-! ## At a point -/

section Quiet

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A]
variable {B : Type} [AddCommGroup B] [Prices B] [Arcs B] [Module K B]
variable {C : Type} [AddCommGroup C] [Prices C] [Arcs C] [Module K C]
variable {n m : ℕ} {f g : A → B} {x : A}

/-- Positive-order derivatives through order `n` have price 0. -/
structure Quiet (n : ℕ) (f : A → B) (x : A) : Prop where
  hol : HolAt f x
  price (m : ℕ) : m < n → ∀ ⦃v : Fin (m+1) → A⦄, Price 0 v →
    Price 0 (iterZ (m+1) f x v)

namespace Quiet

theorem zero (h : HolAt f x) : Quiet 0 f x :=
  ⟨h, fun _ e => False.elim (Nat.not_lt_zero _ e)⟩

theorem mono (h : Quiet n f x) (l : m ≤ n) : Quiet m f x :=
  ⟨h.hol, fun _ i => h.price _ (Nat.lt_of_lt_of_le i l)⟩

theorem price_diff (h : Quiet (n+1) f x) {v} (hv : Price 0 v) :
    Price 0 (difZ f x v) :=
  h.price 0 (Nat.zero_lt_succ _) (v := fun _ => v) (fun _ => hv)

theorem step (h : HolAt f x)
    (p : ∀ v, Price 0 v → Price 0 (difZ f x v))
    (d : ∀ v, Price 0 v → Quiet n (fun y => difZ f y v) x) :
    Quiet (n+1) f x := by
  refine ⟨h, fun m hm v hv => ?_⟩
  rw [iterZ_succ']
  cases m with
  | zero => exact p _ (hv _)
  | succ m => exact (d _ (hv _)).price _ (Nat.lt_of_succ_lt_succ hm) (fun _ => hv _)

variable [Cart A] [Cart B] [Cart C]

open Filter

theorem congr (h : Quiet n f x) (e : f =ᶠ[nhdsZ x] g) : Quiet n g x :=
  ⟨h.hol.congr e, fun _ i _ hv => iterZ_congr e _ _ ▸ h.price _ i hv⟩

variable [ArcTheory]

theorem diff (h : Quiet (n+1) f x) {v} (hv : Price 0 v) :
    Quiet n (fun y => difZ f y v) x := by
  refine ⟨h.hol.holAt_difZ_const _, fun m hm w hw => ?_⟩
  have p : Price 0 (Fin.snoc (α := fun _ => A) w v) :=
    Fin.lastCases (by rw [Fin.snoc_last]; exact hv)
      (fun _ => by rw [Fin.snoc_castSucc]; exact hw _)
  have t := h.price (m+1) (Nat.succ_lt_succ hm) p
  rw [iterZ_succ', Fin.snoc_last] at t
  simpa only [Fin.snoc_castSucc] using t

theorem add (h : Quiet n f x) (k : Quiet n g x) :
    Quiet n (fun y => f y + g y) x := by
  refine ⟨h.hol.add k.hol, fun _ i _ hv => ?_⟩
  rw [h.hol.iterZ_add k.hol]
  exact (h.price _ i hv).add (k.price _ i hv)

theorem sum {ι : Type} {s : Finset ι} {f : ι → A → B}
    (h : ∀ i ∈ s, Quiet n (f i) x) :
    Quiet n (fun y => ∑ i ∈ s, f i y) x := by
  have g := fun i hi => (h i hi).hol
  refine ⟨.sum g, fun _ j _ hv => ?_⟩
  rw [HolAt.iterZ_sum g]
  exact .sum fun i hi => (h i hi).price _ j hv

theorem sub (h : Quiet n f x) (k : Quiet n g x) :
    Quiet n (fun y => f y - g y) x := by
  refine ⟨h.hol.sub k.hol, fun _ i _ hv => ?_⟩
  rw [h.hol.iterZ_sub k.hol]
  exact (h.price _ i hv).sub (k.price _ i hv)

theorem linear (h : Quiet n f x) (L : B →ₗ[K] C)
    (p : ∀ v, Price 0 v → Price 0 (L v)) :
    Quiet n (fun y => L (f y)) x := by
  refine ⟨h.hol.linear L, fun _ i _ hv => ?_⟩
  rw [h.hol.iterZ_linear]
  exact p _ (h.price _ i hv)

theorem pair {g : A → C} (h : Quiet n f x) (k : Quiet n g x) :
    Quiet n (fun y => (f y,g y)) x := by
  refine ⟨h.hol.pair k.hol, fun _ i _ hv => ?_⟩
  rw [h.hol.iterZ_pair k.hol]
  exact ⟨h.price _ i hv, k.price _ i hv⟩

theorem smul {c : A → K} (h : Quiet n c x) (k : Quiet n f x)
    (p : Price 0 (c x)) (q : Price 0 (f x)) :
    Quiet n (fun y => c y • f y) x := by
  induction n generalizing c f with
  | zero => exact zero (h.hol.smul k.hol)
  | succ n ih =>
    refine step (h.hol.smul k.hol) (fun v hv => ?_) (fun v hv => ?_)
    · rw [h.hol.difZ_smul k.hol]
      exact (((h.price_diff hv).smul q).add (p.smul (k.price_diff hv))).mono (zero_add _).ge
    refine ((ih (h.diff hv) (k.mono (Nat.le_succ _)) (h.price_diff hv) q).add
      (ih (h.mono (Nat.le_succ _)) (k.diff hv) p (k.price_diff hv))).congr ?_
    filter_upwards [h.hol.eventually,k.hol.eventually] with _ a b
    exact (a.difZ_smul b v).symm

theorem comp {g : B → C} (k : Quiet n g (f x)) (h : Quiet n f x) :
    Quiet n (fun y => g (f y)) x := by
  induction n generalizing g with
  | zero => exact zero (k.hol.comp h.hol)
  | succ n ih =>
    refine step (k.hol.comp h.hol) (fun v hv => ?_) (fun v hv => ?_)
    · rw [k.hol.difZ_comp h.hol]
      exact k.price_diff (h.price_diff hv)
    let := Fintype.ofFinite (Cart.Index B)
    have term (i : Cart.Index B) :
        Quiet n (fun y => Cart.coord (difZ f y v) i • difZ g (f y) (Cart.unit i)) x :=
      ((h.diff hv).linear ((LinearMap.proj i).comp Cart.coord.toLinearMap)
        (fun _ p => Cart.price_coord.mpr p i)).smul
        (ih (k.diff (Cart.price_unit i)) (h.mono (Nat.le_succ _)))
        (Cart.price_coord.mpr (h.price_diff hv) i)
        (k.price_diff (Cart.price_unit i))
    refine (sum (s := Finset.univ) (fun i _ => term i)).congr ?_
    filter_upwards [h.hol.eventually, h.hol.contAtZ.tendsto.eventually k.hol.eventually] with _ a b
    simp only [← b.difZ_dir_smul, ← b.difZ_dir_sum, Cart.sum_coord, b.difZ_comp a]

theorem wide (h : Hol f (disc 0 x))
    (p : ∀ y ∈ disc 0 x, Price 0 (f y - f x)) :
    Quiet n f x := by
  have k : HolAt f x := ⟨_, h⟩
  refine ⟨k, fun m _ _ hv => ?_⟩
  have e := (h.sub (.const _)).price_iterZ_disc' p mem_disc_self (m+1) hv
  rwa [k.iterZ_sub (.const _), iterZ_const_succ, sub_zero, sub_zero, mul_zero, add_zero] at e

omit [Cart A] [ArcTheory] in
theorem const (b : B) : Quiet n (fun _ => b) x :=
  ⟨.const _, fun _ _ _ _ => by rw [iterZ_const_succ]; exact .zero⟩

end Quiet
end Quiet

/-! ## With discs -/

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Cart A]
  {A₀ : Type} [Reps A A₀]
variable {B : Type} [AddCommGroup B] [Prices B] [Arcs B] [Module K B]
  {B₀ : Type} [Reps B B₀]
variable {C : Type} [AddCommGroup C] [Prices C] [Arcs C] [Module K C]
  {C₀ : Type} [Reps C C₀]
variable {S : Set A} {r q : ℝ} {n m : ℕ} {f g : A → B} {x : A}

/-- Light at rate `r` and quiet through order `n+1`. -/
structure Tune (S : Set A) (r : ℝ) (n : ℕ) (f : A → B) : Prop extends
    Light (Mesh.disc r S).pad r f where
  quiet {x : A} : x ∈ S → Quiet (n+1) f x

structure Melody (S : Set A) (r : ℝ) (n : ℕ) (f : A → B) : Prop extends
    Tune S r n f where
  price {x : A} : x ∈ S → Price 0 (f x)

theorem Tune.melody (h : Tune S r n f) (p : ∀ x ∈ S, Price 0 (f x)) :
    Melody S r n f :=
  ⟨h,p _⟩

theorem Melody.star (h : Melody S r n f) : Star (Mesh.disc r S).pad r f :=
  ⟨h.toLight, h.price⟩

theorem Melody.fringe (h : Melody S r n f) : Fringe (Mesh.disc r S).pad 0 f :=
  h.star.fringe

theorem Tune.down (h : Tune S r n f) (l : m ≤ n) : Tune S r m f :=
  ⟨h.toLight, fun hx => (h.quiet hx).mono (Nat.succ_le_succ l)⟩

theorem Melody.down (h : Melody S r n f) (l : m ≤ n) : Melody S r m f :=
  ⟨h.toTune.down l,h.price⟩

omit [Module K B] in
theorem Light.hol (h : Light (Mesh.disc r S).pad q f)
    (c : (Mesh.disc r S).Cozy) (hx : x ∈ S) : Hol f (disc r x) :=
  fun _ a m => h.arc (c.path hx a m)

omit [Module K B] in
theorem Light.high (h : Light (Mesh.disc r S).pad q f)
    (c : (Mesh.disc r S).Cozy) {y} (hx : x ∈ S) (hy : y ∈ disc r x) :
    High q (f y - f x) := by
  obtain ⟨p,hp,hd⟩ := mem_disc.mp hy
  let v := mon (-(p-r)) • (y-x)
  have hv : Price r v := ((Price.mon _).smul hd).mono (by rarith)
  have t : mon (p-r) ∈ delta := (Price.mon _).high (sub_pos.mpr hp)
  have w : x + mon (p-r) • v = y := by
    unfold v
    rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel]
  have k := h.change (c.path hx (Arc.line x v) (mapsTo_line_disc x hv)) t
  rwa [w, zero_smul, add_zero] at k

variable [Cart B] [Cart C]

theorem Tune.const (b : B) : Tune S r n (fun _ => b) :=
  ⟨.const b, fun _ => .const b⟩

theorem Melody.const {b : B} (p : Price 0 b) : Melody S r n (fun _ => b) :=
  ⟨.const b, fun _ => p⟩

variable [ArcTheory]

theorem Tune.id : Tune S r n (fun x => x) :=
  ⟨.id, fun _ => .wide .id (fun _ hy => (mem_disc.mp hy).price)⟩

theorem Tune.comp {T : Set B} {g : B → C} (k : Tune T r n g)
    (h : Tune S r n f) (m : MapsTo f S T) :
    Tune S r n (fun x => g (f x)) :=
  ⟨k.toLight.comp (h.map m), fun hx => (k.quiet (m hx)).comp (h.quiet hx)⟩

theorem Melody.comp {T : Set B} {g : B → C} (k : Melody T r n g)
    (h : Tune S r n f) (m : MapsTo f S T) :
    Melody S r n (fun x => g (f x)) :=
  ⟨k.toTune.comp h m, fun hx => k.price (m hx)⟩

theorem Tune.mono {U : Set A} (h : Tune S r n f) (m : U ⊆ S) : Tune U r n f :=
  h.comp .id m

theorem Melody.mono {U : Set A} (h : Melody S r n f) (m : U ⊆ S) : Melody U r n f :=
  h.comp .id m

/-- Build from liftability, disc holomorphy and quietness. -/
theorem Tune.of_disc (c : (Mesh.disc q S).Cozy) (le : q ≤ r)
    (l : LiftsOn f S) (d : ∀ x ∈ S, Hol f (disc q x))
    (k : ∀ x ∈ S, Quiet (n+1) f x) : Tune S r n f where
  lift := l
  arc e := d _ e.zero e.plot.1 fun _ ht => mem_disc.mpr ((e.plot.2 ht).mono le)
  change e _ ht := ((d _ e.zero).high_sub_of_difZ
    (fun _ hz _ => (k _ (c.sub e.zero hz)).price_diff)
    ((e.plot.2 ht).mono le) mem_disc_self (e.plot.2 ht)).mono (zero_add _).ge
  quiet := k _

theorem Tune.narrow (h : Tune S q n f) (c : (Mesh.disc q S).Cozy) (le : q ≤ r) :
    Tune S r n f :=
  of_disc c le h.lift (fun _ => h.hol c) (fun _ => h.quiet)

theorem Melody.narrow (h : Melody S q n f) (c : (Mesh.disc q S).Cozy) (le : q ≤ r) :
    Melody S r n f :=
  ⟨h.toTune.narrow c le, h.price⟩

theorem Light.tune (h : Light (Mesh.disc 0 S).pad 0 f)
    (c : (Mesh.disc 0 S).Cozy) (hr : 0 ≤ r) : Tune S r n f :=
  Tune.of_disc c hr h.lift (fun _ => h.hol c)
    (fun _ hx => .wide (h.hol c hx) (fun _ hy => (h.high c hx hy).price))

theorem Melody.of_zero (h : Fringe (Mesh.disc 0 S).pad 0 f)
    (c : (Mesh.disc 0 S).Cozy) (hr : 0 ≤ r) : Melody S r n f :=
  ⟨(fringe_light h).tune c hr,h.price⟩

theorem Melody.stored [Deck A] {b : A} (h : Stored 0 q b f) (k : Calm f)
    (le : q ≤ r) (hn : n < 1000) : Melody univ r n f :=
  ⟨Tune.of_disc Mesh.cozy_disc_univ le h.lift (fun x _ => h.hol x)
    (fun x _ => ⟨⟨_,h.hol x⟩, fun _ hm => k (Nat.le_trans hm hn) x⟩),
    fun _ => h.price _⟩

theorem Tune.pair {g : A → C} (h : Tune S r n f) (k : Tune S r n g) :
    Tune S r n (fun x => (f x,g x)) :=
  ⟨h.toLight.pair k.toLight, fun hx => (h.quiet hx).pair (k.quiet hx)⟩

theorem Melody.pair {g : A → C} (h : Melody S r n f) (k : Melody S r n g) :
    Melody S r n (fun x => (f x,g x)) :=
  ⟨h.toTune.pair k.toTune, fun hx => (h.price hx).pair (k.price hx)⟩

section

variable {ι : Type} [Finite ι]

theorem Tune.fst {u : A → B × C} (h : Tune S r n u) :
    Tune S r n (fun x => (u x).1) :=
  ⟨h.toLight.fst, fun hx => (h.quiet hx).linear (LinearMap.fst ..) (fun _ hp => hp.fst)⟩

theorem Melody.fst {u : A → B × C} (h : Melody S r n u) :
    Melody S r n (fun x => (u x).1) :=
  ⟨h.toTune.fst, fun hx => (h.price hx).fst⟩

theorem Tune.snd {u : A → B × C} (h : Tune S r n u) :
    Tune S r n (fun x => (u x).2) :=
  ⟨h.toLight.snd, fun hx => (h.quiet hx).linear (LinearMap.snd ..) (fun _ hp => hp.snd)⟩

theorem Melody.snd {u : A → B × C} (h : Melody S r n u) :
    Melody S r n (fun x => (u x).2) :=
  ⟨h.toTune.snd, fun hx => (h.price hx).snd⟩

theorem Tune.apply {u : A → ι → B} (h : Tune S r n u) (i : ι) :
    Tune S r n (fun x => u x i) :=
  ⟨h.toLight.apply i, fun hx => (h.quiet hx).linear (LinearMap.proj i) (fun _ hp => hp.apply i)⟩

theorem Melody.apply {u : A → ι → B} (h : Melody S r n u) (i : ι) :
    Melody S r n (fun x => u x i) :=
  ⟨h.toTune.apply i, fun hx => (h.price hx).apply i⟩

variable {u : A → ι → B}

theorem Tune.pi (h : ∀ i, Tune S r n (fun x => u x i)) :
    Tune S r n u := by
  refine ⟨.pi (fun i => (h i).toLight), fun hx => ?_⟩
  have k := fun i => (h i).quiet hx
  have a := holAt_pi_iff.mpr fun i => (k i).hol
  refine ⟨a, fun _ hm _ hv i => ?_⟩
  rw [← a.iterZ_apply]
  exact (k i).price _ hm hv

theorem Melody.pi (h : ∀ i, Melody S r n (fun x => u x i)) :
    Melody S r n u :=
  ⟨.pi (fun i => (h i).toTune), fun hx i => (h i).price hx⟩

end

theorem Tune.congr (h : Tune S r n f) (c : (Mesh.disc r S).Cozy)
    (e : EqOn f g S) : Tune S r n g :=
  of_disc c le_rfl (h.lift.congr e)
    (fun _ hx => (h.hol c hx).congr (e.mono (c.sub hx)))
    (fun _ hx => (h.quiet hx).congr (eventually_nhdsZ_iff.mpr
      ⟨r+1, fun _ hp => e (c.sub hx (hp.high (lt_add_one r)))⟩))

theorem Melody.congr (h : Melody S r n f) (c : (Mesh.disc r S).Cozy)
    (e : EqOn f g S) : Melody S r n g :=
  ⟨h.toTune.congr c e, fun hx => e hx ▸ h.price hx⟩

/-! ## Module operations -/

variable [AddCommGroup B₀] [Module ℝ B₀] [RepsCart B B₀]

section
variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {u v : I → B}
omit [ArcTheory]

theorem Light.plus (h : Light P r u) (k : Light P r v) :
    Light P r (fun x => u x + v x) :=
  ⟨h.lift.add k.lift, fun e => (h.arc e).add (k.arc e),
    fun e _ ht => by rw [add_sub_add_comm]; exact (h.change e ht).add (k.change e ht)⟩

theorem Light.minus (h : Light P r u) (k : Light P r v) :
    Light P r (fun x => u x - v x) :=
  ⟨h.lift.sub k.lift, fun e => (h.arc e).sub (k.arc e),
    fun e _ ht => by rw [sub_sub_sub_comm]; exact (h.change e ht).sub (k.change e ht)⟩

theorem Star.plus (h : Star P r u) (k : Star P r v) :
    Star P r (fun x => u x + v x) :=
  ⟨h.toLight.plus k.toLight, fun hx => (h.price hx).add (k.price hx)⟩

theorem Star.minus (h : Star P r u) (k : Star P r v) :
    Star P r (fun x => u x - v x) :=
  ⟨h.toLight.minus k.toLight, fun hx => (h.price hx).sub (k.price hx)⟩

theorem Star.smul {w : I → K} (h : Star P r w) (k : Star P r v) :
    Star P r (fun x => w x • v x) where
  lift := h.lift.smul k.lift
  arc e := (h.arc e).smul (k.arc e)
  price hx := ((h.price hx).smul (k.price hx)).mono (zero_add _).ge
  change e _ ht := by
    have a := ((h.change e ht).smul_price (k.price (e.maps ht))).mono (add_zero _).ge
    have b := ((h.price e.zero).smul_high (k.change e ht)).mono (zero_add _).ge
    rw [sub_smul] at a
    rw [smul_sub] at b
    simpa only [sub_add_sub_cancel] using a.add b

end

theorem Tune.add (h : Tune S r n f) (k : Tune S r n g) :
    Tune S r n (fun x => f x + g x) :=
  ⟨h.toLight.plus k.toLight, fun hx => (h.quiet hx).add (k.quiet hx)⟩

theorem Melody.add (h : Melody S r n f) (k : Melody S r n g) :
    Melody S r n (fun x => f x + g x) :=
  ⟨h.toTune.add k.toTune, fun hx => (h.price hx).add (k.price hx)⟩

theorem Tune.sub (h : Tune S r n f) (k : Tune S r n g) :
    Tune S r n (fun x => f x - g x) :=
  ⟨h.toLight.minus k.toLight, fun hx => (h.quiet hx).sub (k.quiet hx)⟩

theorem Melody.sub (h : Melody S r n f) (k : Melody S r n g) :
    Melody S r n (fun x => f x - g x) :=
  ⟨h.toTune.sub k.toTune, fun hx => (h.price hx).sub (k.price hx)⟩

theorem Melody.smul {c : A → K} (h : Melody S r n c) (k : Melody S r n g) :
    Melody S r n (fun x => c x • g x) where
  toLight := (h.star.smul k.star).toLight
  quiet hx := (h.quiet hx).smul (k.quiet hx) (h.price hx) (k.price hx)
  price := (h.star.smul k.star).price

theorem Melody.neg (h : Melody S r n g) : Melody S r n (fun x => -(g x)) := by
  simpa only [zero_sub] using (Melody.const .zero).sub h

theorem Melody.mul {c d : A → K} (h : Melody S r n c) (k : Melody S r n d) :
    Melody S r n (fun x => c x * d x) :=
  h.smul k

theorem Melody.sum {ι : Type} {s : Finset ι} {f : ι → A → B}
    (h : ∀ i ∈ s, Melody S r n (f i)) : Melody S r n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem Melody.coord (h : Melody S r n f) :
    Melody S r n (fun x => Cart.coord (f x)) where
  lift := h.lift.coord
  arc e := (h.arc e).linear Cart.coord.toLinearMap
  price hx := Cart.price_coord.mpr (h.price hx)
  change e _ ht := by
    obtain ⟨p,a,b⟩ := h.change e ht
    exact ⟨p,a, by rw [← map_sub]; exact Cart.price_coord.mpr b⟩
  quiet hx := (h.quiet hx).linear Cart.coord.toLinearMap (fun _ p => Cart.price_coord.mpr p)

/-! ## Differentiation -/

variable [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]

/-- Light implies derivative also liftable and bounded. -/
theorem Light.diff (h : Light (Mesh.disc r S).pad q f) (c : (Mesh.disc r S).Cozy)
    {v} (hv : Price 0 v) :
    Fringe (Mesh.disc r S).pad (q-r) (fun x => difZ f x v) := by
  have t := Fringe.diff_of_mesh (f := fun x y => f y - f x) (p := q) c .id (.const hv)
    (fun _ hx => (h.hol c hx).sub (.const _)) (fun _ hy k =>
      ((h.comp hy).minus h).fringe fun x hx => (h.high c hx (k x hx)).price)
  rw [add_zero] at t
  refine t.congr fun x hx => ?_
  have g : HolAt f x := ⟨_, h.hol c hx⟩
  beta_reduce
  rw [g.difZ_sub (.const _), difZ_const, sub_zero]

theorem Tune.diff (h : Tune S r (n+1) f) (c : (Mesh.disc r S).Cozy)
    {v} (hv : Price 0 v) :
    Melody S r n (fun x => difZ f x v) :=
  ⟨of_disc c le_rfl (h.toLight.diff c hv).lift
    (fun _ hx => (h.hol c hx).hol_difZ_const (.disc ..) _)
    (fun _ hx => (h.quiet hx).diff hv), fun hx => (h.quiet hx).price_diff hv⟩

theorem Tune.diff_comp (h : Tune S r (n+1) f) (c : (Mesh.disc r S).Cozy)
    {U : Set C} (d : (Mesh.disc r U).Cozy) {u v : C → A}
    (hu : Tune U r n u) (m : MapsTo u U S) (hv : Melody U r n v) :
    Melody U r n (fun y => difZ f (u y) (v y)) := by
  let := Fintype.ofFinite (Cart.Index A)
  refine (Melody.sum (s := Finset.univ) (fun i _ =>
    (hv.coord.apply i).smul ((h.diff c (Cart.price_unit i)).comp hu m))).congr d ?_
  intro y hy
  have a := (h.quiet (m hy)).hol
  simp only [← a.difZ_dir_smul, ← a.difZ_dir_sum, Cart.sum_coord]

end Tor

/-! ## On optical variables -/

namespace TS

theorem price_tick : Price 0 (tick : TS K) := ⟨.one,.zero,.zero⟩

private theorem price_single (i : Fin 3) : Price 0 (Pi.single i 1 : KV 3) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem price_ex (i : Fin 3) : Price 0 (ex i) :=
  ⟨.zero,price_single i,.zero⟩

theorem price_ep (i : Fin 3) : Price 0 (ep i) :=
  ⟨.zero,.zero,price_single i⟩

/-- Through this region, the formulas use only stable denominators. -/
def water : Set (TS K) := {z | z.Well}

variable {r : ℝ}

theorem cozy_water (hr : 0 ≤ r) : (Mesh.disc r water).Cozy :=
  Mesh.cozy_disc fun _ hx _ hy => Well.near hx ((mem_disc.mp hy).mono hr)

end TS

open Tor TS
variable {r p : ℝ} {U : Set (TS K)} {A Q : TS K → K}

theorem rehom_add (A B : TS K → K) : rehom (A+B) = rehom A + rehom B :=
  funext fun _ => mul_add _ _ _

theorem rehom_smul (A : TS K → K) (t : K) :
    rehom (t • A) = t • rehom A :=
  funext fun _ => mul_left_comm _ _ _

theorem clean_smul (A : TS K → K) (t : K) :
    clean (t • A) = t • clean A := by
  funext z
  simp only [Pi.smul_apply, clean, rehom_smul]
  simp only [Pi.smul_def, smul_eq_mul, difZ_times, mul_sub]

variable [ArcTheory]

theorem clean_add {z : TS K} (h : HolAt (rehom A) z.foot) (k : HolAt (rehom Q) z.foot) :
    clean (A+Q) z = clean A z + clean Q z := by
  simp only [clean, rehom_add]
  simp only [Pi.add_def]
  rw [h.difZ_add k, add_sub_add_comm, add_sub_add_comm]

theorem clean_linear (h : ∀ z, HolAt A z) (k : ∀ z, HolAt Q z)
    {z : TS K} (hz : z.2.2 0 ≠ 0) (t : K) :
    clean (A + t • Q) z = clean A z + t • clean Q z := by
  rw [clean_add, clean_smul, Pi.smul_apply]
  · exact holAt_rehom hz (h _)
  · rw [rehom_smul]
    exact (HolAt.const t).smul (holAt_rehom hz (k _))

namespace Fringe

variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {M : Mesh (TS K)}

theorem grad (h : Fringe M.pad p A) (c : M.Cozy) :
    Fringe M.pad (p-M.cost) (gradTS A) :=
  (h.diff c price_tick).pair ((Fringe.pi fun i => h.diff c (price_ex i)).pair
    (Fringe.pi fun i => h.diff c (price_ep i)))

theorem ham (h : Fringe M.pad p A) (c : M.Cozy) :
    Fringe M.pad (p-M.cost) (TS.ham A) :=
  let d := h.grad c
  (Fringe.const .zero).pair (d.snd.snd.pair d.snd.fst.neg)

variable {F : I × TS K → K}

theorem grad_right (h : Fringe (P.prod M.pad) p F) (c : M.Cozy) :
    Fringe (P.prod M.pad) (p-M.cost)
      (fun x => gradTS (fun z => F (x.1,z)) x.2) :=
  (h.diff_right c price_tick).pair ((Fringe.pi fun i => h.diff_right c (price_ex i)).pair
    (Fringe.pi fun i => h.diff_right c (price_ep i)))

theorem rehom_right (h : Fringe (P.prod (Mesh.disc r water).pad) p F) (hr : 0 ≤ r) :
    Fringe (P.prod (Mesh.disc r water).pad) p
      (fun x => rehom (fun z => F (x.1,z)) x.2) :=
  let id := Light.id (r := r) (S := water)
  let g := (id.snd.snd.apply 0).fringe (fun _ hx => (show Well _ from hx).mom 0)
  let m := (id.west hr (fun _ hx => hx)).map (S := water) fun _ hx => Well.west hx
  (g.neg.right.mul (h.comp (.pair .left (m.comp .right)))).mono (zero_add _).ge

theorem clean_right (h : Fringe (P.prod (Mesh.disc r water).pad) p F) (hr : 0 ≤ r) :
    Fringe (P.prod (Mesh.disc r water).pad) (p-r)
      (fun x => clean (fun z => F (x.1,z)) x.2) :=
  let g := h.rehom_right hr
  let id := Light.id (r := r) (S := water)
  let m := Pad.Map.left (P := P) |>.pair
    ((id.foot.map (S := water) (fun _ hx => Well.foot hx)).comp .right)
  let d := (id.minus id.foot).fringe (fun _ hx => Well.price_sub_foot hx)
  ((g.sub (g.comp m)).mono (sub_le_self _ hr)).sub
    ((g.diff_right_comp (cozy_water hr) m d.right).mono (by rw [add_zero]; exact le_rfl))

end Fringe

namespace Tor

variable {n : ℕ}

theorem Tune.grad (h : Tune U r (n+1) A) (c : (Mesh.disc r U).Cozy) :
    Melody U r n (gradTS A) :=
  (h.diff c price_tick).pair ((Melody.pi fun i => h.diff c (price_ex i)).pair
    (Melody.pi fun i => h.diff c (price_ep i)))

theorem Tune.ham (h : Tune U r (n+1) A) (c : (Mesh.disc r U).Cozy) :
    Melody U r n (TS.ham A) :=
  let d := h.grad c
  (Melody.const .zero).pair (d.snd.snd.pair d.snd.fst.neg)

theorem Tune.castTo (h : Tune U r (n+1) A) (c : (Mesh.disc r U).Cozy) :
    Tune U r n (TS.castTo A) :=
  let i := Tune.id (S := U) (r := r) (n := n)
  i.fst.pair ((i.snd.fst.add (h.grad c).toTune.snd.snd).pair i.snd.snd)

theorem Melody.rehom (h : Melody water r n A) (hr : 0 ≤ r) :
    Melody water r n (G.rehom A) :=
  let w := (Light.id.west le_rfl (fun _ hx => hx)).tune (n := n) (cozy_water le_rfl) hr
  let p := (Tune.id (S := water) (r := r) (n := n)).snd.snd.melody (fun _ hx => Well.mom hx)
  (p.apply 0).neg.mul (h.comp w (fun _ hx => Well.west hx))

theorem Melody.clean (h : Melody water r (n+1) A) (hr : 0 ≤ r) :
    Melody water r n (G.clean A) :=
  let c := cozy_water hr
  let f := Light.id.foot.tune (n := n) (cozy_water le_rfl) hr
  let m : MapsTo foot water water := fun _ hx => Well.foot hx
  let d := (Tune.id.sub f).melody (fun _ hx => Well.price_sub_foot hx)
  let g := h.rehom hr
  let k := g.down (Nat.le_succ _)
  (k.sub (k.comp f m)).sub (g.diff_comp c c f m d)

variable [ElemTheory]

theorem Melody.I (hr : 0 ≤ r) : Melody water r n TS.I :=
  (Melody.of_zero fringe_I cozy_daylight hr).mono (fun _ hx => (show Well _ from hx).crown)

theorem Melody.c (hr : 0 ≤ r) : Melody water r n TS.c :=
  (Melody.of_zero fringe_c cozy_daylight hr).mono (fun _ hx => (show Well _ from hx).crown)

theorem Melody.target {b : Booth K}
    (h : Melody water r n Q) (f : Melody univ r n b.freq) (hr : 0 ≤ r) :
    Melody water r n (b.target Q) :=
  ((I hr).mul (f.comp (Tune.id.fst.pair (c hr).toTune) (mapsTo_univ ..))).add h

end Tor

namespace Stage.Good

variable {s : Stage} (h : s.Good)
include h

theorem melody_freq (hr : σG/1000 ≤ r) : Melody univ r 999 s.seed.freq :=
  .stored h.ready.freq h.low.freq hr (by decide)

theorem melody_a (hr : σG/1000 ≤ r) : Melody water r 999 s.seed.a :=
  ((Melody.stored h.ready.face h.low.face hr (by decide)).mono (subset_univ _)).rehom
    (by rarith [hr])

theorem melody_hi (hr : σG/1000 ≤ r) : Melody water r 998 s.seed.hi :=
  ((Melody.stored h.ready.loft h.low.loft hr (by decide)).mono (subset_univ _)).clean
    (by rarith [hr])

theorem melody_target [ElemTheory] (hr : σG/1000 ≤ r) :
    Melody water r 998 (s.seed.target s.seed.hi) :=
  (h.melody_hi hr).target ((h.melody_freq hr).down (by decide)) (by rarith [hr])

end Stage.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
