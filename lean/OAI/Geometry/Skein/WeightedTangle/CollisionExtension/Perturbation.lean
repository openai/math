import OAI.Geometry.Skein.FramedFamily.DiffeomorphismStability
import OAI.Geometry.Skein.FramedFamily.TransverseVelocity
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.AmbientMaps
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.LocalStrands

/-!
A compactly supported ambient isotopy perturbs a plot into general position with transverse double
points.
-/

/-! Arc parameterizations for intrinsic exterior wires. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

abbrev LocalArc (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) := P.E × ℝ → M.inside.X

/-- Parameterize at y, including all wire velocities. -/
def Records (c : LocalArc P M) (p : P) (y : M.inside.X) (w : Frame (Inner M)) :=
  ∃ z : ℝ, SmoothAt ((vec P.E).prod R) (Inner M) c (p.val, z) ∧ c (p.val, z) = y ∧
    ∀ v, w y v = 0 → ∃ t : ℝ, derivAt R (Inner M) (fun r => c (p.val, r)) z t = v

private abbrev SliceModel := R.prod (TangleCategory.Euclidean 2)

variable {p : P} {x : M.inside.X}
variable {f : P.E × M.inside.X → Plane}

private lemma slice_chart {g : M.inside.X → Plane}
    (h : SmoothAt (Inner M) (TangleCategory.Euclidean 2) g x)
      (s : Surjective (derivAt (Inner M) (TangleCategory.Euclidean 2) g x)) :
    ∃ b : M.inside.X → ℝ, LocalDiffeoAt (Inner M) CollisionExtension.SliceModel
      (fun y => (b y, g y)) x := by
  obtain ⟨b, r⟩ := h.split s
  let e : ModelSpace (TangleCategory.Euclidean 1) ≃L[ℝ] ℝ := (LinearEquiv.ofFinrankEq _ _
    ((TangleCategory.Euclidean 1).atlas.dim.trans R.atlas.dim.symm)).toContinuousLinearEquiv
  have a (x) : LocalDiffeoAt (TangleCategory.Euclidean 1) R e x :=
    localDiffeoAt_diffeo (A := TangleCategory.Euclidean 1) (B := R) e.toDiffeomorph x
  exact ⟨fun z => e (b z), LocalDiffeoAt.comp
    (B := (TangleCategory.Euclidean 1).prod (TangleCategory.Euclidean 2)) (C := CollisionExtension.SliceModel) (g := Prod.map e id) (f := fun y => (b y, g y)) (x := x)
    ((a (b x)).prod (localDiffeoAt_id (A := TangleCategory.Euclidean 2))) r⟩

private def traceArc (k : P.E × CollisionExtension.SliceModel.X → M.inside.X) : LocalArc P M :=
  fun z => k (z.1, z.2, (0 : Plane))

private lemma trace_records {w : Frame (Inner M)} {g : M.inside.X → Plane}
    {b : M.inside.X → ℝ}
    {k : P.E × CollisionExtension.SliceModel.X → M.inside.X}
    (h : SmoothAt (Inner M) CollisionExtension.SliceModel (fun y => (b y, g y)) x)
    (a : SmoothAt ((vec P.E).prod CollisionExtension.SliceModel) (Inner M) k (p.val, b x, g x))
    (e : (fun y => k (p.val, b y, g y)) =ᶠ[𝓝 x] id)
    (z : g x = 0) (wg : derivAt (Inner M) (TangleCategory.Euclidean 2) g x = w x) :
    Records (traceArc k) p x w := by
  have a' := a
  rw [z] at a'
  refine ⟨b x, SmoothAt.comp (A := (vec P.E).prod R)
    (B := (vec P.E).prod CollisionExtension.SliceModel) (C := Inner M) (x := (p.val, b x)) (f := fun u => (u.1, u.2, (0 : Plane))) (g := k) a'
    (smoothAt_fst.pair (smoothAt_snd.pair (smoothAt_const _))), ?_, ?_⟩
  · change k _ = x
    rw [← z]; exact e.eq_of_nhds
  intro v hv
  refine ⟨derivAt (Inner M) R b x v, ?_⟩
  have eq := a.slice.d_comp h
  erw [d_congr e, d_id, h.fst.d_pair h.snd, z, wg] at eq
  have j : SmoothAt R CollisionExtension.SliceModel (fun t => (t, (0 : Plane))) (b x) :=
    smoothAt_id.pair (smoothAt_const _)
  change derivAt R (Inner M) ((fun y => k (p.val, y)) ∘ (fun t => (t, (0 : Plane)))) _ _ = _
  erw [a'.slice.d_comp j,
    (smoothAt_id (A := R) (x := b x)).d_pair (smoothAt_const (B := TangleCategory.Euclidean 2) (0 : Plane)), d_id, d_const]
  have ev := DFunLike.congr_fun eq.symm v
  change derivAt CollisionExtension.SliceModel (Inner M) (fun y => k (p.val, y)) (b x, (0 : Plane))
    (derivAt (Inner M) R b x v, w x v) = v at ev
  rw [hv] at ev
  exact ev

private lemma trace_make
    (h : SmoothAt ((vec P.E).prod (Inner M)) (TangleCategory.Euclidean 2) f (p.val, x))
    (s : Surjective (derivAt (Inner M) (TangleCategory.Euclidean 2) (fun y => f (p.val, y)) x)) :
    ∃ c, ∀ᶠ z : P × M.inside.X in 𝓝 (p, x), ∀ w : Frame (Inner M),
      f (z.1.val, z.2) = 0 → derivAt (Inner M) (TangleCategory.Euclidean 2)
        (fun y => f (z.1.val, y)) z.2 = w z.2 →
      Records c z.1 z.2 w := by
  obtain ⟨g, e⟩ := slice_chart h.slice s
  have hg := e.smoothAt.fst
  let G : P.E × M.inside.X → CollisionExtension.SliceModel.X := fun z => (g z.2, f z)
  have b : SmoothAt ((vec P.E).prod (Inner M)) CollisionExtension.SliceModel G (p.val, x) :=
    (SmoothAt.comp (f := Prod.snd) hg smoothAt_snd).pair h
  have i := b.localDiffeoAt_over e
  let k y := (i.inv y).2
  have sk :
      SmoothAt ((vec P.E).prod CollisionExtension.SliceModel) (Inner M) k («over» G (p.val, x)) :=
    i.localDiffeoAt_inv.smoothAt.snd
  refine ⟨traceArc k, (PlotAt.pv (A := Inner M)).eventually
    (b.near.and ((i.continuous.eventually sk.near).and
      (eventually_eventually_nhds.mpr i.left))) |>.mono ?_⟩
  rintro ⟨p, y⟩ ⟨b', k', e'⟩ w z d
  apply trace_records (g := fun x => f (p.val, x)) (b := g) b'.slice k' _ z d
  exact ((((continuous_const (y := p.val)).prodMk continuous_id).continuousAt
    (x := y)).eventually e').mono fun _ e => congrArg Prod.snd e

def HasTrace (w : P → Frame (Inner M)) (S : Set (LocalArc P M)) (z : P × M.inside.X) :=
  w z.1 z.2 ≠ 0 → ∃ c ∈ S, Records c z.1 z.2 (w z.1)

lemma Filament.trace {w : P → Frame (Inner M)} (h : Filament w p x) :
    ∃ S : Set (LocalArc P M), S.Finite ∧ ∀ᶠ z in 𝓝 (p, x), HasTrace w S z := by
  by_cases e : w p x = 0
  · exact ⟨∅, finite_empty, (h.absent e).mono fun _ m n => (n m).elim⟩
  have r : ∀ᶠ s in Topology.AffinePlot.cover P.s, ∃ c, ∀ᶠ z : P × M.inside.X in 𝓝 (p, x),
      z.1.val ∈ s.v → w z.1 z.2 ≠ 0 → Records c z.1 z.2 (w z.1) := by
    filter_upwards [h] with s b
    by_cases m : p.val ∈ s.v
    · obtain ⟨f, a, l⟩ := b m
      obtain ⟨c, k⟩ := trace_make a (by rw [((l.self_of_nhds m).2 e).2]; exact h.surj e)
      refine ⟨c, ?_⟩
      filter_upwards [k, l] with y j i u n
      exact j _ ((i u).1.mpr n) ((i u).2 n).2
    · exact ⟨fun _ => x, (((continuous_subtype_val.comp continuous_fst).continuousAt
        (x := (p, x))).eventually
          (s.cell.compact.isClosed.isOpen_compl.eventually_mem m)).mono
        fun _ n y => (n y).elim⟩

  obtain ⟨U, n, d, v⟩ := Topology.AffinePlot.cover_finite P.cell r
  have := n.fintype
  choose c hc using fun s : U => d s.val s.prop
  refine ⟨_, finite_range c, ?_⟩
  filter_upwards [eventually_all.mpr hc] with z k m
  obtain ⟨s, p, j⟩ := mem_iUnion₂.mp ((Set.ext_iff.mp v _).mpr z.1.prop)
  exact ⟨_, mem_range_self (⟨s, p⟩ : U), k _ j m⟩

lemma Plot.traces {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} (h : Plot x) {K : Set (P × M.inside.X)}
    (k : IsCompact K) (sub : K ⊆ field x) (c : ℝ) :
    ∃ S : Set (LocalArc P M), S.Finite ∧
      ∀ z ∈ K, HasTrace (fun p => (x p).profile c) S z := by
  classical
  have t : ∀ z, ∃ S : Set (LocalArc P M), S.Finite ∧
      (z ∈ K → ∀ᶠ y in 𝓝 z, HasTrace (fun p => (x p).profile c) S y) := by
    intro z
    by_cases m : z ∈ K
    · obtain ⟨S, f, g⟩ := (h.filament (p := z.1) (z := z.2) (sub m) c).trace
      exact ⟨_, f, fun _ => g⟩
    exact ⟨_, finite_empty, fun i => (m i).elim⟩
  choose S f g using t
  obtain ⟨U, _, b⟩ := k.elim_nhds_subcover
    (fun z => {y | HasTrace (fun p => (x p).profile c) (S z) y}) g
  refine ⟨_, U.finite_toSet.biUnion (fun z _ => f z), fun z m n => ?_⟩
  obtain ⟨t, i, d⟩ := mem_iUnion₂.mp (b m)
  obtain ⟨a, j, r⟩ := d n
  exact ⟨a, mem_iUnion₂.mpr ⟨t, i, j⟩, r⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! General position tests on families of wire charts. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

variable {n m : ℕ} {D : OpenManifold n} {A : OpenManifold m} {B : OpenManifold 3}

/- y is reached by the perturbation g from x at parameter p, with specified velocity v. -/
variable (D A B) in
def HasProjectedTangent (S : Set (D.X × ℝ → A.X)) (s : Set A.X) (g : A.X → B.X)
    (p : D.X) (y : B.X) (v : ModelSpace B) (x : A.X) :=
  x ∈ s ∧ g x = y ∧
  ∃ f ∈ S, ∃ a, SmoothAt (D.prod R) A f (p, a) ∧ f (p, a) = x ∧
    ∃ b, derivAt A B g x (derivAt R A (fun t => f (p, t)) a b) = v

variable (D A B) in
structure TransverseProjection (S : Set (D.X × ℝ → A.X)) (s : Set A.X)
    (G : Set D.X) (g : A.X → B.X) : Prop where
  triple {p y x z w} :
    HasProjectedTangent D A B S s g p y 0 x → HasProjectedTangent D A B S s g p y 0 z → HasProjectedTangent D A B S s g p y 0 w →
    x ≠ z → w = x ∨ w = z
  inverseChart {p y v x z} : HasProjectedTangent D A B S s g p y v x → HasProjectedTangent D A B S s g p y v z →
    x ≠ z → v = 0
  test {p y x z} : p ∈ G → HasProjectedTangent D A B S s g p y 0 x → HasProjectedTangent D A B S s g p y 0 z → x = z

private abbrev ParameterPair := R.prod R

private abbrev ExtendedParameters (D : OpenManifold n) := D.prod (ParameterPair.prod R)

variable {j : ℕ} {T : OpenManifold j}

private def lineFamily {W Z : Type} (D : OpenManifold n) (f : D.X × ℝ → Z)
    (p : W → D.X) (a b : W → ℝ) (z : W × ℝ) :=
  f (p z.1, a z.1 + z.2 • b z.1)

private lemma lineFamily_val {W Z : Type} (D : OpenManifold n) (f : D.X × ℝ → Z)
    (p : W → D.X) (a b : W → ℝ) (u : W) :
    lineFamily D f p a b (u,0) = f (p u,a u) := by simp [lineFamily]

private lemma lineFamily_smoothGerm {u : T.X} {p : T.X → D.X} {a b : T.X → ℝ}
    (hp : SmoothAt T D p u) (ha : SmoothAt T R a u) (hb : SmoothAt T R b u)
    {f : D.X × ℝ → A.X} (hf : SmoothAt (D.prod R) A f (p u, a u)) :
    SmoothAt (T.prod R) A (lineFamily D f p a b) (u, 0) ∧
    speed A (lineFamily D f p a b) u = derivAt R A (fun t => f (p u, t)) (a u) (b u) := by
  let m (z : T.X × ℝ) := a z.1 + z.2 • b z.1
  have sm : SmoothAt (T.prod R) R m (u, 0) :=
    (ha.comp smoothAt_fst).add (smoothAt_snd.smul (hb.comp smoothAt_fst))
  have sp : SmoothAt (T.prod R) D (fun z => p z.1) (u, 0) := hp.comp smoothAt_fst

  have m0 : m (u,0) = a u := by simp [m]
  have e : SmoothAt (D.prod R) A f (p u,m (u,0)) := by rwa [m0]
  have v : speed R m u = b u := speed_line a b R.atlas.dim
  refine ⟨(sp.pair sm).comp_smoothMap (g := f) e, ?_⟩
  change speed A (f ∘ fun z => (p z.1, m z)) _ = _
  erw [(sp.pair sm).speed_comp e, sp.speed_pair sm, speed_zero (A := T) (B := D) p, v, m0,
      hf.d_slice]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma unit_scaled {T : Type} [AddCommMonoid T] [Module ℝ T]
    {f d : ℝ → T} (sf : ∀ r t : ℝ, f (r • t) = r • f t)
    (sd : ∀ r t : ℝ, d (r • t) = r • d t)
    {t k : ℝ} {v} (fv : f t = v) (dv : d k = v) (n : v ≠ 0) :
    f 1 ≠ 0 ∧ ∃ b, f 1 = d b := by
  have w := sf t 1
  rw [smul_eq_mul, mul_one, fv] at w
  have a : t ≠ 0 := fun e => n (by rw [w, e, zero_smul])
  refine ⟨fun e => n (by rw [w, e, smul_zero]), t⁻¹ • k, ?_⟩
  rw [sd, dv, w, inv_smul_smul₀ a]

lemma usual_transverseProjection (D : OpenManifold n) (A : OpenManifold m) (B : OpenManifold 3)
    [SecondCountableTopology D.X] (dim : n ≤ 2)
    {S : Set (D.X × ℝ → A.X)} {G : Set D.X}
    (s : Set A.X) (few : S.Countable) (count : G.Countable)
    (g : E → A.X → B.X) :
    ∀ᶠ q in haarAE E, PerturbationAt A B s 2 g q →
      TransverseProjection D A B S s G (g q) := by
  have := few.to_subtype
  have := count.to_subtype

  have : SecondCountableTopology ParameterPair.X :=
    inferInstanceAs (SecondCountableTopology (ℝ × ℝ))
  have : SecondCountableTopology (ExtendedParameters D).X :=
    inferInstanceAs (SecondCountableTopology (D.X × (ℝ × ℝ) × ℝ))
  let α : (ExtendedParameters D).X → ℝ := fun z => z.2.1.1
  let β : (ExtendedParameters D).X → ℝ := fun z => z.2.1.2
  let γ : (ExtendedParameters D).X → ℝ := fun z => z.2.2
  let pr : (ExtendedParameters D).X → D.X := Prod.fst
  have pa : ∀ z, SmoothAt (ExtendedParameters D) R α z := fun _ => smoothAt_snd.fst.fst
  have pb : ∀ z, SmoothAt (ExtendedParameters D) R β z := fun _ => smoothAt_snd.fst.snd
  have pc : ∀ z, SmoothAt (ExtendedParameters D) R γ z := fun _ => smoothAt_snd.snd
  have pd : ∀ z, SmoothAt (ExtendedParameters D) D pr z := fun _ => smoothAt_fst
  refine ((eventually_countable_forall.mpr fun l : S =>
    eventually_countable_forall.mpr fun r : S =>
      (haarAE_velocity A B (ExtendedParameters D) s 2 (by decide) (by omega) g
        (lineFamily D l.val pr α (fun _ => 1)) (lineFamily D r.val pr β γ)).and
      ((eventually_countable_forall.mpr fun t : S =>
        haarAE_triple A B (ExtendedParameters D) s 2 (by decide) (by omega) g
          (fun z => l.val (pr z, α z)) (fun z => r.val (pr z, β z))
          (fun z => t.val (pr z, γ z))).and

      (eventually_countable_forall.mpr fun p : G =>
        haarAE_pair A B ParameterPair s 2 (by decide) g
          (fun z => l.val (p.val, z.1)) (fun z => r.val (p.val, z.2))))).mono ?_)
  intro q hq e
  constructor
  · rintro p y x z w ⟨a, j, l, m, u, hl, rfl, _⟩ ⟨b, k, r, n, v, hr, rfl, _⟩ ⟨c, i, t, o, w, ht, rfl, _⟩ d
    by_contra! ne
    let z : (ExtendedParameters D).X := (p, (u, v), w)
    exact (hq ⟨_, m⟩ ⟨_, n⟩).2.1 ⟨_, o⟩ e z a b d ne.1.symm ne.2.symm
      (((pd z).pair (pa z)).comp_smoothMap (g := l) hl)
      (((pd z).pair (pb z)).comp_smoothMap (g := r) hr)
      (((pd z).pair (pc z)).comp_smoothMap (g := t) ht)
      (e.smoothAt _ c) (j.trans i.symm) (k.trans i.symm)
  · rintro p y v x z ⟨a, j, l, m, u, hl, rfl, i, d⟩ ⟨b, k, r, n, t, hr, rfl, w, d'⟩ ne
    by_contra vn
    obtain ⟨nv, ξ, eq⟩ := unit_scaled
      (f := fun x => derivAt A B (g q) (l (p, u)) (derivAt R A (fun y => l (p, y)) u x))
      (d := fun x => derivAt A B (g q) (r (p, t)) (derivAt R A (fun y => r (p, y)) t x))
      (by intros; erw [map_smul, map_smul]) (by intros; erw [map_smul, map_smul]) d d' vn

    let z : (ExtendedParameters D).X := (p, (u, t), ξ)
    have L := lineFamily_smoothGerm (A := A) (f := l) (pd z) (pa z) (smoothAt_const (1 : ℝ)) hl
    have R := lineFamily_smoothGerm (A := A) (f := r) (pd z) (pb z) (pc z) hr
    have hv := (hq ⟨_, m⟩ ⟨_, n⟩).1 e z
    erw [lineFamily_val, lineFamily_val, L.2, R.2] at hv
    exact hv a ne L.1 R.1 (e.smoothAt _ b)
      (mt (fun h => (congrArg (derivAt A B (g q) (l (p, u))) h).trans (map_zero _)) nv)
      (j.trans k.symm) eq
  · rintro p y x z pg ⟨a, j, l, m, u, hl, rfl, _⟩ ⟨b, k, r, n, t, hr, rfl, _⟩
    by_contra ne
    have no (L : ModelSpace ParameterPair →L[ℝ] ModelSpace B) (s : Surjective L) : False := by
      have le := LinearMap.finrank_le_finrank_of_surjective (f := L.toLinearMap) s
      rw [ParameterPair.atlas.dim, B.atlas.dim] at le
      omega
    have cp := smoothAt_const (A := ParameterPair) (B := D) (x := (u, t)) p
    exact no _ ((hq ⟨_, m⟩ ⟨_, n⟩).2.2 ⟨_, pg⟩ e (u, t) a ne
      ((cp.pair smoothAt_fst).comp_smoothMap (g := l) hl)
      ((cp.pair smoothAt_snd).comp_smoothMap (g := r) hr)
      (e.smoothAt _ b) (j.trans k.symm))

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! `Perturbation` perturbations of terms. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Topology.Prism

abbrev WeightParameters (P : Topology.Prism) := (vec P.E).prod R

abbrev WeightedInterior (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :=
  (WeightParameters P).prod (Inner M)

abbrev AmbientFamily (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :=
  (WeightedInterior P M).X → M.inside.X

def ambientMaps (f : AmbientFamily P M) (p : P.E) : AmbientMaps M := fun c z => f ((p, c), z)

structure PerturbationDomain (K : Set (P × M.inside.X)) (B : Set P) (C : Set ℝ)
    (U : Set (WeightedInterior P M).X) : Prop where
  op : IsOpen U
  cp : IsCompact (closure U)
  sub {p : P} {c y} : ((p.val, c), y) ∈ U → p ∉ B ∧ (p, y) ∈ interior K
  inc {p : P} {c y} : c ∈ C → p ∉ B → (p, y) ∈ interior K → ((p.val, c), y) ∈ U

variable {K : Set (P × M.inside.X)} {B : Set P} {C : Set ℝ}

local instance : T2Space (WeightedInterior P M).X :=
  inferInstanceAs (T2Space ((P.E × ℝ) × M.inside.X))
local instance : SecondCountableTopology (WeightedInterior P M).X :=
  inferInstanceAs (SecondCountableTopology ((P.E × ℝ) × M.inside.X))
local instance : SecondCountableTopology (vec P.E).X :=
  inferInstanceAs (SecondCountableTopology P.E)

lemma perturbationDomain (k : IsCompact K) (b : IsClosed B) (c : C.Finite) :
    ∃ U, PerturbationDomain K B C U := by
  let A := (P × ℝ) × M.inside.X
  let i (x : A) : (WeightedInterior P M).X := ((x.1.1.val, x.1.2), x.2)
  have h : IsInducing i := (.prodMap (.prodMap .subtypeVal .id) .id)
  obtain ⟨V, o, e⟩ := h.isOpen_iff.mp
    ((b.isOpen_compl.preimage continuous_fst.fst).inter
      ((isOpen_interior (s := K)).preimage (continuous_fst.fst.prodMk continuous_snd)))
  let j (x : (P × M.inside.X) × ℝ) := i ((x.1.1, x.2), x.1.2)
  have jc : Continuous j := h.continuous.comp
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  have := locallyCompact (WeightedInterior P M)
  obtain ⟨L, l, s⟩ := exists_compact_superset ((k.prod c.isCompact).image jc)
  refine ⟨V ∩ interior L, o.inter isOpen_interior,
    l.of_isClosed_subset isClosed_closure (closure_minimal (fun _ h =>
      interior_subset h.2) l.isClosed), ?_, ?_⟩

  · intro p c y m
    exact (Set.ext_iff.mp e ((p, c), y)).mp m.1
  · intro p c y m t u
    exact ⟨(Set.ext_iff.mp e ((p, c), y)).mpr ⟨t, u⟩,
      s (mem_image_of_mem j (show ((p, y), c) ∈ K ×ˢ C from ⟨interior_subset u, m⟩))⟩

variable {U : Set (WeightedInterior P M).X}

lemma ambientDiffeos_over (f : AmbientFamily P M) {e : Diffeo (WeightedInterior P M)
      (WeightedInterior P M)}
    (h : ∀ x, e x = «over» f x) (p) :
    AmbientDiffeos (ambientMaps f p) where
  localDiffeoAt c z := localDiffeoAt_slice (A := WeightParameters P) (B := Inner M) (C := Inner M)
    (p := (p, c)) (x := z) (f := f)
    (by rw [← funext h]; exact localDiffeoAt_diffeo e _)
  bij c := by
    constructor
    · intro y z m
      exact congrArg Prod.snd (show ((p, c), y) = ((p, c), z) from e.injective
        ((h _).trans ((Prod.ext rfl m : «over» f ((p, c), y) = «over» f ((p, c), z)).trans (h _).symm)))
    · intro y
      obtain ⟨⟨a, z⟩, j⟩ := e.surjective ((p, c), y)
      have j := (h (a, z)).symm.trans j
      obtain rfl : a = (p, c) := congrArg Prod.fst j
      exact ⟨z, congrArg Prod.snd j⟩

structure AmbientIsotopy (U : Set (WeightedInterior P M).X)
    (f : ℝ → AmbientFamily P M) : Prop where
  zero : f 0 = Prod.snd
  fixed (t) : ∀ z ∉ U, f t z = z.2
  smoothGerm (t : Topology.Prism.interval) z : SmoothAt (R.prod (WeightedInterior P M)) (Inner M) (uncurry f) (t.val, z)
  ambientDiffeos (t : Topology.Prism.interval) (p) : AmbientDiffeos (ambientMaps (f t.val) p)

lemma eventually_isotopy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → AmbientFamily P M}
    (k : IsCompact (closure U)) (r : Perturbation (WeightedInterior P M) (Inner M) Prod.snd U 2 g) :
    ∀ᶠ q in 𝓝 0, AmbientIsotopy U (fun t => g (t • q)) := by
  have cv := diffeoNearId_open (A := WeightedInterior P M) (P := vec E) (p := (0 : E))
    (f := fun z => «over» (g z.1) z.2)
    (mem_univ _) (fun x => (smoothAt_snd.fst.pair
      (r.smoothAt.self_of_nhds x smoothAt_snd)).smoothGermWithin)
    (by change ∀ x, «over» (g 0) x = x; rw [r.zero]; intro; rfl) k
    (.of_forall fun _ _ n => Prod.ext rfl (r.fixed _ _ (fun m => n (subset_closure m))))
  rw [nhdsWithin_univ] at cv
  let good q := (∀ p, AmbientDiffeos (ambientMaps (g q) p)) ∧
    ∀ z, SmoothAt ((vec E).prod (WeightedInterior P M)) (Inner M) (uncurry g) (q, z)
  have near : ∀ᶠ q in 𝓝 0, good q := by
    filter_upwards [cv, r.smoothAt]
    exact fun q ⟨_, h⟩ a => ⟨ambientDiffeos_over _ h, fun z => a z smoothAt_snd⟩
  have : CompactSpace interval := isCompact_iff_compactSpace.mp Topology.Prism.interval.cell.compact
  have all : ∀ᶠ q in 𝓝 0, ∀ t ∈ (univ : Set Topology.Prism.interval), good (t.val • q) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _

    have ct : ContinuousAt (fun z : E × Topology.Prism.interval => z.2.val • z.1) (0, t) :=
      ((continuous_subtype_val.comp continuous_snd).smul continuous_fst).continuousAt
    exact ct.eventually (by simp only [smul_zero]; exact near)
  filter_upwards [all] with q h
  refine ⟨by rw [zero_smul, r.zero], fun _ => r.fixed _, ?_, fun t => (h t trivial).1⟩
  intro t z
  have m : SmoothAt (R.prod (WeightedInterior P M)) ((vec E).prod (WeightedInterior P M))
      (fun y : ℝ × (WeightedInterior P M).X => ((y.1 : ℝ) • q, y.2)) (t.val, z) :=
    (smoothAt_fst.smul (smoothAt_const q)).pair smoothAt_snd
  exact m.comp_smoothMap (g := uncurry g) ((h t trivial).2 z)

abbrev WeightedArc (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :=
  P.E × ℝ → (WeightedInterior P M).X

lemma exists_transverse_isotopy (dim : Module.finrank ℝ P.E ≤ 2) (r : PerturbationDomain K B C U)
    {S : Set (WeightedArc P M)} {G : Set P.E}
    (few : S.Countable) (count : G.Countable) :
    ∃ f, AmbientIsotopy U f ∧ TransverseProjection (vec P.E) (WeightedInterior P M) (Inner M) S U G
      (f 1) := by
  obtain ⟨m, g, h⟩ := exists_perturbation (WeightedInterior P M) (Inner M) r.op r.cp
    (f := Prod.snd) (fun _ _ => smoothAt_snd) 2

  obtain ⟨q, a, b, c⟩ :=
    ((haarAE_frequently (usual_transverseProjection (vec P.E) (WeightedInterior P M) (Inner M)
    dim U few count g) 0).and_eventually (h.perturbation.and (eventually_isotopy r.cp h))).exists
  exact ⟨_, c, by rw [one_smul]; exact a b⟩

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X False (t p) (s p)} {f : ℝ → AmbientFamily P M}

lemma exists_relative_perturbation (h : Plot x) (sub : K ⊆ field x) (k : IsCompact K)
    (r : PerturbationDomain K B C U)
    (b : AmbientIsotopy U f) :
    ∃ y, Homotopy B x y ∧ Plot y ∧ (∀ p ∈ B, y p = x p) ∧
      ∀ p, PullsBack (ambientMaps (f 1) p.val) (x p).profile (y p).profile := by
  let Q := P.prod Topology.Prism.interval
  let j := fst P Topology.Prism.interval
  let F (z : P.E × ℝ) := ambientMaps (f z.2) z.1
  have a : CompactlySupportedFamily (zip j ⁻¹' K) (fun p : Q => F p.val) := by
    apply launchCompactlySupportedFamily
    · have : CompactSpace Q := isCompact_iff_compactSpace.mp Q.cell.compact
      exact (isCompact_univ.prod (k.image continuous_snd)).of_isClosed_subset
        (k.isClosed.preimage
          (((continuous_iff_continuousAt.mpr (tendsto_prismMap j)).comp continuous_fst).prodMk continuous_snd))
        (fun _ m => ⟨trivial, _, m, rfl⟩)
    · intro p
      exact b.ambientDiffeos (right p) _

    · rintro ⟨p, z⟩ n c
      exact b.fixed (right p).val (((j p).val, c), z)
        (fun m => n (show (j p, z) ∈ K from interior_subset (r.sub m).2))
    · intro p c y
      have h1 : SmoothAt (vec Q.E) (vec P.E) Prod.fst p.val :=
        (smoothAt_self_iff (E := P.E × ℝ) _ _ _ _).mpr (.of_forall fun _ => contDiff_fst.contDiffAt)
      have h2 : SmoothAt (vec Q.E) R Prod.snd p.val :=
        (smoothAt_self_iff (E := P.E × ℝ) _ _ _ _).mpr (.of_forall fun _ => contDiff_snd.contDiffAt)
      have j := smoothAt_fst (A := vec Q.E) (B := Inner M) (z := (p.val, y))
      exact ((j.comp_smoothMap (C := R) (g := Prod.snd) h2).pair
          (((j.comp_smoothMap (C := vec P.E) (g := Prod.fst) h1).pair
        (smoothAt_const (B := R) c)).pair smoothAt_snd)).comp_smoothMap (C := Inner M) (g := uncurry f) (b.smoothGerm (right p) _)
  obtain ⟨z, d, e⟩ := a.pushesForward (h.reindex j) fun _ m => field_zip j (sub m)
  have rel (p) (m : p ∈ B) (t : Topology.Prism.interval) : z (pair p t) = x p :=
    (e _).same fun c y => b.fixed t.val ((p.val, c), y) (fun i => (r.sub i).1 m)
  refine ⟨fun p => z (pair p 1), ⟨z, d, ?_, fun _ => rfl, rel⟩,
    d.reindex (liftProd (𝟙 P) (const P (1 : Topology.Prism.interval))), fun p m => rel p m _,
    fun p => (e (pair p 1)).pullsBack⟩
  exact fun p => (e _).same fun c y => congrFun b.zero ((p.val, c), y)

def weightLift (c : ℝ) (g : LocalArc P M) : WeightedArc P M :=
  fun z => ((z.1, c), g z)

def SendsAim (S : Set (WeightedArc P M)) (U : Set (WeightedInterior P M).X)
    (F : AmbientFamily P M) (p : P) (y : M.inside.X) (w : Profile M) :=
  ∀ c v, w c y ≠ 0 → w c y v = 0 → ∃ x,
    HasProjectedTangent (vec P.E) (WeightedInterior P M) (Inner M) S U F p.val y v ((p.val, c), x)

def ArcCover (S : Set (WeightedArc P M)) (K : Set (P × M.inside.X)) (C : Set ℝ)
    (w : P → Profile M) :=
  ∀ p y c, (p, y) ∈ K → w p c y ≠ 0 → c ∈ C ∧
    ∃ g, weightLift c g ∈ S ∧ Records g p y (w p c)

lemma Plot.arcCover (h : Plot x) (k : IsCompact K) (sub : K ⊆ field x) :
    ∃ (S : Set (WeightedArc P M)) (C : Set ℝ), S.Countable ∧ C.Finite ∧
      ArcCover S K C (fun p => (x p).profile) := by
  choose t few a using h.traces k sub
  let C := _root_.Function.support fun c p => (x p).profile c
  have c : C.Finite := h.uniformlyFiniteWeights
  refine ⟨_, C, (c.biUnion (fun d _ => (few d).image (weightLift d))).countable, c,
    fun p y d m n => ?_⟩
  have j : d ∈ C := fun e => n (congrFun (congrFun e p) y)
  obtain ⟨g, b, u⟩ := a d (p, y) m n
  exact ⟨j, g, mem_iUnion₂.mpr ⟨d, j, g, b, rfl⟩, u⟩

lemma AmbientIsotopy.fixed_far (b : AmbientIsotopy U f) (r : PerturbationDomain K B C U)
    {p : P} {y} (e : (p, y) ∉ interior K) (c : ℝ) :
    ambientMaps (f 1) p.val c y = y :=
  b.fixed _ ((p.val, c), y) (fun m => e (r.sub m).2)

variable {u : P → Profile M} {S : Set (WeightedArc P M)}

lemma AmbientIsotopy.sends (b : AmbientIsotopy U f) (r : PerturbationDomain K B C U)
    (a : ArcCover S K C u) {p : P} {w}
    (burn : PullsBack (ambientMaps (f 1) p.val) (u p) w)
    (n : p ∉ B) {y} (m : (p, y) ∈ interior K) :
    SendsAim S U (f 1) p y w := by

  intro c v h z
  have s : AmbientDiffeos (ambientMaps (f 1) p.val) := b.ambientDiffeos 1 _
  obtain ⟨x, rfl⟩ := (s.bij c).2 y
  obtain ⟨w', rfl⟩ := (s.localDiffeoAt c x).bij.2 v
  have mx : (p, x) ∈ interior K := by
    by_contra e
    rw [b.fixed_far r e] at m
    exact e m
  obtain ⟨j, g, l, t, dg, y, W⟩ := a p x c (interior_subset mx)
    (fun k => h ((burn.is_zero s c x).mpr k))
  obtain ⟨α, eq⟩ := W w' (by rw [← burn c]; exact z)
  have sf : SmoothAt (WeightedInterior P M) (Inner M) (f 1) ((p.val, c), x) :=
    (b.smoothGerm 1 _).slice
  refine ⟨x, r.inc j n mx, rfl, weightLift c g, l, t,
    (smoothAt_fst.pair (smoothAt_const (B := R) c)).pair dg, Prod.ext rfl y, α, ?_⟩
  have sp := (smoothAt_const (A := R) (B := WeightParameters P) (p.val, c)).d_pair dg.slice
  change derivAt (WeightedInterior P M) (Inner M) (f 1) _
      (derivAt R (WeightedInterior P M) (fun r => ((p.val, c), g (p.val, r))) t α) =
    derivAt (Inner M) (Inner M) (fun x => f 1 ((p.val, c), x)) _ _
  erw [sp, d_const, sf.d_slice, ← eq]
  rfl

lemma AmbientIsotopy.transverseDoublePoints (b : AmbientIsotopy U f)
    (r : PerturbationDomain K B C U)
    (a : ArcCover S K C u) {p : P} {w} (n : p ∉ B)
    (burn : PullsBack (ambientMaps (f 1) p.val) (u p) w)
    (h : ∀ x, Collision (u p) x → (p, x) ∈ interior K)
    {G} (sharp : TransverseProjection (vec P.E) (WeightedInterior P M) (Inner M) S U G (f 1)) :
    TransverseDoublePoints w ∧ (p.val ∈ G → DisjointWeights w) := by
  have sends y c d (ne : c ≠ d) (j : w c y ≠ 0) (k : w d y ≠ 0) :
      SendsAim S U (f 1) p y w := by
    apply b.sends r a burn n
    by_contra m
    have t (c) : u p c y = 0 → w c y = 0 := by
      have z := burn.is_zero (b.ambientDiffeos 1 _) c y
      rw [b.fixed_far r m] at z
      exact z.mpr
    exact m (h y ⟨c, d, ne, (fun e => j (t c e)), fun e => k (t d e)⟩)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y c d e ne j k l
    have t := sends y c d ne j k
    obtain ⟨_, i⟩ := t c 0 j (map_zero _)
    obtain ⟨_, i'⟩ := t d 0 k (map_zero _)
    obtain ⟨_, i''⟩ := t e 0 l (map_zero _)
    have ext := fun {x z : (WeightedInterior P M).X} (h : x = z) =>
      congrArg Prod.snd (congrArg Prod.fst h)
    exact (sharp.triple i i' i'' (fun g => ne (ext g))).imp ext ext

  · intro y c d ne j k v z z'
    have t := sends y c d ne j k
    exact sharp.inverseChart (t c v j z).choose_spec (t d v k z').choose_spec
      (fun g => ne (congrArg Prod.snd (congrArg Prod.fst g)))
  · intro pg c d y j k
    by_contra ne
    have t := sends y c d ne j k
    exact ne (congrArg Prod.snd (congrArg Prod.fst
      (sharp.test pg (t c 0 j (map_zero _)).choose_spec
        (t d 0 k (map_zero _)).choose_spec)))

theorem generalPositionPrinciple : GeneralPositionPrinciple := by
  intro P M X I L s t x B G dim hb hg h ha hm
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  have := locallyCompact (Inner M)
  obtain ⟨K, k, i, sub⟩ := exists_compact_between h.compact_collision
    (show IsOpen (field x) from isOpen_interior) (fun _ => h.collision_field)
  obtain ⟨S, C, few, c, a⟩ := h.arcCover k sub
  obtain ⟨U, r⟩ := perturbationDomain k hb c
  obtain ⟨f, b, j⟩ := exists_transverse_isotopy dim r few (hg.image Subtype.val)
  obtain ⟨y, u, p, e, g⟩ := exists_relative_perturbation h sub k r b
  have w q (n : q ∉ B) := b.transverseDoublePoints r a n (g q) (fun _ z => i z) j
  refine ⟨y, ⟨p, fun q => ?_, fun q m => ?_⟩, u⟩ <;> by_cases n : q ∈ B
  · rw [e q n]; exact ha q n
  · exact (w q n).1

  · rw [e q n]; exact hm q ⟨n, m⟩
  · exact (w q n).2 ⟨q, m, rfl⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
