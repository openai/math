import OAI.AlgebraicTopology.GroupoidVanKampen.Descent

/-!
Changes of gauge conjugate the holonomy of a transport. On a simply connected space, a local system
admits a global section with prescribed value at a basepoint.
-/

/-!
## Generation via van Kampen

Transport with values in a subgroup if true on an open cover. A convenient characterization
of when the open-cover groups and connecting arcs generate.
-/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set unitInterval
open scoped PathOrder
open Path.Homotopic.Quotient
variable {X G ι : Type*} [TopologicalSpace X] [Group G]

noncomputable section

abbrev inclusionMap (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev inclusionOfSubset {U V : Set X} (h : U ⊆ V) : C(U, V) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

lemma pathClass_map_subIncl_subInc {U V : Set X} (h : U ⊆ V) (x y : U) (p : PathClass x y) :
    (p.map (inclusionOfSubset h)).map (inclusionMap V) = p.map (inclusionMap U) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

variable {U : ι → Set X}

lemma Transport.mem_of_cover (T : Transport X G) (K : Subgroup G)
    (oh : ∀ i, IsOpen (U i)) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (test : ∀ i (γ : Curve (U i)), T.read ((inclusionMap (U i)).comp γ) ∈ K)
    {x y : X} (p : PathClass x y) : T.eval p ∈ K := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  let D : DescentData X ι G := {
    chart := U
    opens := oh
    cover := cover
    read := fun i => T.pull (inclusionMap (U i))
    agree i j c d H := by
      change T.read _ = T.read _
      apply congrArg T.read
      ext t
      exact H t }
  let γ := p.toContinuousMap
  suffices T.read γ ∈ K from this
  obtain ⟨t, ht, mon, ⟨n, hn⟩, fits⟩ := D.subdivide γ
  suffices T.read (part γ (t 0) (t n)) ∈ K by simpa [ht, hn] using this
  clear hn
  induction n with
  | zero => simp [T.const]
  | succ n ih =>
    obtain ⟨i, hi⟩ := fits n
    rw [T.sub_split _ (mon n.zero_le) (mon n.le_succ)]
    let c : Curve (U i) := ⟨fun u => ⟨part γ (t n) (t (n+1)) u, hi u⟩, by fun_prop⟩
    exact K.mul_mem ih (test i c)

/-- A chosen system of connecting paths from a basepoint. -/
abbrev BasePaths {X : Type*} [TopologicalSpace X] (x : X) := ∀ y : X, PathClass x y

variable {x : X}

def universalTransport (P : BasePaths x) : Transport X (LoopGroup X x) :=
  .ofEval (fun {_ _} p => closePath (P _) (P _) p) (fun _ => closePath_refl ..)
    (fun a b => closePath_trans _ _ _ a b)

@[simp] theorem universalTransport_eval (P : BasePaths x) {y z : X} (a : PathClass y z) :
    (universalTransport P).eval a = closePath (P _) (P _) a := Transport.ofEval_eval _ _ _ _

theorem Transport.rep_universalTransport (P : BasePaths x) (a : LoopGroup X x) :
    (universalTransport P).rep x a = baseChange (P x) a := universalTransport_eval _ _

/-- Subdivision version of the open-cover generation criterion for π₁. -/
theorem eq_top_of_cover (P : BasePaths x) (K : Subgroup (LoopGroup X x))
    (oh : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (test : ∀ i (y z : U i) (a : PathClass y z), closePath (P y) (P z) (a.map (inclusionMap _)) ∈
        K) :
    K = ⊤ := by
  refine Subgroup.eq_top_iff' _ |>.2 fun g => ?_
  obtain ⟨g, rfl⟩ := baseChange_surjective (P x) g
  rw [← Transport.rep_universalTransport]; unfold Transport.rep
  change (universalTransport P).eval _ ∈ K
  refine (universalTransport P).mem_of_cover K oh cover ?_ _
  intro i γ
  change (universalTransport P).eval ((Path.Homotopic.Quotient.mk (asPath γ)).map
      (inclusionMap _)) ∈ _
  rw [universalTransport_eval]; exact test i ..

end

end OAI.AlgebraicTopology.GroupoidVanKampen

/-! ## Based groups by group-valued transport -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set Function unitInterval
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
  {G H J : Type*} [Group G] [Group H] [Group J]

/-- An arrow representing a path (in general not relatively-based, so endpoints included below). -/
def curveClass (c : Curve X) : PathClass (c 0) (c 1) := Path.Homotopic.Quotient.mk (asPath c)

def chosenPathClass [PathConnectedSpace X] (a b : X) : PathClass a b :=
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)

lemma joined_iff_pathClass {x y : X} : Joined x y ↔ Nonempty (PathClass x y) :=
  ⟨fun ⟨p⟩ => ⟨Path.Homotopic.Quotient.mk p⟩, fun ⟨a⟩ => (Path.Homotopic.Quotient.mk_surjective
        a).nonempty⟩

def basedPaths [PathConnectedSpace X] (x : X) : BasePaths x := by
  classical
  exact fun u => if h : u = x then (refl x).cast rfl h else chosenPathClass x u

lemma basedPaths_refl [PathConnectedSpace X] (x : X) : basedPaths x x = refl x := by
  simp [basedPaths]

namespace Transport
variable (T A B : Transport X G)

abbrev walk {x y : X} (p : Path x y) := T.read p.toContinuousMap

lemma eval_curveClass (c : Curve X) : T.eval (curveClass c) = T.read c := rfl

lemma pull_id : T.pull (ContinuousMap.id X) = T := rfl

lemma pull_comp (r : C(Y, X)) (s : C(W, Y)) : (T.pull r).pull s = T.pull (r.comp s) := rfl

lemma pull_congr (r s : C(Y, X)) (h : ∀ x, r x = s x) : T.pull r = T.pull s := by
  rw [ContinuousMap.ext h]

lemma ext_eval (h : ∀ (x y : X) (a : PathClass x y), T.eval a = A.eval a) : T = A :=
  Transport.ext (funext fun c => h _ _ (curveClass c))

def mapGroup (f : G →* H) : Transport X H where
  read c := f (T.read c)
  const x := by rw [T.const, map_one]
  split := by intro c t; rw [T.split c t, map_mul]
  square := by intro r; rw [← map_mul, T.square, map_mul]

lemma mapGroup_eval (f : G →* H) {x y : X} (a : PathClass x y) :
    (T.mapGroup f).eval a = f (T.eval a) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl

lemma mapGroup_pull (f : G →* H) (r : C(Y, X)) :
    (T.mapGroup f).pull r = (T.pull r).mapGroup f := rfl

lemma rep_mapGroup (x : X) (f : G →* H) : (T.mapGroup f).rep x = f.comp (T.rep x) :=
  MonoidHom.ext fun g => T.mapGroup_eval f (LoopGroup.pathClass g)

lemma rep_pull (r : C(Y, X)) (x : Y) : (T.pull r).rep x = (T.rep (r x)).comp (loopsMap r x) :=
  MonoidHom.ext fun g => T.pull_eval _ (LoopGroup.pathClass g)

lemma rep_baseChange (x y : X) (a : PathClass x y) (g : LoopGroup X y) : T.rep x (baseChange a g) =
    MulAut.conj (T.eval a) (T.rep y g) := by
  change T.eval (a ◇> LoopGroup.pathClass g ◇> a.symm) = _ * _ * _
  rw [T.eval_trans, T.eval_trans, T.eval_symm]; rfl

lemma rep_refl_eq_id [PathConnectedSpace X] (x : X) :
    (universalTransport (basedPaths x)).rep x = MonoidHom.id _ := by
  apply MonoidHom.ext; intro a
  rw [rep_universalTransport, basedPaths_refl]
  apply LoopGroup.ext
  change refl x ◇> a.pathClass ◇> (refl x).symm = a.pathClass
  simp

variable {A T B}

def Gauge (v : X → G) (A T : Transport X G) : Prop := ∀ c : Curve X,
  A.read c = v (c 0) * T.read c * (v (c 1))⁻¹

variable (T)

def adjust (v : X → G) : Transport X G where
  read c := v (c 0) * T.read c * (v (c 1))⁻¹
  const := by intro; simp [T.const]
  split c t := by
    rw [T.split c t]
    simp only [part_apply, Icc.convexComb_zero, Icc.convexComb_one]; group
  square H := by
    suffices ∀ a b c d s t u v : G, a*b = c*d → (s*a*t⁻¹)*(t*b*v⁻¹) = (s*c*u⁻¹)*(u*d*v⁻¹) from
      this _ _ _ _ _ _ _ _ (T.square H)
    intro a b c d s t u v H
    rw [show s*a*t⁻¹*(t*b*v⁻¹) = s*(a*b)*v⁻¹ by group, H]; group

lemma Gauge.adjust (v : X → G) : Gauge v (T.adjust v) T := fun _ => rfl

variable {T} {u v w : X → G}

namespace Gauge
variable (D : Gauge v A T)
include D
lemma eval {x y : X} (a : PathClass x y) : A.eval a = v x * T.eval a * (v y)⁻¹ := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => simpa using D a.toContinuousMap

lemma eq_adjust : A = T.adjust v := Transport.ext (funext D)

lemma rep (x : X) (g : LoopGroup X x) : A.rep x g = MulAut.conj (v x) (T.rep x g) :=
  D.eval (LoopGroup.pathClass g)

lemma pull (r : C(Y, X)) : Gauge (v ∘ r) (A.pull r) (T.pull r) := fun c => D (r.comp c)

lemma symm : Gauge (fun x => (v x)⁻¹) T A := by intro c; rw [D c]; group

lemma trans (h : Gauge u T B) : Gauge (fun x => v x * u x) A B := by intro c; rw [D c, h c]; group

omit D in lemma of_eval (h : ∀ {x y} (a : PathClass x y), A.eval a = v x * T.eval a * (v y)⁻¹) : Gauge v A T :=
  fun c => h (curveClass c)
-- Form for loops based on two sides of a homotopy using natural comparison, transport.
end Gauge

-- Gauge from homotopy.
variable {r s : C(Y, X)}

def flow (H : r.Homotopy s) (x : Y) : Curve X :=
  ⟨fun t => H (t, x), H.continuous.comp (by fun_prop)⟩

lemma flow_zero (H : r.Homotopy s) (x : Y) : flow H x 0 = r x := H.map_zero_left x

lemma flow_one (H : r.Homotopy s) (x : Y) : flow H x 1 = s x := H.map_one_left x

lemma Gauge.homotopy (T : Transport X G) (H : r.Homotopy s) :
    Gauge (fun x => T.read (flow H x)) (T.pull r) (T.pull s) := by
  intro c
  change T.read (r.comp c) = _ * T.read (s.comp c) * _
  rw [eq_mul_inv_iff_mul_eq]; let L : ParamSquare X := ⟨fun t => H (t.1, c t.2), H.continuous.comp (by fun_prop)⟩
  rw [show r.comp c = row L 0 from ContinuousMap.ext (fun t => (H.map_zero_left (c t)).symm),
      show s.comp c = row L 1 from ContinuousMap.ext (fun t => (H.map_one_left (c t)).symm)]
  exact T.square L

def GaugeEquivalent (A T : Transport X G) : Prop := ∃ v : X → G, Gauge v A T

namespace GaugeEquivalent

lemma symm (D : GaugeEquivalent A T) : GaugeEquivalent T A := ⟨_, D.choose_spec.symm⟩

lemma trans (D : GaugeEquivalent A T) (F : GaugeEquivalent T B) : GaugeEquivalent A B :=
  ⟨_, D.choose_spec.trans F.choose_spec⟩

lemma pull (D : GaugeEquivalent A T) (r : C(Y, X)) : GaugeEquivalent (A.pull r) (T.pull r) :=
  ⟨_, D.choose_spec.pull r⟩

lemma homotopic (T : Transport X G) (h : r.Homotopic s) : GaugeEquivalent (T.pull r) (T.pull s) :=
  ⟨_, Gauge.homotopy T (Classical.choice h)⟩

end GaugeEquivalent

lemma Gauge.of_universalTransport (b : X) (P : BasePaths b) (T : Transport X G) :
    Gauge (fun x => T.eval (P x)) ((universalTransport P).mapGroup (T.rep b)) T := by
  apply Gauge.of_eval; intro x y p; rw [(universalTransport P).mapGroup_eval, universalTransport_eval]
  change T.eval (P x ◇> p ◇> (P y).symm) = _; rw [T.eval_trans, T.eval_trans, T.eval_symm]

end Transport
end

end OAI.AlgebraicTopology.GroupoidVanKampen

namespace OAI.AlgebraicTopology.GroupoidVanKampen.Transport

open Set Function unitInterval Subgroup
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace Z]
 {G H J : Type*} [Group G] [Group H] [Group J]
variable {S T A : Transport X G} {K : Subgroup G} {u : X → G} {a b : X}

def MapsInto (T : Transport X G) (K : Subgroup G) := ∀ c : Curve X, T.read c ∈ K

def HolonomyLE (T : Transport X G) (x : X) (K : Subgroup G) : Prop := (T.rep x).range ≤ K
/-- Trivial on loops at any point. Useful even for nonconnected subspaces. -/
def TrivialHolonomy (T : Transport X G) : Prop := ∀ x, T.rep x = 1

lemma MapsInto.eval (D : MapsInto T K) {x y : X} (p : PathClass x y) : T.eval p ∈ K := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => exact D p.toContinuousMap

lemma MapsInto.pull (D : MapsInto T K) (r : C(Y, X)) : MapsInto (T.pull r) K :=
  fun c => D (r.comp c)

lemma MapsInto.of_eval (D : ∀ {x y : X} (p : PathClass x y), T.eval p ∈ K) : MapsInto T K :=
  fun c => D (curveClass c)

lemma MapsInto.holonomyLE (D : MapsInto T K) (x : X) : HolonomyLE T x K := by
  rintro _ ⟨p, rfl⟩; exact D.eval (LoopGroup.pathClass p)

lemma HolonomyLE.mem (D : T.HolonomyLE a K) (p : PathClass a a) : T.eval p ∈ K :=
  D ⟨LoopGroup.mk p, rfl⟩

lemma HolonomyLE.iff_pathClass : T.HolonomyLE a K ↔ ∀ p : PathClass a a, T.eval p ∈ K :=
  ⟨HolonomyLE.mem, fun h _ ⟨g, e⟩ => e ▸ h (LoopGroup.pathClass g)⟩

lemma HolonomyLE.pull (f : C(Y, X)) (b : Y) (D : T.HolonomyLE (f b) K) :
    (T.pull f).HolonomyLE b K := by
  rintro _ ⟨g, rfl⟩; rw [T.rep_pull]; exact D ⟨_, rfl⟩

lemma HolonomyLE.gauge_mapsInto (P : BasePaths a) (h : T.HolonomyLE a K) :
    (T.adjust (fun x => T.eval (P x))).MapsInto K := by
  apply MapsInto.of_eval; intro x y p
  rw [(Gauge.adjust _ _).eval]
  simpa only [eval_trans, eval_symm] using h.mem (P x ◇> p ◇> (P y).symm)

lemma MapsInto.gauge (D : MapsInto T K) (E : Gauge u A T) (v : ∀ x, u x ∈ K) : MapsInto A K := by
  intro c; rw [E c]; exact K.mul_mem (K.mul_mem (v _) (D c)) (K.inv_mem (v _))

lemma HolonomyLE.gauge (D : HolonomyLE T a K) (E : Gauge u A T) (h : u a ∈ K) :
    HolonomyLE A a K := by
  rintro _ ⟨g, rfl⟩; rw [E.rep]; exact K.mul_mem (K.mul_mem h (D ⟨_, rfl⟩)) (K.inv_mem h)

lemma TrivialHolonomy.bot (D : TrivialHolonomy T) (x : X) : T.HolonomyLE x ⊥ := by
  rw [HolonomyLE, D x]; rintro _ ⟨g, rfl⟩; rfl

lemma TrivialHolonomy.iff_pathClass :
    T.TrivialHolonomy ↔ ∀ (x : X) (p : PathClass x x), T.eval p = 1 :=
  ⟨fun D x => D.bot x |>.mem, fun h x => MonoidHom.ext fun g => h x (LoopGroup.pathClass g)⟩

lemma HolonomyLE.bot_iff : T.HolonomyLE a ⊥ ↔ T.rep a = 1 :=
  ⟨fun h => MonoidHom.ext fun x => h ⟨x, rfl⟩, fun e => by rw [HolonomyLE, e]; rintro _ ⟨g, rfl⟩; rfl⟩

lemma TrivialHolonomy.eval (D : T.TrivialHolonomy) : ∀ p : PathClass a a, T.eval p = 1 :=
  D.bot a |>.mem

lemma TrivialHolonomy.eval_eq (D : T.TrivialHolonomy) (p q : PathClass a b) :
    T.eval p = T.eval q := by
  have h := D.eval (p ◇> q.symm)
  simpa only [T.eval_trans, T.eval_symm, mul_inv_eq_one] using h

lemma TrivialHolonomy.of_base [PathConnectedSpace X] (D : T.rep a = 1) : T.TrivialHolonomy := by
  intro x; apply MonoidHom.ext; intro g
  have e : T.rep a (baseChange (chosenPathClass a x) g) = 1 := D ▸ rfl
  rw [T.rep_baseChange] at e
  exact (MulAut.conj _).map_eq_one_iff.mp e

lemma TrivialHolonomy.gaugeEquivalent (D : T.TrivialHolonomy) (E : GaugeEquivalent A T) :
    A.TrivialHolonomy :=
  TrivialHolonomy.iff_pathClass.2 fun x p => by
  rw [E.choose_spec.eval, D.eval p]; group

lemma TrivialHolonomy.pull (D : T.TrivialHolonomy) (r : C(Y, X)) : (T.pull r).TrivialHolonomy :=
  TrivialHolonomy.iff_pathClass.mpr fun _ p =>
  (T.pull_eval ..).trans (D.eval (p.map r))

/-- Constant one transport. -/
def trivialTransport (X : Type*) (G : Type*) [TopologicalSpace X] [Group G] : Transport X G where
  read _ := 1
  const _ := rfl
  split _ _ := (one_mul _).symm
  square _ := rfl

lemma trivialTransport_eval (x y : X) (p : PathClass x y) : (trivialTransport X G).eval p = 1 := by
  induction p using Path.Homotopic.Quotient.ind with | mk a => rfl

lemma coboundary_eq_adjust (u : X → G) :
    coboundary u = (trivialTransport _ _).adjust (fun x => (u x)⁻¹) := by
  apply Transport.ext; funext x; simp [coboundary, trivialTransport, adjust]

lemma eval_coboundary (u : X → G) {x y : X} (p : PathClass x y) :
    (coboundary u).eval p = (u x)⁻¹ * u y := by
  rw [coboundary_eq_adjust, (Gauge.adjust _ _).eval, trivialTransport_eval]; simp

end

end OAI.AlgebraicTopology.GroupoidVanKampen.Transport

namespace OAI.AlgebraicTopology.GroupoidVanKampen

open Set Function unitInterval TopologicalSpace _root_.Topology
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
universe p
variable {X Y Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 {G : Type*} [Group G]

def liftsInto {f : Y → X} (hf : IsEmbedding f) (g : C(Z, X)) (h : ∀ z, g z ∈ range f) : C(Z, Y) :=
  ⟨fun z => (h z).choose, hf.isInducing.continuous_iff.mpr (by
    rw [show (f ∘ fun z => (h z).choose) = (g : Z→X) from funext fun z => (h z).choose_spec]
    exact g.continuous)⟩

lemma of_liftsInto {f : Y → X} (hf : IsEmbedding f) (g : C(Z, X)) (h z) :
    f (liftsInto hf g h z) = g z :=
  (h z).choose_spec

def Matches {f : Y → X} {g : Z → X} (U : Transport Y G) (V : Transport Z G) : Prop :=
    ∀ (c : Curve Y) (d : Curve Z), (∀ t, f (c t) = g (d t)) → U.read c = V.read d

omit [TopologicalSpace X] in
lemma Matches.symm {f : Y → X} {g : Z → X} {U : Transport Y G} {V : Transport Z G}
    (D : Matches (f := f) (g := g) U V) : Matches (f := g) (g := f) V U :=
      fun c d h => (D d c fun t => (h t).symm).symm

omit [TopologicalSpace X] in
lemma Matches.refl {f : Y → X} (U : Transport Y G) (h : Injective f) :
    Matches (f := f) (g := f) U U :=
  fun _ _ e => congrArg U.read (ContinuousMap.ext fun t => h (e t))

structure EmbeddedCover (X : Type*) [TopologicalSpace X] (ι : Type*) where
  Part : ι → Type p
  [topology : ∀ i, TopologicalSpace (Part i)]
  into (i : ι) : Part i → X
  isOpenEmbedding (i : ι) : IsOpenEmbedding (into i)
  coverage (x : X) : ∃ i, x ∈ range (into i)
attribute [instance] EmbeddedCover.topology
namespace EmbeddedCover
variable (R : EmbeddedCover X ι)

abbrev patchMap (i : ι) : C(R.Part i, X) := ⟨R.into i, (R.isOpenEmbedding i).continuous⟩

def lift (i : ι) : C(range (R.into i), R.Part i) :=
  liftsInto (R.isOpenEmbedding i).isEmbedding (inclusionMap _) fun x => x.property

lemma lift_eq (i : ι) (x : range (R.into i)) : R.into i (R.lift i x) = x := of_liftsInto ..

lemma ext_pull_cover (T S : Transport X G) (h : ∀ i, T.pull (R.patchMap i) =
      S.pull (R.patchMap i)) :
    T = S := by
  refine T.ext_of_cover S _ (fun i => (R.isOpenEmbedding i).isOpen_range) R.coverage
    (fun i => (R.patchMap i).comp (R.lift i)) R.lift_eq fun i => ?_
  rw [←T.pull_comp, h, ←S.pull_comp]

lemma mapsInto_of_cover (T : Transport X G) (K : Subgroup G)
    (h : ∀ i, (T.pull (R.patchMap i)).MapsInto K) :
    T.MapsInto K := by
  apply Transport.MapsInto.of_eval; intro x y p
  apply T.mem_of_cover K (fun i => (R.isOpenEmbedding i).isOpen_range) R.coverage _ p
  intro i γ
  rw [show (inclusionMap (range (R.into i))).comp γ = (R.patchMap i).comp ((R.lift i).comp γ) from
    ContinuousMap.ext fun t => (R.lift_eq i (γ t)).symm]
  exact h i _

variable (U : ∀ i, Transport (R.Part i) G)

lemma glue_exists (h : ∀ i j, Matches (f := R.into i) (g := R.into j) (U i) (U j)) :
    ∃ T : Transport X G, ∀ i, T.pull (R.patchMap i) = U i := by
  let D : DescentData X ι G := {
    chart := fun i => range (R.into i)
    opens i := (R.isOpenEmbedding i).isOpen_range
    cover := R.coverage
    read i := (U i).pull (R.lift i)
    agree i j c d H := by
      change (U i).read ((R.lift i).comp c) = (U j).read ((R.lift j).comp d)
      apply h; intro t; exact (R.lift_eq i _).trans ((H t).trans (R.lift_eq j _).symm) }
  let E (i : ι) : C(R.Part i, range (R.into i)) :=
    ⟨fun x => ⟨R.into i x, mem_range_self x⟩, (R.isOpenEmbedding i).continuous.subtype_mk _⟩
  refine ⟨D.glued, fun i => ?_⟩
  have eq : (R.lift i).comp (E i) = .id (R.Part i) := ContinuousMap.ext fun x =>
    (R.isOpenEmbedding i).injective (R.lift_eq i (E i x))
  change D.glued.pull ((D.incl i).comp (E i)) = U i
  rw [← Transport.pull_comp, D.glued_patch]
  change ((U i).pull _).pull _ = _
  rw [Transport.pull_comp, eq, Transport.pull_id]

-- Construct covers without dependent transports.
variable (Y Z : Type p) [TopologicalSpace Y] [TopologicalSpace Z]

def binary (f : Y → X) (g : Z → X) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : ∀ x, x ∈ range f ∨ x ∈ range g) : EmbeddedCover X Bool where
  Part | true => Y | false => Z
  topology | true => (inferInstance : TopologicalSpace Y) | false => (inferInstance : TopologicalSpace Z)
  into | true => f | false => g
  isOpenEmbedding | true => hf | false => hg
  coverage x := (h x).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩

def ternary {W : Type p} [TopologicalSpace W] (f : Y → X) (g : Z → X) (o : W → X)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (ho : IsOpenEmbedding o)
    (h : ∀ x, x ∈ range f ∨ x ∈ range g ∨ x ∈ range o) : EmbeddedCover X (Option Bool) where
  Part | some true => Y | some false => Z | none => W
  topology
    | some true => inferInstanceAs (TopologicalSpace Y)
    | some false => inferInstanceAs (TopologicalSpace Z)
    | none => inferInstanceAs (TopologicalSpace W)
  into | some true => f | some false => g | none => o
  isOpenEmbedding | some true => hf | some false => hg | none => ho
  coverage x := (h x).elim (fun h => ⟨some true, h⟩)
    fun h => h.elim (fun h => ⟨some false, h⟩) (fun h => ⟨none, h⟩)

end EmbeddedCover
end

end OAI.AlgebraicTopology.GroupoidVanKampen

/-! ## Construct local germs making a section when transit simply-connected -/

namespace OAI.AlgebraicTopology.GroupoidVanKampen

noncomputable section

open Function Set Filter _root_.Topology TopologicalSpace unitInterval Transport
open Path.Homotopic.Quotient (refl trans)
universe u v w
variable {X : Type u} {G : X→ Type v} {U : Type w} [TopologicalSpace X] {ι : Type*}

structure LocalSystem (G : X→ Type v) (U : Type w) (O : ι → Set X) where
 isOpen : ∀ i, IsOpen (O i)
 isPathConnected : ∀ i, IsPathConnected (O i)
 cover : ∀ x, ∃ i, x ∈ O i
 trivialization : ∀ i (x : O i), U ≃ G x.val
 isOpen_agreement : ∀ i j a b, IsOpen {x | ∃ (p : x∈O i) (q : x∈O j), trivialization i ⟨x,p⟩ a=trivialization j ⟨x,q⟩ b}

variable {O : ι→Set X}
namespace LocalSystem
variable (D : LocalSystem G U O)

private def baseTrivialization (x) : U ≃ G x := D.trivialization _ ⟨x, (D.cover x).choose_spec⟩

private def transition (i) (x : O i) : Equiv.Perm U :=
  (D.baseTrivialization x).trans (D.trivialization i x).symm

private lemma transition_apply (i) (x : O i) (a : U) :
    D.trivialization i x (D.transition i x a) = D.baseTrivialization x a :=
  Equiv.apply_symm_apply ..

private lemma agree_along (γ : Curve X) {i j a b} (hi : ∀ t, γ t ∈ O i) (hj : ∀ t, γ t ∈ O j)
    (u v : I)
 (p : D.trivialization i ⟨γ u, hi u⟩ a = D.trivialization j ⟨γ u, hj u⟩ b) :
   D.trivialization i ⟨γ v, hi v⟩ a = D.trivialization j ⟨γ v, hj v⟩ b := by
 let U (b : _) := {t : I | D.trivialization i ⟨γ t,hi t⟩ a=D.trivialization j ⟨γ t,hj t⟩ b}
 have o (b) : IsOpen (U b) := by
   convert (D.isOpen_agreement i j a b).preimage γ.continuous using 1; ext x; exact ⟨fun p => ⟨_, _, p⟩, fun ⟨_, _, p⟩ => p⟩
 have C : IsClosed (U b) := by
   apply isOpen_compl_iff.mp; apply isOpen_iff_mem_nhds.mpr; intro x h
   obtain ⟨d, e⟩ := (D.trivialization j ⟨γ x, hj x⟩).surjective (D.trivialization i ⟨γ x, hi x⟩ a)
   have K : d≠b := by rintro rfl; exact h e.symm
   refine mem_of_superset ((o d).mem_nhds (show x ∈ U d from e.symm))
     (fun t ht hx => K ((D.trivialization j ⟨γ t, hj t⟩).injective
         ((show D.trivialization i ⟨γ t, hi t⟩ a = D.trivialization j ⟨γ t,
           hj t⟩ d from ht).symm.trans (show _ ∈ U b from hx))))
 exact (show v ∈ U b from (IsClopen.eq_univ ⟨C, o b⟩ ⟨u, p⟩).symm ▸ mem_univ v)

private def descentData : DescentData X ι (Equiv.Perm U) where
 chart := O
 opens := D.isOpen
 cover := D.cover
 read := fun i => coboundary (transition D i)
 agree i j γ δ h := by
   let p : Curve X := ⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩
   have J (t : I) : p t ∈ O j := (show p t = (δ t).val from h t).symm ▸ (δ t).2
   have W (t) : δ t = ⟨p t, J t⟩ := Subtype.ext (h _).symm
   ext a : 1
   change ((transition D i (γ 0)).symm (transition D i (γ 1) a)) =
     ((transition D j (δ 0)).symm (transition D j (δ 1) a))
   rw [W 0, W 1]
   let d := D.transition i (γ 1) a; let b := D.transition j ⟨p 1, J 1⟩ a
   change (D.baseTrivialization (p 0)).symm (D.trivialization i (γ 0) d) =
     (D.baseTrivialization (p 0)).symm (D.trivialization j ⟨p 0, J 0⟩ b)
   exact congrArg _ (D.agree_along p (show ∀ t, p t ∈ O i from fun t => (γ t).2) J 1 0
       ((D.transition_apply i (γ 1) a).trans (D.transition_apply j ⟨p 1, J 1⟩ a).symm))

variable [SimplyConnectedSpace X]

private def toBase (b x : X) := D.descentData.glued.eval (chosenPathClass x b)

private lemma toBase_self (b) : toBase D b b = 1 := by
  unfold toBase; rw [Subsingleton.elim (chosenPathClass b b) (refl b), Transport.eval_refl]

private lemma toBase_transition (b : X) (i) (x y : O i) :
    toBase D b x = ((D.transition i x)⁻¹ * D.transition i y) * toBase D b y := by
 let _ : PathConnectedSpace (O i) := isPathConnected_iff_pathConnectedSpace.mp (D.isPathConnected i)
 let P : PathClass x y := chosenPathClass x y
 let Q : PathClass (x : X) y.val := P.map (D.descentData.incl i)
 unfold toBase; rw [show chosenPathClass x.val b = trans Q (chosenPathClass y.val b) from Subsingleton.elim .., Transport.eval_trans]; congr 1
 change D.descentData.glued.eval (P.map (D.descentData.incl i)) = _
 erw [←Transport.pull_eval]; exact (congrArg (fun (t : Transport (O i) _) => t.eval P) (D.descentData.glued_patch i)).trans (eval_coboundary (D.transition i) P)

include D in
theorem exists_section (b : X) (a : G b) : ∃ s : ∀ x, G x, s b = a ∧ ∀ i, ∃ c : U, ∀ x : O i,
      s x.val = D.trivialization i x c := by
 let z (x : X) := D.toBase b x ((D.baseTrivialization b).symm a)
 let s (x : X) := D.baseTrivialization x (z x)
 refine ⟨s, ?_, ?_⟩
 · dsimp only [s, z]; rw [toBase_self]; simp
 intro i; obtain ⟨y⟩ := (D.isPathConnected i).nonempty.to_subtype
 refine ⟨D.transition i y (z y), fun x => ?_⟩; change D.baseTrivialization x.val (z x.val) = _
 rw [← transition_apply D i x]; congr 1; change D.transition i x (D.toBase b _ ((D.baseTrivialization b).symm a)) = _; rw [D.toBase_transition b i x y]; simp [z]

end LocalSystem

end

end OAI.AlgebraicTopology.GroupoidVanKampen
