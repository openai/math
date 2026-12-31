module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BTreeCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Formal

/-!
# Einstein polynomials on series jets

For the wave analysis (e.g., ADS bchirp, transaction on the stencil;
F A3, interaction trees) we often need squarefree coefficients
of the Einstein tensor density, action and other geometric expressions.
We especially need:

* Dependence on input coefficients through the label in question.
* Scaling laws.
* Cost estimates in terms of the input coefficients; also on
their differences; and with a special gain (or loss) in certain
labels.
* Maybe also support rules, or regularity in whole families.

Although we work with series and exact field data, these
calculations will be much like those for a fixed pointwise jet.
It's important to be able to chain them (as when constructing a tree);
we can get a cost bound even independent of the number of legs,
if we organize the budget with slack.

`Bill` is a generic relation between coefficient rings, similar
to `EE.Rel` but graded by labels. Polynomial estimates are stated in terms of
propagation of such relations on families (of course, singleton families
are allowed).

`Coffer`: the input dataset for these algebraic operators. No
symmetry, and in general no invertibility, is assumed. Slots in a jet have the
same order as in EE. Coefficients of the series themselves are not
constrained to have squarefree support, which makes expression in
terms of `EE.Formal` often definitional. However, such
conversions can be too expensive if done in one shot; see e.g.
`Coffer.form_density`.

Main contract: `FolioTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Matrix
open Ext.Tree (M V)

abbrev Rod (R : Type) :=
  M R × (Fin 4 → M R) × (Fin 4 → Fin 4 → M R)

structure Coffer (σ R : Type) where
  Λ : R
  μ : R
  rod : Rod (Series σ R)

section
variable {σ R : Type}

namespace Rod

abbrev g (r : Rod R) : M R :=
  r.1

abbrev dg (r : Rod R) : Fin 4 → M R :=
  r.2.1

abbrev ddg (r : Rod R) : Fin 4 → Fin 4 → M R :=
  r.2.2

theorem ext {r s : Rod R} (h : r.g = s.g) (h' : r.dg = s.dg) (h'' : r.ddg = s.ddg) :
    r = s :=
  Prod.ext h (Prod.ext h' h'')

/-- Squarefree coefficient. -/
def part (r : Rod (Series σ R)) (I : Finset σ) : Rod R :=
  (Series.mat r.g (MI.mark I),
    fun i => Series.mat (r.dg i) (MI.mark I),
    fun i j => Series.mat (r.ddg i j) (MI.mark I))

def make [Field R] (f : Finset σ → Rod R) : Rod (Series σ R) :=
  (Tree.series (fun I => (f I).g),
    fun i => Tree.series (fun I => (f I).dg i),
    fun i j => Tree.series (fun I => (f I).ddg i j))

@[simp] theorem make_part [Field R] (f : Finset σ → Rod R) (I : Finset σ) :
    (make f).part I = f I := by
  simp [part, make, g, dg, ddg, Tree.series]

def scale [Semiring R] (t : R) (r : Rod R) : Rod R :=
  (r.g, t • r.dg, t ^ 2 • r.ddg)

/-- Plane-wave principal jet. Include any factor $i$ in the
momentum argument if needed. -/
def plane [Semiring R] (p : V R) (y : M R) : Rod R :=
  (y, fun i => p i • y, fun i j => (p i * p j) • y)

def spot {F : Type} [Cal.Spots F R] (g : V F → M R) (x : V F) : Rod R :=
  (g x, EE.Spot.dm g x, EE.Spot.ddm g x)

def form {F : Type} [Cal.Spots F R] (g : EE.Formal.Tensor σ (Fin 4) F R)
    (x : V F) : Rod (Series σ R) :=
  (EE.Formal.packM g x, EE.Formal.packDM g x, EE.Formal.packDDM g x)

theorem form_part {F : Type} [Cal.Spots F R] (f : EE.Formal.Tensor σ (Fin 4) F R)
    (x : V F) (I : Finset σ) :
    (form f x).part I = spot (f (MI.mark I)) x :=
  rfl

@[simp] theorem scale_one [Semiring R] (r : Rod R) : r.scale 1 = r := by
  rw [scale, one_pow, one_smul, one_smul]

section
open EE.Spot Cal Filter

variable {F : Type} [Field F] [Streets F] [Spots F F]
  [Field R] [Spots F R] [Algebra F R] [Laws F R]
  {x : V F} {f g : V F → M R}

theorem spot_congr [LinearOrder F] [IsStrictOrderedRing F] [City F]
    (hf : niceM f x) (he : f =ᶠ[hood x] g) :
    spot f x = spot g x :=
  Rod.ext (hood_self (p := fun z => f z = g z) he) (dm_congr hf he) (ddm_congr hf he)

theorem spot_zero (x : V F) : spot (fun _ => (0 : M R)) x = 0 :=
  Rod.ext rfl (dm_const ..) (ddm_const ..)

theorem spot_neg (hf : niceM f x) :
    spot (fun y => -f y) x = -spot f x :=
  Rod.ext rfl (dm_neg hf) (ddm_neg hf)

theorem spot_add (hf : niceM f x) (hg : niceM g x) :
    spot (fun y => f y + g y) x = spot f x + spot g x :=
  Rod.ext rfl (dm_add hf hg) (ddm_add hf hg)

theorem spot_sub (hf : niceM f x) (hg : niceM g x) :
    spot (fun y => f y - g y) x = spot f x - spot g x :=
  Rod.ext rfl (dm_sub hf hg) (ddm_sub hf hg)

theorem spot_const_smul (a : R) (hf : niceM f x) :
    spot (fun y => a • f y) x = a • spot f x :=
  Rod.ext rfl (dm_const_smul a hf) (ddm_const_smul a hf)

end

end Rod

namespace Coffer

variable (c : Coffer σ R)

def jet (I : Finset σ) : Rod R :=
  c.rod.part I

def form {F : Type} [Cal.Spots F R] (Λ : R) (b : V F → R)
    (g : EE.Formal.Tensor σ (Fin 4) F R) (x : V F) : Coffer σ R :=
  ⟨Λ, b x, Rod.form g x⟩

def root : M R :=
  Series.mat c.rod.g 0

@[simp] theorem jet_empty_g : (c.jet ∅).g = c.root := by
  rw [jet, Rod.part, MI.mark_empty]
  rfl

variable [Finite σ] [Field R] [CharZero R]

def di : R :=
  (c.root.det)⁻¹

def upperSeries : M (Series σ R) :=
  Series.invM (Series.C c.di) c.rod.g

def volSeries : Series σ R :=
  Series.volM EE.half (Series.C c.di) (Series.C c.μ) c.rod.g

def christSeries : Fin 4 → Fin 4 → Fin 4 → Series σ R :=
  EE.christ c.upperSeries c.rod.dg

def densitySeries : M (Series σ R) :=
  EE.density (Series.C c.Λ) c.volSeries c.rod.g c.upperSeries c.rod.dg c.rod.ddg

def mixedSeries : M (Series σ R) :=
  c.densitySeries * c.rod.g

def lagrSeries : Series σ R :=
  EE.lagr (Series.C c.Λ) c.volSeries c.upperSeries c.rod.dg c.rod.ddg

def linLagrSeries (h : Rod (Series σ R)) : Series σ R :=
  EE.linLagr (Series.C c.Λ) c.volSeries c.upperSeries c.rod.dg c.rod.ddg h.g h.dg h.ddg

def boundarySeries (h : Rod (Series σ R)) : V (Series σ R) :=
  EE.boundary c.volSeries c.upperSeries c.rod.dg h.g h.dg

def upper (I : Finset σ) : M R :=
  Series.mat c.upperSeries (MI.mark I)

def vol (I : Finset σ) : R :=
  c.volSeries (MI.mark I)

def christ (I : Finset σ) : Fin 4 → Fin 4 → Fin 4 → R :=
  fun i j k => c.christSeries i j k (MI.mark I)

def density (I : Finset σ) : M R :=
  Series.mat c.densitySeries (MI.mark I)

def mixed (I : Finset σ) : M R :=
  Series.mat c.mixedSeries (MI.mark I)

def lagr (I : Finset σ) : R :=
  c.lagrSeries (MI.mark I)

def linLagr (h : Rod (Series σ R)) (I : Finset σ) : R :=
  c.linLagrSeries h (MI.mark I)

def boundary (h : Rod (Series σ R)) (I : Finset σ) : V R :=
  fun i => c.boundarySeries h i (MI.mark I)

section
variable {F : Type} [Cal.Spots F R] (Λ : R) (b : V F → R)
  (g h : EE.Formal.Tensor σ (Fin 4) F R) (x : V F) (I : Finset σ)

omit [Finite σ] [Field R] [CharZero R] in
theorem form_jet :
    (form Λ b g x).jet I = Rod.spot (g (MI.mark I)) x :=
  rfl

open EE.Formal

omit [CharZero R] in
theorem form_upperSeries :
    (form Λ b g x).upperSeries = packM (EE.Formal.upper g) x := by
  rw [upperSeries, packM_upper]
  rfl

theorem form_volSeries :
    (form Λ b g x).volSeries = pack (EE.Formal.vol g b) x := by
  rw [volSeries, pack_vol]
  rfl

theorem form_densitySeries :
    (form Λ b g x).densitySeries =
      packM (EE.Formal.density (Series.C Λ) (EE.Formal.vol g b) g) x := by
  rw [densitySeries, form_volSeries, form_upperSeries, packM_density]
  rfl

theorem form_lagrSeries :
    (form Λ b g x).lagrSeries = pack (EE.Formal.lagr (Series.C Λ) (EE.Formal.vol g b) g) x := by
  rw [lagrSeries, form_volSeries, form_upperSeries, pack_lagr]
  rfl

theorem form_linLagrSeries :
    (form Λ b g x).linLagrSeries (Rod.form h x) =
      pack (EE.Formal.linLagr (Series.C Λ) (EE.Formal.vol g b) g h) x := by
  rw [linLagrSeries, form_volSeries, form_upperSeries, pack_linLagr]
  rfl

theorem form_boundarySeries :
    (form Λ b g x).boundarySeries (Rod.form h x) =
      packV (EE.Formal.boundary (EE.Formal.vol g b) g h) x := by
  rw [boundarySeries, form_volSeries, form_upperSeries, packV_boundary]
  rfl

omit [CharZero R] in
theorem form_upper :
    (form Λ b g x).upper I = EE.Formal.upper g (MI.mark I) x := by
  rw [upper, form_upperSeries]
  rfl

theorem form_vol :
    (form Λ b g x).vol I = EE.Formal.vol g b (MI.mark I) x := by
  rw [vol, form_volSeries]
  rfl

theorem form_density :
    (form Λ b g x).density I =
      EE.Formal.density (Series.C Λ) (EE.Formal.vol g b) g (MI.mark I) x := by
  rw [density, form_densitySeries]
  rfl

theorem form_lagr :
    (form Λ b g x).lagr I = EE.Formal.lagr (Series.C Λ) (EE.Formal.vol g b) g (MI.mark I) x := by
  rw [lagr, form_lagrSeries]
  rfl

theorem form_linLagr :
    (form Λ b g x).linLagr (Rod.form h x) I =
      EE.Formal.linLagr (Series.C Λ) (EE.Formal.vol g b) g h (MI.mark I) x := by
  rw [linLagr, form_linLagrSeries]
  rfl

theorem form_boundary :
    (form Λ b g x).boundary (Rod.form h x) I =
      EE.Formal.boundary (EE.Formal.vol g b) g h (MI.mark I) x := by
  unfold boundary
  rw [form_boundarySeries]
  rfl

end

/-! ## Plane-wave inputs -/

def flat (p : σ → V R) (Y : Finset σ → M R) : Coffer σ R :=
  let g := Tree.series Y
  let D := Tree.planeD p
  ⟨0, 1, (g, D.dm g, D.ddm g)⟩

section
variable (p : σ → V R) (Y : Finset σ → M R)

theorem flat_jet (I : Finset σ) :
    (flat p Y).jet I = Rod.plane (Tree.mom p I) (Y I) := by
  have h : ∀ a b, Tree.series Y a b (MI.mark I) = Y I a b := by simp [Tree.series]
  dsimp [jet, flat, Rod.part, Rod.plane, Rod.g, Rod.dg, Rod.ddg]
  refine Prod.ext (Matrix.ext h) (Prod.ext ?_ ?_)
  · ext i a b
    change Tree.planeD p i _ (MI.mark I) = _ * _
    rw [Tree.planeD_apply, h]
  · ext i j a b
    change Tree.planeD p i (Tree.planeD p j _) (MI.mark I) = _ * _
    rw [Tree.planeD_apply, Tree.planeD_apply, h, ← mul_assoc]

theorem flat_root : (flat p Y).root = Y ∅ := by
  rw [← jet_empty_g, flat_jet]
  rfl

theorem flat_upperSeries : (flat p Y).upperSeries = Tree.inv Y := by
  rw [upperSeries, di, flat_root]
  rfl

theorem flat_volSeries : (flat p Y).volSeries = Tree.vol Y := by
  rw [volSeries, di, flat_root, flat]
  simp only [map_one]
  rfl

theorem flat_densitySeries :
    (flat p Y).densitySeries =
      EE.density 0 (Tree.vol Y) (Tree.series Y) (Tree.inv Y)
        ((Tree.planeD p).dm (Tree.series Y)) ((Tree.planeD p).ddm (Tree.series Y)) := by
  rw [densitySeries, flat_upperSeries, flat_volSeries]
  rw [show Series.C (flat p Y).Λ = (0 : Series σ R) from map_zero _]
  rfl

theorem flat_lagrSeries :
    (flat p Y).lagrSeries =
      EE.lagr 0 (Tree.vol Y) (Tree.inv Y)
        ((Tree.planeD p).dm (Tree.series Y)) ((Tree.planeD p).ddm (Tree.series Y)) := by
  rw [lagrSeries, flat_upperSeries, flat_volSeries]
  rw [show Series.C (flat p Y).Λ = (0 : Series σ R) from map_zero _]
  rfl

theorem flat_density (I : Finset σ) :
    (flat p Y).density I = -Tree.current p Y I := by
  rw [density, flat_densitySeries]
  unfold Tree.current
  exact (neg_neg _).symm

theorem flat_lagr (I : Finset σ) :
    (flat p Y).lagr I = -Tree.action p Y I := by
  rw [lagr, flat_lagrSeries]
  unfold Tree.action
  exact (neg_neg _).symm

end

/-- Wave inputs with an extra derivative scaling; e.g. $t=i$. -/
def wave (t μ : R) (p : σ → V R) (Y : Finset σ → M R) : Coffer σ R :=
  ⟨0, μ, Rod.make (fun I => (Rod.plane (Tree.mom p I) (Y I)).scale t)⟩

omit [Finite σ] [CharZero R] in
theorem wave_jet (t μ : R) (p : σ → V R) (Y : Finset σ → M R) (I : Finset σ) :
    (wave t μ p Y).jet I = (Rod.plane (Tree.mom p I) (Y I)).scale t := by
  simp [wave, jet]

/-! ## Rotation and dependence on the top coefficient -/

section
variable (d : Coffer σ R) (L : Finset σ) (t δ : R) (θ : σ → R)

/-- Change the derivative scale by `t`, volume by `δ`,
and scale individual leaves by `θ`. -/
structure Rotation : Prop where
  Λ : d.Λ = t ^ 2 * c.Λ
  μ : d.μ = δ * c.μ
  jet : ∀ I, I ⊆ L → d.jet I = (∏ i ∈ I, θ i) • (c.jet I).scale t

def Turns (a : R) (h k : Rod (Series σ R)) : Prop :=
  ∀ I, I ⊆ L → k.part I = (a * ∏ i ∈ I, θ i) • (h.part I).scale t

structure RotationFacts : Prop where
  upper : d.upper L = (∏ i ∈ L, θ i) • c.upper L
  vol : d.vol L = (δ * ∏ i ∈ L, θ i) * c.vol L
  christ : d.christ L = (t * ∏ i ∈ L, θ i) • c.christ L
  density : d.density L = (δ * t ^ 2 * ∏ i ∈ L, θ i) • c.density L
  mixed : d.mixed L = (δ * t ^ 2 * ∏ i ∈ L, θ i) • c.mixed L
  lagr : d.lagr L = (δ * t ^ 2 * ∏ i ∈ L, θ i) * c.lagr L
  linLagr {a h k} : Turns L t θ a h k →
    d.linLagr k L = (a * δ * t ^ 2 * ∏ i ∈ L, θ i) * c.linLagr h L
  boundary {a h k} : Turns L t θ a h k →
    d.boundary k L = (a * δ * t * ∏ i ∈ L, θ i) • c.boundary h L

end

structure Facts : Prop where
  rotation {d L t δ θ} :
    c.Rotation d L t δ θ → c.RotationFacts d L t δ θ
  upper_empty : c.upper ∅ = (c.root)⁻¹
  density_empty :
    c.density ∅ =
      EE.density c.Λ c.μ c.root (c.root)⁻¹ (c.jet ∅).dg (c.jet ∅).ddg
  upper_top {d : Coffer σ R} {L : Finset σ}
      (ne : L.Nonempty)
      (same : ∀ I, I ⊂ L → c.jet I = d.jet I)
      (hg : EE.IsMetric c.root) :
    c.upper L - d.upper L = EE.linInv (c.root)⁻¹ ((c.jet L).g - (d.jet L).g)
  density_top {d : Coffer σ R} {L : Finset σ}
      (ne : L.Nonempty)
      (e : c.Λ = d.Λ) (e' : c.μ = d.μ)
      (same : ∀ I, I ⊂ L → c.jet I = d.jet I)
      (hg : EE.IsMetric c.root) (hm : c.μ ≠ 0) :
    c.density L - d.density L =
      EE.linDensity c.Λ c.μ c.root (c.root)⁻¹ (c.jet ∅).dg (c.jet ∅).ddg
        ((c.jet L).g - (d.jet L).g)
        ((c.jet L).dg - (d.jet L).dg)
        ((c.jet L).ddg - (d.jet L).ddg)

end Coffer

/-! ## Polynomial relations -/

/--
A relation between two rings of coefficients, with labels and a cost.
Intended to apply to a pair of coefficients with that label,
and compatible with arithmetic. Multiplication uses disjoint
labels (as we are ultimately interested in squarefree coefficients).
-/
structure Bill (σ A B : Type) [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] where
  r : Finset σ → ℕ → A → B → Prop
  mono {I p q a b} : r I p a b → p ≤ q → r I q a b
  add {I p a b c d} : r I p a c → r I p b d → r I p (a + b) (c + d)
  mul [DecidableEq σ] {I J p q a b c d} :
    Disjoint I J → r I p a c → r J q b d → r (I ∪ J) (p + q) (a * b) (c * d)
  neg {I p a b} : r I p a b → r I p (-a) (-b)
  zero (I) : r I 0 0 0
  one : r ∅ 0 1 1
  half : r ∅ 0 EE.half EE.half

namespace Bill

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  (P : Bill σ A B)

/-- A strengthened multiplication rule. We can deduct at least 15
from the cost of a strict split; this will absorb the costs from
inverse and volume. -/
structure Discount : Prop where
  mul : ∀ [DecidableEq σ] ⦃I J : Finset σ⦄ ⦃p q a b c d⦄,
    I.Nonempty → J.Nonempty → Disjoint I J → P.r I p a c → P.r J q b d →
    P.r (I ∪ J) (p + q - 15) (a * b) (c * d)

/-- Ordinary relation at the empty label. -/
def empty : EE.Rel A B where
  r := P.r ∅
  mono := P.mono
  add := P.add
  neg := P.neg
  zero := P.zero ∅
  one := P.one
  half := P.half
  mul := by
    classical
    intro _ _ _ _ _ _ h h'
    simpa using P.mul (by simp) h h'

def ofRel (Q : EE.Rel A B) : Bill σ A B where
  r _ := Q.r
  mono := Q.mono
  add := Q.add
  neg := Q.neg
  zero _ := Q.zero
  one := Q.one
  half := Q.half
  mul _ := Q.mul

variable {I : Finset σ} {p q : ℕ} {a b : A} {c d : B}

theorem zero' : P.r I p 0 0 :=
  P.mono (P.zero I) (Nat.zero_le _)

theorem sub (h : P.r I p a c) (h' : P.r I p b d) : P.r I p (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact P.add h (P.neg h')

theorem mul_left (h : P.r ∅ p a c) (h' : P.r I q b d) : P.r I (p + q) (a * b) (c * d) := by
  classical
  simpa using P.mul (by simp) h h'

theorem sum {ι : Type*} {T : Finset ι} {f : ι → A} {g : ι → B}
    (h : ∀ i ∈ T, P.r I p (f i) (g i)) :
    P.r I p (∑ i ∈ T, f i) (∑ i ∈ T, g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (P.zero' (p := p) (I := I))
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact P.add (h _ (by simp)) (ih fun i hm => h i (by simp [hm]))

end

variable {S X Z : Type} [Field R] [CharZero R] [Field S] [CharZero S]
variable (P : Bill σ (X → R) (Z → S))

section
variable (I : Finset σ) (k : ℕ)

abbrev mat (g : X → M R) (g' : Z → M S) :=
  ∀ i j, P.r I k (fun x => g x i j) (fun z => g' z i j)

structure HasRod (h : X → Rod R) (h' : Z → Rod S) : Prop where
  g : P.mat I k (fun x => (h x).g) (fun z => (h' z).g)
  dg : ∀ i, P.mat I k (fun x => (h x).dg i) (fun z => (h' z).dg i)
  ddg : ∀ i j, P.mat I k (fun x => (h x).ddg i j) (fun z => (h' z).ddg i j)

end

variable (L : Finset σ) (c : X → Coffer σ R) (d : Z → Coffer σ S)

/-- Families of inputs on the two sides, related through L.
The extra fee-0 hypothesis will normally ask for a relation between
constant 1 families. -/
structure Input : Prop where
  Λ : P.r ∅ 3 (fun x => (c x).Λ) (fun z => (d z).Λ)
  μ : P.r ∅ 3 (fun x => (c x).μ) (fun z => (d z).μ)
  di : P.r ∅ 3 (fun x => (c x).di) (fun z => (d z).di)
  unit : P.r ∅ 0 (fun x => (c x).di * (c x).root.det) (fun z => (d z).di * (d z).root.det)
  jet : ∀ I, I ⊆ L → P.HasRod I 3 (fun x => (c x).jet I) (fun z => (d z).jet I)

abbrev HasDir (h : X → Rod (Series σ R)) (h' : Z → Rod (Series σ S)) :=
  ∀ I, I ⊆ L → P.HasRod I 3 (fun x => (h x).part I) (fun z => (h' z).part I)

variable [Finite σ]

structure Output (k : ℕ) : Prop where
  upper : P.mat L k (fun x => (c x).upper L) (fun z => (d z).upper L)
  vol : P.r L k (fun x => (c x).vol L) (fun z => (d z).vol L)
  christ : ∀ i j l, P.r L k (fun x => (c x).christ L i j l) (fun z => (d z).christ L i j l)
  density : P.mat L k (fun x => (c x).density L) (fun z => (d z).density L)
  mixed : P.mat L k (fun x => (c x).mixed L) (fun z => (d z).mixed L)
  lagr : P.r L k (fun x => (c x).lagr L) (fun z => (d z).lagr L)
  linLagr {h h'} : P.HasDir L h h' →
    P.r L k (fun x => (c x).linLagr (h x) L) (fun z => (d z).linLagr (h' z) L)
  boundary {h h'} : P.HasDir L h h' → ∀ i,
    P.r L k (fun x => (c x).boundary (h x) L i) (fun z => (d z).boundary (h' z) L i)

end Bill

end

/-! ## Contract -/

class FolioTheory : Prop where
  pay {σ X Z R S : Type} [Finite σ] [Field R] [CharZero R] [Field S] [CharZero S]
      {P : Bill σ (X → R) (Z → S)} {L c d} :
    P.Input L c d → P.Output L c d (200 + 15 * L.card)
  discount {σ X Z R S : Type} [Finite σ] [Field R] [CharZero R] [Field S] [CharZero S]
      {P : Bill σ (X → R) (Z → S)} {L c d} :
    P.Input L c d → P.Discount → P.Output L c d 200
  facts {σ R : Type} [Finite σ] [Field R] [CharZero R] (c : Coffer σ R) :
    c.Facts

namespace Bill

variable [FolioTheory] {σ X Z R S : Type} [Finite σ] [Field R] [CharZero R]
  [Field S] [CharZero S] {P : Bill σ (X → R) (Z → S)}
  {L : Finset σ} {c : X → Coffer σ R} {d : Z → Coffer σ S}

theorem Input.pay (h : P.Input L c d) : P.Output L c d (200 + 15 * L.card) :=
  FolioTheory.pay h

theorem Input.discount (h : P.Input L c d) (hs : P.Discount) : P.Output L c d 200 :=
  FolioTheory.discount h hs

end Bill

namespace Coffer

variable [FolioTheory] {σ R : Type} [Finite σ] [Field R] [CharZero R]

theorem facts (c : Coffer σ R) : c.Facts :=
  FolioTheory.facts c

theorem Rotation.facts {c d : Coffer σ R} {L : Finset σ} {t δ : R} {θ : σ → R}
    (h : c.Rotation d L t δ θ) :
    c.RotationFacts d L t δ θ :=
  c.facts.rotation h

variable (t μ : R) (p : σ → V R) (Y : Finset σ → M R)

omit [FolioTheory] in
theorem wave_rotation (L : Finset σ) :
    (flat p Y).Rotation (wave t μ p Y) L t μ (fun _ => 1) where
  Λ := (mul_zero _).symm
  μ := (mul_one _).symm
  jet I _ := by rw [wave_jet, flat_jet, Finset.prod_const_one, one_smul]

theorem wave_density (L : Finset σ) :
    (wave t μ p Y).density L = (-(μ * t ^ 2)) • Tree.current p Y L := by
  rw [(wave_rotation t μ p Y L).facts.density, flat_density,
      Finset.prod_const_one, mul_one, smul_neg, neg_smul]

theorem wave_lagr (L : Finset σ) :
    (wave t μ p Y).lagr L = (-(μ * t ^ 2)) * Tree.action p Y L := by
  rw [(wave_rotation t μ p Y L).facts.lagr, flat_lagr,
      Finset.prod_const_one, mul_one, mul_neg, neg_mul]

end Coffer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
