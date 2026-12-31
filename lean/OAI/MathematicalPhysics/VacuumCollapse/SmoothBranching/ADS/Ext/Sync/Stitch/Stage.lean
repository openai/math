module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch.Posing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Parcel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Latch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintBoost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Paired

/-!
# Linearization of clear metric perturbations

* On a posed stage, the linearized contravariant Einstein density of a clear
  field is again clear. Basic mechanism: Green property persists under ∂x.
* Rotation covariance, reality.
* Real mean soft correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch.Stage

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open Set Filter ZoomCalc Rotate Credit
open scoped Matrix

section Lifts

variable {A A' B B' : Type} [Reps A A'] [Field B] [Field B']
variable [Reps B B'] [RepsMul B B'] [RepsGroup B B']
variable {U : Set A}

omit [RepsGroup B B'] in
lemma lifts_prod {ι : Type} {F : ι → A → B} {s : Finset ι}
    (h : ∀ i ∈ s, LiftsOn (F i) U) : LiftsOn (fun a => ∏ i ∈ s, F i a) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using LiftsOn.const (U := U) (1 : B)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {F : A → Matrix (Fin 4) (Fin 4) B}

lemma lifts_det (h : LiftsOn F U) : LiftsOn (fun a => (F a).det) U := by
  simp only [Matrix.det_apply']
  exact LiftsOn.sum fun σ _ => (LiftsOn.const _).mul (lifts_prod fun i _ => h.entry _ i)

lemma lifts_adj (h : LiftsOn F U) : LiftsOn (fun a => (F a).adjugate) U := by
  refine LiftsOn.matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine lifts_det (LiftsOn.matrix fun k l => ?_)
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split
  · split <;> exact LiftsOn.const _
  exact h.entry k l

lemma lifts_inv [RepsInv B B'] (h : LiftsOn F U) (hn : ∀ a ∈ U, (F a).det ≠ 0) :
    LiftsOn (fun a => (F a)⁻¹) U := by
  refine LiftsOn.matrix fun i j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply]
  exact ((lifts_det h).inv hn).mul ((lifts_adj h).entry i j)

end Lifts

open Cal EE.Spot

variable [Zoom] {w : ℝ}

def slice (F : Site → KM) (y : Site) : MF := fun x => F (y.1, y.2.1, x)

lemma slice_width {F : Site → KM} (h : UniformZ w F) (y : Site) : UniformZ w (slice F y) where
  lifts := ((LiftsOn.const _).pair ((LiftsOn.const _).pair LiftsOn.id)).post h.lifts
  hol x := by
    intro γ a g
    refine h.hol (y.1, y.2.1, x) ((Arc.const _).pair ((Arc.const _).pair a)) ?_
    intro t ht
    refine High.pair ?_ (High.pair ?_ (g ht)) <;> rw [sub_self] <;> exact High.zero

def D (i : Fin 4) (F : Site → KM) (y : Site) : KM :=
  dm (slice F y) y.2.2 i

private abbrev assoc (F : Site → KM) (y : (K × K) × K4) : KM := F (y.1.1, y.1.2, y.2)

private lemma assoc_width {F : Site → KM} (h : UniformZ w F) : UniformZ w (assoc F) where
  lifts := (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)).post h.lifts
  hol y _ a g := h.hol (y.1.1, y.1.2, y.2) (a.fst.fst.pair (a.fst.snd.pair a.snd))
    (fun _ t => (High.fst (g t)).fst.pair ((High.fst (g t)).snd.pair (High.snd (g t))))

lemma slice_nice {F : Site → KM} (h : UniformZ w F) (y : Site) (x) : niceM (slice F y) x :=
  niceM_zoom.mpr ⟨_, (slice_width h y).hol x⟩

lemma D_eq [Cal.ZoomTheory] {F : Site → KM} (h : UniformZ w F) (i : Fin 4) (y : Site) :
    D i F y = difZ (slice F y) y.2.2 (Pi.single i 1) :=
  Matrix.ext fun j k => ((slice_nice h y _).difZ_D i j k).symm

lemma D_width [Cal.ZoomTheory] [RawTheory] {F : Site → KM} (h : UniformZ w F) (i : Fin 4) :
    UniformZ w (D i F) := by
  have d := RawTheory.dx (assoc_width h) i
  have eq : D i F = fun y => dx i (assoc F) ((y.1, y.2.1), y.2.2) := funext fun y => D_eq h i y
  rw [eq]
  refine ⟨((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd).post d.lifts, ?_⟩
  intro y γ a g
  refine d.hol ((y.1, y.2.1), y.2.2) ((a.fst.pair a.snd.fst).pair a.snd.snd) ?_
  exact fun _ t => ((High.fst (g t)).pair (High.snd (g t)).fst).pair (High.snd (g t)).snd

open Ribbon

variable (s : Stage) (R u : ℝ) (V : Pos → Prop)

structure Warm {A A'} [Reps A A'] [Arcs A] (F : Site → A) : Prop where
  lifts : Lifts F
  green : s.Green R u V F

variable {s R u V}

lemma Warm.entry {F : Site → KM} (h : s.Warm R u V F) (i j) :
    s.Warm R u V (fun y => F y i j) :=
  ⟨h.lifts.entry i j, fun _ a b => h.green a b i j⟩

lemma warm_matrix {F : Site → KM} (h : ∀ i j, s.Warm R u V (fun y => F y i j)) :
    s.Warm R u V F :=
  ⟨LiftsOn.matrix fun i j => (h i j).lifts, fun _ a b i j => (h i j).green a b⟩

lemma warm_const (c : KC) : s.Warm R u V (fun _ => c) :=
  ⟨.const _, fun _ _ _ => .const _⟩

lemma Green.d [Cal.ZoomTheory] [ArcTheory] {F : Site → KM} (g : s.Green R u V F)
    (m : s.Port R u V) (h : UniformZ w F) (i : Fin 4) :
    s.Green R u V (D i F) := by
  have a (y) : HolAt F y := ⟨_, h.hol _⟩
  suffices hz : D i F = fun y => difZ F y (0, 0, Pi.single i 1) by rw [hz]; exact g.dx m a _
  funext y
  rw [D_eq h]
  have y' : HasDifZ (fun x => (y.1, y.2.1, x)) y.2.2 (Pi.single i 1) (0, 0, Pi.single i 1) :=
    (HasDifZ.const _).pair ((HasDifZ.const _).pair .id)
  exact ((y'.comp (a y)).difZ : _)

variable (s R u V)

private def warmRel : EE.Rel KC (Site → KC) where
  r _ _ f := s.Warm R u V f
  mono h _ := h
  add h h' := ⟨h.lifts.add h'.lifts, fun _ a b => (h.green a b).add (h'.green a b)⟩
  mul h h' := ⟨h.lifts.mul h'.lifts, fun _ a b => (h.green a b).mul (h'.green a b)⟩
  neg h := ⟨h.lifts.neg, fun _ a b => (h.green a b).neg⟩
  zero := warm_const 0
  one := warm_const 1
  half := warm_const _

private structure Regular (F : Site → KM) : Prop where
  width : UniformZ (2*s.P) F
  green : s.Green R u V F

variable {s R u V}

private lemma Regular.warm {F} (h : s.Regular R u V F) : s.Warm R u V F :=
  ⟨h.width.lifts, h.green⟩

private lemma Regular.d [Cal.ZoomTheory] [ArcTheory] [RawTheory]
    {F} (h : s.Regular R u V F) (m : s.Port R u V) (i : Fin 4) :
    s.Regular R u V (D i F) :=
  ⟨D_width h.width _, h.green.d m h.width _⟩

private lemma Regular.linear [Cal.ZoomTheory] [ArcTheory] [RawTheory] {G H}
    (g : s.Regular R u V G) (m : s.Port R u V) (h : s.Regular R u V H)
    (gi : s.Warm R u V (fun y => (G y)⁻¹)) (gv : s.Warm R u V (fun y => (-(G y).det).sqrt))
    (Λ : KC) :
    s.Warm R u V (fun y => Raw.L Λ (slice G y) (slice H y) y.2.2) := by
  have a := (s.warmRel R u V).linDensity_pi (p := 0)
    (Λ := 0) (μ := 0) (g := 0) (u := 0) (h := 0) (dg := 0) (ddg := 0) (dh := 0) (ddh := 0)
    (Λ' := fun _ => Λ) (μ' := fun y => (-(G y).det).sqrt) (g' := G) (u' := fun y => (G y)⁻¹) (h' := H)
    (dg' := fun y i => D i G y) (ddg' := fun y i j => D i (D j G) y)
    (dh' := fun y i => D i H y) (ddh' := fun y i j => D i (D j H) y)
    (warm_const _) gv g.warm.entry gi.entry
    (fun i => (g.d m i).warm.entry)
    (fun i j => ((g.d m j).d m i).warm.entry)
    h.warm.entry
    (fun i => (h.d m i).warm.entry)
    (fun i j => ((h.d m j).d m i).warm.entry)
  exact warm_matrix a

lemma Port.green {A A'} [Reps A A'] [Arcs A] {F : K × K4 → A} (m : s.Port R u V)
    (h : UniformZ R F) :
    s.Green R u V (fun y => F (y.1, y.2.2)) := by
  intro γ hg p
  have a := m.place_arc hg
  refine h.hol ((γ 0).1, actual s.f (γ 0)) (a.fst.pair a.snd.snd) ?_
  intro t ht
  have n := hg.near ht
  exact n.v.pair (m.actual (m.on p) n)

variable (s R)
structure Bed : Prop where
  healthy (v x) : Healthy (s.nom v x)
  width : UniformZ R (Function.uncurry s.nom)

def cast : RM →ₗ[K] KM := (Algebra.linearMap K KC).mapMatrix

def g (v : K) : MF := fun x => cast (s.nom v x)

abbrev bed (y : Site) : KM := s.g y.1 y.2.2

lemma g_det (v x) : (s.g v x).det = (s.nom v x).det :=
  ((algebraMap K KC).map_det _).symm

def lin (Λ : K) (H : Site → KM) (y : Site) : KM :=
  Raw.L Λ (s.g y.1) (slice H y) y.2.2

variable {s R}
namespace Bed
variable (h : s.Bed R)
include h
lemma symm (v x) : (s.g v x).IsSymm :=
  (h.healthy v x).symm.map _

lemma det (v x) : ExactPrice 0 (s.g v x).det := by
  rw [s.g_det]
  exact ⟨(by simpa using (h.healthy v x).price.detZ.ofK), (h.healthy v x).det_low.ofK⟩

lemma pos (v x) : 0 < (-(s.g v x).det).re := by
  rw [s.g_det]
  simpa using (h.healthy v x).det_neg

variable [RawTheory]

lemma gw : UniformZ R (Function.uncurry s.g) := RawTheory.linear h.width cast

lemma metric (v x) : IsMetricAt (s.g v) x where
  nice := niceM_zoom.mpr ⟨_, (RawTheory.freeze h.gw v).hol x⟩
  eventually_isSymm := .of_forall (h.symm v)
  det_ne := (h.det v x).low.ne_zero

variable (m : s.Port R u V)
include m

private lemma regular : s.Regular R u V s.bed := by
  refine ⟨RawTheory.mono ?_ (m.RP.trans (by linarith [m.bhalf, s.b0, m.RP])), m.green h.gw⟩
  refine ⟨(LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post h.gw.lifts, ?_⟩
  intro y γ a b
  exact h.gw.hol (y.1, y.2.2) (a.fst.pair a.snd.snd) (fun _ t => (High.fst (b t)).pair (High.snd (b t)).snd)

private lemma inv [ArcTheory] : s.Warm R u V (fun y => (s.bed y)⁻¹) where
  lifts := lifts_inv (h.regular m).width.lifts (fun _ _ => (h.det _ _).low.ne_zero)
  green _ a b := ((h.regular m).green a b).matrix_invZ (fun _ _ => (h.det _ _).1) (h.det _ _).2

private lemma vol [ElemTheory] : s.Warm R u V (fun y => (-(s.bed y).det).sqrt) where
  lifts := (lifts_det (h.regular m).width.lifts).neg.csqrt (fun _ _ => h.pos _ _)
  green _ a b := ((h.regular m).green a b).detZ.neg.csqrt (h.det _ _).low.neg
    (fun _ _ => (h.det _ _).price.neg.sub (h.det _ _).price.neg) (fun _ _ => h.pos _ _)

end Bed

lemma Clear.lin [Cal.ZoomTheory] [RawTheory] [ArcTheory] [ElemTheory]
    {F : Site → KM} (h : s.Clear R u V F) (m : s.Port R u V) (b : s.Bed R) (Λ : K) :
    s.Clear R u V (s.lin Λ F) := by
  have f : s.Regular R u V F := ⟨h.width m, h.green⟩
  have w : s.Warm R u V (s.lin Λ F) := (b.regular m).linear m f (b.inv m) (b.vol m) Λ
  refine ⟨w.lifts, ?_, ?_, w.green⟩
  · rintro ⟨v, t, x⟩
    contrapose!
    intro hx
    have e : slice F (v, t, x) =ᶠ[hood x] 0 := by
      rw [hood_zoom]
      filter_upwards [disc_mem_nhdsZ (2*s.P)] with z hz
      by_contra hn
      apply hx
      refine m.move (show s.Front V (v, t, z) from h.front hn) ?_
      exact High.pair (by rw [sub_self]; exact High.zero) (High.pair (by rw [sub_self]; exact High.zero)
        (by rw [← neg_sub]; exact High.neg hz))
    change Raw.L Λ (s.g v) (slice F (v, t, x)) x = 0
    calc
      _ = Raw.L Λ (s.g v) 0 x := (linDensity_linear ..).congr (slice_nice f.width _ _) e
      _ = _ := congrFun (RawTheory.L_zero ..) x
  · intro v t t' x ht
    have e : slice F (v, t, x) = slice F (v, t', x) := funext fun _ => h.tile ht
    unfold Stage.lin
    rw [e]

/-- Rotation covariance on sites, common contract for all metric or density fields. -/
def Spins (l : Lattice) (F : Site → KM) : Prop :=
  ∀ ⦃v v' t z⦄, l.Jump v v' t z → ∀ clk x,
    let i := Iso.az t z
    F (v', clk, i.pos x) = i.mat (F (v, clk, x))

lemma cast_mul (a b : RM) : cast (a*b) = cast a * cast b :=
  map_mul (algebraMap K KC).mapMatrix a b

lemma spin_nom {l : Lattice} (h : Film.Turns l s.nom) : Spins l s.bed := by
  intro v v' t z e _ x i
  change cast (s.nom v' (i.pos x)) = _
  rw [h e, cast_mul, cast_mul]
  rfl

lemma nice_pos (i : Iso) (x) : niceV i.pos x :=
  niceV_zoom.mpr ⟨0, fun _ a _ => (a.linear i.m.mulVecLin).add (.const _)⟩

lemma det_mat (i : Iso) (b : KM) : (i.mat b).det = b.det := by
  rw [Iso.mat, Matrix.det_mul, Matrix.det_mul, mul_comm _ b.det, mul_assoc,
    ← Matrix.det_mul, i.orth_mc', Matrix.det_one, mul_one]

section
variable [Cal.ZoomTheory]

lemma jac_pos (i : Iso) (x) : Jac i.pos x = i.m := by
  ext k j
  rw [Jac, Matrix.of_apply, ← (nice_pos i x).difZ_D]
  have e : difZ i.pos x (Pi.single j 1) = i.m *ᵥ Pi.single j 1 + 0 :=
    (((HasDifZ.id.linear i.m.mulVecLin).add (.const _)).difZ : _)
  simp [e, Matrix.mulVec_single]

lemma spotJac_pos (i : Iso) (x) : EE.Spot.jac KC i.pos x = i.mc := by
  rw [EE.Spot.jac, jac_pos]; rfl

lemma pull_eq (i : Iso) {f g : MF} (h : ∀ x, g (i.pos x) = i.mat (f x)) :
    pull i.pos g = f := by
  rw [← (i.pull_eq_iff _ _).mpr h]
  funext x
  rw [pull, spotJac_pos]
  rfl

lemma chart_pos (i : Iso) (x) : IsChartAt i.pos x where
  nice := nice_pos i x
  det_ne := by
    rw [jac_pos]
    intro h
    simpa [Matrix.det_mul, h] using congrArg Matrix.det i.orth

variable [RawTheory] {F : Site → KM}

lemma lin_symm (b : s.Bed R) (h : UniformZ w F) (hj : ∀ y, (F y).IsSymm)
    (Λ : K) (y) : (s.lin Λ F y).IsSymm :=
  let g := b.metric y.1 y.2.2
  IsSymmAt.linDensity_isSymm ⟨g.nice, g.eventually_isSymm⟩ _ _
    ⟨slice_nice h y _, Eventually.of_forall (fun _ => hj _)⟩

lemma Spins.lin [EE.Theory] {l : Lattice} (p : Spins l F)
    (b : s.Bed R) (n : Film.Turns l s.nom) (h : UniformZ w F)
    (hj : ∀ y, (F y).IsSymm) (Λ : K) : Spins l (s.lin Λ F) := by
  intro v v' t z e c x i
  let f := slice F (v, c, x)
  let f' := slice F (v', c, i.pos x)
  have h' : IsSymmAt f' (i.pos x) :=
    ⟨slice_nice h _ _, Eventually.of_forall (fun _ => hj _)⟩
  have hg (a) : s.g v' (i.pos a) = i.mat (s.g v a) := spin_nom n e c a
  have hu : Raw.vol (s.g v) x = 1 * Raw.vol (s.g v') (i.pos x) := by
    rw [one_mul, Raw.vol, Raw.vol, hg, det_mat]
  have hq : pull i.pos f' = f := pull_eq i (p e c)
  have a := (chart_pos i x).linDensity_push (b.metric v' _) h' Λ _ _ hu
  rw [pull_eq i hg, hq, spotJac_pos, one_smul] at a
  exact a.symm

end

open scoped ComplexConjugate

def bar : KM →ₗ[K] KM := LinearMap.mapMatrix
  { toFun := conj
    map_add' := map_add _
    map_smul' := fun a z => by simp [KC.smul_def] }

lemma bar_cast (a) : bar (cast a) = cast a := Matrix.ext fun _ _ => KC.conj_ofK _

lemma bar_mat (i : Iso) (a) : bar (i.mat a) = i.mat (bar a) := by
  have m (a b) : bar (a*b) = bar a * bar b := map_mul (starRingEnd KC).mapMatrix a b
  have h : bar i.mc = i.mc := bar_cast _
  have t : bar i.mcᵀ = i.mcᵀ := bar_cast (i.mᵀ)
  rw [Iso.mat, m, m, h, t]
  rfl

lemma cast_inv (a : RM) (h : a.det ≠ 0) : (cast a)⁻¹ = cast (a⁻¹) :=
  Matrix.inv_eq_right_inv (by
    rw [← cast_mul, Matrix.mul_nonsing_inv _ h.isUnit]
    exact map_one ((algebraMap K KC).mapMatrix : RM →+* KM))

section
variable [Cal.ZoomTheory] [ArcTheory] [RawTheory] {F : Site → KM}

lemma bar_D (h : UniformZ w F) (i) (y) : bar (D i F y) = D i (bar ∘ F) y := by
  rw [D_eq h, D_eq (show UniformZ w (bar ∘ F) from RawTheory.linear h bar)]
  exact ((niceM_zoom.mp (slice_nice h y _)).difZ_linear bar _).symm

lemma bar_DD (h : UniformZ w F) (i j) (y) :
    bar (D i (D j F) y) = D i (D j (bar ∘ F)) y := by
  rw [bar_D (D_width h j), show bar ∘ D j F = D j (bar ∘ F) from funext (bar_D h j)]

lemma bar_lin (b : s.Bed R) (m : s.Port R u V) (h : UniformZ w F) (Λ : K) (y) :
    bar (s.lin Λ F y) = s.lin Λ (bar ∘ F) y := by
  have hb := (b.regular m).width
  have a : bar ∘ s.bed = s.bed := funext fun y => bar_cast _
  have det := (b.healthy y.1 y.2.2).det_neg
  have inv : bar ((s.bed y)⁻¹) = (s.bed y)⁻¹ := by
    unfold bed g
    rw [cast_inv _ det.ne, bar_cast]

  let v := Raw.vol (s.g y.1) y.2.2
  have vol : conj v = v := by
    unfold v Raw.vol
    rw [g_det, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr det), KC.conj_ofK]
  calc
    _ = EE.linDensity (conj (Λ : KC)) (conj v) (bar (s.bed y)) (bar ((s.bed y)⁻¹))
        (fun i => bar (D i s.bed y)) (fun i j => bar (D i (D j s.bed) y))
        (bar (F y)) (fun i => bar (D i F y)) (fun i j => bar (D i (D j F) y)) :=
      (EE.map_linDensity conj (Λ : KC) v (s.bed y) (s.bed y)⁻¹
        (fun i => D i s.bed y) (fun i j => D i (D j s.bed) y)
        (F y) (fun i => D i F y) (fun i j => D i (D j F) y) : _)
    _ = _ := by
      rw [KC.conj_ofK, vol, inv, show bar (s.bed y) = s.bed y from bar_cast _]
      simp only [bar_D hb, bar_D h, bar_DD hb, bar_DD h, a]
      rfl

end

/-- Real soft perturbation, by pairing with the conjugate. -/
def twice : KM →ₗ[K] RM := (KC.reₗ + KC.reₗ).mapMatrix

lemma twice_cast (a : KM) : cast (twice a) = a + bar a := by
  refine Matrix.ext fun i j => ?_
  change (( (a i j).re + (a i j).re : K) : KC) = a i j + conj (a i j)
  ext <;> simp

lemma cast_injective : Function.Injective cast := by
  intro a b h
  exact Matrix.ext fun i j => (algebraMap K KC).injective (congrArg (fun u : KM => u i j) h)

lemma twice_symm {a : KM} (h : a.IsSymm) : (twice a).IsSymm :=
  h.map _

lemma twice_price {a : KM} (h : Price w a) : Price w (twice a) :=
  fun i j => (h.entry i j).re.add (h.entry i j).re

lemma bar_price {a : KM} (h : Price w a) : Price w (bar a) :=
  fun i j => (h.entry i j).conj

lemma twice_mat (i : Iso) (a : KM) :
    twice (i.mat a) = i.m * twice a * i.mᵀ := by
  apply cast_injective
  rw [twice_cast, cast_mul, cast_mul, bar_mat, twice_cast, ← i.mat_add]
  rfl

lemma Clear.twice {F : Site → KM} (h : s.Clear R u V F) : s.Clear R u V (twice ∘ F) where
  lifts := h.lifts.linear _
  green _ a b := (h.green a b).linear _
  front e := h.front (fun r => e (by rw [Function.comp_apply, r, map_zero]))
  tile p := congrArg Stage.twice (h.tile p)

abbrev TileClock := Clock (Fin 1)

section
variable {A} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def avg (F : Site → A) (v : K) (x : K4) : A :=
  ∫ᶻ t : TileClock, F (v, t 0, x) ∂unitZ

lemma avg_support {F : Site → A} {v x} (h : avg F v x ≠ 0) : ∃ t, F (v, t, x) ≠ 0 := by
  by_contra! a
  exact h (by unfold avg; simp only [a, integralZ_zero])

variable {A'} [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

lemma avg_price [RawTheory] {F : Site → A} (h : Lifts F) {v x}
    (p : ∀ t, Price w (F (v, t, x))) : Price w (avg F v x) :=
  RawTheory.clockMean_price (i := Fin 1) (f := fun z : TileClock × K4 => F (v, z.1 0, z.2)) (x := x)
    (((LiftsOn.const _).pair ((LiftsOn.id.apply 0).pair (.const _))).post h) (fun _ => p _)

end

def film (F : Site → KM) : Film := avg (twice ∘ F)

lemma film_symm {F} (h : ∀ y, Matrix.IsSymm (F y)) (v x) : (film F v x).IsSymm := by
  let L := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
  change L (film F v x) = _
  rw [film, avg, map_integralZ]
  exact integralZ_congr fun _ _ => twice_symm (h _)

lemma Spins.turns {l F} (h : Spins l F) : (film F).Turns l := by
  intro v v' t z e x i
  let L := (LinearMap.mulRight K i.mᵀ).comp (LinearMap.mulLeft K i.m)
  change _ = L (film F v x)
  unfold film avg
  rw [map_integralZ]
  refine integralZ_congr fun _ _ => ?_
  rw [Function.comp_apply, h e, twice_mat]
  rfl

lemma Clear.soft [IntegrationTheory] [GenericAPI.FubiniTheory] [RawTheory]
    [ArcTheory] [DSL.ChartTheory] {F : Site → KM}
    (h : s.Clear R u V F) (m : s.Port R u V) (hj : ∀ y, (F y).IsSymm)
    {l} (a : Spins l F) (p : ∀ y, Price w (F y)) :
    Soft l R w (film F) where
  symm := film_symm hj
  price _ _ := avg_price h.twice.lifts (fun _ => twice_price (p _))
  turns := a.turns
  uniform := h.twice.mean m (0:Fin 1)

variable {F : Site → KM}

lemma lin_avg [RawTheory] (s : Stage) (h : UniformZ w F) (Λ : K) (v) :
    Raw.L Λ (s.g v) (avg F v) = avg (s.lin Λ F) v := by
  have f : UniformZ w (fun z : TileClock × K4 => F (v, z.1 0, z.2)) := by
    refine ⟨((LiftsOn.const v).pair ((LiftsOn.id.fst.apply 0).pair LiftsOn.id.snd)).post h.lifts, ?_⟩
    intro z γ a b
    exact h.hol (v, z.1 0, z.2) ((Arc.const _).pair ((a.fst 0).pair a.snd)) (fun _ t =>
      High.pair (by rw [sub_self]; exact High.zero)
        (((High.fst (b t)).apply 0).pair (High.snd (b t))))
  exact ((RawTheory.clockMean_lin f _ _).symm : _)

lemma lin_add [RawTheory] (s : Stage) (h : UniformZ w F) {G : Site → KM} (k : UniformZ w G)
    (Λ : K) : s.lin Λ (F+G) = s.lin Λ F + s.lin Λ G := by
  funext y
  change Raw.L Λ (s.g y.1) (slice F y + slice G y) y.2.2 = _
  rw [RawTheory.L_add (slice_width h _) (slice_width k _)]
  rfl

/-- Tile mean commutes with the linearization. Thus the response of the real
metric correction is the mean of both the positive and conjugate responses. -/
lemma film_lin [Cal.ZoomTheory] [ArcTheory] [RawTheory]
    (h : UniformZ w F) (m : s.Port R u V) (b : s.Bed R) (Λ : K) (v) :
    Raw.L Λ (s.g v) (cast ∘ film F v) =
      avg (s.lin Λ F + bar ∘ s.lin Λ F) v := by
  have c : cast ∘ film F v = avg (F + bar ∘ F) v := by
    funext x
    rw [Function.comp_apply, film, avg, map_integralZ]
    exact integralZ_congr fun _ _ => twice_cast _
  have k : UniformZ w (bar ∘ F) := RawTheory.linear h bar
  have e : bar ∘ s.lin Λ F = s.lin Λ (bar ∘ F) := funext (bar_lin b m h Λ)
  rw [c, s.lin_avg (RawTheory.add h k), s.lin_add h k, e]

end

/-!
## Deboosting, washout, and soft perturbations

Frame coefficients are needed only within the posed strip. On that strip
we have uniform determinant lower bounds, so when multiplying zero-extended
data by the coefficients we can model them with clipping. No need to model
an actual aperture predicate.
-/

open Set Filter ZoomCalc Credit Rotate DSL Ribbon Stave Wing
open scoped Matrix

variable [Zoom]

lemma lifts_clip {F : Pos → RM} (h : Lifts F) {a : K} (ha : 0 < a) :
    Lifts (fun p => clipMat a (F p)) := by
  have d := lifts_det h
  refine (d.div ((d.pow 2).max (.const (a^2))) ?_).smul (lifts_adj h)
  intro _ _
  exact (lt_of_lt_of_le (pow_pos ha 2) (le_max_right ..)).ne'

variable (s : Stage) (b : K)

def loom (p : Pos) := (s.f p.1).boostFrame b p.2.1 p.2.2

private def tiny := mon (2*s.b + 1)

private def cloth (p : Pos) := (s.f p.1).frame s.tiny p.2.1 p.2.2

private lemma lifts_cloth : Lifts s.cloth := by
  have e : Lifts (fun p : Pos => (p.2.1, spectator p.1, p.2.2)) :=
    LiftsOn.id.snd.fst.pair ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd.snd)
  unfold cloth frame
  exact (e.post s.varies.jac.lifts).matMul (lifts_clip (e.post s.varies.adapt.lifts) (mon_pos _))

variable {s} {R u : ℝ} {V : Pos → Prop} {p : Pos}

private lemma tiny_high (s : Stage) : High (2*s.b) s.tiny :=
  ⟨_, by linarith, (ExactPrice.mon (2*s.b+1)).price⟩

namespace Port
variable (m : s.Port R u V)
include m

private lemma cloth_eq (hp : V p) :
    s.cloth p = (s.f p.1).frame 0 p.2.1 p.2.2 :=
  (m.posed hp).frame_clip (s.tiny_high.mono (by change s.b ≤ _; linarith only [s.b0]))

lemma loom_inv_lift :
    ∃ F : Pos → KM, Lifts F ∧ ∀ p, V p → F p = (s.loom b p).j⁻¹ := by
  refine ⟨fun p => cast ((PoseChart.boost b)⁻¹ * clipMat s.tiny (s.cloth p)),
    ((LiftsOn.const _).matMul (lifts_clip s.lifts_cloth (mon_pos _))).linear cast, ?_⟩
  intro p hp
  dsimp only
  rw [Boost.Frame.j_inv, m.cloth_eq hp, clipMat_of_le (s.tiny_high.abs_lt (m.posed hp).frame_low).le,
    ← Matrix.mul_inv_rev]
  rfl

lemma loom_fee_lift :
    ∃ F : Pos → KC, Lifts F ∧ ∀ p, V p → F p = (s.loom b p).fee := by
  refine ⟨fun p => ↑|(s.cloth p * PoseChart.boost b).det|,
    (lifts_det (s.lifts_cloth.matMul (.const _))).abs.ofK, ?_⟩
  intro p hp
  dsimp only
  rw [m.cloth_eq hp]
  rfl

variable {γ : K → Pos}

lemma arc_looms [ElemTheory] [ArcTheory] (g : s.Bed R) (hp : V (γ 0))
    (h : Probe s.f R u γ) :
    Arc (fun t => (s.loom b (γ t)).j⁻¹) ∧ Arc (fun t => (s.loom b (γ t)).fee) := by
  let G := s.varies.posed_hol (v := spectator (γ 0).1) (m.band hp) (m.on hp)
  have a := h.arc.snd.fst.pair ((arc_spec h.arc.fst).pair h.arc.snd.snd)
  have k : MapsTo (fun t => ((γ t).2.1, spectator (γ t).1, (γ t).2.2)) delta
      (disc s.r.offset (γ 0).2.1 ×ˢ disc (100*s.b) (spectator (γ 0).1, (γ 0).2.2)) :=
    fun _ ht => ⟨(h.lam ht).mono m.offset,
      (m.toRates.va (h.near ht)).mono (by linarith only [m.big])⟩
  constructor
  · refine (((Arc.const ((PoseChart.boost b)⁻¹)).matMulZ (G.frame_inv a k)).linear cast).congr ?_
    intro t _
    dsimp only
    rw [Boost.Frame.j_inv, ← Matrix.mul_inv_rev]
    rfl
  let d (t) := -(s.nom (γ t).1 (actual s.f (γ t))).det
  have ad : Arc d := ((m.green g.width h hp).detZ.neg : _)
  have p (t) : ExactPrice 0 (d t) :=
    let l := g.healthy (γ t).1 (actual s.f (γ t))
    ⟨by simpa [d] using l.price.detZ.neg, l.det_low.neg⟩

  have q (t) := (p t).sqrt (neg_nonneg.mpr (g.healthy _ _).det_neg.le)
  have r := ad.sqrt (p 0).low (fun t _ => (p t).price.sub (p 0).price)
  refine (((Arc.const (b^4)).mul ((G.area a k).pow 2)).div r
    (fun t _ => (q t).price) (q 0).low).ofK.congr ?_
  intro t ht
  exact ((m.posed (m.near hp (h.near ht))).fee (s.rich _).nominal b).symm

end Port

variable {v v' z z' : K} {a a' : Coord K}

lemma frame_untiled (s : Stage) (h : s.r.tiled = false) :
    (s.f v).frame 0 z a = (s.f v).frame 0 z' a := by
  have hj : (s.f v).jac z a = (s.f v).jac z' a := by
    ext i j
    simp only [Wing.jac, Matrix.of_apply]
    refine congrFun (difZ_congr_line (Eventually.of_forall fun _ => ?_)) _
    exact Tile.hit (.inr h) v _
  have hu (x y) : (s.f v).u x = (s.f v).u y :=
    let g := (s.rich v).plain h
    (g.u x).trans (g.u y).symm
  have ho : (s.f v).opt z a = (s.f v).opt z' a := by
    funext j
    exact difZ_congr_line (Eventually.of_forall fun _ => congrFun (hu _ _) _)
  unfold frame adapt
  rw [hj, ho]

lemma Tile.loom (h : s.Tile z z') (e : (s.f v).Mate a a') :
    s.loom b (v, z, a) = s.loom b (v, z', a') := by
  unfold Stage.loom boostFrame
  dsimp only
  have p := (s.rich v).twins e
  rcases h with h|h
  · rw [p.frame 0 h]
  · rw [p.frame 0 (z := z) (w := z) (by rw [sub_self]; exact IntK.zero),
      s.frame_untiled (z := z) (z' := z') h]

lemma clock_pair (h : s.Tile z z')
    (e : IntK ((s.f v).theta a.1 - (s.f v').theta a'.1)) :
    s.Tile (s.clock (v, z, a)) (s.clock (v', z', a')) := by
  apply Tile.sign
  rcases h with h|h
  · left
    rw [sub_sub_sub_comm]
    exact h.sub e
  · right; exact h

structure Along (i : Iso) (A B : Boost.Frame) : Prop where
  a : B.α = A.α
  eq : B.J = i.m * A.J

lemma loom_along [ArcTheory] {i : Iso} {d : ℝ} {ratio : K}
    (e : Paired d ratio i (s.f v) (s.f v') a a') :
    Along i (s.loom b (v, z, a)) (s.loom b (v', z, a')) := by
  refine ⟨rfl, ?_⟩
  unfold loom boostFrame
  dsimp only
  rw [e.frame (s.rich _).smooth, mul_assoc]

namespace Along
variable {i : Iso} {A B : Boost.Frame} (h : Along i A B)
include h
lemma j_inv : B.j⁻¹ = A.j⁻¹ * i.mcᵀ := by
  have e : B.j = i.mc * A.j := by
    change cast B.J = _
    rw [h.eq, cast_mul]; rfl
  rw [e, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv i.orth_mc]

lemma fee : B.fee = A.fee := by
  have a : |i.m.det| = 1 := by
    have d := congrArg Matrix.det i.orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at d
    exact (sq_eq_sq_iff_abs_eq_abs ..).mp (by simpa [pow_two] using d) |>.trans abs_one
  rw [Boost.Frame.fee, h.eq, Matrix.det_mul, abs_mul, a, one_mul]; rfl

lemma charge (T : KM) : B.charge (i.mat T) = A.charge T := by
  have e (X : KM) : i.mcᵀ * (i.mc * X) = X := by rw [← mul_assoc, i.orth_mc, one_mul]
  rw [Boost.Frame.charge_apply, Boost.Frame.charge_apply, h.fee, h.j_inv, Iso.mat,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [mul_assoc, e]

lemma unmetric (T : KM) : B.unmetric T = i.mat (A.unmetric T) := by
  rw [Boost.Frame.unmetric_apply, Boost.Frame.unmetric_apply, h.j_inv, h.a,
    Matrix.transpose_mul, Matrix.transpose_transpose, i.mat_smul, Iso.mat]
  simp only [mul_assoc]

end Along

lemma Port.wove (m : s.Port R u V) {F : Pos → KM} (l : Lifts F) (d : ∀ p, F p ≠ 0 → V p)
    (a : ∀ γ, Probe s.f R u γ → V (γ 0) → Arc (fun t => F (γ t))) :
    Woven s.f R u F := by
  refine ⟨l, ?_⟩
  intro γ h
  by_cases v : V (γ 0)
  · exact a _ h v
  refine (Arc.const 0).congr fun t ht => Eq.symm ?_
  by_contra e
  exact v (m.near (d _ e) (h.near ht).symm)

def wash (s : Stage) (F : Site → KM) (p : Pos) :=
  max 0 (min 1 (10*s.canvas p)) • F (s.place p)

def bill (s : Stage) (b : K) (F : Site → KM) (p : Pos) :=
  (s.loom b p).charge (s.wash F p)

namespace Clear

variable {F : Site → KM} (h : s.Clear R u V F) (m : s.Port R u V)
  (l : ∀ p, V p → 1/10 ≤ s.canvas p)
include h m

lemma wash_support (hw : s.wash F p ≠ 0) : V p := by
  have x : F (s.place p) ≠ 0 := by
    intro e; exact hw (by rw [Stage.wash, e, smul_zero])
  have y : 0 < s.canvas p := by
    by_contra! c
    exact hw (by rw [Stage.wash, max_eq_left ((min_le_right ..).trans (by linarith)), zero_smul])
  exact m.of_front (on y) (h.front x)

include l

lemma wash_eq (hp : s.On p) : s.wash F p = F (s.place p) := by
  by_cases x : F (s.place p) = 0
  · rw [Stage.wash, x, smul_zero]
  have c := l _ (m.of_front hp (h.front x))
  rw [Stage.wash, min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]

lemma washed : s.Print R u V (s.wash F) where
  support := h.wash_support m
  woven := by
    have c : Lifts s.canvas :=
      ((LiftsOn.pi fun _ => LiftsOn.id.fst).pair LiftsOn.id.snd.snd).post s.quality.canvas.lifts
    refine m.wove (((LiftsOn.const _).max ((LiftsOn.const _).min
      ((LiftsOn.const _).mul c))).smul (s.lifts_place.post h.lifts)) (fun _ => h.wash_support m) ?_
    intro γ a v
    exact (h.green a v).congr fun _ t => (h.wash_eq m l (m.on (m.near v (a.near t)))).symm
  deck := by
    intro v z z' a a' ht d
    have k := (s.rich v).twins d
    have e : actual s.f (v, z, a) = actual s.f (v, z', a') :=
      (ht.hit _ _).trans (k.hit (by rw [sub_self]; exact IntK.zero))
    rw [h.wash_eq m l d.left, h.wash_eq m l d.right, place, place, e]
    exact h.tile (clock_pair ht k.theta)

lemma bill_eq (hp : s.On p) : s.bill b F p = (s.loom b p).charge (F (s.place p)) := by
  rw [Stage.bill, h.wash_eq m l hp]

end Clear

def lade (s : Stage) (b : K) (M : Pos → KM) (p : Pos) :=
  (s.loom b p).unmetric (M p)

namespace Print
variable {M : Pos → KM} (h : s.Print R u V M) (m : s.Port R u V)
include h m

private lemma through (L : Boost.Frame → KM →ₗ[KC] KM)
    (lift : Lifts (fun p => L (s.loom b p) (M p)))
    (arc : ∀ γ, Probe s.f R u γ → V (γ 0) → Arc (fun t => L (s.loom b (γ t)) (M (γ t)))) :
    s.Print R u V (fun p => L (s.loom b p) (M p)) := by
  have d (p) (z : L (s.loom b p) (M p) ≠ 0) : V p :=
    h.support fun e => z (by rw [e, map_zero])
  refine ⟨m.wove lift d arc, fun {p} => d p, ?_⟩
  intro v z z' a a' ht e

  rw [ht.loom b e, h.deck ht e]

omit h m in
private lemma transpose {G : Pos → KM} (g : Lifts G) : Lifts (fun p => (G p)ᵀ) :=
  LiftsOn.matrix fun _ _ => g.entry _ _

variable [ElemTheory] [ArcTheory]

lemma charge (g : s.Bed R) : s.Print R u V (fun p => (s.loom b p).charge (M p)) := by
  apply through b h m Boost.Frame.charge
  · obtain ⟨J, j, ej⟩ := m.loom_inv_lift b
    obtain ⟨F, f, ef⟩ := m.loom_fee_lift b
    refine (f.smul ((j.matMul h.woven.lifts).matMul (transpose j))).congr ?_
    intro p _
    dsimp only
    by_cases e : M p = 0
    · simp only [e, mul_zero, zero_mul, smul_zero, map_zero]
    rw [ej p (h.support e), ef p (h.support e)]
    rfl
  · intro γ a v
    have ⟨j, f⟩ := m.arc_looms b g v a
    exact f.smul' ((j.matMulZ (h.woven.arc a)).matMulZ j.transposeZ)

lemma lade (g : s.Bed R) : s.Print R u V (s.lade b M) := by
  apply through b h m Boost.Frame.unmetric
  · obtain ⟨J, j, ej⟩ := m.loom_inv_lift b
    refine ((LiftsOn.const ((b : KC)^2)).smul (((transpose j).matMul h.woven.lifts).matMul j)).congr ?_
    intro p _
    dsimp only
    by_cases e : M p = 0
    · simp only [e, mul_zero, zero_mul, smul_zero, map_zero]
    rw [ej p (h.support e)]
    rfl
  · intro γ a v
    have j := (m.arc_looms b g v a).1
    exact (Arc.const ((b : KC)^2)).smul' ((j.transposeZ.matMulZ (h.woven.arc a)).matMulZ j)

end Print

open Pass

variable {b}
variable (s R u V) (l : Credit.Lattice)

structure Atlas : Prop extends s.Port R u V, s.Bed R where
  flash {p : Pos} : V p → Flash (s.f p.1) p.2.2
  turns : Film.Turns l s.nom
  law {v v' t z : K} : l.Jump v v' t z → LatchLaw s.r (s.f v) (s.f v') (.az t z)

structure Marked (F : Site → KM) : Prop extends s.Clear R u V F where
  spins : Spins l F

structure Wax (M : Pos → KM) : Prop where
  woven : Woven s.f R u M
  tile {v z z' : K} {a : Coord K} : s.Tile z z' → M (v, z, a) = M (v, z', a)
  latch : Latched l s.f M
  support {p : Pos} : M p ≠ 0 → V p

def bond (b : K) (M : Pos → KM) : Site → KM :=
  s.publish (s.lade b M)

variable {s R u V l}
variable {M : Pos → KM} {F : Site → KM}

lemma Atlas.lamp (g : s.Atlas R u V l) (p : Pos) (hp : V p) : 1/10 ≤ s.canvas p :=
  (g.flash hp).canvas

lemma flash_on (h : Flash (s.f p.1) p.2.2) : s.On p :=
  lit_of_flash (s.rich _).aperture h

lemma Wax.printed (h : s.Wax R u V l M) (g : s.Atlas R u V l) : s.Print R u V M where
  woven := h.woven
  support := h.support
  deck := by
    intro v z z' a a' ht e
    rw [h.tile ht]
    by_cases q : Flash (s.f v) a
    · exact (h.latch .refl ((latch_zero_iff (s.rich v).toLegal).mpr ⟨q, e⟩) z').symm
    have q' := mt (mate_flash_iff (s.rich v).toLegal e).mpr q
    exact (not_ne_iff.mp (fun h1 => q (g.flash (h.support h1)))).trans
      (not_ne_iff.mp (fun h1 => q' (g.flash (h.support h1)))).symm

lemma Print.tile_all (h : s.Print R u V M) (m : s.Port R u V) (ht : s.Tile z z') :
    M (v, z, a) = M (v, z', a) := by
  by_cases d : (s.f v).Lit a
  · exact h.deck ht (selfMate d)
  have e (t) : M (v, t, a) = 0 := not_ne_iff.mp fun n => d (m.on (h.support n))
  rw [e, e]

lemma latch_clock {t w} (g : s.Atlas R u V l)
    (e : l.Jump v v' t w) (d : Latch (s.f v) (s.f v') (.az t w) a a') (z : K) :
    s.Tile (s.clock (v', z, a')) (s.clock (v, z, a)) :=
  clock_pair (.refl s z) (((g.law e).patch d).theta)

def Coturns (s : Stage) (l : Credit.Lattice) (F : Site → KM) : Prop :=
  ∀ ⦃v v' t w⦄, l.Jump v v' t w → ∀ ⦃a a'⦄,
    Latch (s.f v) (s.f v') (.az t w) a a' → ∀ z,
      F (s.place (v', z, a')) = (Iso.az t w).mat (F (s.place (v, z, a)))

lemma Clear.spins_iff (h : s.Clear R u V F) (g : s.Atlas R u V l) :
    Spins l F ↔ s.Coturns l F := by
  constructor
  · intro k v v' t w e a a' d z
    have he : actual s.f (v', z, a') = _ := ((g.law e).patch d).hit z
    rw [place, h.tile (latch_clock g e d z), he]
    exact k e _ _
  intro k v v' t w e c x i
  by_cases h₁ : F (v, c, x) ≠ 0
  · obtain ⟨⟨_, z, a⟩, p, d⟩ := h.front h₁
    cases d
    obtain ⟨a', q⟩ := (g.law e).left (g.flash p)
    have f := k e q z
    rw [place, h.tile (latch_clock g e q z)] at f
    have he : actual s.f (_, z, a') = _ := ((g.law e).patch q).hit z
    rw [he] at f
    exact f
  by_cases h₂ : F (v', c, i.pos x) ≠ 0
  · obtain ⟨⟨v₀, z, a'⟩, p, d⟩ := h.front h₂
    simp only [place, Prod.mk.injEq] at d
    obtain ⟨rfl, rfl, hx⟩ := d
    obtain ⟨a, q⟩ := (g.law e).right (g.flash p)

    have ex : actual s.f (v, z, a) = x := by
      have e' : i.pos (actual s.f (v, z, a)) = i.pos x := (((g.law e).patch q).hit z).symm.trans hx
      exact (Function.LeftInverse.injective i.pos_symm_pos) e'
    have f := k e q z
    rw [place, place, h.tile (latch_clock g e q z).symm, hx, ex] at f
    exact f
  rw [not_ne_iff.mp h₂, not_ne_iff.mp h₁]
  simp

variable [ArcTheory] [ElemTheory]

lemma Marked.wax (h : s.Marked R u V l F) (g : s.Atlas R u V l) (b) :
    s.Wax R u V l (s.bill b F) := by
  have a : s.Print R u V (s.bill b F) :=
    (h.washed g.toPort g.lamp).charge b g.toPort g.toBed
  refine ⟨a.woven, fun ht => a.tile_all g.toPort ht, ?_, a.support⟩
  intro v v' t w e x x' q z
  rw [h.bill_eq b g.toPort g.lamp (flash_on q.right), h.bill_eq b g.toPort g.lamp (flash_on q.left),
    (h.spins_iff g).mp h.spins e q z]
  exact (loom_along b ((g.law e).paired q)).charge _

lemma Marked.lin [Cal.ZoomTheory] [RawTheory] [EE.Theory]
    (h : s.Marked R u V l F) (g : s.Atlas R u V l)
    (hs : ∀ y, (F y).IsSymm) (Λ : K) : s.Marked R u V l (s.lin Λ F) where
  toClear := h.toClear.lin g.toPort g.toBed Λ
  spins := h.spins.lin g.toBed g.turns (h.width g.toPort) hs Λ

namespace Wax
variable [DSL.ChartTheory]
variable (h : s.Wax R u V l M) (g : s.Atlas R u V l)
include h g
lemma bond_eq (hp : s.On p) :
    s.bond b M (s.place p) = (s.loom b p).unmetric (M p) :=
  ((h.printed g).lade b g.toPort g.toBed).place g.toPort hp

lemma marked (b) : s.Marked R u V l (s.bond b M) := by
  have c : s.Clear R u V (s.bond b M) := ((h.printed g).lade b g.toPort g.toBed).clear g.toPort
  refine ⟨c, (c.spins_iff g).mpr ?_⟩
  intro v v' t w e x x' q z
  rw [h.bond_eq g (flash_on q.right), h.bond_eq g (flash_on q.left), h.latch e q z]
  exact (loom_along b ((g.law e).paired q)).unmetric _

lemma symm (hs : ∀ p, V p → (M p).IsSymm) (b y) : (s.bond b M y).IsSymm := by
  by_cases d : s.bond b M y = 0
  · rw [d]; exact Matrix.transpose_zero
  obtain ⟨p, hp, rfl⟩ := (h.marked g b).front d
  rw [h.bond_eq g (g.on hp)]
  exact (s.loom b p).unmetric_symm (hs p hp)

end Wax

omit [ArcTheory] [ElemTheory] in
lemma Port.valid (m : s.Port R u V) (hp : V p) (hb : b ≠ 0) : (s.loom b p).Valid := by
  refine ⟨hb, ?_⟩
  unfold loom boostFrame
  dsimp only
  rw [Matrix.det_mul, PoseChart.boost, Matrix.det_diagonal]
  refine mul_ne_zero (m.posed hp).frame_low.ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
  intro i _
  simp only [PoseChart.weights]
  split
  · exact pow_ne_zero _ hb
  · split
    · exact one_ne_zero
    exact hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Stitch.Stage
