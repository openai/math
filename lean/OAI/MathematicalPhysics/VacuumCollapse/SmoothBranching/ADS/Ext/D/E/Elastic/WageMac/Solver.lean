module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Award
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitBeaker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix

/-!
# Compact solver for wage transactions

This file:
* Moving from the compact transmission solver in each strip.
* Desk construction (`desk`) with actual kernels.
* Implementing stress and packet payouts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

/-!
# Moving between the film and individual Wage stalls

Here we lift the compact transmission solve to the actual
session-indexed profiles, still working with abstract response kernels.
This is basically restriction to strips and extension by zero;
the estimates from separated tests apply thanks to the comparison
principle for tensors. Everything fits together because for a pair
the missing-leg operator on a cloth produces no residual on other
cloths. (There are also transactions that use *different* cloths,
the feature edges, not needed for surjectivity here.)

`mend` is the solve with missing equations only. `settle` asks
instead for a stress, and we return a possible pinned residual
in a form convenient for applying the Ward argument.

The second part defines the actual kernels, and starts discharging
the hypotheses, giving the coupon identities.
-/

section

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Wage Symbol Joint Stencil

section Solver
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
    {n : Node b.page} {k : Kind} {U : Set (Session a)} {q : ℝ}

theorem precision (b : Book) {H : ℕ} (h : 0 < H) (q) :
    q + accuracy b H ≤ q + H * b.d - b.i 11 / 100 := by
  have one : (1 : ℝ) ≤ H := by exact_mod_cast h
  rw [accuracy]
  linarith only [entropy b, dpos b, mul_le_mul_of_nonneg_right one (dpos b).le]

/-- Locality of the pins when restricting to a strip for the loom. -/
structure Full {j} (m : Strip j .loom) : Prop where
  proper : m.Proper
  pin_leg i : m.leg (pin dims .loom i) = pin dims j i
  ontoEdge : Function.Surjective m.edge
  ontoLeg : Function.Surjective m.leg

omit [Forecast] [Zoom] in
theorem Full.obtain {j} (h : j = .loom) : ∃ m : Strip j .loom, Full m := by
  subst j
  exact ⟨.ident .loom, .loom, fun _ => rfl, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

variable [Boards]
variable (n U) (H : ℕ) (m : Strip n.kind k) (s : Stall b k (Dept U)) (t : Tailor k)

structure Recipe : Prop where
  wins : Solves H t s (m.border n U)
  proper : m.Proper
  pos : 0 < H
  intercept (p i X) :
    ((s.stamp p).intercept i X.1, X.2) = score n (file p) (m.leg i) X
  mend {w g q} : (m.border n U).SpanOK w → (m.border n U).OpenOK g →
    Price q w → Price q g →
    ∀ i α β p z, t.mend s.stamp w g i α β p z ≠ 0 → area a n (file p) z.1
  pay {w g h q} : (m.border n U).SpanOK w → (m.border n U).OpenOK g →
    (m.border n U).BulkOK h → Price q w → Price q g → Price q h →
    ∀ μ ν p X, t.pay s.stamp w g h μ ν p X ≠ 0 → area a n (file p) X

def MTest (v : Net a n) : Prop :=
  ∀ p X, area a n (file p) X →
    v.Test m t (s.stamp p) (file p) X (H * b.d)

def missed (v : Net a n) (w : Span dims k (Dept U)) (g : Open dims k (Dept U)) :=
  m.pullM n U (v.miss (m.push n (w, g)))

section Missing

variable {n U H m s t}
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] [Tensor.Theory]

theorem MTest.missing {v} (d : MTest n U H m s t v)
    (c : v.Clean U) (r : Recipe n U H m s t) :
    Missing H t s (m.border n U) (missed n U m v) where
  ok hw hg := m.pullM_ok n <| c.clings.ok <|
    r.proper.push_ok n c.lift ⟨hw, hg⟩
  add {w g w' g'} hw hg hw' hg' := by
    rw [missed, show (w + w', g + g') = (w, g) + (w', g') from rfl,
      Strip.push_add, c.add (r.proper.push_ok n c.lift ⟨hw, hg⟩)
        (r.proper.push_ok n c.lift ⟨hw', hg'⟩)]
    rfl
  compare {w g q} hw hg pw pg := by
    simp only [price_pi_iff, Pi.sub_apply]
    intro i α β p z
    have hx : OK n U (m.push n (w, g)) := r.proper.push_ok n c.lift ⟨hw, hg⟩
    by_cases ha : area a n (file p) z.1
    · exact (c.compare_of_push m r.proper (d p _ ha) hx
        (m.push_price n (pw.pair pg)) i α β z.2).mono (precision b r.pos q)
    · have hm : missed n U m v w g i α β p z = 0 := by
        by_contra h
        exact ha (((m.pullM_ok n (c.clings.ok hx) i α β).supp h).1.1)
      have hm' : t.mend s.stamp w g i α β p z = 0 := by
        by_contra h
        exact ha (r.mend hw hg pw pg _ _ _ _ _ h)
      rw [hm, hm', sub_self]
      exact .zero

theorem mend {v : Net a n} (c : v.Clean U)
    (patch : ∀ (k : Kind) (m : Strip n.kind k), m.Proper →
      ∃ s t, Recipe n U H m s t ∧ MTest n U H m s t v)
    (hk : n.kind = .loom ∨ n.kind = .pair)
    {f} (hf : OpenOK n U f) (pf : Price q f) :
    ∃ x, OK n U x ∧ Filler n x.1 ∧ Price (q - loss b H) x ∧ v.miss x = f := by
  refine c.clings.solve c.lift hk ?_ hf pf
  intro k m hm g hg pg
  obtain ⟨s, t, r, d⟩ := patch k m hm
  obtain ⟨w, h, e, hw, hh, pw, ph⟩ := r.wins.missing (d.missing c r) q g hg pg
  exact ⟨(w, h), ⟨hw, hh⟩, pw.pair ph, e⟩

end Missing

variable {n U H m s t} in
theorem MTest.congr {v v'} (d : MTest n U H m s t v)
    (hc : v'.Close v U (H * b.d)) :
    MTest n U H m s t v' := fun p X ha => {
  w e o l c _ hf pf := (hc.w p.1.2 hf pf o l c X).sub_trans
    ((d p X ha).w e o l c hf pf)
  k i α β c _ hg pg :=
    ((hc.k p.1.2 hg pg ..).mono (zero_add _).ge).sub_trans
      ((d p X ha).k i α β c hg pg)
}

open Engine Engine.Kiln

abbrev Charge (a : Atlas b) := Bulk (PS a)
variable [E.Size]

/-- On our session wallet a scaled read of the paid packet and
a separate metric term make up the stress. -/
structure Window (a : Atlas b) where
  see : PS a → XT → Fin 4 → Fin 4 → Packet b.page → KC
  metric : Charge a → Charge a

variable (w : Window a) (v : Revenue a n)

-- ensure masking outside wallet (reads may not be good)

def stress (x : Pairing a n) (h : Charge a) : Charge a :=
  fun μ ν p X => if p.1 ∈ U then w.see p X μ ν (v.pay x p) + w.metric h μ ν p X else 0

def taxed (f : Span dims k (Dept U)) (g : Open dims k (Dept U)) (h : Bulk (Dept U)) :=
  pullS U (stress n U w v (m.push n (f, g)) (pushS h))
structure Smooth : Prop where
  clean : v.Clean U
  ok {x h} : OK n U x → BulkOK n U h →
    BulkOK n U (stress n U w v x h) ∧ Wage.Symm (stress n U w v x h)
  add {x h x' h'} : OK n U x → BulkOK n U h → OK n U x' → BulkOK n U h' →
    stress n U w v (x + x') (h + h') = stress n U w v x h + stress n U w v x' h'

structure STest : Prop where
  table (p X μ ν) : area a n (file p) X →
    ∃ P, v.Test m t (s.stamp p) (file p) X (H * b.d) P (w.see (file p) X μ ν) μ ν
  metric (p X μ ν) : area a n (file p) X →
    ∀ {h q}, BulkOK n U h → Price q h →
    Price (q + H * b.d) (w.metric h μ ν (file p) X -
      ∑ i, ∑ j, t.payMetric (s.stamp p) i j (atTV (h i j (file p)) X.2) μ ν X.1)

variable {n U H w v}

omit [Boards] [E.Size] in
theorem spare (b : Book) : 0 < b.i 11 := by
  eprice [fpos b]

section

variable {m : Strip n.kind .loom} {s : Stall b .loom (Dept U)} {t : Tailor .loom}
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] [Tensor.Theory]

theorem STest.tax (d : STest n U H m s t w v)
    (c : Smooth n U w v) (r : Recipe n U H m s t) (hf : Full m) :
    Stress H t s (m.border n U) (taxed n U m w v) where
  ok {f g h} hw hg hh := by
    obtain ⟨ok, sy⟩ := c.ok (r.proper.push_ok n (x := (f, g)) c.clean.lift ⟨hw, hg⟩)
      (pushS_ok c.clean.lift hh)
    exact ⟨pullS_ok m ok, fun i j => congrArg (shrink U) (sy i j)⟩
  add {f g h f' g' h'} hw hg hh hw' hg' hh' := by
    rw [taxed, show (f + f', g + g') = (f, g) + (f', g') from rfl,
      Strip.push_add, pushS_add, c.add (r.proper.push_ok n c.clean.lift ⟨hw, hg⟩)
        (pushS_ok c.clean.lift hh) (r.proper.push_ok n c.clean.lift ⟨hw', hg'⟩)
          (pushS_ok c.clean.lift hh')]
    rfl
  compare {f g h q} hw hg hh pw pg ph := by
    have hx : OK n U (m.push n (f, g)) := r.proper.push_ok n c.clean.lift ⟨hw, hg⟩
    have hh' := pushS_ok c.clean.lift hh
    simp only [price_pi_iff, Pi.sub_apply]
    intro μ ν p X
    by_cases ha : area a n (file p) X
    · obtain ⟨P, test⟩ := d.table p X μ ν ha
      rw [taxed, pullS, shrink, stress, ite_eq_left p.1.2]
      refine (c.clean.compare_of_push m r.proper test hx
        (m.push_price n (pw.pair pg)) hf.ontoEdge hf.ontoLeg h _ ?_).mono (precision b r.pos q)
      have cmp := d.metric p X μ ν ha hh' (pushS_price ph)
      simpa only [pushS, spread_file] using
        cmp.mono (sub_le_self _ (div_nonneg (spare b).le (by norm_num : (0 : ℝ) ≤ 100)))
    · have ex : taxed n U m w v f g h μ ν p X = 0 := by
        by_contra h'
        exact ha (((pullS_ok m (c.ok hx hh').1 μ ν).supp h').1)
      have ex' : t.pay s.stamp f g h μ ν p X = 0 := by
        by_contra h'
        exact ha (r.pay hw hg hh pw pg ph _ _ _ _ h')
      rw [ex, ex', sub_self]
      exact .zero

end

variable {m : Strip n.kind .loom} {s : Stall b .loom (Dept U)} {t : Tailor .loom}

omit [E.Size] in
theorem pins (hf : Full m) (r : Recipe n U H m s t)
    {F : Due a n} (hr : Pinned s (m.pullM n U F)) (p : Dept U) :
    Ward.Pins (file p) F where
  price := by
    obtain ⟨q, hq⟩ := hr.price
    refine ⟨q, ?_⟩
    simp only [price_pi_iff] at *
    intro i α β z
    obtain ⟨i, rfl⟩ := hf.ontoLeg i
    exact hq i α β p z
  support i α β h := by
    obtain ⟨i, rfl⟩ := hf.ontoLeg i
    obtain ⟨⟨j, rfl⟩, rfl, rfl⟩ := hr.where_ i α β (fun e => h (congrFun e p))
    exact ⟨⟨j, hf.pin_leg j⟩, rfl, rfl⟩
  diag q hd := by
    have ok := hr.diag q p fun i x => by
      rw [r.intercept]
      exact hd (m.leg i) x
    simp only [price_pi_iff]
    intro i α β z
    obtain ⟨i, rfl⟩ := hf.ontoLeg i
    exact ok i α β z

omit [Boards] [E.Size] in
theorem pullS_inj {x y} (hx : BulkOK n U x) (hy : BulkOK n U y)
    (he : pullS U x = pullS U y) : x = y := by
  funext μ ν p
  by_cases hp : p.1 ∈ U
  · exact congrFun (congrFun (congrFun he μ) ν) (⟨_, hp⟩, p.2)
  · rw [hx.2 _ _ _ hp, hy.2 _ _ _ hp]

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [GenericTheory] [Tensor.Theory]

theorem settle {d : Net a n} (cd : d.Clean U) (c : Smooth n U w v)
    (hf : Full m) (r : Recipe n U H m s t)
    (mt : MTest n U H m s t d) (st : STest n U H m s t w v)
    {F} (hF : BulkOK n U F) (sy : Wage.Symm F) (pF : Price q F) :
    ∃ x h, OK n U x ∧ BulkOK n U h ∧
      Price (q - loss b H) x ∧ Price (q - loss b H) h ∧
      stress n U w v x h = F ∧
      ∀ p, p.1 ∈ U → Ward.Pins p (d.miss x) := by
  have price : Price q (pullS U F) := by
    simp only [price_pi_iff] at *
    exact fun μ ν p z => pF μ ν (file p) z
  obtain ⟨f, g, h, eq, pin, hf', hg, hh, pf, pg, ph⟩ := r.wins.stress rfl
    (mt.missing cd r) (st.tax c r hf) q (pullS U F) (pullS_ok m hF) price
      (fun i j => congrArg (shrink U) (sy i j))
  have hx : OK n U (m.push n (f, g)) := r.proper.push_ok n cd.lift ⟨hf', hg⟩
  have oh := pushS_ok cd.lift hh
  exact ⟨_, _, hx, oh, m.push_price n (pf.pair pg), pushS_price ph,
    pullS_inj (c.ok hx oh).1 hF eq,
    fun p hp => pins hf r pin (⟨_, hp⟩, p.2)⟩

end Solver

/-! ## Metric term

Handling the compact metric correction in the stress test.
-/

open Taylor Taylor.Oven

namespace Metric

variable [Zoom]

abbrev M := SW.Mat KC

/-- Locally holomorphic everywhere (no common radius required here). -/
def Soft (f : Wave) : Prop := ∀ x, HolAt f x

abbrev δ (s : Taylor.Scene) := s.der s.offset

abbrev lin (s : Taylor.Scene) := s.lin s.offset

variable (s : Taylor.Scene) {f g : Wave}

theorem zero : Soft 0 := fun _ => .const _

theorem Soft.add (hf : Soft f) (hg : Soft g) : Soft (f + g) :=
  fun x => (hf x).add (hg x)

variable [ArcTheory]

theorem Soft.der (hf : Soft f) (i) : Soft (δ s i f) :=
  fun x => ((hf x).holAt_difZ_const _).add
    ((HolAt.const (KC.I * KC.ofK (s.offset x i))).smul' (hf x))

theorem δ_add (hf : Soft f) (hg : Soft g) (i) :
    δ s i (f + g) = δ s i f + δ s i g := by
  funext x
  unfold δ Patch.der
  rw [Pi.add_apply, Pi.add_apply, smul_add, add_add_add_comm (difZ f x _)]
  exact congrArg (· + _) ((hf x).difZ_add (hg x) _)

theorem δ_smul (hf : Soft f) (c : KC) (i) :
    δ s i (c • f) = c • δ s i f := by
  funext x
  unfold δ Patch.der
  rw [Pi.smul_apply, Pi.smul_apply, smul_add, smul_comm _ c]
  congr 1
  simpa using! (HolAt.const c).difZ_smul' (hf x) (s.partials i)

theorem lin_add (hf : Soft f) (hg : Soft g) :
    lin s (f + g) = lin s f + lin s g := by
  funext x
  simp only [lin, Patch.lin, ← δ.eq_def, δ_add s hf hg,
    δ_add s (hf.der s _) (hg.der s _), Pi.add_apply]
  exact (EE.linDensity_linear ..).add ..

theorem lin_smul (hf : Soft f) (c : KC) :
    lin s (c • f) = c • lin s f := by
  funext x
  simp only [lin, Patch.lin, ← δ.eq_def, δ_smul s hf,
    δ_smul s (hf.der s _), Pi.smul_apply]
  exact (EE.linDensity_linear ..).smul ..

theorem lin_sum {I : Type} (S : Finset I) {f : I → Wave} (hf : ∀ i, Soft (f i)) :
    Soft (∑ i ∈ S, f i) ∧ lin s (∑ i ∈ S, f i) = ∑ i ∈ S, lin s (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨zero, by simpa using lin_smul s zero 0⟩
  | @insert i S hi ih =>
    simpa only [Finset.sum_insert hi, lin_add s (hf i) ih.1, ih.2, and_true]
      using (hf i).add ih.1

omit [ArcTheory] in
private def relish (b : J.Zed) : EE.Rel KC (b.set → KC) where
  r _ _ x := Delicious x
  mono h _ := h
  add h g := h.add g
  mul h g := h.mul g
  neg h := h.neg
  zero := .const _
  one := .const _
  half := .const _

abbrev Savory {z : J.Zed} (f : z.set → Wave) : Prop :=
  ∀ x μ ν, Delicious (fun t => f t x μ ν)

variable [Request] [Design] [Forecast] {b : Book}
    {f : b.cup.set → Wave}

theorem Savory.der (d : Diet b) (hf : ∀ t, Soft (f t)) (h : Savory f)
    (i) : Savory (fun t => δ s i (f t)) := by
  intro x μ ν
  refine Trolley.add ?_ (Delicious.mul (.const _) (h x μ ν))
  have hv := d.dif (fun t => (hf t x).entryZ μ ν) (fun y => h y μ ν) (s.partials i)
  simpa only [(((hf _ x).hasDifZ _).entryZ μ ν).difZ] using hv

theorem Savory.linear (d : Diet b) (hf : ∀ t, Soft (f t)) (h : Savory f) :
    Savory (fun t => lin s (f t)) := by
  intro x
  change (relish b.cup).mat_pi (11 * 0) (EE.linDensity 0 0 0 0 0 0 0 0 0)
    (fun t => lin s (f t) x)
  unfold lin Patch.lin
  refine (relish b.cup).linDensity_pi (Trolley.const _) (Trolley.const _)
    (fun _ _ => Trolley.const _) (fun _ _ => Trolley.const _)
    (fun _ _ _ => Trolley.const _) (fun _ _ _ _ => Trolley.const _)
    (h x) (fun i => h.der s d hf i x)
    (fun i j => (h.der s d hf j).der s d (fun t => (hf t).der s j) i x)

end Metric

namespace Metric

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}
    {n : Node b.page} {U : Set (Session a)} {h : Charge a} {q : ℝ}

def knit (h : Charge a) (p : PS a) (X : XT) : M :=
  ∑ i, ∑ j, h i j p X • Staff.unit i j

theorem entry (h : Charge a) (p X μ ν) :
    knit h p X μ ν = h μ ν p X * EE.half + h ν μ p X * EE.half := by
  simp only [knit, Matrix.sum_apply, Matrix.smul_apply, Staff.unit, Matrix.add_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul, ite_and, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const_zero]

theorem symmetric (h : Charge a) (p X) : (knit h p X).IsSymm := by
  ext i j : 1
  rw [Matrix.transpose_apply, entry, entry, add_comm]

theorem add (h h' : Charge a) : knit (h + h') = knit h + knit h' := by
  funext p X
  simp only [knit, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem price (ph : Price q h) : Price q (knit h) := by
  simp only [price_pi_iff, price_matrix_iff, entry] at *
  exact fun p X μ ν =>
    (((ph _ _ _ _).mul Ward.half).add ((ph _ _ _ _).mul Ward.half)).mono (add_zero q).ge

theorem comfy (hh : BulkOK n U h) (μ ν) :
    Comfy (tracks a) (layout a n).X (fun p X => knit h p X μ ν) := by
  simp only [entry, mul_comm _ EE.half]
  exact ((hh.1 μ ν).cmul _).add ((hh.1 ν μ).cmul _)

abbrev slice (h : Charge a) (p : PS a) (tv : TV) : Wave := fun x => knit h p (x, tv)

abbrev scrap (i j : Fin 4) (f : X3 → KC) : Wave :=
  fun x => f x • Staff.unit i j

theorem slice_sum (h : Charge a) (p tv) :
    slice h p tv = ∑ i, ∑ j, scrap i j (atTV (h i j p) tv) := by
  funext x
  simp only [Finset.sum_apply]; rfl

theorem soft (hh : BulkOK n U h) (p tv) : Soft (slice h p tv) := by
  intro x
  refine ⟨b.i 50, ?_⟩
  intro g a' b'
  exact arc_matrix_iff.mpr fun μ ν => FitsX.hol ((comfy hh μ ν).fit p) tv x a' b'

abbrev due (n : Node b.page) (h : Charge a) (p : PS a) (X : XT) :=
  lin (stage n p) (slice h p X.2) X.1

variable [ArcTheory]

theorem slow (d : Diet b) (hh : BulkOK n U h) {p} (hp : (tracks a).plot p)
    (X μ ν) : Delicious (fun z => due n h (p z) X μ ν) := by
  let f t := slice h (p t) X.2
  have hs : Savory f := fun x k l => (comfy hh k l).slow _ hp
  obtain ⟨s, t, k, rfl⟩ := hp
  exact hs.linear (stage n (s, t)) d (fun _ => soft hh _ _) X.1 μ ν
variable {p : PS a} {g : XT → KC}

omit [ArcTheory] in
theorem scrap_soft (hg : FitsX n p g) (tv i j) :
    Soft (scrap i j (atTV g tv)) :=
  fun x => (show HolAt (atTV g tv) x from ⟨_, FitsX.hol hg tv x⟩).smul' (.const _)

omit [ArcTheory] in
theorem wet (hg : FitsX n p g) (pg : Price 0 g) (tv) :
    Wet (stage n p) (atTV g tv) where
  hol x _ := FitsX.hol hg tv x
  bound _ _ := (pg.apply _).mono (neg_nonpos.mpr (ipos b).le)

variable [Boards] {k : Kind} {l : Leg k → Taylor.Rail}
    {N H : ℕ} {t : Ticket} {T : Tailor k} {X : XT}
    (hs : Shows N H t T (stage n p) l) (ha : area a n p X)

include hs ha

theorem scrap_test (hg : FitsX n p g) (pg : Price q g) (i j μ ν) :
    Price (q + H * b.d) (lin (stage n p) (scrap i j (atTV g X.2)) X.1 μ ν -
      T.payMetric (stamp N (stage n p) l) i j (atTV g X.2) μ ν X.1) := by
  let z := stamp N (stage n p) l
  let c := KC.ofK (mon q)
  have ec : ExactPrice q c := (ExactPrice.mon q).ofK
  let f := c⁻¹ • g
  have ef : g = c • f := (smul_inv_smul₀ ec.ne_zero g).symm
  have hf := Tensor.Fit.cmul hg c⁻¹
  have pf : Price 0 f :=
    price_pi_iff.mpr fun x => (ec.inv.price.mul (pg.apply x)).mono (neg_add_cancel q).ge
  have sy : scrap i j (atTV g X.2) = c • scrap i j (atTV f X.2) := by
    rw [ef]; exact funext fun _ => mul_smul ..
  have jet : partsD (atTV g X.2) X.1 = fun r => c * partsD (atTV f X.2) X.1 r := by
    rw [ef]; exact funext (partsD_cmul (atTV f X.2) X.1 c)
  rw [sy, lin_smul _ (scrap_soft hf _ _ _), Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Tail.payMetric, jet, (T.payH_cap z X.1 i j μ ν).cmul, ← mul_sub]
  exact ec.price.mul (hs.payH i j _ μ ν (wet hf pf X.2) X.1 ha)

theorem test (hh : BulkOK n U h) (ph : Price q h) (μ ν) :
    Price (q + H * b.d) (due n h p X μ ν -
      ∑ i, ∑ j, T.payMetric (stamp N (stage n p) l) i j (atTV (h i j p) X.2) μ ν X.1) := by
  have hf (i j) := (hh.1 i j).fit p
  have inner i := lin_sum (stage n p) Finset.univ (fun j => scrap_soft (hf i j) X.2 i j)
  rw [due, slice_sum, (lin_sum _ _ (fun i => (inner i).1)).2]
  simp only [(inner _).2, Finset.sum_apply, Matrix.sum_apply, ← Finset.sum_sub_distrib]
  exact Price.sum fun i _ => Price.sum fun j _ =>
    scrap_test hs ha (hf i j) (((ph.apply i).apply j).apply p) i j μ ν

end Metric

end

/-!
## The actual desk and its joint-mode formulas

Define the operations. Feed the Kiln per-edge and per-leg operations
into our tensor kernels. Derive coupon formulas given slot quality, in
particular identifying exactly the mode samples of the missing equation
with the conditional actual TT residuals.

There are three scale choices of note:
* we put in the leg debt with a factor of `ink⁻¹`;
* missing-leg outputs are multiplied by `ink²`;
* paid packets are **not** scaled to define the desk. (In the normalized
  stress equation on a loom their contribution is multiplied by `ink³`.)
-/

section

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Tensor Taylor Engine Engine.Kiln
open Function

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

abbrev ink (a : Atlas b) := Ward.ink a

abbrev wear (b : Book) : ℝ := Rung.freq * b.d

section Pass

variable (t : Ticket) {a : Atlas b} {n : Node b.page} {p : PS a}

abbrev ready (n : Node b.page) (p : PS a)
    {A A' : Type} [Zero A] [Reps A A'] [Arcs A] :=
  @Atlas.Ready _ _ _ _ b a p.1.cell n A A' _ _ _ (n.date.val + 0.2)

theorem ready_iff {g} : ready n p g ↔ FitsX n p g := by
  exact ⟨fun h => ⟨h.lift, h.arc, h.tie, fun hn => ⟨h.supp hn, trivial⟩⟩,
    fun h => ⟨h.lift, h.arc, h.tie, fun hn => (h.supp hn).1⟩⟩

def chit (β : Fin 2) (g : XT → KC) : IOU := fun X => Pi.single β (g X)
def debit (a : Atlas b) (β : Fin 2) (g : XT → KC) : IOU :=
  (ink a)⁻¹ • chit β g

theorem FitsX.chit_ready {g} (hg : FitsX n p g) (β) : ready n p (chit β g) := by
  apply Atlas.Ready.pi
  intro c
  by_cases h : c = β
  · subst c
    simpa [chit] using ready_iff.mpr hg
  · simp only [chit, Pi.single_eq_of_ne h]
    exact .zero

theorem FitsX.ready {g} (hg : FitsX n p g) (β) : ready n p (debit a β g) :=
  (FitsX.chit_ready hg β).smul _

theorem debit_entry (β g X c) :
    debit a β g X c = (if c = β then (ink a)⁻¹ else 0) * g X := by
  by_cases h : c = β <;> simp [debit, chit, h]

theorem debit_lift {J J' : Type} [Reps J J'] (a : Atlas b) (β)
    {g : J → XT → KC} {X : J → XT} (lg : Lifts (fun j => g j (X j))) :
    Lifts (fun j => debit a β (g j) (X j)) := by
  refine .pi fun c => ?_
  simp only [debit_entry]
  exact (LiftsOn.const _).mul lg

theorem debit_mul (a : Atlas b) (β g) (z : KC) :
    debit a β (z • g) = z • debit a β g := by
  funext X c
  rw [debit_entry, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, debit_entry,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem debit_tab (a : Atlas b) (J : Tablet) (β) (g : J → XT → KC) :
    debit a β (fun X => ∫ᶻ j, g j X ∂tabZ J) = fun X => ∫ᶻ j, debit a β (g j) X ∂tabZ J := by
  funext X c
  simp only [debit_entry, integralZ_apply, i_mul_left]

theorem debit_price {q X g} (hg : Price q (g X))
    (e : ExactPrice (wear b) (ink a)) (β) :
    Price (q - wear b) (debit a β g X) := by
  rw [sub_eq_add_neg, add_comm]
  simp only [price_pi_iff, debit_entry]
  exact fun _ => Price.mul (by split <;> [exact e.inv.price; exact .zero]) hg

variable (n p)

def flash (e : Edge n.kind) (α : Word) (f : Part → YT → KC) (d : Part) :=
  issue t n p (dims.hit e d) (α d) (f d)

theorem flash_update (e α f d g) :
    flash t n p e α (update f d g) =
      update (flash t n p e α f) d (issue t n p (dims.hit e d) (α d) g) := by
  funext c
  by_cases h : c = d <;> simp [flash, h]

variable [ArcTheory] [TransferTheory] [FilterTheory] {n p}

theorem tender {i f} (hf : FitsY n i p f) (α) :
    Tender b n.date.val (issue t n p i α f) :=
  ⟨FitsY.launch_lift t hf α, FitsY.launch_shape t hf α⟩

theorem tenders {e f} (hf : Fits (layout a n) p e f) (α d) :
    Tender b n.date.val (flash t n p e α f d) :=
  tender t (hf d) _

end Pass

variable [E.Size] [Place.Socket]
variable (o : Office b) (n : Node b.page) (t : Ticket)

def net (u : Packet b.page) : Net o.a n where
  askW e α d c p X f :=
    (ink o.a) ^ 2 * Trade.WM o u n p.1 p.2 e (flash t n p e α f) d X c
  askK i β c p X g :=
    (ink o.a) ^ 2 * Trade.DM o u n p.1 p.2 i (debit o.a β g) X c

def revenue (u : Packet b.page) : Revenue o.a n where
  wedge e α p f := Trade.WS o u n p.1 p.2 e (flash t n p e α f)
  debt i α β p f g :=
    Trade.KS o u n p.1 p.2 i (debit o.a β g) (issue t n p i α f)

def desk : Desk o n where
  miss u := (net o n t u).miss
  pay u := (revenue o n t u).pay
  bite w s :=
    match n.prev? with
    | none => 0
    | some (r, _) => (KC.ofK (s.normer n)) •
        readTT o (s.pod n) r s.parent ((revenue o n t 0).pay (w, 0) (s, 0))

omit [Request] [Design] [Forecast] [Zoom] [E.Size] [Place.Socket] in
/-- For joint liftability of a field masked outside the wallet, it suffices to
check the field along lifted parameters taking values inside the wallet.
This version leaves the parameter domain unchanged. -/
theorem masked {A A' B B' C C' : Type}
    [Reps A A'] [Reps B B'] [Reps C C'] [Zero C]
    {u : Set A} {f : A → B → C}
    (lu : Lifts (· ∈ u))
    (off : ∀ p, p ∉ u → ∀ z, f p z = 0)
    (inside : ∀ q : A → A, Lifts q → (∀ p, q p ∈ u) →
      Lifts (fun z : A × B => f (q z.1) z.2)) :
    Lifts (uncurry f) := by
  by_cases h : u.Nonempty
  · obtain ⟨p, hp⟩ := h
    let q x := if x ∈ u then x else p
    have lq : Lifts q := lu.split
      (.congr .id fun x hx => (ite_eq_left hx.2).symm)
      (.congr (.const _) fun x hx => (ite_eq_right hx.2).symm)
    have lf := inside q lq (fun x => by unfold q; split <;> assumption)
    refine (pull lu LiftsOn.id.fst).split ?_ ?_
    · exact (lf.mono (Set.subset_univ _)).congr fun z hz => by
        dsimp [q, uncurry]
        rw [ite_eq_left hz.2]
    · exact (LiftsOn.const 0).congr fun z hz => (off z.1 hz.2 z.2).symm
  · exact (LiftsOn.const 0).congr fun z _ => (off z.1 (fun hx => h ⟨_, hx⟩) z.2).symm

omit [E.Size] [Place.Socket] in
theorem fee_wear (b : Book) : wear b ≤ fee b := by eprice [fpos b]
variable (U : Set (Session o.a))

variable [FrameTheory]

/-- The positioning and liftability facts for issuing commands. -/
structure Tune : Prop where
  basket : Basket o.g n U
  admit {s} : s ∈ U → Admitted o.toJar n s
  scale : ExactPrice (wear b) (ink o.a)
  quote (p) : p.1 ∈ U → ∀ i, Quote t n p i
  setup : Setup o.a n
  diet : Diet b
  lift_ref : LiftsOn (fun p => (stage n p).sRef) (till U)
  lift_knob (i v) : LiftsOn (fun p => knob n p i v) (till U)
  slow (i v) {p} : (tracks o.a).plot p → (∀ z, p z ∈ till U) →
    Delicious (fun z => knob n (p z) i v)
  see (i) {s t t'} : s ∈ U → (∀ k, dims.sees (dims.part i) k → t k = t' k) →
    knob n (s, t) i = knob n (s, t') i

namespace Tune

variable [ArcTheory] [TransferTheory] [FilterTheory]
variable {o n t U} (h : Tune o n t U)
include h
omit [Socket]

theorem price_flash {p e f} (hp : p ∈ till U)
    (hf : Fits (layout o.a n) p e f) (pf : Price 0 f) (α) :
    Price 0 (flash t n p e α f) :=
  price_pi_iff.mpr fun d => (h.quote p hp _).price_issue (hf d) (pf.apply d) _

omit [ArcTheory] in
theorem lift_launch {J J' : Type} [Reps J J'] {p : J → PS o.a}
    (lp : Lifts p) (hp : ∀ j, p j ∈ till U)
    {i f} (hf : ∀ j, FitsY n i (p j) (f j)) (lf : Lifts (uncurry f)) (α) :
    Lifts (fun z : J × KV 4 => issue t n (p z.1) i α (f z.1) z.2) :=
  let lp' := pull lp (show Lifts (Prod.fst (α := J) (β := KV 4)) from LiftsOn.id.fst)
  issue_lifts t α (h.lift_ref.comp lp' (fun z _ => hp z.1))
    (fun v => (h.lift_knob i v).comp lp' (fun z _ => hp z.1))
    (pull (h.setup.mark i) lp')
    (fun _ => hf _) (pull lf (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)) LiftsOn.id.snd

theorem slow_launch {p} (hp : ∀ j, p j ∈ till U) (l : (tracks o.a).plot p)
    {i} {f : b.cup.set → YT → KC} (hf : ∀ j, FitsY n i (p j) (f j))
    (sf : ∀ y, Delicious (fun j => f j y))
    (α z β) :
    Delicious (fun j => issue t n (p j) i α (f j) z β) :=
  issue_slow t h.diet l (fun v => h.slow i v l hp) hf sf α z β

end Tune

variable (s : Roll o.a n) (x : Pairing o.a n)

def award : Award o.a n (Band s) where
  W := rate s x.1
  L i p := if p.1 ∈ U then fun j : Band s => issue t n p i j.1 (s.mode i p j.2)
    else 0
  D i p j X c := (ink o.a)⁻¹ * slice s x.2 i c p j X

section
omit [FrameTheory] [Socket]
variable {o n t U s x} {p : PS o.a}

theorem lamps (hp : p ∈ till U) (i j) :
    (award o n t U s x).L i p j = issue t n p i j.1 (s.mode i p j.2) := by
  simp only [award, ite_eq_left (show p.1 ∈ U from hp)]

theorem lamps_off (hp : p.1 ∉ U) (i) : (award o n t U s x).L i p = 0 := by
  simp only [award, ite_eq_right hp]

theorem bulbs (hp : p ∈ till U) (e v) :
    (award o n t U s x).line e p v =
      flash t n p e (hue v) (s.modes e p (key v)) :=
  funext fun _ => lamps hp _ _

theorem dues (i j) :
    (award o n t U s x).D i p j = ∑ β, debit o.a β (slice s x.2 i β p j) := by
  funext X c
  simp [award, Finset.sum_apply, debit_entry, ite_mul]
end

namespace Tune
variable {o n t U}
variable (h : Tune o n t U)
include h

omit [Socket] in
theorem dues_fit (hx : OK n U x) (p i j β) :
    ready n p (debit o.a β (slice s x.2 i β p j)) :=
  FitsX.ready ((slice_comfy s h.setup hx.2 i β j).fit p) β

variable [TransferTheory] [FilterTheory]

omit [Socket] in
theorem lift_lamps (i) :
    Lifts (fun z : PS o.a × Band s × KV 4 => (award o n t U s x).L i z.1 z.2.1 z.2.2) := by
  refine masked (f := fun p (z : Band s × KV 4) => (award o n t U s x).L i p z.1 z.2)
    (pull h.basket.lift LiftsOn.id.fst)
    (fun p hp z => by rw [lamps_off hp]; rfl) ?_
  intro q lq hq
  simp only [lamps (hq _)]
  have l (α) := h.lift_launch (pull lq LiftsOn.id.fst)
    (fun z : PS o.a × Band s => hq z.1)
    (fun z => s.fit i (q z.1) z.2.2)
    (s.lift_val i (pull lq LiftsOn.id.fst.fst) LiftsOn.id.fst.snd.snd LiftsOn.id.snd)
    α
  exact pick LiftsOn.id.snd.fst.fst (fun α => pull (l α)
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd))

variable [ArcTheory]

theorem prize (hx : OK n U x) (m : Match s x) :
    Prize (desk o n t) U x (award o n t U s x) where
  ne := band_ne s
  card := m.band_card
  liftL := h.lift_lamps s x
  liftD i := .pi fun c => (LiftsOn.const _).mul
    (slice_lift s hx.2 i c LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd)
  liftW e := rate_lift s hx.1 e LiftsOn.id.fst LiftsOn.id.snd
  slowL i a τ k j z α := by
    by_cases ha : a ∈ U
    · simp only [lamps (p := (a, _)) ha]
      have hp : (tracks o.a).plot (fun y => (a, update τ k y)) := ⟨_, _, _, rfl⟩
      exact h.slow_launch (fun _ => ha) hp (fun _ => s.fit ..)
        (fun y => (s.comfy i j.2).slow y hp) _ _ _
    · simp only [lamps_off (p := (a, _)) ha]
      exact .const _
  slowD i a τ k j z α := Delicious.mul (.const _)
    ((slice_comfy s h.setup hx.2 i α j).slow z ⟨a, τ, k, rfl⟩)
  slowW e a τ k j := rate_slow s h.setup hx.1 e j ⟨a, τ, k, rfl⟩
  seeL i a τ υ he := by
    by_cases ha : a ∈ U
    · funext j
      rw [lamps ha, lamps ha, issue_see t n (a, τ) i (a, υ) rfl (h.see i ha he),
        s.mode_eq i (p := (a, τ)) (p' := (a, υ)) rfl]
    · rw [lamps_off ha, lamps_off ha]
  maskL i a τ ha := lamps_off ha i
  maskD i a τ ha := by
    funext j X c
    simp only [award, slice, hx.2.2 i _ _ (a, τ) ha, Pi.zero_apply, mul_zero]
  maskW e a τ ha := by
    funext v
    simp only [award, rate, hx.1.2 e _ (a, τ) ha, Pi.zero_apply]
  fitL i a τ j := by
    by_cases ha : a ∈ U
    · rw [lamps ha]; exact tender t (s.fit ..) _
    · rw [lamps_off ha]; exact ⟨.const _, .zero⟩
  fitD i a τ j := by
    rw [dues]
    exact Atlas.Ready.sum _ (fun β _ => h.dues_fit s x hx (a, τ) i j β)
  priceL := by
    refine price_pi_iff.mpr fun i => price_pi_iff.mpr fun p => ?_
    by_cases hp : p.1 ∈ U
    · refine price_pi_iff.mpr fun j => ?_
      rw [lamps hp]
      exact (h.quote p hp i).price_issue (s.fit ..) (s.price _ _ _) _
    · rw [lamps_off hp]
      exact price_pi_iff.mpr fun _ => price_pi_iff.mpr fun _ => .zero
  priceD {q} ph := by
    simp only [price_pi_iff] at ph ⊢
    intro i p j X c
    have e : q - fee b ≤ -(wear b) + q := by
      rw [add_comm, ← sub_eq_add_neg]; exact sub_le_sub_left (fee_wear b) q
    exact (h.scale.inv.price.mul (ph i j.1 c p _)).mono e
  priceW ph := by
    simp only [price_pi_iff] at ph ⊢
    exact fun _ _ => ph _ _ _

end Tune

structure Station (u : Packet b.page) : Prop extends Tune o n t U where
  clean : (net o n t u).Clean U
  returns : (revenue o n t u).Clean U
  debt {p} : p ∈ till U → ∀ {g g' : IOU}, ready n p g → ready n p g' →
    ∀ i, Trade.DM o u n p.1 p.2 i (g + g') =
      Trade.DM o u n p.1 p.2 i g + Trade.DM o u n p.1 p.2 i g'
  wage {p} : p ∈ till U → ∀ {g g' : IOU}, ready n p g → ready n p g' →
    ∀ {f}, Tender b n.date.val f → ∀ i, Trade.KS o u n p.1 p.2 i (g + g') f =
      Trade.KS o u n p.1 p.2 i g f + Trade.KS o u n p.1 p.2 i g' f

/-- Unscaled residual at an individual mode of an award. -/
def check (u : Packet b.page) {J : Tablet} (aw : Award o.a n J)
    (p : PS o.a) (i : Leg n.kind) (j : J) : IOU :=
  Trade.DM o u n p.1 p.2 i (aw.D i p j) +
      (∑ e ∈ Finset.univ.filter (dims.On · i), fun z =>
        ∫ᶻ v : Part → J, if v (dims.part i) = j then
          aw.W e p v • Trade.WM o u n p.1 p.2 e (aw.line e p v) (dims.part i) z
        else 0 ∂tabZ _)

variable {o n t U s x} {u : Packet b.page}

namespace Station
variable (h : Station o n t U u)
include h
variable [Tensor.Theory] [GenericTheory]

theorem sampled (hx : OK n U x) (m : Match s x)
    {p} (hp : p ∈ till U)
    (i) (j : Band s) (X c) :
    (net o n t u).miss x i j.1 c p (X, s.node i p j.2) =
      (ink o.a) ^ 2 * check o n u (award o n t U s x) p i j X c := by
  have hg := h.toTune.dues_fit s x hx p i j
  rw [h.clean.at_node s hx m hp, add_comm, check, dues, Fin.sum_univ_two,
    Fin.sum_univ_two, h.debt hp (hg 0) (hg 1)]
  simp only [Pi.add_apply, Finset.sum_apply, integralZ_apply, bulbs hp,
    mul_add, Finset.mul_sum, ← i_mul_left]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ => ?_)
  refine tabInt_congr fun v => ?_
  split
  · exact mul_left_comm ..
  · exact (mul_zero _).symm

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem redeem (hx : OK n U x) (m : Match s x) :
    Redeems (desk o n t) U x (award o n t U s x) u where
  miss hm a ha τ i j := by
    change check o n u (award o n t U s x) (a, τ) i j = 0
    funext X c
    have eq := (h.sampled hx m (p := (a, τ)) ha i j X c).symm
    change (net o n t u).miss x = 0 at hm
    rw [hm] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ h.scale.ne_zero)
  pay a τ ha := by
    have hp : (a, τ) ∈ till U := ha
    simp only [bulbs hp, dues, lamps hp]
    refine (h.returns.coupons hx hp m).trans ?_
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
      congrArg collect (funext fun j => ?_))
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hg := h.toTune.dues_fit s x hx (a, τ) i j
    exact (h.wage hp (hg 0) (hg 1) (tender t (s.fit ..) _) i).symm

end Station

variable [TransferTheory] [FilterTheory] [ArcTheory]
variable [Tensor.Theory]

/-- To justify operational meaning simultaneously for all incumbents,
it suffices to justify the slots for each separately. -/
theorem coupons [GenericTheory]
    (ht : ∀ U, Basket o.g n U → Tune o n t U)
    (hs : ∀ U, Basket o.g n U → ∀ u, Incumbent o n.date.val u → Station o n t U u) :
    Coupons (desk o n t) where
  award hb hx _ hu := by
    obtain ⟨s, m⟩ := matching (ht _ hb).setup hx
    exact ⟨_, _, (ht _ hb).prize s _ hx m, fun u hi => (hs _ hb u (hu u hi)).redeem hx m⟩
  mask _ hx _ _ hp _ := Revenue.mask _ hx hp

end

/-!
# Reading the critical transactions as stresses

The packet codec in Clasp lets us go between the physical packet
and an active-coordinate matrix profile. In particular one can
read a density off a base packet.

The lattice of Loom equations solved in `Solver` includes a stress.
Here we:

* set up the stress as the read density (plus that of a metric
  correction), suitably scaled;
* verify shapes, in particular slow dependence of this density on
  one tag;
* produce a solution, now as packets, given the local Taylor tests
  and the Ward identity (applied to any profiles satisfying the pin
  condition with payment divergence-free).

We also package the feature branch through TT reading.

-/

open ZoomCalc Ultra Place
open scoped ZoomCalc.Tablet Classical

open Engine Engine.Kiln Taylor
open Function

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Place.Socket]
variable {b : Book}
variable (o : Office b) (n : Node b.page) (U : Set (Session o.a))

abbrev rollPod (s : Session o.a) : Pod o.toJar := s.pod n

structure Cache : Prop where
  clasp : Clasp o
  latch : Latch o (.wage n.date.val true)
  right {s} : s ∈ U → (rollPod o n s).Right
  closed (s l) : Closed (Packs o (rollPod o n s) l)

variable {o n U}

section

omit [Socket]

theorem carry {J J' I I' : Type} [Reps J J'] [Reps I I'] {m : Menu}
    {f : J → Packet m} {p : I → J} (lf : LiftsPacket f) (lp : Lifts p) :
    LiftsPacket (fun z => f (p z)) :=
  pull lf (.pair (pull lp (.fst .id)) (.snd .id))

omit [Request] [Design] [Forecast] [E.Size] in
theorem km_int {J : Type} (μ : MeasureZ J) (f : J → KM) (i k) :
    integralZ μ f i k = ∫ᶻ j, f j i k ∂μ :=
  let L : KM →ₗ[K] KC :=
    ⟨⟨fun x => x i k, by intros; rfl⟩, by intros; rfl⟩
  map_integralZ μ f L

end

namespace Cache

variable (h : Cache o n U)
include h

theorem loop {J J' : Type} [Reps J J'] [Tabular J] {s : J → Session o.a}
    (hs : ∀ j, s j ∈ U) (ls : Lifts s) :
    Looped o (fun j => rollPod o n (s j)) :=
  h.clasp.looped (n := n)
    ⟨ls.fst, Ext.J.Zed.lifts_val_iff.mpr ls.snd.fst.val, fun _ => rfl, fun j => h.right (hs j)⟩

variable {s : Session o.a} (hs : s ∈ U)
include hs

theorem case_file (k) : Case o (rollPod o n s) k :=
  h.clasp.box (h.right hs) k

theorem probe (k X μ ν) :
    ProbeLaw (Packs o (rollPod o n s) 0) (fun u => read o (rollPod o n s) k u X μ ν) where
  toClosed := h.closed s _
  plus _ _ := by rw [(linear_read ..).map_add]; rfl
  smul _ _ _ := by rw [(linear_read ..).map_smul]; rfl
  lifts I _ lf hf :=
    let L := (h.loop (fun _ => hs) (.const _)).read_lift hf lf k
    (pull L (.pair .id (.const X))).entry μ ν
  through I {f} lf hf := by
    change read _ _ _ (packetSum f) X μ ν = _
    rw [h.latch.read_tab (fun j => (hf j).cabin) lf, km_int]

theorem probeTT {r x} (t : (rollPod o n s).Title r x) (X α) :
    ProbeLaw (Packs o (rollPod o n s) ((rollPod o n s).stem r x).word)
      (fun u => readTT o (rollPod o n s) r x u X α) where
  toClosed := h.closed s _
  plus _ _ := by rw [(linear_readTT ..).map_add]; rfl
  smul _ _ _ := by rw [(linear_readTT ..).map_smul]; rfl
  lifts I _ lf hf :=
    let L := (h.loop (fun _ => hs) (.const _)).readTT_lift (fun _ => t) (.const _) hf lf
    (pull L (.pair .id (.const X))).apply α
  through I {f} lf hf := by
    change readTT _ _ _ _ (packetSum f) X α = _
    rw [h.latch.readTT_tab (fun j => (hf j).cabin) lf, integralZ_apply]

end Cache

/-! ## Feature reading -/

open Tensor

section

variable [FrameTheory]
variable (o n U) (t : Ticket) (r : Ray b.page)

structure Note : Prop extends Cache o n U, Station o n t U 0 where
  prev : ∃ arm, n.prev? = some (r, arm)
  title {s} : s ∈ U → (rollPod o n s).Title r s.parent
  lift : LiftsOn (fun s : Session o.a => KC.ofK (s.normer n)) U
  ne {s} : s ∈ U → KC.ofK (s.normer n) ≠ 0
  cover {s} : s ∈ U → ∀ e, dims.Feature e →
    (revenue o n t 0).CoversW (s, 0)
      (Packs o (rollPod o n s) ((rollPod o n s).stem r s.parent).word) e 0

namespace Note
variable {o n U t r}
variable (h : Note o n U t r)
include h
variable {W W' : Sw o.a n} {s : Session o.a}

theorem bite (W : Sw o.a n) (s) :
    (desk o n t).bite W s = KC.ofK (s.normer n) •
      readTT o (rollPod o n s) r s.parent ((revenue o n t 0).pay (W, 0) (s, 0)) := by
  obtain ⟨arm, ha⟩ := h.prev
  simp only [desk, ha]

theorem off (hw : SpanOK n U W) (hs : s ∉ U) :
    (desk o n t).bite W s = 0 := by
  rw [h.bite, Revenue.mask _ ⟨hw, .zero⟩ hs, readTT_zero, smul_zero]
theorem file (hs : s ∈ U) : File o (rollPod o n s) r s.parent :=
  h.clasp.file (h.right hs) (h.title hs)

variable [Tensor.Theory]

theorem packs (hw : SpanOK n U W) (wh : White n W) (hs : s ∈ U) :
    Packs o (rollPod o n s) ((rollPod o n s).stem r s.parent).word
      ((revenue o n t 0).pay (W, 0) (s, 0)) :=
  h.returns.pack ⟨hw, .zero⟩ hs (h.closed s _) (Revenue.covers_white (h.cover hs) wh)

theorem bite_roll (hw : SpanOK n U W) (wh : White n W) (hs : s ∈ U)
    {r' arm} (e : n.prev? = some (r', arm)) :
    (desk o n t).pay 0 (W, 0) (s, 0) =
      rollTT o (s.pod n) r' s.parent ((KC.ofK (s.normer n))⁻¹ • (desk o n t).bite W s) := by
  have := Option.some.inj (h.prev.choose_spec.symm.trans e)
  rw [← (Prod.mk.inj this).1, h.bite, inv_smul_smul₀ (h.ne hs)]
  exact ((h.file hs).roll_read (h.packs hw wh hs)).symm

variable [GenericTheory]

theorem bite_add (hw : SpanOK n U W) (hw' : SpanOK n U W') :
    (desk o n t).bite (W + W') = (desk o n t).bite W + (desk o n t).bite W' := by
  have e := h.returns.pay_add (x := (W, 0)) (y := (W', 0)) ⟨hw, .zero⟩ ⟨hw', .zero⟩
  rw [Prod.mk_add_mk, add_zero] at e
  funext s
  rw [Pi.add_apply, h.bite, h.bite, h.bite, e, Pi.add_apply, (linear_readTT ..).map_add, smul_add]

attribute [local irreducible] Revenue.pay readTT

theorem bite_petal (hw : SpanOK n U W) (wh : White n W) :
    Petal n U ((desk o n t).bite W) where
  ready s := by
    by_cases hs : s ∈ U
    · rw [h.bite]
      exact ((h.file hs).open_pack (h.packs hw wh hs)).smul _
    · rw [h.off hw hs]
      exact .zero
  mask hs := h.off hw hs
  lift := masked h.basket.lift (fun _ hs z => congrFun (h.off hw hs) z) (by
    intro p lp hp
    simp only [h.bite, Pi.smul_apply]
    have lm := h.lift.comp lp (fun s _ => hp s)
    have lx : Lifts (fun s => (p s).parent) :=
      .pi fun i => J.Zed.lifts_val_iff.mpr (lp.snd.snd.apply i).val
    exact (pull lm (.fst .id)).smul ((h.toCache.loop hp lp).readTT_lift
      (fun s => h.title (hp s)) lx (fun s => h.packs hw wh (hp s))
      (carry (h.returns.pay_lifts ⟨hw, .zero⟩) (.pair lp (.const _)))))
theorem bite_near {q} (hw : SpanOK n U W) (wh : White n W) (pw : Price q W)
    (hs : s ∈ U) (z : Booth)
    (cmp : ∀ e, dims.Feature e → ∀ f, Fits (layout o.a n) (s, 0) e f → Price 0 f →
      Price (b.i 11)
        (KC.ofK (s.normer n) • Trade.WRow o n s 0 r e (flash t n (s, 0) e 0 f) z -
          (∏ d, f d (o.a.scores s.cell (n.ray (dims.hit e d)) z)) •
            (KC.ofK ∘ o.a.badge s.cell n none e 0))) :
    Price (q + 0.9 * b.i 11) ((desk o n t).bite W s z - leading n W s z) := by
  intro α
  let coef e := KC.ofK (o.a.badge s.cell n none e 0 α)
  let Y e d := o.a.scores s.cell (n.ray (dims.hit e d)) z
  have hc := h.returns.leading (p := (s, 0)) hs
    ((h.toCache.probeTT hs (h.title hs) z α).scale (KC.ofK (s.normer n)))
    (h.cover hs) hw wh pw (b.i 11) coef Y (by
      intro e he f hf pf
      rw [mul_comm (coef e)]
      exact (cmp e he f hf pf).apply α)
  rw [h.bite, Pi.sub_apply, leading, Finset.sum_apply]
  exact hc.mono (by linarith [spare b])

end Note
end

attribute [local irreducible] Revenue.pay

/-! ## Slow dependence through packet assembly and reading -/

def Season (b : Book) (f : b.cup.set → KM) :=
  ∀ μ ν, Delicious (fun z => f z μ ν)

section
omit [E.Size] [Socket]

theorem relish {I : Type} (S : Finset I) {f : b.cup.set → I → KC}
    (h : ∀ i, Delicious (fun z => f z i)) : Delicious (fun z => ∑ i ∈ S, f z i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

theorem Season.const (c) : Season b (fun _ => c) :=
  fun _ _ => .const _

variable {f g : b.cup.set → KM}

theorem Season.mul (hf : Season b f) (hg : Season b g) :
    Season b (fun z => f z * g z) := by
  intro μ ν
  simp only [Matrix.mul_apply]
  exact relish _ fun i => Delicious.mul (hf μ i) (hg i ν)

theorem Season.scale {c} (hc : Delicious c) (hf : Season b f) :
    Season b (fun z => c z • f z) :=
  fun μ ν => Delicious.mul hc (hf μ ν)

theorem Season.glass (hf : Season b f) (a : Atlas b) (k : Form) (c v) :
    Season b (fun z => k.toGlass a c v (f z)) := by
  cases k <;> exact .scale (.const _) (.mul (.mul (.const _) hf) (.const _))

theorem seasoned_int [RailTheory] {I R : Type} [Reps I R] (μ : MeasureZ I) [μ.Finite]
    {f : b.cup.set → I → KM}
    (h : ∀ i, Season b (fun z => f z i)) (l : ∀ z, Lifts (f z)) :
    Season b (fun z => integralZ μ (f z)) := by
  intro α β
  simp only [km_int]
  exact Delicious.integral_finite (b.flows_cup (fpos b))
    (fun i _ => h i α β) (fun z => ((l z).entry α β).mono (Set.subset_univ _))

end

def Meal (b : Book) (f : b.cup.set → Packet b.page) :=
  ∀ a X, Season b (fun z => f z a X)

namespace Meal
variable {f g : b.cup.set → Packet b.page}
section
omit [Socket]

theorem add (hf : Meal b f) (hg : Meal b g) :
    Meal b (fun z => f z + g z) :=
  fun a X μ ν => (hf a X μ ν).add (hg a X μ ν)

theorem scale {c} (hc : Delicious c) (hf : Meal b f) : Meal b (fun z => c z • f z) :=
  fun a X => .scale hc (hf a X)

theorem sum {I : Type} (S : Finset I) {f : b.cup.set → I → Packet b.page}
    (h : ∀ i, Meal b (fun z => f z i)) : Meal b (fun z => ∑ i ∈ S, f z i) := by
  intro a X μ ν
  simp only [Finset.sum_apply, Matrix.sum_apply]
  exact relish _ fun i => h i a X μ ν

variable [GenericTheory]
theorem tab [RailTheory] {I R : Type} [Reps I R] [Tabular I]
    {f : b.cup.set → I → Packet b.page}
    (h : ∀ i, Meal b (fun z => f z i)) (l : ∀ z, LiftsPacket (f z)) :
    Meal b (fun z => packetSum (f z)) :=
  fun a X => seasoned_int _ (fun i => h i a X)
    (fun z => pull (l z) (.pair .id (.const (a, X))))

end
variable [IntegrationTheory]
variable [RailTheory] (h : Meal b f) (l : ∀ z, Lifts (uncurry (f z)))
include h l

theorem center (d) : Season b (fun z => (f z).seats d 0) := by
  simp only [Packet.seats, seat, fourierCoeffZ_zero_index]
  apply seasoned_int _ (fun i => h _ _)
  exact fun z => pull (l z) (.pair (.const _) (.pair
    (liftsOn_enc (.fst .id) (.snd .id) (.const _)) (.const _)))

theorem view (p : Pod o.toJar) (k X) : Season b (fun z => read o p k (f z) X) := by
  simp only [Kiln.read, Envelope.pull, baseEnvelope]
  by_cases hx : p.Wax X
  · simp only [ite_eq_left hx]
    exact .glass (.scale (.const _) (h.center l _)) _ _ _ _
  · simp only [ite_eq_right hx]
    exact .const _

end Meal
/-! ## The loom revenue as stress -/

variable [FrameTheory]
open Engine.Aurora

section
variable (o n U)

structure Funds (p : PS o.a) : Prop where
  ws {f} : (∀ i, Tender b n.date.val (f i)) →
    ∀ e, Packs o (rollPod o n p.1) 0 (Trade.WS o 0 n p.1 p.2 e f)
  ks {f g} : Tender b n.date.val f → ready n p g →
    ∀ i, Packs o (rollPod o n p.1) 0 (Trade.KS o 0 n p.1 p.2 i g f)
  liftW (J : Tablet) {f : J → Part → Spark} :
    (∀ j i, Tender b n.date.val (f j i)) →
    (∀ i, Lifts (fun z : J × KV 4 => f z.1 i z.2)) →
    ∀ e, LiftsPacket (fun j => Trade.WS o 0 n p.1 p.2 e (f j))
  liftK (J : Tablet) {f : J → Spark} {g : J → IOU} :
    (∀ j, Tender b n.date.val (f j)) → (∀ j, ready n p (g j)) →
    Lifts (uncurry f) → Lifts (uncurry g) →
    ∀ i, LiftsPacket (fun j => Trade.KS o 0 n p.1 p.2 i (g j) (f j))

structure Taste (s : Session o.a) (v : b.cup.set → Tags b) : Prop where
  ws {f : b.cup.set → Part → Spark} :
    (∀ z i, Tender b n.date.val (f z i)) →
    (∀ i X α, Delicious (fun z => f z i X α)) →
    ∀ e, Meal b (fun z => Trade.WS o 0 n s (v z) e (f z))
  ks {f : b.cup.set → Spark} {g : b.cup.set → IOU} :
    (∀ z, Tender b n.date.val (f z)) → (∀ z, Draft o.toJar n s (g z)) →
    (∀ X α, Delicious (fun z => f z X α)) →
    (∀ X α, Delicious (fun z => g z X α)) →
    ∀ i, Meal b (fun z => Trade.KS o 0 n s (v z) i (g z) (f z))

structure Deposits (t : Ticket) : Prop extends Cache o n U, Station o n t U 0 where
  funds {p} : p ∈ till U → Funds o n p
  taste {s} : s ∈ U → ∀ v k, Taste o n s (fun z => update v k z)

end

variable {t : Ticket}

/-! ### Prizes at a fixed point in the till -/

section
variable (o n)
variable {J : Tablet} (aw : Award o.a n J) (p : PS o.a)

abbrev Wcoins (e v) := Trade.WS o 0 n p.1 p.2 e (aw.line e p v)
abbrev Kcoins (i j) := Trade.KS o 0 n p.1 p.2 i (aw.D i p j) (aw.L i p j)

abbrev base (s : Session o.a) := Packs o (rollPod o n s) 0

abbrev sheet (s : Session o.a) := read o (rollPod o n s) .density

structure Lineup : Prop where
  fitL (i j) : Tender b n.date.val (aw.L i p j)
  fitD (i j) : ready n p (aw.D i p j)
  rate (e) : Lifts (aw.W e p)
  liftL (i) : Lifts (uncurry (aw.L i p))
  liftD (i) : Lifts (uncurry (aw.D i p))

variable {o n aw p}

omit [FrameTheory]

omit [Socket] in
theorem Prize.lineup {d : Desk o n} {x} (h : Prize d U x aw) (p) :
    Lineup o n aw p where
  fitL i := h.fitL i p.1 p.2
  fitD i := h.fitD i p.1 p.2
  rate e := pull (h.liftW e) (.pair (.const p) .id)
  liftL i := pull (h.liftL i) (.pair (.const p) .id)
  liftD i := pull (h.liftD i) (.pair (.const p) .id)

namespace Lineup

variable (h : Lineup o n aw p)
include h

omit [Socket] in
theorem line (e v d) : Tender b n.date.val (aw.line e p v d) :=
  h.fitL _ _

omit [Socket] in
theorem line_lift (e d) :
    Lifts (fun z : (Part → J) × KV 4 => aw.line e p z.1 d z.2) :=
  pull (h.liftL _) (.pair ((LiftsOn.id.fst).apply d) (.snd .id))

variable (w : Funds o n p)
include w

theorem packW (e v) : base o n p.1 (Wcoins o n aw p e v) :=
  w.ws (h.line _ _) _

theorem packK (i j) : base o n p.1 (Kcoins o n aw p i j) :=
  w.ks (h.fitL _ _) (h.fitD _ _) _

theorem liftW (e) : LiftsPacket (Wcoins o n aw p e) :=
  w.liftW (Tablet.of _) (h.line e) (h.line_lift e) e

theorem liftK (i) : LiftsPacket (Kcoins o n aw p i) :=
  w.liftK J (h.fitL i) (h.fitD i) (h.liftL i) (h.liftD i) i
theorem lift_cut (e) : LiftsPacket (fun v => aw.W e p v • Wcoins o n aw p e v) :=
  packet_lifts_mul (h.rate e) (h.liftW w e)

theorem sheet_pay (c : Cache o n U) (hp : p ∈ till U)
    {d : Desk o n} {x} (r : Redeems d U x aw 0) (X) :
    sheet o n p.1 (d.pay 0 x p) X =
      (∑ e, ∫ᶻ v, aw.W e p v •
        Trade.WSoft o n p.1 p.2 e (aw.line e p v) X ∂tabZ _) +
      ∑ i, ∫ᶻ j, Trade.KSoft o n p.1 p.2 i (aw.D i p j) (aw.L i p j) X ∂tabZ J := by
  have pay : d.pay 0 x p =
      (∑ e, packetSum fun v => aw.W e p v • Wcoins o n aw p e v) +
        ∑ i, packetSum (Kcoins o n aw p i) :=
    r.pay p.1 p.2 hp
  let lin := linear_read o (rollPod o n p.1) .density
  unfold sheet
  have sum {I : Type} (S : Finset I) (f : I → Packet b.page) :
      read o (rollPod o n p.1) .density (∑ i ∈ S, f i) =
        ∑ i ∈ S, read o (rollPod o n p.1) .density (f i) :=
    map_sum lin.mk' f S
  rw [pay, lin.map_add, sum, sum, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  refine congrArg₂ _ (Finset.sum_congr rfl fun e _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have pack v := (c.closed p.1 _).mul (aw.W e p v) (h.packW w e v)
    rw [c.latch.read_tab (fun v => (pack v).cabin) (h.lift_cut w e)]
    simp only [lin.map_smul]
    rfl
  · exact c.latch.read_tab (fun j => (h.packK w i j).cabin) (h.liftK w i) _ _ _

end Lineup
end

namespace Deposits

variable (d : Deposits o n U t)
include d

variable {p : PS o.a}
variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem coversW (hp : p ∈ till U) (e α) :
    (revenue o n t 0).CoversW p (base o n p.1) e α :=
  fun _ hf => (d.funds hp).ws (tenders t hf α) e

theorem coversK (hp : p ∈ till U) (i α β) :
    (revenue o n t 0).CoversK p (base o n p.1) i α β :=
  fun _ _ hf hg => (d.funds hp).ks (tender t hf α) (hg.ready β) i

variable [Tensor.Theory] {x : Pairing o.a n}

theorem banked (hx : OK n U x) (hp : p ∈ till U) :
    base o n p.1 ((revenue o n t 0).pay x p) :=
  d.returns.pack hx hp (d.closed p.1 _)
    ⟨fun e α _ => d.coversW hp e α, fun i α β _ => d.coversK hp i α β⟩

variable [GenericTheory] [RailTheory]

theorem meal (hx : OK n U x)
    {s} (hs : s ∈ U) (v k) :
    Meal b (fun z => (revenue o n t 0).pay x (s, update v k z)) := by
  obtain ⟨J, aw, prize, r⟩ : ∃ J, ∃ aw : Award o.a n J,
      Prize (desk o n t) U x aw ∧ Redeems (desk o n t) U x aw 0 := by
    obtain ⟨_, m⟩ := matching d.setup hx
    exact ⟨_, _, d.toTune.prize _ _ hx m, d.toStation.redeem hx m⟩
  let p (z : b.cup.set) : PS o.a := (s, update v k z)
  have pay z : (revenue o n t 0).pay x (s, update v k z) =
      (∑ e, packetSum fun j => aw.W e (p z) j • Wcoins o n aw (p z) e j) +
        ∑ i, packetSum (Kcoins o n aw (p z) i) :=
    r.pay s _ hs
  have u z := prize.lineup (p z)
  have w z : Funds o n (p z) := d.funds hs
  simp only [pay]
  refine .add (.sum _ fun e => ?_) (.sum _ fun i => ?_)
  · refine .tab (fun j => .scale (prize.slowW e s v k j) ?_) (fun z => (u z).lift_cut (w z) e)
    exact (d.taste hs v k).ws (fun z => (u z).line e j)
      (fun i => prize.slowL _ s v k _) e
  · refine .tab (fun j => ?_) (fun z => (u z).liftK (w z) i)
    exact (d.taste hs v k).ks (fun z => (u z).fitL i j) (fun z => (u z).fitD i j)
      (prize.slowL i s v k j) (prize.slowD i s v k j) i

end Deposits

/-! ### Packet-keeping on the till -/

variable (o n U)
abbrev FundsList := PS o.a → Packet b.page

structure Folio (f : FundsList o) : Prop where
  lift : LiftsPacket f
  pack (p) : base o n p.1 (f p)
  off {p} : p ∉ till U → f p = 0

def page (f : FundsList o) : Charge o.a :=
  fun μ ν p X => sheet o n p.1 (f p) X μ ν

def sweet (f : FundsList o) : Prop :=
  ∀ s ∈ U, ∀ v k X, Season b (fun z => sheet o n s (f (s, update v k z)) X)

variable {o n U}

namespace Folio
omit [FrameTheory]

variable {f g : FundsList o} (hf : Folio o n U f)
include hf

theorem page_off {p} (hp : p ∉ till U) (μ ν) :
    page o n f μ ν p = 0 := by
  funext X
  simp [page, hf.off hp, sheet]

variable (c : Cache o n U)
include c

theorem mul (m : KC) : Folio o n U (m • f) where
  lift := packet_lifts_mul (.const _) hf.lift
  pack p := (c.closed ..).mul _ (hf.pack p)
  off hp := by rw [Pi.smul_apply, hf.off hp, smul_zero]
theorem add (hg : Folio o n U g) : Folio o n U (f + g) where
  lift := LiftsOn.add hf.lift hg.lift
  pack p := (c.closed ..).add (hf.pack p) (hg.pack p)
  off hp := by rw [Pi.add_apply, hf.off hp, hg.off hp, add_zero]

theorem price {q} (pf : Price q f) :
    Price (q - handle o) (page o n f) := by
  intro μ ν p
  by_cases hp : p ∈ till U
  · have e := (c.case_file hp .density).read_price (hf.pack p) (pf.apply p)
    exact fun X => (e.apply X).entry μ ν
  · rw [hf.page_off hp]
    exact .zero

theorem readyAt (p) : ready n p (sheet o n p.1 (f p)) := by
  by_cases hp : p ∈ till U
  · exact (c.case_file hp .density).open_pack (hf.pack p)
  · rw [hf.off hp]
    simp only [sheet, read_zero]
    exact .zero

theorem write (l : Lifts (· ∈ till U)) (w : sweet o n U f) :
    BulkOK n U (page o n f) ∧ Wage.Symm (page o n f) := by
  refine ⟨⟨?_, fun μ ν _ hp => hf.page_off hp μ ν⟩, ?_⟩
  · intro μ ν
    have fit (p) : FitsX n p (page o n f μ ν p) :=
      ready_iff.mp ((hf.readyAt c p).entry μ ν)
    refine ⟨?_, ?_, ?_, fun {p} => (fit p).supp, ?_⟩
    · refine masked l (fun _ hp X => congrFun (hf.page_off hp μ ν) X) ?_
      exact fun p lp hp => ((c.loop hp lp.fst).read_lift
        (fun j => hf.pack (p j)) (carry hf.lift lp) .density).entry μ ν
    · intro p X hp hX
      rw [show p = fun _ => p 0 from hp]
      exact (fit _).arc hX
    · rintro p p' X X' rfl hX
      exact (fit _).tie hX
    · rintro p X ⟨s, v, k, rfl⟩
      by_cases hs : s ∈ U
      · exact w s hs v k X μ ν
      · have e z := hf.page_off (p := (s, update v k z)) hs μ ν
        change Delicious _
        exact (Trolley.const 0).congr fun z _ => (congrFun (e z) X).symm
  · intro μ ν
    funext p X
    by_cases hp : p ∈ till U
    · exact ((c.case_file hp .density).open_symm (hf.pack p) X).apply _ _
    · rw [hf.page_off hp, hf.page_off hp]
theorem ext (hg : Folio o n U g) (e : page o n f = page o n g) : f = g := by
  funext p
  by_cases hp : p ∈ till U
  · have r : sheet o n p.1 (f p) = sheet o n p.1 (g p) := by
      ext X μ ν : 2
      exact congrArg (fun w => w μ ν p X) e
    have hc := c.case_file hp .density
    exact (hc.roll_read (hf.pack p)).symm.trans
      ((congrArg _ r).trans (hc.roll_read (hg.pack p)))
  · rw [hf.off hp, hg.off hp]

end Folio

namespace Deposits

variable [ArcTheory] [TransferTheory] [FilterTheory] [Tensor.Theory] [GenericTheory]
variable {x : Pairing o.a n} (d : Deposits o n U t) (hx : OK n U x)
include d hx

theorem pay : Folio o n U ((revenue o n t 0).pay x) where
  lift := d.returns.pay_lifts hx
  off hp := Revenue.mask _ hx hp
  pack p := by
    by_cases hp : p ∈ till U
    · exact d.banked hx hp
    · rw [Revenue.mask _ hx hp]
      exact (d.closed ..).zero

theorem snack [IntegrationTheory] [RailTheory] :
    sweet o n U ((revenue o n t 0).pay x) := by
  intro s hs v k X
  exact (d.meal hx hs v k).view (fun z =>
    pull (d.pay hx).lift (.pair (.const (s, update v k z)) .id)) _ _ X

end Deposits

section

variable (o n)

def backs (h : Charge o.a) : FundsList o :=
  fun p => roll o (rollPod o n p.1) .metric (Metric.knit h p)

/-- Density cost for a metric correction. -/
def patch (h : Charge o.a) : FundsList o :=
  fun p => libra o.rig (backs o n h p)

def window : Window o.a where
  see p X μ ν f := (ink o.a) ^ 3 * sheet o n p.1 f X μ ν
  metric h := page o n (patch o n h)

omit [FrameTheory]

variable {o n} {h : Charge o.a} (hh : BulkOK n U h)
include hh

omit [Socket] in
theorem knit_ready (p) : ready n p (Metric.knit h p) :=
  .matrix fun μ ν => ready_iff.mpr ((Metric.comfy hh μ ν).fit p)

theorem backs_off {p} (hp : p ∉ till U) :
    backs o n h p = 0 := by
  have : Metric.knit h p = 0 := by
    ext X μ ν : 2
    simp [Metric.entry, fun μ ν => hh.2 μ ν p hp]
  rw [backs, this, roll_zero]

variable (c : Cache o n U)
include c

theorem backs_pack (p) : base o n p.1 (backs o n h p) := by
  by_cases hp : p ∈ till U
  · exact (c.case_file hp .metric).cover (knit_ready hh p) (Metric.symmetric h p)
  · rw [backs_off hh hp]
    exact (c.closed ..).zero

theorem backs_price {q} (ph : Price q h) :
    Price (q - handle o) (backs o n h) := by
  intro p
  by_cases hp : p ∈ till U
  · exact (c.case_file hp .metric).roll_price (knit_ready hh p)
      (Metric.symmetric h p) ((Metric.price ph).apply p)
  · rw [backs_off hh hp]
    exact .zero
theorem backing (l : Lifts (· ∈ till U)) : Folio o n U (backs o n h) where
  pack := backs_pack hh c
  off := backs_off hh
  lift := masked (f := fun p (z : Park b.page) => backs o n h p z.1 z.2) l (fun p hp z => by
    rw [backs_off hh hp]; rfl) (by
      intro p lp hp
      exact (c.loop hp lp.fst).roll_lift
        (f := fun j => Metric.knit h (p j))
        (fun j => knit_ready hh _)
        (fun j => Metric.symmetric h _)
        (.matrix fun μ ν => pull (Metric.comfy hh μ ν).lift
          (.pair (pull lp (.fst .id)) (.snd .id))) .metric)

end

variable (o n U t)

/-- Libra reading on compact corrections. -/
structure Counter : Prop extends Deposits o n U t where
  lib {f} : Folio o n U f → Folio o n U (libra o.rig ∘ f)
  add {s f g} : base o n s f → base o n s g →
    libra o.rig (f + g) = libra o.rig f + libra o.rig g
  mul {s f} : base o n s f → ∀ z : KC, libra o.rig (z • f) = z • libra o.rig f
  bianchi {s f} : base o n s f → divNom o.rig (libra o.rig f) = 0
  sum {s f g} : base o n s f → base o n s g →
    divNom o.rig (f + g) = divNom o.rig f + divNom o.rig g
  linear {p} : p ∈ till U → ∀ {f}, base o n p.1 f → ∀ X, area o.a n p X →
    sheet o n p.1 (libra o.rig f) X =
      Metric.lin (stage n p)
        (fun x => read o (rollPod o n p.1) .metric f (x, X.2)) X.1

variable {o n U t}

namespace Counter

variable (d : Counter o n U t)
include d

theorem till_lift : Lifts (· ∈ till U) :=
  pull d.basket.lift (.fst .id)

variable {h : Charge o.a} (hh : BulkOK n U h)
include hh

theorem patched : Folio o n U (patch o n h) :=
  d.lib (backing hh d.toCache d.till_lift)

theorem due {p} (hp : p ∈ till U) {X} (ha : area o.a n p X) :
    sheet o n p.1 (patch o n h p) X = Metric.due n h p X := by
  rw [patch, d.linear hp (backs_pack hh d.toCache p) _ ha, backs,
    (d.toCache.case_file hp .metric).read_roll (knit_ready hh p) (Metric.symmetric h p)]

theorem patch_sweet [ArcTheory] : sweet o n U (patch o n h) := by
  intro s hs v k X μ ν
  let p (z : b.cup.set) : PS o.a := (s, update v k z)
  have lp : (tracks o.a).plot p := ⟨_, _, _, rfl⟩
  by_cases ha : (rollPod o n s).Wax X
  · refine (Metric.slow d.diet hh lp X μ ν).congr fun z _ => ?_
    exact congrArg (fun x : KM => x μ ν) (d.due hh (p := p z) hs ha).symm
  · refine (Trolley.const 0).congr fun z _ => ?_
    exact congrArg (fun x : KM => x μ ν)
      (((d.patched hh).readyAt d.toCache (p z)).out ha).symm

theorem patch_add {h'} (hh' : BulkOK n U h') :
    patch o n (h + h') = patch o n h + patch o n h' := by
  have e p : backs o n (h + h') p = backs o n h p + backs o n h' p := by
    simp only [backs, Metric.add, Pi.add_apply, (linear_roll ..).map_add]
  funext p
  rw [patch, e]
  exact d.add (backs_pack hh d.toCache p) (backs_pack hh' d.toCache p)

omit hh

variable (o n t) in
def total (x : Pairing o.a n) (h : Charge o.a) : FundsList o :=
  (ink o.a) ^ 3 • (revenue o n t 0).pay x + patch o n h

variable [TransferTheory] [FilterTheory] [ArcTheory] [GenericTheory] [Tensor.Theory]
variable {x : Pairing o.a n}
include hh

theorem cleared (hx : OK n U x) : Folio o n U (total o n t x h) :=
  ((d.toDeposits.pay hx).mul d.toCache _).add d.toCache (d.patched hh)

theorem total_sweet [IntegrationTheory] [RailTheory] (hx : OK n U x) :
    sweet o n U (total o n t x h) := by
  intro s hs v k X μ ν
  simp only [sheet, total, Pi.add_apply, Pi.smul_apply, (linear_read ..).map_add,
    (linear_read ..).map_smul]
  exact (Delicious.mul (Trolley.const _) (d.toDeposits.snack hx s hs v k X μ ν)).add
    (d.patch_sweet hh s hs v k X μ ν)

theorem statement (hx : OK n U x) :
    stress n U (window o n) (revenue o n t 0) x h =
      page o n (total o n t x h) := by
  funext μ ν p X
  by_cases hp : p.1 ∈ U
  · rw [stress, ite_eq_left hp]
    simp only [window, page, sheet, total, Pi.add_apply, Pi.smul_apply,
      (linear_read ..).map_add, (linear_read ..).map_smul]
    rfl
  · rw [stress, ite_eq_right hp, (d.cleared hh hx).page_off hp]
    rfl

omit hh

theorem smooth [IntegrationTheory] [RailTheory] :
    Smooth n U (window o n) (revenue o n t 0) where
  clean := d.returns
  ok hx hh := by
    rw [d.statement hh hx]
    exact (d.cleared hh hx).write d.toCache d.till_lift (d.total_sweet hh hx)
  add {x g x' g'} hx hg hx' hg' := by
    rw [d.statement hg hx, d.statement hg' hx', d.statement (hg.add hg') (hx.add hx')]
    have e : total o n t (x + x') (g + g') = total o n t x g + total o n t x' g' := by
      unfold total
      rw [d.patch_add hg hg', d.returns.pay_add hx hx', smul_add, add_add_add_comm]
    rw [e]
    funext μ ν p X
    simp only [Pi.add_apply, page, sheet, (linear_read ..).map_add]
    rfl

end Counter

/-! ### Statement payout -/

def Restored (o : Office b) (n : Node b.page) (U : Set (Session o.a)) (t : Ticket) :=
  ∀ {x q}, OK n U x → Price q x →
    (∀ p, p.1 ∈ U → Ward.Pins p ((net o n t 0).miss x)) →
    (∀ p, p.1 ∈ U → divNom o.rig ((revenue o n t 0).pay x p) = 0) →
    (net o n t 0).miss x = 0

namespace Counter

variable (d : Counter o n U t)
include d
variable [TransferTheory] [FilterTheory] [ArcTheory] [GenericTheory] [Tensor.Theory]

theorem finish (re : Restored o n U t)
    {f : FundsList o} (hf : Folio o n U f)
    (div : ∀ p, p.1 ∈ U → divNom o.rig (f p) = 0)
    {x h q} (hx : OK n U x) (px : Price q x) (hh : BulkOK n U h)
    (e : stress n U (window o n) (revenue o n t 0) x h =
      page o n ((ink o.a) ^ 3 • f))
    (pin : ∀ p, p.1 ∈ U → Ward.Pins p ((net o n t 0).miss x)) :
    let g := ((ink o.a) ^ 3)⁻¹ • backs o n h
    (net o n t 0).miss x = 0 ∧ Folio o n U g ∧
      ∀ p, (revenue o n t 0).pay x p + libra o.rig (g p) = f p := by
  intro g
  rw [d.statement hh hx] at e
  have u := (d.cleared hh hx).ext d.toCache (hf.mul d.toCache _) e
  have bh := backing hh d.toCache d.till_lift
  have hg : Folio o n U g := bh.mul d.toCache _
  have ne : (ink o.a) ^ 3 ≠ 0 := (d.scale.pow _).ne_zero
  have pay p : (revenue o n t 0).pay x p + libra o.rig (g p) = f p := by
    unfold g
    rw [Pi.smul_apply, d.mul (bh.pack _) _]
    apply smul_right_injective _ ne
    dsimp only
    rw [smul_add, smul_inv_smul₀ ne]
    exact congrFun u p
  refine ⟨re hx px pin (fun p hp => ?_), hg, pay⟩
  have hpkt : base o n p.1 (libra o.rig (g p)) := (d.lib hg).pack p
  have dv := div p hp
  rwa [← pay p, d.sum ((d.toDeposits.pay hx).pack _) hpkt,
    d.bianchi (hg.pack _), add_zero] at dv
open Wage Symbol

variable [Boards] [IntegrationTheory] [RailTheory]
variable {H : ℕ} {m : Strip n.kind .loom} {s : Stall b .loom (Dept U)}
    {T : Tailor .loom}

/-- Simultaneous missing and packet solve on loom. -/
theorem payout (re : Restored o n U t)
    (full : Full m) (r : Recipe n U H m s T)
    (mt : MTest n U H m s T (net o n t 0))
    (st : STest n U H m s T (window o n) (revenue o n t 0))
    (money : loss b H + 2 * handle o ≤ fee b)
    (pos : 0 ≤ handle o)
    {f : Session o.a → Packet b.page} {q}
    (lf : LiftsPacket f) (off : ∀ s ∉ U, f s = 0)
    (inside : ∀ s ∈ U, base o n s (f s) ∧ divNom o.rig (f s) = 0)
    (pf : Price q f) :
    ∃ x h, OK n U x ∧ Price (q - fee b) x ∧ (desk o n t).miss 0 x = 0 ∧
      LiftsPacket h ∧ (∀ s ∉ U, h s = 0) ∧ Price (q - fee b) h ∧
      ∀ s ∈ U, base o n s (h s) ∧
        (desk o n t).pay 0 x (s, 0) + libra o.rig (h s) = f s := by
  let F : FundsList o := fun p => f p.1
  have pf' : Price q F := fun p => pf.apply p.1
  have hf : Folio o n U F :=
    { lift := carry lf (.fst .id)
      off := fun hp => off _ hp
      pack := fun p => by
        by_cases hp : p.1 ∈ U
        · exact (inside p.1 hp).1
        · dsimp only [F]
          rw [off _ hp]
          exact (d.closed ..).zero }
  have cost : ExactPrice (3 * wear b) ((ink o.a) ^ 3) := by simpa using d.scale.pow 3
  have hf' := hf.mul d.toCache ((ink o.a) ^ 3)
  obtain ⟨ok, symm⟩ := hf'.write d.toCache d.till_lift
    (fun s _ _ _ X => Season.const (sheet o n s ((ink o.a) ^ 3 • f s) X))
  obtain ⟨x, h, hx, hh, px, ph, e, pin⟩ := settle d.clean d.smooth full r mt st ok symm
    (hf'.price d.toCache (cost.1.smul pf'))
  let g := ((ink o.a) ^ 3)⁻¹ • backs o n h
  obtain ⟨clear, hg, pay⟩ :=
    d.finish re hf (fun _ hp => (inside _ hp).2) hx px hh e pin
  have pg : Price (q - fee b) g :=
    (cost.inv.1.smul (backs_price hh d.toCache ph)).mono (by linarith)
  have nn : 0 ≤ wear b := by eprice [fpos b]
  exact ⟨x, fun a => g (a, 0), hx, px.mono (by linarith), clear,
    carry hg.lift (.pair .id (.const _)), fun a ha => hg.off ha,
    fun a => pg.apply (a, 0), fun a _ => ⟨hg.pack (a, 0), pay (a, 0)⟩⟩

end Counter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac
