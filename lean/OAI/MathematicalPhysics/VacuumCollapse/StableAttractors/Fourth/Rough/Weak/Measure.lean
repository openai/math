module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Weak.Science
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Positive functionals and Lebesgue integration

We will work with several densities in the low estimate (all
realized internally by ordinary integration). Isolate once
the algebra of positive functionals (`Energy`).

Equip our rectangle algebra with Lebesgue integration
(`leb`), and prove:
* divergence theorem in outflow form;
* interpolation and pointwise recovery for supported fields,
  allowing arbitrarily thin rectangles. `Faint` means negligible
  at scale K, in L². By integration by parts, using vanishing
  on lower faces, a faint field has faint derivative as soon as
  the first two derivatives are L²-moderate. If also all derivatives
  are faint, then the field is pointwise negligible. To see this
  at any point p, consider the smaller rectangle with upper corner p.
  The field and its derivatives are L²-negligible there. Transfer
  this to faces (again exploiting the lower boundary), then
  lower-dimensional faces, down through the point p itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Weak

set_option autoImplicit false

noncomputable section

open Run

variable [Run]

@[expose] public section

structure Energy where
  read : Poly →ₗ[N] N
  nonneg {u} : NonnegP u → 0 ≤ read u

end

public section

namespace Energy

variable (m : Energy) {u v : Poly} {r : Regime} {a : N}

lemma mono (h : ∀ p, atP p u ≤ atP p v) : m.read u ≤ m.read v := by
  rw [← sub_nonneg, ← map_sub]
  apply m.nonneg
  intro p
  rw [map_sub]
  exact sub_nonneg.mpr (h p)

lemma mono_abs (h : ∀ p, |atP p u| ≤ atP p v) : |m.read u| ≤ m.read v := by
  refine abs_le'.mpr ⟨m.mono fun p => (le_abs_self _).trans (h p), ?_⟩
  rw [← map_neg]
  exact m.mono fun p => by rw [map_neg]; exact (neg_le_abs _).trans (h p)

/-- Pointwise bounds (even with a loss power not known uniformly)
give integral bounds. -/
lemma costs (hv : NonnegP v) (h : ∀ p, Costs r (atP p u) (atP p v)) :
    Costs r (m.read u) (m.read v) := by
  have mv := m.nonneg hv
  refine Costs.of_large fun x hx => ?_
  rw [abs_of_nonneg mv, ← smul_eq_mul, ← map_smul]
  refine m.mono_abs fun p => ?_
  rw [map_smul, smul_eq_mul]
  obtain ⟨n, e⟩ := h p
  rw [abs_of_nonneg (hv p)] at e
  exact e.trans (mul_le_mul_of_nonneg_right (hx n) (hv p))

/-- L² seminorm. -/
def norm (u : Poly) : N := (root_exists (m.nonneg (NonnegP.sq (u := u)))).choose

lemma pos (u : Poly) : 0 ≤ m.norm u :=
  (root_exists (m.nonneg NonnegP.sq)).choose_spec.1

lemma mul_self (u : Poly) : m.norm u * m.norm u = m.read (u^2) :=
  (root_exists (m.nonneg NonnegP.sq)).choose_spec.2

lemma sq (u : Poly) : m.norm u ^ 2 = m.read (u^2) := by rw [pow_two, m.mul_self]

lemma norm_zero : m.norm 0 = 0 := by
  apply sq_eq_zero_iff.mp
  rw [m.sq, pow_two, zero_mul, map_zero]

lemma read_add_sq (u v) :
    m.read ((u+v)^2) = m.read (u^2) + 2*m.read (u*v) + m.read (v^2) := by
  rw [add_sq, map_add, map_add, mul_assoc (2:Poly), two_mul, map_add, two_mul]

lemma cauchy (u v : Poly) : |m.read (u*v)| ≤ m.norm u * m.norm v := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (m.pos _) (m.pos _)), sq_abs,
    mul_pow, m.sq, m.sq]
  have q : discrim (m.read (u^2)) (2*m.read (u*v)) (m.read (v^2)) ≤ 0 := by
    refine discrim_le_zero fun a => ?_
    have h := m.nonneg (NonnegP.sq (u := a • u + v))
    rw [m.read_add_sq, smul_pow, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  unfold discrim at q
  linarith only [q]

lemma norm_add (u v : Poly) : m.norm (u+v) ≤ m.norm u + m.norm v := by
  rw [← sq_le_sq₀ (m.pos _) (add_nonneg (m.pos _) (m.pos _)), add_sq, m.sq, m.sq,
    m.sq, m.read_add_sq, mul_assoc]
  gcongr
  exact (le_abs_self _).trans (m.cauchy u v)

lemma norm_costs (h : ∀ p, Costs r (atP p u) (atP p v)) : Costs r (m.norm u) (m.norm v) := by
  apply Costs.of_sq
  rw [m.sq, m.sq]
  exact m.costs NonnegP.sq fun p => by rw [map_pow, map_pow]; exact (h p).sq

lemma norm_mul (h : Small r u) (v : Poly) : Costs r (m.norm (u*v)) (m.norm v) :=
  m.norm_costs fun p => by rw [map_mul]; exact (h p).mul_left .self

lemma norm_neg (u : Poly) : m.norm (-u) = m.norm u :=
  (sq_eq_sq₀ (m.pos _) (m.pos _)).mp (by rw [m.sq, m.sq, neg_sq])

lemma norm_smul (a : N) (u : Poly) : m.norm (a • u) = |a| * m.norm u := by
  rw [← sq_eq_sq₀ (m.pos _) (mul_nonneg (abs_nonneg _) (m.pos _)), mul_pow, sq_abs,
    m.sq, m.sq, smul_pow, map_smul, smul_eq_mul]

lemma pair {b : N} (h : Costs r (m.norm u) a) (g : Costs r (m.norm v) b) :
    Costs r (m.read (u*v)) (a*b) :=
  (h.mul g).smaller_abs (m.cauchy u v)

/-- Multiply the density by a nonnegative weight. -/
def weight {w : Poly} (hw : NonnegP w) : Energy where
  read :=
    { toFun := fun x => m.read (w*x)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun a x => by rw [mul_smul_comm, map_smul]; rfl }
  nonneg hx := m.nonneg (hw.mul hx)

lemma weight_read {w : Poly} (hw : NonnegP w) (u : Poly) :
    (m.weight hw).read u = m.read (w*u) := Eq.refl _

lemma norm_compare (n : Energy) (h : ∀ v, NonnegP v → Costs r (m.read v) (n.read v))
    (u : Poly) : Costs r (m.norm u) (n.norm u) :=
  .of_sq (by rw [m.sq, n.sq]; exact h _ .sq)

end Energy

namespace Costs

variable {m : Energy} {u v : Poly} {r : Regime} {a : N}

lemma norm_add (h : Costs r (m.norm u) a) (g : Costs r (m.norm v) a) :
    Costs r (m.norm (u+v)) a :=
  (h.add g).smaller (m.pos _) (m.norm_add ..)

lemma norm_neg (h : Costs r (m.norm u) a) : Costs r (m.norm (-u)) a := by
  rwa [m.norm_neg]

lemma norm_mul (h : Costs r (m.norm u) a) (hv : Small r v) :
    Costs r (m.norm (v*u)) a := (m.norm_mul hv _).trans h

lemma norm_zero : Costs r (m.norm 0) a := by rw [m.norm_zero]; exact zero

lemma norm_sum {ι : Type} {s : Finset ι} {w : ι → Poly} (h : ∀ i, Costs r (m.norm (w i)) a) :
    Costs r (m.norm (∑ i ∈ s, w i)) a :=
  Finset.sum_induction _ (fun u => Costs r (m.norm u) a)
    (fun _ _ => norm_add) norm_zero (fun i _ => h i)

end Costs
end

/-! ### Cells (faces of rectangles) and Lebesgue energy -/

open Set Filter Topology MeasureTheory

omit [Run] in section

def rest (a b : X 4) (i : Fin 4) : Set (X 3) :=
  Icc (a ∘ i.succAbove) (b ∘ i.succAbove)

lemma insert_mem (a b : X 4) (i : Fin 4) (x : X 3) (t : ℝ) :
    i.insertNth t x ∈ Icc a b ↔ t ∈ Icc (a i) (b i) ∧ x ∈ rest a b i := by
  simp only [mem_Icc, rest, Pi.le_def, i.forall_iff_succAbove, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  exact and_and_and_comm

lemma slice_integral (μ : Fin 4 → Measure ℝ) [∀ i, IsLocallyFiniteMeasure (μ i)]
    {a b : X 4} {f : X 4 → ℝ} (hf : ContinuousOn f (Icc a b)) (i : Fin 4) :
    ∫ x in Icc a b, f x ∂Measure.pi μ =
      ∫ x in rest a b i, ∫ t in Icc (a i) (b i), f (i.insertNth t x) ∂(μ i)
        ∂(Measure.pi (μ ∘ i.succAbove)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (n := 3) (fun _ => ℝ) i)
  have r : e.symm ⁻¹' Icc a b = Icc (a i) (b i) ×ˢ rest a b i :=
    Set.ext fun _ => insert_mem ..
  rw [← ((measurePreserving_piFinSuccAbove μ i).symm e).setIntegral_preimage_emb
    e.symm.measurableEmbedding, r, ← setIntegral_prod_swap, setIntegral_prod]
  · rfl
  · refine (hf.comp ?_ ?_).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · exact (continuous_snd.finInsertNth (A := fun _ => ℝ) i continuous_fst).continuousOn
    · exact fun _ h => (insert_mem ..).mpr ⟨h.2, h.1⟩

def slot (b : X 4) (s : Finset (Fin 4)) (i : Fin 4) : Measure ℝ :=
  if i ∈ s then volume else Measure.dirac (b i)

instance (b s i) : IsLocallyFiniteMeasure (slot b s i) := by
  unfold slot; split <;> infer_instance

lemma insert_deriv (i : Fin 4) (x : X 3) (t : ℝ) :
    HasDerivAt (fun t => i.insertNth t x : ℝ → X 4) (axis (X 4) i) t := by
  refine hasDerivAt_pi.mpr (i.succAboveCases ?_ fun j => ?_)
  · simpa using hasDerivAt_id' t
  · simpa using hasDerivAt_const t (x j)

lemma face_integral {a b : X 4} (le : a ≤ b) {s} {i} (m : i ∈ s)
    {f : X 4 → ℝ} (hf : COn ⊤ f (Icc a b)) (h : ∀ x ∈ Icc a b, x i = a i → f x = 0) :
    ∫ x in Icc a b, pd i f x ∂Measure.pi (slot b s) =
      ∫ x in Icc a b, f x ∂Measure.pi (slot b (s.erase i)) := by
  have c : ContinuousOn f (Icc a b) := fun _ hx =>
    (hf _ hx).continuousAt.continuousWithinAt
  have d : ContinuousOn (pd i f) (Icc a b) := fun _ hx =>
    ((hf _ hx).pd i (l := ⊤) le_top).continuousAt.continuousWithinAt
  rw [slice_integral _ d i, slice_integral _ c i]
  have e : slot b (s.erase i) ∘ i.succAbove = slot b s ∘ i.succAbove :=
    funext fun j => by simp [slot]
  rw [e]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have k {t} (ht : t ∈ Icc (a i) (b i)) := (insert_mem a b i x t).mpr ⟨ht, hx⟩
  rw [slot, ite_eq_left m, slot, ite_eq_right (s.notMem_erase i), setIntegral_dirac,
    ite_eq_left (right_mem_Icc.mpr (le i)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le i), intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => f (i.insertNth t x)),
    h _ (k (left_mem_Icc.mpr (le i))) (Fin.insertNth_apply_same ..), sub_zero]
  · rw [uIcc_of_le (le i)]
    intro t ht
    exact ((hf _ (k ht)).diff le_top).hasFDerivAt.comp_hasDerivAt t (insert_deriv ..)
  · exact (d.comp (fun t _ => (insert_deriv i x t).continuousAt.continuousWithinAt)
      (fun _ ht => k ht)).intervalIntegrable_of_Icc (le i)

lemma frozen (b s i) (m : i ∉ s) :
    ∀ᵐ x ∂Measure.pi (slot b s), x i = b i := by
  refine (Measure.quasiMeasurePreserving_eval (slot b s) i).ae
    (show ∀ᵐ x ∂slot b s i, x = b i from ?_)
  rw [slot, ite_eq_right m]
  simp

lemma full (b) :
    Measure.pi (slot b Finset.univ) = volume := by
  rw [show slot b Finset.univ = fun _ => volume by funext i; simp [slot]]
  rfl

lemma empty (b) :
    Measure.pi (slot b ∅) = Measure.dirac b := by
  have ae : ∀ᵐ x ∂Measure.pi (slot b ∅), x = b :=
    (eventually_all.mpr (fun i => frozen b ∅ i (Finset.notMem_empty i))).mono fun _ => funext
  have p (i) : IsProbabilityMeasure (slot b ∅ i) := by rw [slot, ite_eq_right (Finset.notMem_empty _)]; infer_instance
  simpa using Measure.map_congr ae

end

variable {u v : Poly} {f : Fields}

lemma Reg.cont (h : Reg f) : Ev (ContinuousOn f rect) :=
  h.at_pt.mono fun hc _ hx => (hc _ hx).continuousAt.continuousWithinAt

section
variable (p : Test) (s : Finset (Fin 4))

def cellRect : ℋ (Set (X 4)) := Icc c.lo p.pt

def integ (u : Poly) : N :=
  nx (∫ x in cellRect p, raw u x ∂Measure.pi (slot p.pt s))

lemma cell_sub : Ev (cellRect p ⊆ rect) :=
  p.mem.mono fun h => Icc_subset_Icc le_rfl h.2

lemma integ_rep (h : Rep u f) :
    integ p s u = nx (∫ x in cellRect p, f x ∂Measure.pi (slot p.pt s)) := by
  apply nx_eq.mpr
  evt [cell_sub p, (rep u).agree h] with m e
  exact setIntegral_congr_fun measurableSet_Icc (e.mono m)

/-- Restrict to the rectangle with upper corner p; integrate in coordinates s,
freezing all remaining coordinates at p. -/
def cell : Energy where
  read :=
    { toFun := integ p s
      map_add' := fun u v => by
        rw [integ_rep _ _ ((rep u).add (rep v)), integ, integ]
        pointify
        evt [(rep u).reg.cont, (rep v).reg.cont, cell_sub p] with hu hv m
        exact integral_add (hu.mono m).integrableOn_Icc (hv.mono m).integrableOn_Icc
      map_smul' := fun a u => by
        obtain ⟨b, rfl⟩ := nx_surj a
        change integ p s (nx b • u) = nx b * integ p s u
        rw [integ_rep _ _ ((rep u).smul b), integ]
        pointify
        evt []
        exact integral_const_mul b _ }
  nonneg {u} h := by
    change 0 ≤ integ p s u
    unfold integ
    pointify
    evt [(rep u).nonneg.mp h, cell_sub p] with h m
    exact setIntegral_nonneg measurableSet_Icc (fun _ hx => h _ (m hx))

lemma cell_read (h : Rep u f) :
    (cell p s).read u = nx (∫ x in cellRect p, f x ∂Measure.pi (slot p.pt s)) := integ_rep _ _ h

lemma cell_empty :
    (cell p ∅).read u = atP p u := by
  rw [cell_read _ _ (rep u), (rep u).eval, nx_eq]
  evt [p.mem] with m
  classical
  rw [empty, setIntegral_dirac, ite_eq_left (show p.pt ∈ cellRect p from ⟨m.1, le_rfl⟩)]

lemma cell_full (h : Rep u f) :
    (cell p Finset.univ).read u = nx (∫ x in cellRect p, f x) := by
  rw [cell_read _ _ h, nx_eq]
  evt []
  rw [full]

end

def peakPoint : Test :=
  ⟨top, slice.mono fun s => ⟨fun i => (s.lt i).le, le_rfl⟩⟩

/-- Lebesgue integration on the rectangle. -/
public def leb := cell peakPoint Finset.univ

lemma Rep.leb (h : Rep u f) : leb.read u = nx (∫ x in rect, f x) := cell_full peakPoint h

lemma cell_le (p) :
    (cell p Finset.univ).norm u ≤ leb.norm u := by
  apply le_of_sq_le_sq _ (leb.pos u)
  rw [Energy.sq, leb.sq, cell_full p (rep _), (rep _).leb, nx_le]
  evt [cell_sub p, (rep (u^2)).reg.cont, (rep (u^2)).nonneg.mp NonnegP.sq] with s c n
  exact setIntegral_mono_set c.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hx => n _ hx)
    (Eventually.of_forall s)

lemma rect_closure : Ev (rect ⊆ closure (interior rect)) := by
  evt [rect_interior] with h
  rw [(show Convex ℝ rect from convex_Icc ..).closure_interior_eq_closure_of_nonempty_interior h]
  exact subset_closure

lemma leb_faithful (hu : NonnegP u) (h : leb.read u = 0) : u = 0 := by
  rw [(rep u).leb] at h
  pointify at h
  apply (rep u).eq Rep.zero
  evt [h, (rep u).nonneg.mp hu, (rep u).reg.cont, rect_closure] with h hu hc r
  have ae : 0 ≤ᵐ[volume.restrict rect] raw u :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hu _ hx
  exact Measure.eqOn_of_ae_eq
    ((setIntegral_eq_zero_iff_of_nonneg_ae ae hc.integrableOn_Icc).mp h)
    hc continuousOn_const r

public lemma zero_of_leb_norm (h : leb.norm u = 0) : u = 0 := by
  have e : u^2 = 0 := leb_faithful .sq (by rw [← leb.sq, h]; exact pow_two _ |>.trans (zero_mul _))
  apply poly_ext
  intro p
  rw [map_zero]
  exact sq_eq_zero_iff.mp (by rw [← map_pow, e, map_zero])

omit [Run] in
lemma rectangle_volume {a b : X 4} (h : a ≤ b) :
    volume.real (Icc a b) = ∏ i, (b i - a i) := by
  rw [Measure.real, Real.volume_Icc_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))

lemma leb_one : leb.read 1 ≼ₖ 1 := by
  refine ⟨4, ?_⟩
  rw [abs_of_nonneg (leb.nonneg .one), abs_one, mul_one, Rep.one.leb]
  change _ ≤ nx K.val ^ 4
  pointify
  evt [slice, sub_rect, funds.ok, bx_le] with s sub v le
  have h : c.lo ≤ top := fun i => (s.lt i).le
  have hx := (sub (show top ∈ rect from ⟨h, le_rfl⟩)).2
  change (∫ _ in Icc c.lo top, (1:ℝ)) ≤ _
  rw [setIntegral_const, smul_eq_mul, mul_one, rectangle_volume h]
  have lp : ∀ i, 0 ≤ top i - c.lo i := fun i => sub_nonneg.mpr (h i)
  have up : ∀ i, top i - c.lo i ≤ K.val :=
    fun i => (sub_le_sub_right (hx i) _).trans ((v.size i).2.trans le)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => lp i) (fun i _ => up i)

lemma leb_norm_one : leb.norm 1 ≼ₖ 1 :=
  Costs.self_of_sq (by rw [leb.sq, one_pow]; exact leb_one) .self

/-! ### Divergence sign -/

public section

lemma zone_margin :
    Ev (∀ x ∈ rect, x ∈ zone →
      (∀ i, c.lo i < x i) ∧ (∀ j, x (screen j) < top (screen j))) := by
  evt [sub_rect, adm, slice, funds.ok] with sub a s v
  intro x hx hz
  have p := inv_pos.mpr v.pos
  refine ⟨fun i => ?_, fun j => ?_⟩
  · induction i using coordCases with
    | u => exact (lt_add_of_pos_right _ p).trans_le (a.lower _ (sub hx) hz)
    | t => exact a.initial _ (sub hx) hz
    | y j => exact (lt_add_of_pos_right _ p).trans_le (a.lateral _ (sub hx) hz j).1
  · rw [s.screen]
    exact (a.lateral _ (sub hx) hz j).2.trans_lt (sub_lt_self _ p)

@[expose] def Face (p : Test) (i : Fin 4) : Prop := Ev (p.pt i = top i)

end

lemma cell_faces (p) {s : Finset (Fin 4)} {i} (m : i ∈ s) (h : Supp u) :
    (cell p (s.erase i)).read u = (cell p s).read (diff i u) := by
  rw [cell_read _ _ (rep u), cell_read _ _ ((rep u).diff i), nx_eq]
  evt [p.mem, cell_sub p, zone_margin, (rep u).supp.mp h, (rep u).reg.at_pt]
    with k r z t c
  refine (face_integral k.1 m (fun _ hx => c _ (r hx)) ?_).symm
  exact fun x hx e => t x (r hx) (fun b => ((z x (r hx) b).1 i).ne' e)

def face (i : Fin 4) := cell peakPoint (Finset.univ.erase i)

lemma leb_d (i) (h : Supp u) : leb.read (diff i u) = (face i).read u :=
  (cell_faces peakPoint (Finset.mem_univ i) h).symm

lemma boundary_one (i) (h : Supp u) (g : ∀ p, Face p i → 0 ≤ atP p u) :
    0 ≤ leb.read (diff i u) := by
  have n : Ev (∀ x ∈ rect, x i = top i → 0 ≤ raw u x) := viaTest fun p =>
    Ev.imp_iff.mpr fun hp => nx_le.mp (nx_zero.le.trans ((g p hp).trans ((rep u).eval p).le))
  rw [leb_d i h, face, cell_read _ _ (rep u), ← nx_zero, nx_le]
  evt [n]
  refine integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Icc).mp (ae_restrict_of_ae ?_))
  exact (frozen _ _ _ (Finset.notMem_erase _ _)).mono fun _ e hx => n _ hx e

lemma boundary_side (i) (h : Supp u) : 0 ≤ leb.read (diff (screen i) u) := by
  refine boundary_one _ h fun p hp => (h p ?_).ge
  evt [zone_margin, p.mem, hp] with m k e
  exact fun b => ((m _ k b).2 i).ne e

public section

lemma lateral (i) (h : Supp u) : leb.read (diff (screen i) u) = 0 :=
  le_antisymm (by simpa only [map_neg, neg_nonneg] using boundary_side i h.neg) (boundary_side i h)

/-- Outflow form of the divergence theorem. Only the top t and U
faces need to be checked (indices 1 and 0). -/
lemma boundary (w : Fin 4 → Poly) (hw : ∀ i, Supp (w i))
    (U : ∀ p, Face p 0 → 0 ≤ atP p (w 0))
    (T : ∀ p, Face p 1 → 0 ≤ atP p (w 1)) :
    0 ≤ leb.read (∑ i, diff i (w i)) := by
  rw [map_sum]
  apply Finset.sum_nonneg
  refine fun i _ => ?_
  induction i using coordCases with
  | u => exact boundary_one _ (hw _) U
  | t => exact boundary_one _ (hw _) T
  | y j => exact boundary_side _ (hw _)

lemma boundary_eq (w : Fin 4 → Poly) (hw : ∀ i, Supp (w i))
    (U : ∀ p, Face p 0 → atP p (w 0) = 0)
    (T : ∀ p, Face p 1 → atP p (w 1) = 0) :
    leb.read (∑ i, diff i (w i)) = 0 := by
  apply le_antisymm _ (boundary w hw (fun p h => (U p h).ge) (fun p h => (T p h).ge))
  simpa only [map_neg, Finset.sum_neg_distrib, neg_nonneg] using
    boundary (fun i => -w i) (fun i => (hw i).neg)
      (fun p h => by rw [map_neg, U p h, neg_zero])
      (fun p h => by rw [map_neg, T p h, neg_zero])

/-! ### Qualitative classes

Moderate derivatives are part of our a priori controls. For
supported fields we use spacetime (L^2), leveraging interpolation
thanks to the incoming boundary condition. Negligibility can
then be tested simply at order zero.
-/

@[expose] def Mild (u : Poly) : Prop := leb.norm u ≼ₖ 1

@[expose] def Faint (u : Poly) : Prop := Tiny (leb.norm u)

lemma Mild.of_bounded (h : Bounded u) : Mild u := by
  simpa only [Mild, mul_one] using leb_norm_one.norm_mul h

lemma Mild.one : Mild 1 := leb_norm_one

lemma Mild.zero : Mild 0 := .norm_zero

lemma Mild.add (h : Mild u) (g : Mild v) : Mild (u+v) :=
  Costs.norm_add h g

lemma Mild.neg (h : Mild u) : Mild (-u) := Costs.norm_neg h

lemma Mild.mul (h : Mild u) (g : Bounded v) : Mild (v*u) :=
  Costs.norm_mul h g

lemma Mild.pair (h : Mild u) (g : Mild v) : leb.read (u*v) ≼ₖ 1 := by
  simpa only [mul_one] using leb.pair h g

lemma Tiny.smaller {x y : N} (h : Tiny y) (g : |x| ≤ y) : Tiny x :=
  h.of_costs (.of_abs_le g)

namespace Faint

lemma zero : Faint 0 := by
  rw [Faint, leb.norm_zero]
  exact Tiny.zero

lemma add (h : Faint u) (g : Faint v) : Faint (u+v) :=
  (Tiny.add h g).of_costs (.of_le (leb.pos _) (leb.norm_add ..))

lemma neg (h : Faint u) : Faint (-u) := by rwa [Faint, leb.norm_neg]

lemma sub (h : Faint u) (g : Faint v) : Faint (u-v) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma sum {ι : Type} {s : Finset ι} {w : ι → Poly} (h : ∀ i, Faint (w i)) :
    Faint (∑ i ∈ s, w i) :=
  Finset.sum_induction _ Faint (fun _ _ => add) zero (fun i _ => h i)

lemma mul (h : Faint u) (g : Bounded v) : Faint (v*u) :=
  Tiny.of_costs h (leb.norm_mul g u)

/-- Pointwise negligible multiplier sends mild to faint. -/
lemma point_mul (h : ∀ p, Tiny (atP p v)) (g : Mild u) : Faint (v*u) := by
  obtain ⟨q, b⟩ := max_abs v
  have e : leb.norm (v*u) ≼ₖ leb.norm (atP q v • u) :=
    leb.norm_costs fun p => by
      rw [map_mul, map_smul, smul_eq_mul]
      exact (Costs.of_abs (b p)).mul .self
  rw [leb.norm_smul, mul_comm _ (leb.norm u)] at e
  exact (((h q).of_costs Costs.self.abs).mul g).of_costs e

lemma of_point (h : ∀ p, Tiny (atP p u)) : Faint u := by
  simpa only [mul_one] using point_mul h Mild.one

end Faint

lemma tiny_pair (e : Energy) (h : Tiny (e.norm u)) (g : e.norm v ≼ₖ 1) :
    Tiny (e.read (u*v)) := by
  rw [mul_comm]; exact (h.mul g).smaller (e.cauchy ..)

lemma tiny_trace (e r : Energy) (i)
    (eqn : r.read (u*u) = e.read (diff i (u*u)))
    (h : Tiny (e.norm u)) (g : e.norm (diff i u) ≼ₖ 1) :
    Tiny (r.norm u) := by
  apply Tiny.of_sq
  rw [r.sq, pow_two, eqn, product, mul_comm (diff i u), map_add]
  exact (tiny_pair e h g).add (tiny_pair e h g)

/-- Interpolation to upgrade negligible fields to negligible derivatives. -/
lemma Faint.diff_of_mild (hs : Supp u) (h : Faint u) (i)
    (g : Mild (diff i u)) (g' : Mild (diff i (diff i u))) : Faint (diff i u) := by
  have m : (face i).norm (diff i u) ≼ₖ 1 := by
    apply Costs.self_of_sq _ Costs.self
    rw [Energy.sq, pow_two, ← leb_d i ((hs.diff i).mul), product, map_add]
    exact (g'.pair g).add (g.pair g')
  have t := tiny_pair _ (tiny_trace _ _ i (leb_d i hs.mul).symm h g) m
  apply Tiny.of_sq
  rw [leb.sq, pow_two]
  rw [← leb_d i hs.mul', product, map_add] at t
  simpa only [add_neg_cancel_right] using t.add (tiny_pair _ h g').neg

/-- Pointwise recovery for derivative-closed families of supported negligible fields. -/
lemma pointwise (F : Poly → Prop) (s : ∀ u, F u → Supp u) (d : ∀ u, F u → ∀ i, F (diff i u))
    (h : ∀ u, F u → Faint u) (p) (u) (hu : F u) :
    Tiny (atP p u) := by
  have main (w : Finset (Fin 4)) (g : ∀ u, F u → Tiny ((cell p w).norm u)) :
      Tiny (atP p u) := by
    induction w using Finset.induction_on with
    | empty =>
      have e := tiny_pair _ (g u hu) (g u hu).costs
      rw [cell_empty, map_mul, ← pow_two] at e
      exact e.of_sq
    | insert i w m ih =>
      apply ih
      intro v hv
      refine tiny_trace _ _ i ?_ (g v hv) (g _ (d _ hv i)).costs
      simpa only [Finset.erase_insert m, pow_two] using
        cell_faces p (Finset.mem_insert_self i w) (s v hv).sq
  exact main Finset.univ (fun u hu =>
    Tiny.of_costs (h u hu) (.of_le (Energy.pos _ _) (cell_le p)))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rough.Weak
