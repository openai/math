module

public import OAI.AlgebraicGeometry.Langlands.Betti.KData.Free.Friedrichs

@[expose] public section
noncomputable section

/-!
Transport maps for forms between manifold and flat chart with cutoff.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData

open Form Set Filter Topology
variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ}
  {e : Patch X n}

structure Tile (e : Patch X n) where
  p : Form X
  compact : p.Compactly
  supp : p.supp ⊆ e.target
  sym : rev (cc p) = p

namespace Tile
variable (q : Tile e) {z : V n}

/-- Grade zero. -/
def Scalar := q.p ∈ grade X 0

def D (h : q.Scalar) : Tile e where
  p := d q.p
  compact := q.compact.d
  supp := (supp_d _).trans q.supp
  sym := sym_d q.sym h

private def putAux (a : Form (V n)) : Form X :=
  cut q.p (Raw.pull e.symm a.raw) (fun _ hx =>
    (a.regular _).pull (e.holoAt_symm (q.supp hx)))

private lemma ev_putAux (a : Form (V n)) {m} {f : V m → X} {x} (hf : Plot f x) :
    (q.putAux a).ev f x = q.p.ev f x * a.ev (e.symm ∘ f) x :=
  ev_cut _ _ _ hf

/-- Pull back from flat chart and multiply. -/
@[no_expose] def put : Form (V n) →ₗ[ℂ] Form X where
  toFun := q.putAux
  map_add' _ _ := Form.ext fun _ _ _ hf => by
    rw [ev_putAux _ _ hf, ev_add, ev_add, ev_putAux _ _ hf, ev_putAux _ _ hf, mul_add]
  map_smul' _ _ := Form.ext fun _ _ _ hf => by
    rw [ev_putAux _ _ hf, ev_smul, ev_smul, ev_putAux _ _ hf, mul_smul_comm]
    rfl

lemma put_supp (a) : (q.put a).supp ⊆ q.p.supp :=
  supp_cut _ _ (fun _ hx => (a.regular _).pull (e.holoAt_symm (q.supp hx)))

lemma put_region (a) : (q.put a).supp ⊆ e.target :=
  (q.put_supp a).trans q.supp

lemma put_compact (a) : (q.put a).Compactly :=
  .of_subset q.compact (q.put_supp _)

lemma ev_put (hz : z ∈ e.source) (a) :
    (q.put a).ev e z = q.p.ev e z * a.ev id z := by
  have he : e.symm ∘ e =ᶠ[𝓝 z] id := e.eventually_left_inverse hz
  rw [a.ev_congr (plot_id z) he.symm]
  exact q.ev_putAux _ (e.plot hz)

private lemma patch_ext {a b : Form X} (ha : a.supp ⊆ e.target) (hb : b.supp ⊆ e.target)
    (h : ∀ z ∈ e.source, a.ev e z = b.ev e z) : a = b := by
  refine eq_of_agree fun x => ?_
  by_cases hx : x ∈ e.target
  · exact (agree_patch hx).mpr (h _ (e.map_target hx))
  · exact (off_supp fun hx' => hx (ha hx')).trans (off_supp fun hx' => hx (hb hx')).symm

lemma d_put (h : q.Scalar) (a) : d (q.put a) = (q.D h).put a + q.put (d a) := by
  refine patch_ext ((supp_d _).trans (q.put_region _))
    ((supp_add ..).trans (union_subset ((q.D h).put_region _) (q.put_region _))) fun z hz => ?_
  have he : (q.put a).ev e =ᶠ[𝓝 z] fun w => q.p.ev e w * a.ev id w := by
    filter_upwards [e.open_source.mem_nhds hz] with _ hw using q.ev_put hw a
  rw [ev_d _ (e.plot hz), Blade.δ_congr _ he,
    Blade.δ_mul _ (q.p.cd (e.plot hz)) (a.cd (plot_id z)),
    ← Form.ev_flip, flip_of_grade h, pow_zero, one_smul, ev_add,
    ev_put _ hz, ev_put _ hz, show (q.D h).p = d q.p from rfl,
    ev_d _ (plot_id z), ev_d _ (e.plot hz)]

private lemma exists_get (a) :
    ∃ b, e.Match b (q.p * a) ∧ b.Compactly ∧ b.supp ⊆ e.source :=
  e.transport (q.compact.mul_right _) ((supp_mul_left ..).trans q.supp)

private def getAux (a) := (q.exists_get a).choose

private lemma getAux_spec (a) :
    e.Match (q.getAux a) (q.p * a) ∧ (q.getAux a).Compactly ∧ (q.getAux a).supp ⊆ e.source :=
  (q.exists_get a).choose_spec

/-- Multiply, read in chart, extend. -/
@[no_expose] def get : Form X →ₗ[ℂ] Form (V n) where
  toFun := q.getAux
  map_add' a b := by
    have hm := (q.getAux_spec a).1.add (q.getAux_spec b).1
    rw [← mul_add] at hm
    exact (q.getAux_spec _).1.unique hm (q.getAux_spec _).2.2
      ((supp_add ..).trans (union_subset (q.getAux_spec _).2.2 (q.getAux_spec _).2.2))
  map_smul' r a := by
    have hm := (q.getAux_spec a).1.smul r
    rw [← mul_smul_comm] at hm
    exact (q.getAux_spec _).1.unique hm (q.getAux_spec _).2.2
      ((supp_smul ..).trans (q.getAux_spec _).2.2)

lemma get_match (a) : e.Match (q.get a) (q.p*a) := (q.getAux_spec a).1

lemma get_compact (a) : (q.get a).Compactly := (q.getAux_spec a).2.1

lemma get_region (a) : (q.get a).supp ⊆ e.source := (q.getAux_spec a).2.2

lemma ev_get (hz : z ∈ e.source) (a) :
    (q.get a).ev id z = q.p.ev e z * a.ev e z := by
  rw [Window.match_patch.mp (q.get_match a) _ hz, ev_mul]

lemma get_zero (hz : z ∉ e.source) (a) : (q.get a).ev id z = 0 :=
  ev_zero_off (plot_id z) fun h => hz (q.get_region a h)

lemma get_uniform : ∃ K, IsCompact K ∧ ∀ a, (q.get a).supp ⊆ K := by
  refine ⟨e.symm '' q.p.supp, IsCompact.image_of_continuousOn q.compact
    (e.symm.continuousOn.mono q.supp), fun a x hx => ?_⟩
  have hz := q.get_region a hx
  exact ⟨e x, supp_mul_left _ _ ((q.get_match a).mem_supp hz hx), e.left_inv hz⟩

variable (r : Tile e)

lemma put_get (a) : q.put (r.get a) = (q.p * r.p) * a :=
  patch_ext (q.put_region _)
    ((supp_mul_left ..).trans ((supp_mul_left ..).trans q.supp)) fun _ hz => by
      rw [ev_put _ hz, ev_get _ hz, ev_mul, ev_mul, mul_assoc]

lemma get_mul {b} (h : q.p * b = r.p) (a) : q.get (b * a) = r.get a := by
  refine (q.get_match _).unique ?_ (q.get_region _) (r.get_region _)
  rw [← mul_assoc, h]
  exact r.get_match _

lemma mul_put {b} (h : b * q.p = r.p) (a) : b * q.put a = r.put a :=
  patch_ext ((supp_mul_right ..).trans (q.put_region _)) (r.put_region _) fun _ hz => by
    rw [ev_put r hz, ev_mul, ev_put q hz, ← mul_assoc, ← ev_mul, h]

lemma larger [Nice X] : ∃ r : Tile e, r.Scalar ∧ r.p * q.p = q.p ∧ q.p * r.p = q.p := by
  obtain ⟨f,hf,hc,hs,-,h⟩ := compact_cut q.compact e.open_target q.supp
  have h0 := cR_mem_grade hf
  have he := cR_left q.p hf h
  have hm : cR hf * q.p = q.p * cR hf := c_comm _ _
  exact ⟨⟨cR hf,compactly_cR hf hc,by rwa [supp_cR],by rw [cc_cR, rev_zero h0]⟩,
    h0,he,hm.symm.trans he⟩

lemma adjoint [Nice X] [PureDim X n] [MeasurableSpace X] [BorelSpace X]
    (a : Form X) (b : Form (V n)) :
    total n (rev (cc (q.get a)) * b) = total n (rev (cc a) * q.put b) := by
  refine total_match (e := e) (Window.match_patch.mpr fun z hz => ?_)
    ((supp_mul_left ..).trans ((supp_paint ..).trans ((supp_cc _).trans (q.get_region a))))
    ((supp_mul_right ..).trans (q.put_region _))
  rw [ev_mul, ev_mul, ev_rev, ev_cc, ev_get _ hz, map_mul, Blade.rev_mul,
    ev_put _ hz, mul_assoc, ← ev_cc q.p, ← ev_rev, q.sym, ev_rev, ev_cc]

end Tile
end KData
end OAI.AlgebraicGeometry.Langlands.Betti

/-!
Localization of the joint minimal graph.
-/

namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace KData
open Form Filter Topology _root_.MeasureTheory
open scoped ComplexConjugate

variable {X : Type} [TopologicalSpace X] [PlotSpace X] {n : ℕ} [PureDim X n]
  [Nice X] [MeasurableSpace X] [BorelSpace X] (s : KData X n)

open Free
variable {e : Patch X n} (q : Tile e) {a : Form X} {b : Form (V n)}

omit [MeasurableSpace X] [BorelSpace X] in
lemma sandbox {A : Module.End ℂ (Form X)} (hA : s.Fiber A) :
    Localized (q.get.comp (A.comp q.put)) where
  zero b z h := by
    change (q.get (A (q.put b))).ev id z = 0
    by_cases hz : z ∈ e.source
    · have he : Agree (A (q.put b)) 0 (e z) := by
        apply hA.zero
        rw [agree_patch' hz, q.ev_put hz, h, mul_zero, ev_zero]
      rw [agree_patch' hz, ev_zero] at he
      rw [q.ev_get hz, he, mul_zero]
    · exact q.get_zero hz _
  compact := by
    obtain ⟨K,hK,h⟩ := q.get_uniform
    exact ⟨K,hK,fun _ => h _⟩

lemma inner_tile (ha : s.Sq a) (hb : std.Sq b) :
    inner ℂ (std.j (std.inc (q.get a))) (std.inc b) =
      inner ℂ (s.j (s.inc a)) (s.inc (q.put b)) := by
  rw [std.mukai (std.test (q.get_compact a)) hb, s.mukai ha (s.test (q.put_compact _))]
  exact q.adjoint a b

private lemma inner_self_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : ‖inner ℂ x x‖ = ‖x‖ ^ 2 := by
  simp [inner_self_eq_norm_sq_to_K]

lemma put_bound :
    ∃ B : ℝ, ∀ b, std.Sq b → ‖s.inc (q.put b)‖ ≤ B * ‖std.inc b‖ := by
  obtain ⟨C,hC,h⟩ := (s.sandbox q s.fiber_Ji).fiber
  refine ⟨Real.sqrt C, fun b hb => le_of_sq_le_sq ?_ (by positivity)⟩
  have hμ := s.inner_tile q (s.fiber_Ji.sq (s.test (q.put_compact b))) hb
  rw [← s.ji_inc (s.test (q.put_compact _)), s.j_ji] at hμ
  rw [mul_pow, Real.sq_sqrt hC, ← inner_self_norm, ← hμ,
    pow_two, ← mul_assoc]
  apply (norm_inner_le_norm ..).trans
  rw [std.norm_j]
  exact mul_le_mul_of_nonneg_right (std.norm_le hb hC (h b)) (norm_nonneg _)

lemma get_bound :
    ∃ B : ℝ, ∀ a, s.Sq a → ‖std.inc (q.get a)‖ ≤ B * ‖s.inc a‖ := by
  obtain ⟨B,h⟩ := s.put_bound q
  refine ⟨max B 0, fun a ha => ?_⟩
  rcases (norm_nonneg (std.inc (q.get a))).eq_or_lt with he|he
  · rw [← he]
    exact mul_nonneg (le_max_right ..) (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left B 0) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ he
  have hg := std.test (q.get_compact a)
  have hb := std.fiber_J.sq hg
  have hμ := s.inner_tile q ha hb
  rw [← std.j_inc hg, std.inner_j] at hμ
  rw [← pow_two, ← inner_self_norm, hμ]
  apply (norm_inner_le_norm ..).trans
  have h' := h _ hb
  rw [← std.j_inc hg, std.norm_j] at h'
  rw [s.norm_j, mul_comm B, mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (norm_nonneg _)

/-- Out of manifold, into flat chart. -/
def exportTo : s.H →L[ℂ] Space n :=
  s.lift std q.get

/-- Back into manifold. -/
def importFrom : Space n →L[ℂ] s.H :=
  std.lift s q.put

lemma export_inc (ha : s.Sq a) : s.exportTo q (s.inc a) = std.inc (q.get a) :=
  s.lift_inc std (s.get_bound q) ha

lemma import_inc (hb : std.Sq b) : s.importFrom q (std.inc b) = s.inc (q.put b) :=
  std.lift_inc s (s.put_bound q) hb

lemma mukai_export (u : s.H) (hb : b.Compactly) :
    inner ℂ (std.j (s.exportTo q u)) (std.inc b) = inner ℂ (s.j u) (s.inc (q.put b)) :=
  s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => by
    rw [s.export_inc q ha, s.inner_tile q ha (std.test hb)]

lemma weak_export (hq : q.Scalar) {u v} (h : s.Weak u v) :
    std.Weak (s.exportTo q u) (s.exportTo (q.D hq) u + s.exportTo q v) := by
  intro b hb
  rw [map_add, inner_add_left, s.mukai_export _ _ hb, s.mukai_export _ _ hb,
    s.mukai_export _ _ hb.d, h _ (q.put_compact b), q.d_put hq, map_add, inner_add_right]
  abel

/-- J on the patch, read with cutoff. -/
def patchJ : Module.End ℂ (Form (V n)) := q.get.comp (s.J.comp q.put)

omit [MeasurableSpace X] [BorelSpace X] in
lemma localized_J : Localized (s.patchJ q) :=
  s.sandbox q s.fiber_J

variable (r : Tile e)

lemma export_j (hq : q.Scalar) (h : r.p * q.p = q.p) (u) :
    s.exportTo q (s.j u) = std.lift std (s.patchJ r) (s.exportTo q u) := by
  refine s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => ?_
  rw [s.j_inc ha, s.export_inc _ (s.fiber_J.sq ha), s.export_inc _ ha,
    (s.localized_J r).fiber.inc (std.test (q.get_compact a))]
  change _ = std.inc (r.get (s.J (r.put (q.get a))))
  rw [Tile.put_get, h, s.J_mul_zero hq, r.get_mul q h]

omit [Nice X] [MeasurableSpace X] [BorelSpace X] in
lemma put_patchJ (hq : q.Scalar) (h : q.p * r.p = q.p) (b) :
    s.J (q.put b) = q.put (s.patchJ r b) := by
  change _ = q.put (r.get (s.J (r.put b)))
  rw [Tile.put_get, h, ← s.J_mul_zero hq, r.mul_put q h]

lemma import_min (hq : q.Scalar) (hr : q.p * r.p = q.p)
    {u v w} (h : std.Min (s.patchJ r) u v w) :
    s.Min s.J (s.importFrom q u)
      (s.importFrom (q.D hq) u + s.importFrom q v)
      (s.importFrom (q.D hq) (std.lift std (s.patchJ r) u) + s.importFrom q w) := by
  refine h.induction ?_ fun b hb => ?_
  · apply s.closed_min <;> fun_prop
  have hf := (s.localized_J r).fiber
  have hb' := hf.compact hb
  have hm := s.min_test s.J (q.put_compact b)
  rw [s.put_patchJ q r hq hr, q.d_put hq, q.d_put hq, map_add, map_add] at hm
  rw [s.import_inc _ (std.test hb), s.import_inc _ (std.test hb), s.import_inc _ (std.test hb.d),
    hf.inc (std.test hb), s.import_inc _ (std.test hb'), s.import_inc _ (std.test hb'.d)]
  exact hm

lemma import_export (h : r.p * q.p = q.p) (u) :
    s.importFrom r (s.exportTo q u) = s.wedge q.p u :=
  s.induction u (isClosed_eq (by fun_prop) (by fun_prop)) fun a ha => by
    rw [s.export_inc _ ha, s.import_inc _ (std.test (q.get_compact a)), Tile.put_get, h,
      s.wedge_test q.compact ha]

lemma patch_domain (hq : q.Scalar) {u v w} (hv : s.Weak u v) (hw : s.Weak (s.j u) w) :
    s.wedge q.p u ∈ s.domain s.J := by
  obtain ⟨p,hp,hpq,-⟩ := q.larger
  obtain ⟨r,-,hrp,hpr⟩ := p.larger
  have hrq : r.p * q.p = q.p := by rw [← hpq, ← mul_assoc, hrp]
  have h := s.weak_export q hq hw
  rw [s.export_j q r hq hrq] at h
  have hm := (s.localized_J r).min (s.weak_export q hq hv) h
  rw [← s.import_export q p hpq]
  exact (s.import_min p r hp hpr hm).domain

/-- Joint graph approximation theorem. -/
theorem core (c : Cutoffs n s.Ω) {u v w} (hv : s.Weak u v) (hw : s.Weak (s.j u) w) :
    s.Min s.J u v w :=
  s.globalize c hv hw fun e p hc hs h h0 =>
    s.patch_domain (e := e) ⟨p,hc,hs,h⟩ h0 hv hw

end KData
end OAI.AlgebraicGeometry.Langlands.Betti
