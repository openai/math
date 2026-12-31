module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.Chamber

/-!
# Checking the hypotheses of the conormal estimates

For a solution of the modified wave law in either type of CE chamber.
At the vertex we also treat comparison with a second solution (fixed;
we only need its smoothness and tip compatibility). This gives a stronger
stability statement than comparison with the reference solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open Ultra CE Cartan Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

lemma top_order {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma comp_trace {n m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : V n → V m} {u v : V m → E} {x : V n} {k : ℕ}
    (hf : ContDiffAt ℝ ∞ F x) (hu : ContDiffAt ℝ ∞ u (F x))
    (hv : ContDiffAt ℝ ∞ v (F x))
    (h : ∀ l : List (Fin m), l.length ≤ k → pds l u (F x) = pds l v (F x)) :
    ∀ l : List (Fin n), l.length ≤ k → pds l (u ∘ F) x = pds l (v ∘ F) x := by
  have eq (i : ℕ) (hi : i ≤ k) :
      ftaylorSeries ℝ u (F x) i = ftaylorSeries ℝ v (F x) i := by
    ext w
    unfold ftaylorSeries
    rw [iteratedFDeriv_apply_eq_sum_pds (hu.of_le top_order),
        iteratedFDeriv_apply_eq_sum_pds (hv.of_le top_order)]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ • ·) (h _ (by simpa using hi))
  intro l hl
  have le : (l.length : ℕ∞ω) ≤ ∞ := top_order
  rw [pds_eq_iteratedFDeriv ((hu.comp x hf).of_le le),
      pds_eq_iteratedFDeriv ((hv.comp x hf).of_le le),
      iteratedFDeriv_comp hu hf le, iteratedFDeriv_comp hv hf le]
  congr 1
  unfold FormalMultilinearSeries.taylorComp
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  rw [eq _ (c.length_le.trans hl)]

namespace Buffer
open Ultra.Extensions

variable {r : Rig} (P : Buffer r)

def front (σ τ : Seed) (b : ℝ) (u v : WField) : Run :=
  ⟨0, b, u - v, fun z => P.g z (u z), σ.v - τ.v⟩

def back (σ : Seed) (b : ℝ) (u : WField) : Run :=
  ⟨-P.s, b - topTime, u ∘ r.YZ, chartMetric P u r.YZ, σ.trace r ∘ r.YZ⟩

section

variable {P} {σ τ : Seed} {b : ℝ} {u v : WField} {x : V 4}

lemma front_region :
    x ∈ (P.front σ τ b u v).region .vertex ↔ x ∈ cone ∧ 0 < x 0 ∧ x 0 ≤ b := by
  rw [Run.region, mem_inter_iff, mem_ofPred, Chamber.vertex_time]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.1.le, h.2.2⟩⟩

lemma back_region :
    x ∈ (P.back σ b u).region (.tail r.a) ↔ x ∈ P.sectorP ∧ r.YZ x 0 ≤ b := by
  rw [Run.region, mem_inter_iff, mem_ofPred, Chamber.tail_time, Rig.YZ_time, late,
    sub_eq_add_neg, add_comm, ← le_sub_iff_add_le]
  change (_ ∧ -P.s ≤ _ ∧ _) ↔ _
  rw [neg_le_neg_iff, ← and_assoc]; rfl

lemma edge_scri (hx : x 0 < topTime) : Chamber.vertex.edge x = 0 ↔ x ∈ scri := by
  rw [Chamber.edge, Chamber.sign, one_mul, sub_eq_zero]
  exact ⟨fun he => ⟨he.symm, hx⟩, fun h => h.1.symm⟩

variable (P)
include P

lemma edge_scriY (hx : x ∈ r.buffer) : (Chamber.tail r.a).edge x = 0 ↔ r.YZ x ∈ scri := by
  rw [P.rig.scri_YZ _ hx, Chamber.edge, Chamber.sign, neg_one_mul, sub_eq_zero, eq_comm]

lemma edge_Y (hx : x ∈ r.buffer) : Chamber.vertex.edge (r.YZ x) = 0 ↔ (Chamber.tail r.a).edge x = 0 := by
  rw [edge_scri (P.rig.time_lt _ (P.rig.maps_YZ hx)), P.edge_scriY hx]

lemma seam_data : Seam r.a P.seam (-P.s) r.YZ := by
  have mem {y} (hy : y ∈ (Chamber.tail r.a).slice (-P.s)) : y ∈ P.sectorP :=
    ⟨hy.1, le_of_eq (neg_injective ((Chamber.tail_time ..).symm.trans hy.2))⟩
  have ht y : Chamber.vertex.time (r.YZ y) = (Chamber.tail r.a).time y - -P.s + P.seam := by
    rw [Chamber.vertex_time, Chamber.tail_time, seam, Rig.YZ_time, late]; ring
  refine ⟨P.rig.inj_YZ.mono (fun _ hy => P.sector_buffer (mem hy)), ?_, ?_⟩
  · intro y hy
    have h := ht y
    rw [hy.2, sub_self, zero_add] at h
    refine ⟨⟨(P.sector_props (mem hy)).2, ?_⟩, h⟩
    rw [← Chamber.vertex_time (r.YZ y), h]; exact P.seam_mem.1
  · intro y hy
    filter_upwards [r.isOpen_buffer.mem_nhds (P.sector_buffer (mem hy))] with x hx
    exact ⟨P.rig.cd_YZ _ hx, P.rig.det_YZ _ hx, ht _, P.edge_Y hx⟩

end

section

lemma symm_g (z u) : (P.g z u).IsSymm := flatten_symm (isSymm_metric _) _

lemma back_k {y} (hy : y ∈ P.sectorP) (σ b u) : (P.back σ b u).g y ∈ P.k := by
  change pull (P.g _ _) _ ∈ _
  rw [← P.gY_pull hy]
  exact P.slanted_active hy _ _

lemma sector_lt {y} (hy : y ∈ P.sectorP) : r.YZ y 0 < topTime :=
  P.rig.time_lt _ (P.sector_props hy).1

def inside (b : ℝ) : Set (V 4) := {x | x ∈ cone ∧ x 0 ≤ b ∧ x 0 < topTime}

lemma inside_sector {b x} (hx : x ∈ P.sectorP) (ht : r.YZ x 0 ≤ b) :
    r.YZ x ∈ inside b :=
  ⟨(P.sector_props hx).2, ht, P.sector_lt hx⟩

include P in
lemma inside_scri {b x} (hx : x ∈ scri) (ht : x 0 ≤ b) : x ∈ inside b :=
  ⟨P.rig.upper (P.rig.lower hx), ht, hx.2⟩

variable {P} {σ τ : Seed} {b : ℝ} {u v : WField} {x : V 4}

lemma inside_front (hb : b < topTime) (hx : x ∈ (P.front σ τ b u v).region .vertex) :
    x ∈ inside b :=
  let ⟨h, _, ht⟩ := front_region.mp hx
  ⟨h, ht, ht.trans_lt hb⟩

lemma inside_back (hx : x ∈ (P.back σ b u).region (.tail r.a)) :
    r.YZ x ∈ inside b :=
  let ⟨h, ht⟩ := back_region.mp hx
  P.inside_sector h ht

variable [Profile]

/-- A prepared solution through `b` or up to spatial infinity. -/
structure Reached (P : Buffer r) (σ : Seed) (b : ℝ) (u : WField) : Prop where
  spec : σ.Spec r
  good : (P.wave σ).Good
  short {t} : t ≤ b → t < topTime → P.Short σ t u

lemma base_reached [ProfileAPI] [RefAPI] (P : Buffer r) (b) :
    P.Reached (baseSeed r) b 0 :=
  ⟨base_spec P.rig, base_good P, fun _ _ => base_short ..⟩

namespace Reached
open SmoothBranching.Extensions

variable (h : P.Reached σ b u)
include h

lemma mono {t} (ht : t ≤ b) : P.Reached σ t u :=
  ⟨h.spec, h.good, fun ha => h.short (ha.trans ht)⟩

lemma sm (hx : x ∈ inside b) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y :=
  (h.short hx.2.1 hx.2.2).sm x hx.1 le_rfl

lemma cd (hx : x ∈ inside b) : ContDiffAt ℝ ∞ u x :=
  (h.sm hx).self_of_nhds

lemma eqn (hx : x ∈ inside b) : (P.wave σ).residual u x = 0 :=
  (h.short hx.2.1 hx.2.2).eqn x hx.1 le_rfl []

lemma trace (hx : x ∈ scri) (ht : x 0 ≤ b) (l) :
    pds l u x = pds l (σ.w - r.w0) x :=
  (h.short ht hx.2).trace x hx le_rfl l

lemma null (hx : x ∈ scri) (ht : x 0 ≤ b) :
    bil (P.g x (u x))⁻¹ (eta 4 *ᵥ x) (eta 4 *ᵥ x) = 0 := by
  rw [show u x = _ from h.trace hx ht []]
  exact h.good.null x hx

lemma tip (ht : 0 ≤ b) : u 0 = 0 :=
  (h.trace scri_tip ht []).trans (tip_val h.spec)

variable [RefAPI]

lemma cd_metric (hx : x ∈ inside b) : ContDiffAt ℝ ∞ (fun z => P.g z (u z)) x :=
  (P.cd_g (z := x) hx.2.2 (u x)).comp
    (g := fun p : V 4 × WVal => P.g p.1 p.2) x (contDiffAt_id.prodMk (h.cd hx))

lemma trace' (hx : x ∈ scri) (ht : x 0 ≤ b) (l) :
    pds l u x = pds l σ.w x - pds l r.w0 x :=
  (h.trace hx ht l).trans (pds_sub ((h.spec.germ x hx).self_of_nhds.cdW.of_le top_order)
    ((RefAPI.fields P.rig x (P.rig.sub (P.rig.lower hx))).1.cdW.of_le top_order))

lemma trace_pair (k : P.Reached τ b v) (hx : x ∈ scri) (ht : x 0 ≤ b) :
    ContDiffAt ℝ ∞ (σ.v - τ.v) x ∧ ∀ l : List (Fin 4), l.length ≤ 2 →
      pds l (u - v) x = pds l (σ.v - τ.v) x := by
  have dh := (h.spec.cd x hx).self_of_nhds
  have dk := (k.spec.cd x hx).self_of_nhds
  have hm := P.inside_scri hx ht
  refine ⟨dh.sub dk, fun l hl => ?_⟩
  rw [pds_sub ((h.cd hm).of_le top_order) ((k.cd hm).of_le top_order),
    pds_sub (dh.of_le top_order) (dk.of_le top_order), h.trace' hx ht, k.trace' hx ht,
    sub_sub_sub_cancel_right, h.spec.trace x hx l hl, k.spec.trace x hx l hl]

lemma front_good (k : P.Reached τ b v) (hb : b < topTime) :
    (P.front σ τ b u v).Good .vertex := by
  constructor
  · intro x hx
    have m := inside_front hb hx
    exact ⟨(h.cd m).sub (k.cd m), h.cd_metric m⟩
  · exact fun x => P.symm_g _ _
  · exact fun x hx => ⟨P.sliced (inside_front hb hx).2.2 _, trivial⟩
  · intro x hx he
    have m := inside_front hb hx
    exact h.null ((edge_scri m.2.2).mp he) m.2.1
  · intro x hx he
    have m := inside_front hb hx
    exact h.trace_pair k ((edge_scri m.2.2).mp he) m.2.1

lemma vertex (k : P.Reached τ b v) (hb : 0 ≤ b) :
    (P.front σ τ b u v).Vertex := by
  have m := P.inside_scri scri_tip hb
  refine ⟨(h.cd m).sub (k.cd m), h.cd_metric m, P.sliced m.2.2 _, fun l i hi => ?_⟩
  change pds l (u - v) 0 i = _
  rw [pds_sub ((h.cd m).of_le top_order) ((k.cd m).of_le top_order), h.trace scri_tip hb,
    k.trace scri_tip hb, Pi.sub_apply, h.spec.tip l i hi, k.spec.tip l i hi, sub_zero]

lemma back_good [ProfileAPI] : (P.back σ b u).Good (.tail r.a) := by
  constructor
  · intro y hy
    have hf := P.rig.cd_YZ _ (P.sector_buffer (back_region.mp hy).1)
    have m := inside_back hy
    exact ⟨(h.cd m).comp y hf, ((h.cd_metric m).comp y hf).pull (hf.jacmat (by simp))⟩
  · exact fun y => (P.symm_g _ _).pull _
  · exact fun y hy => P.slanted.2 _ (P.back_k (back_region.mp hy).1 σ b u)
  · intro y hy he
    obtain ⟨hm, ht⟩ := back_region.mp hy
    have buf := P.sector_buffer hm
    have hz := (P.edge_scriY buf).mp he
    exact Chamber.pull_null (rad_pos_iff.mp hm.1.1) he
      ((P.rig.cd_YZ _ buf).differentiableAt (by simp)) (P.rig.det_YZ _ buf)
      (rad_pos_iff.mp (hz.1.symm ▸ P.seam_mem.1.trans_le (P.sector_time hm)))
      ((r.isOpen_buffer.eventually_mem buf).mono fun _ hx => (P.edge_Y hx).mpr)
      (h.null hz ht)
  · intro y hy he
    obtain ⟨hm, ht⟩ := back_region.mp hy
    have hf := P.rig.cd_YZ _ (P.sector_buffer hm)
    obtain ⟨dh, eq⟩ := h.trace_pair (P.base_reached b)
      ((P.edge_scriY (P.sector_buffer hm)).mp he) ht
    simp only [sub_zero] at eq
    exact ⟨dh.comp y hf, comp_trace (F := r.YZ) hf (h.cd (inside_back hy)) dh eq⟩

end Reached

end

/-!
## Re-centering the conormal model

For comparison at a standard solution we need to re-center the
conormal equation there, with an extra term (change of principal
coefficient times Hessian of that solution). Also, to avoid smallness
issues on noncompact neighborhoods of solution space, we don't assume
the cutoff in the state has vanished. Instead keep it explicitly in
the model; this makes the model valid independently of the size
of the state.
-/
set_option synthInstance.maxSize 512

abbrev Offset := HJet × WJet × Hess

/-- Known background slots (common parameters + standard forcing
gauge and solution through second jets). -/
abbrev Axle := SlotBase × Offset

def shiftB (a : ℝ) (e : Axle) (u : WVal) :=
  high P a e.1 (e.2.2.1.1 + u)

section

variable [Profile]

/-- Equation RHS less contraction against the known Hessian;
vanishes for zero deviation at actual solution jets. Thus it can
also be replaced by the centered version `shiftS`; see `wheel_S`. -/
def slope (a : ℝ) (e : Axle) (k : HJet) (u : WJet) :=
  force P a e.1 (e.2.1 + k) (e.2.2.1 + u) -
    contract (high P a e.1 (e.2.2.1 + u).1) e.2.2.2

def shiftS (a : ℝ) (e : Axle) (k : HJet) (u : WJet) :=
  slope P a e k u - slope P a e 0 0

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {a : E → ℝ} {z : E → Axle} (ha : ContDiffAt ℝ ∞ a x) (hz : ContDiffAt ℝ ∞ z x)
    (hs : Healthy P (z x).1)
include ha hz hs

omit [Profile] in
lemma cd_shiftB {u : E → WVal} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => shiftB P (a y) (z y) (u y)) x :=
  have w := hz.snd.snd.fst.fst.add hu
  cd_principal hz.fst.fst hz.fst.snd (P.cd_gain ha w) w ((hs.2 _ _).flatten _).det_ne

variable [ProfileAPI] {k : E → HJet} {u : E → WJet}

lemma cd_slope (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => slope P (a y) (z y) (k y) (u y)) x :=
  have w := hz.snd.snd.fst.add hu
  (cd_source hz.fst.fst hz.fst.snd (P.cd_gain ha w.fst) (hz.snd.fst.add hk) w hs.1
    ⟨hs.1.1, (hs.2 _ _).det_ne⟩).sub (cd_contract (P.cd_shiftB ha hz hs hu.fst) hz.snd.snd.snd)

lemma cd_shiftS (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun y => shiftS P (a y) (z y) (k y) (u y)) x :=
  (P.cd_slope ha hz hs hk hu).sub (P.cd_slope ha hz hs contDiffAt_const contDiffAt_const)

end

variable [ProfileAPI]

/-- CE model for deviations. -/
def model (e : Axle) (hs : Healthy P e.1) : CE.Model Axle HJet where
  b0 := e
  B := shiftB P
  S := shiftS P
  smoothB _ := P.cd_shiftB contDiffAt_fst contDiffAt_snd.fst (by exact hs) contDiffAt_snd.snd
  smoothS _ := P.cd_shiftS contDiffAt_fst contDiffAt_snd.fst (by exact hs)
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd
  rest _ e := by rw [shiftS, sub_self]

end

lemma contract_zero (g : Mat 4 4) : contract g 0 = 0 := by simp [contract]

lemma shift_zero [Profile] (a : ℝ) (c : SlotBase) :
    shiftS P a (c, 0) 0 = force P a c 0 := by
  funext u
  change shiftS P a (c, 0, 0, 0) 0 u = _
  simp only [shiftS, zero_add, slope, contract_zero, sub_zero, force, source_zero]

lemma model_flat [Profile] [ProfileAPI] [RefAPI] (q : ℝ) (hs) :
    (model P (flatSlot r q, 0) hs).Flat := by
  refine ⟨fun a => ?_, fun a i v hv => ?_⟩
  · change high P a (flatSlot r q) (0 + 0) = _
    rw [zero_add, high_flat]
  · change fderiv ℝ (shiftS P a (flatSlot r q, 0) 0) _ _ _ = _
    rw [shift_zero]
    exact force_flat P q a i v hv

/-! ## Subtracting equations -/

lemma first_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : V 4 → E}
    {x} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    firstJet (u - v) x = firstJet u x - firstJet v x :=
  Prod.ext rfl (funext fun _ => pd_sub (hu.differentiableAt (by decide))
    (hv.differentiableAt (by decide)))

lemma zoom_sub (d : ℝ) (u v : WField) :
    zoomW d (u - v) = zoomW d u - zoomW d v :=
  funext fun _ => (lin_scaleW _).map_sub _ _

def hess (u : WField) (x : V 4) : Hess :=
  fun i j => pd i (pd j u) x

def wheel (c : SlotBase) (l : HJet) (v : WField) (x : V 4) : Axle :=
  (c, l, firstJet v x, hess v x)

lemma wheel_B (a : ℝ) (c : SlotBase) (l : HJet) (u v : WField) (x : V 4) :
    high P a c (u x) = shiftB P a (wheel c l v x) ((u - v) x) :=
  congrArg _ (add_sub_cancel (v x) (u x)).symm

lemma wave_sub (g : Mat 4 4) {u v : WField} {x}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    wavePrincipal g (u - v) x = wavePrincipal g u x - wavePrincipal g v x :=
  wavePrincipal_sub g (hu.of_le (by decide)) (hv.of_le (by decide))

lemma wheel_S [Profile] {a : ℝ} {c : SlotBase} {k l : HJet} {u v : WField} {x}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (he : wavePrincipal (high P a c (u x)) u x = force P a c k (firstJet u x))
    (hf : wavePrincipal (high P a c (v x)) v x = force P a c l (firstJet v x)) :
    wavePrincipal (high P a c (u x)) (u - v) x =
      shiftS P a (wheel c l v x) (k - l) (firstJet (u - v) x) := by
  rw [wave_sub _ hu hv, he, first_sub hu hv]
  simp only [wheel, shiftS, add_sub_cancel, slope, add_zero, ← hf]
  rw [show wavePrincipal (high P a c (v x)) v x =
      contract (high P a c (firstJet v x).1) (hess v x) by rfl, sub_self, sub_zero]
  rfl

/-! ## Scaled equations for solutions -/

variable {P}

section

variable [Profile] {σ τ : Seed} {b : ℝ} {u v : WField} {d : ℝ} {F : V 4 → V 4} {y : V 4}
    (h : P.Reached σ b u)
include h

lemma Reached.cd_zoom (hf : ChartAt F (d • y)) (hy : F (d • y) ∈ inside b) :
    ContDiffAt ℝ ∞ (zoomW d (u ∘ F)) y :=
  cd_scaleW contDiffAt_const (Reduction.cd_zoom ((h.cd hy).comp _ hf.cd))

lemma Reached.off (hp : P.ψ (d • y) = 0) (hy : d • y ∈ inside b) :
    wavePrincipal (eta 4) (zoomW d u) y = 0 := by
  have eq : wavePrincipal (P.g _ _)⁻¹ u (d • y) = P.rhs σ _ _ := sub_eq_zero.mp (h.eqn hy)
  rw [P.g_off hp, inv_eta, P.rhs_off hp] at eq
  rw [Sys.wave_zoomW (h.cd hy), eq, (lin_scaleW _).map_zero, smul_zero]

variable [RefAPI]

lemma gamma_diff (k : P.Reached τ b v) (hf : ChartAt F (d • y)) (hy : F (d • y) ∈ r.S) :
    firstJet (zoomH d ((σ.h - τ.h) ∘ F)) y = σ.gamma r d F y - τ.gamma r d F y := by
  have dx {σ : Seed} (hs : σ.Spec r) : ContDiffAt ℝ ∞ (zoomH d (σ.k r ∘ F)) y :=
    cd_scaleH contDiffAt_const (Reduction.cd_zoom ((P.ck hs hy).comp _ hf.cd))
  have he : zoomH d ((σ.h - τ.h) ∘ F) =
      zoomH d (σ.k r ∘ F) - zoomH d (τ.k r ∘ F) := by
    funext x
    simp only [Seed.k, Pi.sub_apply, zoomH, zoom, ← (lin_scaleH _).map_sub, Function.comp_apply,
      sub_sub_sub_cancel_right]
  rw [he, first_sub (dx h.spec) (dx k.spec)]
  rfl

/-- The exact scaled equation (coordinate change is allowed where the metric
flattening and RHS cutoff are inactive). The gain, including state cutoff,
may be arbitrary; it is frozen at the point. -/
lemma Reached.eq_scaled [ProfileAPI] [ReducedAPI] (hd : 0 < d)
    (hc : F = id ∨ P.ψ (F (d • y)) = 1)
    (hf : ChartAt F (d • y)) (hm : F (d • y) ∈ P.regionP) (hy : F (d • y) ∈ inside b) :
    let v := zoomW d (u ∘ F)
    wavePrincipal (high P (P.alpha d F y) (P.beta d F y) (v y)) v y =
      force P (P.alpha d F y) (P.beta d F y) (σ.gamma r d F y) (firstJet v y) := by
  let s := σ.sys r u
  let ψ := P.ψ (F (d • y))
  let a := P.amp (F (d • y)) (u (F (d • y)))
  have ea : P.gain (P.alpha d F y) (zoomW d (u ∘ F) y) = a := P.gain_scale ..
  simp only [high, force, firstJet, ea]
  have hg := P.sys_good h.spec hm (h.cd hy)
  have e : (s.chart F).op ψ a (d • y) = s.op ψ a (F (d • y)) := by
    rcases hc with rfl | hc
    · rw [Sys.chart_id]; rfl
    · rw [show ψ = 1 from hc]
      exact Sys.op_chart hg hf
  have hz : s.op ψ a (F (d • y)) = 0 := h.eqn hy
  apply sub_eq_zero.mp
  change ((s.chart F).scaled d).op ψ a y = 0
  rw [Sys.op_scaled (hg.chart hf) hd, e, hz, (lin_scaleW _).map_zero, smul_zero]

end

/-! ## Active model

Models for either chamber. In addition to estimates on gauge
differences, we need control of the second solution itself (the
offset jets). In the tail we use this just when the second
solution is the reference (zero perturbation). In the vertex chamber
we may use any standard second solution.
-/

def offset (r : Rig) (τ : Seed) (v : WField) (d : ℝ) (F : V 4 → V 4) (x : V 4) : Offset :=
  (τ.gamma r d F x, firstJet (zoomW d (v ∘ F)) x, hess (zoomW d (v ∘ F)) x)

def Anchored (r : Rig) (τ : Seed) (v : WField) (d : Hy ℝ) (F : V 4 → V 4) (x : Hy (V 4)) :
    Prop :=
  ∃ o, Peg (d ^ (0.8:ℝ)) (offset r τ v d F) x o ∧ (d ≺ 1 → o = 0)

lemma zoom_diff (d : ℝ) (F : V 4 → V 4) (u v : WField) :
    zoomW d ((u - v) ∘ F) = zoomW d (u ∘ F) - zoomW d (v ∘ F) := zoom_sub ..

variable {ε d b : Hy ℝ} {σ : Hy Seed} {τ : Seed} {u : Hy WField} {v : WField}
    {x : Hy (V 4)}

lemma active_fit [Profile] [ProfileAPI] [RefAPI] [ReducedAPI] [SampleAPI]
    {q F} {s : Hy (Set (V 4))}
    (l : Ev (P.Reached σ b u)) (k : Ev (P.Reached τ b v))
    (hx : Ready P q d F x)
    (hin : Ev (MapsTo (fun y => F (d • y)) s (inside b)))
    (hc : Ev (∀ᶠ y in 𝓝 x, F = id ∨ P.ψ (F (d • y)) = 1))
    (g : AllJetAt .base (ε * d ^ q) (zoomH d ((σ.h - τ.h) ∘ F)) x)
    (a : Anchored r τ v d F x) :
    HasModel s (zoomW d ((u - v) ∘ F)) (zoom d (chartMetric P u F)) x d (ε * d ^ q) := by
  obtain ⟨c, hs, pb, eb⟩ := hx.beta
  obtain ⟨o, po, eo⟩ := a
  have pe := pb.prodMk po
  simp only [zoom_diff]
  refine .mk (model P (c, o) hs) ⟨?_, P.alpha d F,
    fun y => (P.beta d F y, offset r τ v d F y),
    firstJet (zoomH d ((σ.h - τ.h) ∘ F)), pe.near, hx.knob, pe.delta,
    g.prodMk (AllJetAt.pi fun i => g.pd i), ?_⟩
  · intro hd
    obtain rfl := eb hd
    obtain rfl := eo hd
    exact model_flat ..
  filter_upwards [l, k, hx.probe.pos, hx.region, hx.probe.local_chart P.rig, hin, hc]
    with _ l k hd hr hf hin hc
  have cd : ContinuousAt (fun y => d • y) x := by fun_prop
  have cf : ContinuousAt (fun y => F (d • y)) x := hf.cd.continuousAt.comp cd
  filter_upwards [hc, cd.eventually hf.eventually_nhds,
    cf.eventually ((open_region P.rig _ _).eventually_mem hr)] with y hc hf hr
  rw [scaled_metric P u hc, gamma_diff l k hf hr.1.1]
  refine ⟨wheel_B .., fun hy => ?_⟩
  exact wheel_S P (l.cd_zoom hf (hin hy)) (k.cd_zoom hf (hin hy))
    (l.eq_scaled hd hc hf hr (hin hy)) (k.eq_scaled hd hc hf hr (hin hy))

lemma offset_zero (r : Rig) (d F) : offset r (baseSeed r) 0 d F = 0 := by
  have ew : zoomW d ((0 : WField) ∘ F) = 0 := funext fun _ => (lin_scaleW _).map_zero
  have eh : zoomH d ((0 : HField) ∘ F) = 0 := funext fun _ => (lin_scaleH _).map_zero
  funext x
  have ez : hess 0 x = 0 := by
    funext i j
    simp [hess, show pd j (0 : WField) = 0 from funext fun _ => pd_zero, pd_zero]
  rw [offset, Seed.gamma, k_base, eh, ew, firstJet_zero, firstJet_zero, ez]; rfl

lemma base_anchor (r : Rig) (d F x) : Anchored r (baseSeed r) 0 d F x := by
  refine ⟨0, ?_, fun _ => rfl⟩
  simp only [offset_zero]
  exact Peg.const ..

variable {z : V 4} {t : ℝ}

lemma peg_gamma {σ : WP.Seed} (h : Early d x z)
    (hk : ContDiffAt ℝ ∞ (σ.k r) z) :
    ∃ k, Peg (d ^ (0.8:ℝ)) (σ.gamma r d id) x k ∧ (d ≺ 1 → k = 0) := by
  obtain ⟨a, ha, e⟩ := h.peg_dil
  have g := ha.smooth (cd_scaleH contDiffAt_fst (hk.comp (a, z) contDiffAt_snd))
  obtain ⟨_, dg, ed⟩ := g.next
  refine ⟨_, g.prodMk dg, fun hd => ?_⟩
  change (scaleH a _, _) = _
  rw [ed (Probe.tiny_rate hd), e hd]
  refine Prod.ext (funext fun i => ?_) rfl
  simp [scaleH]

lemma Reached.anchor [Profile] [RefAPI] (k : P.Reached τ t v) (ht : 0 ≤ t)
    (h : Early d x z) (hz : z ∈ r.S) (m : z ∈ inside t) :
    Anchored r τ v d id x := by
  obtain ⟨_, pk, ek⟩ := peg_gamma h (P.ck k.spec hz)
  obtain ⟨a, ha, -⟩ := h.peg_dil
  have g : Peg (d ^ (0.8:ℝ)) (zoomW d v) x (scaleW a (v z)) :=
    ha.smooth (cd_scaleW contDiffAt_fst ((k.cd m).comp (a, z) contDiffAt_snd))
  obtain ⟨_, p₁, e₁⟩ := g.next
  obtain ⟨_, p₂, e₂⟩ := g.second
  refine ⟨_, pk.prodMk ((g.prodMk p₁).prodMk p₂), fun hd => ?_⟩
  rw [ek hd, e₁ (Probe.tiny_rate hd), e₂ (Probe.tiny_rate hd), h.tip hd, k.tip ht,
    (lin_scaleW _).map_zero]; rfl

/-! ## Trivial model -/

def trivialModel : Model ℝ ℝ where
  b0 := 0
  B _ _ _ := eta 4
  S _ _ _ _ := 0
  smoothB _ := contDiffAt_const
  smoothS _ := contDiffAt_const
  rest _ _ := rfl

lemma trivial_flat : trivialModel.Flat := by
  refine ⟨fun _ => rfl, fun a i v _ => ?_⟩
  change fderiv ℝ (fun _ => (0 : WVal)) 0 v i = _
  rw [fderiv_fun_const]; rfl

lemma trivial_fit [Profile] {f : Hy ℝ} {s : Hy (Set (V 4))}
    (l : Ev (P.Reached σ b u)) (k : Ev (P.Reached τ b v))
    (hin : Ev (MapsTo (fun y => d • y) s (inside b)))
    (hoff : Ev (∀ᶠ z in 𝓝 (d • x), P.ψ z = 0)) :
    HasModel s (zoomW d (u - v)) (zoom d (chartMetric P u id)) x d f := by
  simp only [zoom_sub]
  refine .mk trivialModel ⟨fun _ => trivial_flat, 0, 0, 0, tendsto_const_nhds, .zero, ?_, .zero, ?_⟩
  · simpa only [trivialModel, Pi.zero_apply, sub_zero] using
      (AllJetAt.zero (x := x))
  filter_upwards [l, k, hin, hoff] with _ l k hin hoff
  have cd : ContinuousAt (fun y => d • y) x := by fun_prop
  filter_upwards [cd.eventually hoff] with y hp
  rw [zoom, chartMetric_id, P.g_off hp, inv_eta]
  refine ⟨rfl, fun hm => ?_⟩
  have hy := hin hm
  have hf := ChartAt.identity (d • y)
  rw [wave_sub (u := zoomW d u) (v := zoomW d v) _ (l.cd_zoom hf hy) (k.cd_zoom hf hy),
    l.off hp hy, k.off hp hy, sub_zero]
  rfl

/-! ## Conormal inputs -/

variable {b₀ : ℝ}

lemma front_early (h : Point .vertex (P.front σ τ b u v) d x)
    (hb : Ev (b ≤ b₀)) (hb₀ : b₀ < topTime) :
    ∃ z, Early d x z := by
  unfold Point at h
  refine exists_early hb₀ (h.mono fun h => h.1)
    (h.mono fun h => (front_region.mp h.2.1).1)
    ((h.and hb).mono fun h => (front_region.mp h.1.2.1).2.2.trans h.2)
    (.of_ev_eq (h.mono fun h => ?_))
  rw [← Chamber.vertex_depth (d • x), Chamber.depth_smul _ h.1.le, h.2.2, mul_one]

lemma back_late (h : Point (.tail r.a) (P.back σ b u) d x) : Late P d x := by
  unfold Point at h
  exact ⟨h.mono fun h => h.1, h.mono fun h => (back_region.mp h.2.1).1,
    .of_ev_eq (h.mono fun h => (Chamber.tail_depth ..).symm.trans h.2.2)⟩

/-- A short perturbative run for the vertex estimate. -/
structure EarlyRun (v : Hy Run) (ε : Hy ℝ) : Prop where
  tiny : ε ≺ 1
  start : Ev (v.lo = 0 ∧ 0 < v.hi ∧ v.Vertex)
  short : Ev (v.hi ≤ 1)
  input : Input .vertex v ε

/-- The vertex estimate applies up to any fixed time short of spatial infinity. -/
def AllEarly (u : Hy WField) (ε : Hy ℝ) : Prop :=
  ∀ b ∈ Ioo 0 topTime, ∃ (g : Hy BField) (w : Hy WField), EarlyRun ⟨0, b, u, g, w⟩ ε

variable [Profile] [ProfileAPI] [ReducedAPI] [RefAPI] [SampleAPI]

/-- Input for comparison with a standard second solution in a vertex chamber. -/
lemma front_input (l : Ev (P.Reached σ b u)) (k : P.Reached τ b₀ v)
    (ht : Ev (b ∈ Ioc 0 b₀)) (hb₀ : b₀ < topTime)
    (pos : Ev (0 < ε)) (tiny : ε ≺ 1)
    (bounds : ∀ (d : Hy ℝ) (x : Hy (V 4)), Sample r 3.8 d id x →
      AllJetAt .base (ε * d ^ (3.8 : ℝ)) (zoomH d (σ.h - τ.h)) x ∧
      (Ev (d • x ∈ scri) → AllJetAt .base (ε * d ^ (3.8 : ℝ)) (zoomW d (σ.v - τ.v)) x)) :
    EarlyRun (P.front σ τ b u v) ε := by
  have hb := ht.mono fun h => h.2
  refine ⟨tiny, ?_, hb.mono (fun h => h.trans (hb₀.le.trans (by norm_num [topTime]))), ?_⟩
  · filter_upwards [l, ht] with _ l hb
    exact ⟨rfl, hb.1, l.vertex (k.mono hb.2) hb.1.le⟩
  refine ⟨trivial, pos, ?_, ?_, ?_, ?_⟩
  · filter_upwards [l, hb] with _ l hb
    exact l.front_good (k.mono hb) (hb.trans_lt hb₀)
  · intro y hy
    have hm := hy.mono fun h => front_region.mp h
    have hne : Ev (y ≠ 0) := hm.mono fun h he => h.2.1.ne' (congrFun he 0)
    obtain ⟨_, _, z, he, eq, _⟩ := early_scale hb₀ (hm.mono fun h => h.1) hne
      ((hm.and hb).mono fun h => h.1.2.2.trans h.2)
    have hn : Near (𝓝 z) y := he.near.congr (eq.mono fun h => h.symm)
    obtain ⟨g, hg, hg'⟩ := P.g_shadow he.slab hn (u y)
    exact ⟨g, ⟨hg, trivial⟩, hg'⟩
  · intro d x h
    obtain ⟨z, he⟩ := front_early h hb hb₀
    have em (σ τ : Seed) b u v : (P.front σ τ b u v).g = chartMetric P u id :=
      funext fun y => (chartMetric_id ..).symm
    simp only [em]
    have k' := hb.mono k.mono
    have hin : Ev (MapsTo (fun y => d • y)
        {y | d • y ∈ (P.front σ τ b u v).region .vertex} (inside b)) :=
      hb.mono fun hb _ => inside_front (hb.trans_lt hb₀)
    by_cases hz : z ∈ P.regionP
    · unfold Point at h
      have m := h.mono fun h => front_region.mp h.2.1
      have c := he.near.closed (s := cone)
        (isClosed_le (continuous_rad.comp continuous_sp) (continuous_apply 0))
        (m.mono fun h => h.1)
      have t := (he.near.apply 0).le (.const b₀) ((m.and hb).mono fun h => h.1.2.2.trans h.2)
      exact active_fit l k' (he.ready hz) hin
        (.of_forall (Eventually.of_forall fun _ => Or.inl rfl))
        (bounds d x (he.sample hz.1.1)).1
        (k.anchor (((rad_nonneg _).trans c).trans t) he hz.1.1 ⟨c, t, t.trans_lt hb₀⟩)
    · exact trivial_fit l k' hin (he.near.ev (P.ψ_off _ he.slab hz).eventually_nhds)
  · intro d x h hx
    obtain ⟨z, he⟩ := front_early h hb hb₀
    have hm : Ev (d • x ∈ scri) := by
      unfold Point at h
      filter_upwards [h, hb, hx] with _ h hb hx
      apply (edge_scri (((front_region.mp h.2.1).2.2.trans hb).trans_lt hb₀)).mp
      rw [Chamber.edge_smul _ h.1.le, hx, mul_zero]
    exact (bounds d x (he.sample (P.rig.sub (P.rig.lower (he.scri hm))))).2 hm

lemma front_base (hs : Small r σ ε) (l : Ev (P.Reached σ b u))
    (ht : Ev (b ∈ Ioc 0 b₀)) (hb₀ : b₀ < topTime) :
    EarlyRun ⟨0, b, u, fun z => P.g z (u z), σ.trace r⟩ ε := by
  have h := front_input l (P.base_reached b₀) ht hb₀ hs.pos hs.tiny
    (fun _ _ hx => hs.prep _ _ _ _ hx)
  simp only [front, sub_zero] at h
  exact h

lemma back_input (hu : Ev (P.Reached σ b u))
    (prep : PrepBounds r ε σ.v σ.h) (hp : Ev (0 < ε)) :
    Input (.tail r.a) (P.back σ b u) ε := by
  refine ⟨⟨P.rig.a_pos, P.rig.a_lt⟩, hp, ?_, ?_, ?_, ?_⟩
  · exact hu.mono fun h => h.back_good
  · intro y hy
    obtain ⟨g, hg, hg'⟩ := P.slanted.1.exists_near
      (hy.mono fun hy => P.back_k (back_region.mp hy).1 σ b u)
    exact ⟨g, P.slanted.2 _ hg, hg'⟩
  · intro d x h
    have hl := back_late h
    have hin : Ev (MapsTo (fun y => r.YZ (d • y))
        {y | d • y ∈ (P.back σ b u).region (.tail r.a)} (inside b)) :=
      .of_forall (fun h => inside_back h)
    simpa only [sub_zero] using! active_fit hu (.of_forall (P.base_reached b)) hl.ready hin
      (hl.cutoff.mono fun h => h.mono fun _ h => Or.inr h.1) (hl.probe.prep prep).1
      (base_anchor ..)
  · intro d x h hx
    have hl := back_late h
    refine (hl.probe.prep prep).2 ?_
    filter_upwards [hl.sector, hl.pos, hx] with _ hm hd hx
    apply (P.edge_scriY (P.sector_buffer hm)).mp
    rw [Chamber.edge_smul _ hd.le, hx, mul_zero]

variable [CE.API]

lemma back_output (hs : Small r σ ε) (hu : Ev (P.Reached σ b u))
    (hb : Ev (b ∈ Ioc P.seam topTime)) :
    Output (.tail r.a) (P.back σ b u) ε ∧ Ev (Persists (.tail r.a) (P.back σ b u)) := by
  have hu' : Ev (P.Reached σ P.seam u) := (hu.and hb).mono fun h => h.1.mono h.2.1.le
  have p := front_base hs hu' (.of_forall ⟨P.seam_mem.1, le_rfl⟩) P.seam_mem.2
  apply API.tail hs.tiny P.seam_data p.input (back_input hu hs.prep hs.pos)
  filter_upwards [p.start, hb] with _ hv hb
  refine ⟨rfl, rfl, hv.2.1, hv.2.2, rfl, ?_, sub_nonpos.mpr hb.2, rfl⟩
  have h : topTime - P.s < b := hb.1
  change -P.s < b - topTime
  linarith only [h]

end Buffer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP
