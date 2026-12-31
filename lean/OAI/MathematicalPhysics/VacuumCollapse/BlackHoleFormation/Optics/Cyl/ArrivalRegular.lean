module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalElementary
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Air
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Cylinder: regularity and face geometry

Elementary consequences of `Good` and `Tends`. Unlike the causal, ODE and
optical parts of the API, these do not require a contract.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl

set_option autoImplicit false

open scoped Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching SmoothBranching.Extensions

variable {c : Cyl} {k M : ℕ} {z : V 4} {n : V 3} {s t a b : ℝ}

/-! ### Compactness in slabs -/

lemma Good.isClosed_dom (h : c.Good k M) : IsClosed c.dom :=
  (h.closed.preimage (continuous_apply _)).inter (isClosed_Icc.preimage continuous_x)

lemma isCompact_depth {T : Set ℝ} (hT : IsCompact T) :
    IsCompact {z : V 4 | z 0 ∈ T ∧ 0 ≤ x z} := by
  apply ((hT.prod (isCompact_rad_le 2)).image (txCLE 3).continuous).of_isClosed_subset
    ((hT.isClosed.preimage (continuous_apply _)).inter (isClosed_Ici.preimage continuous_x))
  rintro z ⟨ht, hx⟩
  exact ⟨(z 0, sp z), ⟨ht, show rad (sp z) ≤ 2 from sub_nonneg.mp hx⟩, tx_sp _⟩

lemma Good.isCompact_dom (h : c.Good k M) {T : Set ℝ} (hT : IsCompact T) :
    IsCompact {z ∈ c.dom | z 0 ∈ T} :=
  (isCompact_depth hT).of_isClosed_subset
    (h.isClosed_dom.inter (hT.isClosed.preimage (continuous_apply _)))
    (fun _ hz => ⟨hz.2, hz.1.2.1⟩)

variable {ι : Type} {l : Filter ι} {u : Ultrafilter ι} {cs : ι → Cyl} {zs : ι → V 4}

lemma Tends.mem_dom [l.NeBot] (h : Tends k M l cs c) (ht : z 0 ∈ c.times)
    (hz : Tendsto zs l (𝓝 z)) (hi : ∀ᶠ i in l, zs i ∈ (cs i).dom) :
    z ∈ c.dom := by
  have hx := (continuous_x.tendsto _).comp hz
  exact ⟨ht, ge_of_tendsto hx (hi.mono fun _ m => m.2.1),
    le_of_tendsto_of_tendsto hx h.width (hi.mono fun _ m => m.2.2)⟩

/-- Along an ultrafilter, compactness in a varying slab (the left endpoint
must limit into the time interval). -/
lemma Tends.slab (h : Tends k M u cs c) {as bs : ι → ℝ}
    (ha : Tendsto as u (𝓝 a)) (hb : Tendsto bs u (𝓝 b)) (ht : a ∈ c.times)
    (hi : ∀ᶠ i in u, zs i ∈ (cs i).dom) (hz : ∀ᶠ i in u, zs i 0 ∈ Icc (as i) (bs i)) :
    ∃ z ∈ c.dom, z 0 ∈ Icc a b ∧ Tendsto zs u (𝓝 z) := by
  obtain ⟨A, hA⟩ := exists_lt a
  obtain ⟨B, hB⟩ := exists_gt b
  have ed : ∀ᶠ i in u, zs i 0 ∈ Icc A B ∧ 0 ≤ x (zs i) := by
    filter_upwards [hi, hz, ha.eventually (le_mem_nhds hA), hb.eventually (ge_mem_nhds hB)]
      with i m t l r using ⟨⟨l.trans t.1, t.2.trans r⟩, m.2.1⟩
  obtain ⟨z, _, tz⟩ := (isCompact_depth isCompact_Icc).ultrafilter_le_nhds' (u.map zs) ed
  change Tendsto zs u (𝓝 z) at tz
  have tk := (continuous_apply (0 : Fin 4) |>.tendsto z).comp tz
  have tl := le_of_tendsto_of_tendsto ha tk (hz.mono fun _ t => t.1)
  exact ⟨_, h.mem_dom (h.limit.up tl ht) tz hi,
    ⟨tl, le_of_tendsto_of_tendsto tk hb (hz.mono fun _ t => t.2)⟩, tz⟩

/-! ### Regularity -/

lemma Good.det_ne (h : c.Good k M) (hz : z ∈ c.dom) : (c.g z).det ≠ 0 :=
  (h.sliced hz).det_ne

lemma Good.regular (h : c.Good k M) (hz : z ∈ c.dom) (hx : 0 < x z) : Bichar.Regular c.g z :=
  ⟨((h.smooth _ hz).interior h.pos hx (h.depth_lt hz)).fst.of_le (by exact_mod_cast h.order),
    h.sliced_near _ hz⟩

lemma Tends.gw (h : Tends k M l cs c) (hz : z ∈ c.dom) (t : Tendsto zs l (𝓝 z))
    (hx : ∀ᶠ i in l, 0 ≤ x (zs i)) :
    Tendsto (fun i => Scri.gw (cs i).g (zs i)) l (𝓝 (Scri.gw c.g z)) := by
  have m := h.limit.pos
  have p := h.limit.depth_lt hz
  have o := Scri.ok_raises m hz.2.1 p
  have e := Scri.projects_raises m hz.2.1 p
  rw [← e]
  apply ((h.metric _ o (e.symm ▸ hz)).tendsto_apply
    ((Scri.continuousAt_raises M p).tendsto.comp t)).congr'
  filter_upwards [hx, ((continuous_x.tendsto _).comp t).eventually (gt_mem_nhds p)]
    with i h₁ h₂ using congrArg (Scri.gw _) (Scri.projects_raises m h₁ h₂)

lemma Tends.metric_limit (h : Tends k M l cs c) (hz : z ∈ c.dom) (t : Tendsto zs l (𝓝 z))
    (hx : ∀ᶠ i in l, 0 ≤ x (zs i)) :
    Tendsto (fun i => (cs i).g (zs i)) l (𝓝 (c.g z)) :=
  (h.gw hz t hx).fst_nhds

lemma Tends.interior (h : Tends k M l cs c) (hz : z ∈ c.dom) (hx : 0 < x z) :
    TendsCAt k l (fun i => Scri.gw (cs i).g) (Scri.gw c.g) z := by
  have m := h.limit.pos
  have p := h.limit.depth_lt hz
  have o := Scri.ok_raises m hx.le p
  have e := Scri.projects_raises m hx.le p
  have ev : ∀ᶠ y in 𝓝 z, Scri.projects M (Scri.raises M y) = y :=
    ((continuous_x.tendsto _).eventually (Ioo_mem_nhds hx p)).mono fun _ hy =>
      Scri.projects_raises m hy.1.le hy.2
  exact ((Scri.contDiffAt_raises M hx p).tendsCAt.andThen (h.metric _ o (e.symm ▸ hz))).congr
    ((tendsto_snd.eventually ev).mono fun _ h => congrArg _ h)
    (ev.mono fun _ h => congrArg _ h)

/-! ### Face coordinates -/

lemma Good.air (h : c.Good k M) : Scri.Air k M c.g c.times :=
  ⟨le_trans (by decide) h.order, h.pos, h.even, h.up.ordConnected,
    fun ht hx => h.smooth _ (h.mem_dom ht hx),
    fun ht hx => h.det_ne (h.mem_dom ht hx),
    fun ht hx => h.forward _ (h.mem_dom ht hx) hx,
    fun ht hx => h.null _ (h.mem_dom ht hx) hx⟩

lemma x_face (c : Cyl) (s t : ℝ) (hn : rad n = 1) : x (c.face s t n) = 0 :=
  Scri.x_toFace (Scri.ne_of_unit hn)

lemma Good.face_mem (h : c.Good k M) (ht : t ∈ c.times) (hn : rad n = 1) :
    c.face s t n ∈ c.dom :=
  h.mem_dom ht (x_face _ _ _ hn)

lemma Good.rad_label (h : c.Good k M) (hz : z ∈ c.dom) :
    rad (c.label s z) = 1 :=
  Scri.fly_unit (rad_ang (h.depth_lt hz))

lemma Good.label_face (h : c.Good k M) (hs : s ∈ c.times) (ht : t ∈ c.times)
    (hn : rad n = 1) : c.label s (c.face s t n) = n := by
  rw [label, face_zero, Scri.ang_toFace (Scri.ne_of_unit hn), h.air.fly_back hs ht, dir_eq hn]

lemma Good.face_label (h : c.Good k M) (hs : s ∈ c.times) (hz : z ∈ c.dom) (hx : x z = 0) :
    c.face s (z 0) (c.label s z) = z := by
  rw [face, Scri.toFace, dir_eq (h.rad_label hz), label, h.air.fly_back hz.1 hs, ← hx, polar_repr]

lemma Good.label_c (h : c.Good k M) (hs : s ∈ c.times) (hz : z ∈ c.dom) :
    ContDiffAt ℝ k (c.label s) z :=
  (h.air.fly_c hz.1 hs (Scri.ne_of_unit (rad_ang (h.depth_lt hz)))).comp
    (f := fun y => (y 0, s, ang y)) z
    ((contDiffAt_apply ..).prodMk (contDiffAt_const.prodMk (contDiffAt_ang (h.depth_lt hz))))

variable {ss ts : ι → ℝ} {ns : ι → V 3}

lemma Tends.fly_c (h : Tends k M l cs c) (hs : s ∈ c.times) (ht : t ∈ c.times) (hn : n ≠ 0) :
    TendsCAt k l (fun i (p : ℝ × ℝ × V 3) => Scri.fly (cs i).g p.1 p.2.1 p.2.2)
      (fun p => Scri.fly c.g p.1 p.2.1 p.2.2) (s, t, n) :=
  h.limit.air.fly_tends
    (fun _ ha ht hx => (h.metric _ ha (h.limit.mem_dom ht hx)).fst) hs ht hn

lemma Tends.face_c (h : Tends k M l cs c) (hs : s ∈ c.times) (ht : t ∈ c.times) (hn : n ≠ 0) :
    TendsCAt k l (fun i (p : ℝ × ℝ × V 3) => (cs i).face p.1 p.2.1 p.2.2)
      (fun p => c.face p.1 p.2.1 p.2.2) (s, t, n) :=
  h.limit.air.toFace_tends
    (fun _ ha ht hx => (h.metric _ ha (h.limit.mem_dom ht hx)).fst) hs ht hn

lemma Tends.face (h : Tends k M l cs c) (hs : s ∈ c.times) (ht : t ∈ c.times)
    (hn : rad n = 1) (hs' : Tendsto ss l (𝓝 s)) (ht' : Tendsto ts l (𝓝 t))
    (hn' : Tendsto ns l (𝓝 n)) :
    Tendsto (fun i => (cs i).face (ss i) (ts i) (ns i)) l (𝓝 (c.face s t n)) :=
  (h.face_c hs ht (Scri.ne_of_unit hn)).tendsto_apply (hs'.prodMk_nhds (ht'.prodMk_nhds hn'))

lemma Tends.label (h : Tends k M l cs c) (hs : s ∈ c.times) (hz : z ∈ c.dom)
    (hs' : Tendsto ss l (𝓝 s)) (hz' : Tendsto zs l (𝓝 z)) :
    Tendsto (fun i => (cs i).label (ss i) (zs i)) l (𝓝 (c.label s z)) := by
  have d := h.limit.depth_lt hz
  have tk : Tendsto (fun i => zs i 0) l (𝓝 (z 0)) :=
    ((continuous_apply _).tendsto z).comp hz'
  have ta : Tendsto (fun i => ang (zs i)) l (𝓝 (ang z)) :=
    (differentiableAt_ang d).continuousAt.tendsto.comp hz'
  exact (h.fly_c hz.1 hs (Scri.ne_of_unit (rad_ang d))).tendsto_apply
    (y := fun i => (zs i 0, ss i, ang (zs i))) (tk.prodMk_nhds (hs'.prodMk_nhds ta))

lemma Tends.gen (h : Tends k M l cs c) (hz : z ∈ c.dom) (hx : x z = 0)
    (t : Tendsto zs l (𝓝 z)) (hi : ∀ᶠ i in l, 0 ≤ x (zs i)) :
    Tendsto (fun i => (cs i).gen (zs i)) l (𝓝 (c.gen z)) := by
  have e (c : Cyl) (z : V 4) : c.gen z = Scri.genMap (z, c.g z) :=
    Scri.gen_congr (show c.g z = (fun _ => c.g z) z from rfl)
  have e' : Scri.normalMap (z, c.g z) = Scri.normal c.g z :=
    Scri.normal_congr (show (fun _ => c.g z) z = c.g z from rfl)
  simp only [e]
  exact (Scri.contDiffAt_genMap (j := 0) (h.limit.depth_lt hz) (h.limit.det_ne hz)
      (by rw [e']; exact (h.limit.forward _ hz hx).ne')).continuousAt.tendsto.comp
        (t.prodMk_nhds (h.metric_limit hz t hi))

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl
