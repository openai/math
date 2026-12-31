module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Comm
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Packet multiplier through the wave graph

Raw matrix multiplier, projected into a packet; the projection loss is
estimated separately with a third-order Taylor remainder. Applying this
at each kernel shift yields the `Ticket` test bound.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions SmoothBranching.Rig.Adj.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra _root_.Filter _root_.Set
open Complex (I)
open scoped Topology _root_.ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Spaces SmoothBranching.Rig.Zoom SmoothBranching.Gauge SmoothBranching.Micro MeasureTheory

/-- Coefficient size, paying k per derivative on the input. -/
structure Load (b : Budget) (k : Hy ℝ) (W : Hy Weight)
    (a : Hy ℝ) (P : Hy Adj.Op) : Prop where
  cost (w : Wd) (x : Hy X4) : ‖P.c w x‖ ≲[b] a * W x / k^w.len

namespace Load

variable [TorAPI] {b : Budget} {k a : Hy ℝ} {W S T : Hy Weight}
    {P : Hy Adj.Op} {u : Hy Vec} {C : ℝ}

lemma mass_shift (h : Load b k W a P) (hs : Temper b k S) (ht : PositiveWeight T)
    (e : ∀ x : Hy X4, √(T x) * W x ≲[b] √(S x))
    (hc : 1 ≤ C) (hu : Ev (Band C k u)) (hp : Ev (Solid P)) :
    mass T (P.run u) ≲[b] a * mass S u := by
  refine ht.dual ((hp.and hu).mono fun fg => fg.1.run fg.2.firm) ?_
  intro v hv
  have eq : Ev (tp v (P.run u) = ∑ w, -tp v (post (P.c w) (pds w.l u))) := by
    apply Ev.of_forall; intro
    have i : P.run u = -∑ w, post (P.c w) (pds w.l u) := by
      ext; simp [Op.run, post]
    rw [i, map_neg, map_sum, Finset.sum_neg_distrib]
  suffices t : ∑ w, -tp v (post (P.c w) (pds w.l u)) ≲[b]
      mass T⁻¹ v * (a * mass S u) by ugrow [t, eq]
  refine cost_sum fun w _ => ?_
  let p : Hy Vec := post (P.c w) (pds w.l u)
  have hd := hu.mono fun f => (bands.band_pds f w.l).ok
  have po : Ev (FieldOK p) := (hp.and hd).mono fun f => (f.1.coeff _).post f.2
  have y : mass T p ≲[b] (a/k^w.len) * mass S (pds w.l u) := by
    apply Mass.scale hs.ok hd
    intro x
    change √(T x) * ‖P.c w x _‖ ≲[b] _
    ugrow [e x, h.cost w x, Trail.act_bound (P.c w x) (pds w.l u x)]
  change -tp v p ≲[b] _
  ugrow [ht.cs b po hv, y, pds_mass hs hc hu w.l, hs.kp,
    show Ev (tp v p = tp p v) from .of_forall (tp_comm ..)]

lemma down (h : Load b k W a P) (hw : Temper b k W)
    (hc : 1 ≤ C) (hu : Ev (Band C k u)) (hp : Ev (Solid P)) :
    mass W⁻¹ (P.run u) ≲[b] a * mass W u :=
  h.mass_shift hw hw.inv.toPositiveWeight (fun x => by
    simp only [Pi.inv_apply]; ugrow [hw.pos x]) hc hu hp

lemma keep (h : Load b k 1 a P) (hw : Temper b k W)
    (hc : 1 ≤ C) (hu : Ev (Band C k u)) (hp : Ev (Solid P)) :
    mass W (P.run u) ≲[b] a * mass W u :=
  h.mass_shift hw hw.toPositiveWeight (fun _ => by simp only [Pi.one_apply]; ugrow []) hc hu hp

end Load

lemma wave_local (a : Coeff) (u : Vec) (x : X4) :
    wave a u x = -∑ i : Ix4, ∑ j : Ix4,
      (pd i a x i j • pd j u x + a x i j • pd i (pd j u) x) :=
  wave_def ..

def sea (a : Coeff) : Adj.Op where
  c
  | .nil => 0
  | .one j => fun x => ∑ i, pd i a x i j • (1 : CM)
  | .two i j => fun x => a x i j • (1 : CM)

lemma wave_eq (a) (v : Vec) : wave a v = (sea a).run v := by
  funext x
  simp only [wave_local, Op.run, Wd.sum, sea, Wd.l, pds_nil, pds_cons, Pi.zero_apply, Ix4]
  cm_ring

/-- Wave commutator with matrix multiplication. -/
def foam (a : Coeff) (M : MatFn) : Adj.Op where
  c
  | .nil => fun x => ∑ i, ∑ j,
      (pd i a x i j • pd j M x + a x i j • pd i (pd j M) x)
  | .one j => fun x => ∑ i, (a x i j + a x j i) • pd i M x
  | .two _ _ => 0

lemma wave_post {M : MatFn} {v : Vec} (hm : ContDiff ℝ 2 M) (hv : ContDiff ℝ 2 v)
    (a : Coeff) :
    wave a (post M v) = post M (wave a v) + (foam a M).run v := by
  have m := hm.differentiable (by decide)
  have z := hv.differentiable (by decide)
  have e (i) : pd i (post M v) = post (pd i M) v + post M (pd i v) :=
    funext fun x => pd_cm (m x) (z x)
  funext x
  have t (i j) : pd i (pd j (post M v)) x =
      pd i (pd j M) x (v x) + pd j M x (pd i v x) +
        (pd i M x (pd j v x) + M x (pd i (pd j v) x)) := by
    rw [e]
    have dm := hm.pd (m := 1) j le_rfl
    have dz := hv.pd (m := 1) j le_rfl
    exact (pd_add
      ((dm.cm (hv.of_le (by decide))).differentiable one_ne_zero x)
      (((hm.of_le (by decide)).cm dz).differentiable one_ne_zero x)).trans
      (congrArg₂ _ (pd_cm (dm.differentiable one_ne_zero x) (z x))
        (pd_cm (m x) (dz.differentiable one_ne_zero x)))
  rw [wave_local]
  simp_rw [t, e]
  simp only [post, wave_local, Op.run, Wd.sum, foam, Wd.l, pds_nil, pds_cons,
    Pi.zero_apply, Pi.add_apply, Ix4]
  cm_ring

def matEntry (i j : Ix4) : Mat 4 4 →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

lemma FieldOK.total {E : Type} [NormedAddCommGroup E] {ι : Type} [Fintype ι]
    {f : ι → X4 → E} (h : ∀ i, FieldOK (f i)) :
    FieldOK (fun x => ∑ i, f i x) := by
  simp only [← Finset.sum_apply]
  exact .sum fun i _ => h i

section

variable [Zoom]

structure Hull (P : Hy Adj.Op) : Prop where
  mac (w : Wd) : MacField (P.c w)

namespace Hull

variable {P : Hy Adj.Op} (h : Hull P) {k : Hy ℝ}

include h

lemma solid : Ev (Solid P) :=
  (show Ev (∀ w, FieldOK (P.c w)) from
    eventually_all.mpr fun w => mac_ok (h.mac w)).mono fun e => ⟨e⟩

lemma load (hk : Ev (1 ≤ k)) : Load subp k 1 (k^2) P where
  cost w x := by
    simp only [Pi.one_apply]
    have g : Ev (1 ≤ k^w.len ∧ k^w.len ≤ k^2) :=
      hk.mono fun e => ⟨one_le_pow₀ e, pow_le_pow_right₀ e w.len_le⟩
    ugrow [g, ((h.mac w).jet x).val]

lemma mass [TorAPI] (hk : Ev (1 ≤ k)) {W : Hy Weight} (hw : Temper subp k W)
    {u : Hy Vec} {C : ℝ} (hc : 1 ≤ C) (hu : Ev (Band C k u)) :
    Adj.mass W (P.run u) ≲[subp] k^2 * Adj.mass W u :=
  (h.load hk).keep hw hc hu h.solid

end Hull

lemma mac_pd {a : Hy Coeff} (h : MacField a) (i) : MacField (pd i a) :=
  ⟨h.per.mono (·.pd i), fun x => (h.jet x).pd i⟩

lemma mac_total {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {f : Hy (ι → X4 → E)} (h : ∀ i, MacField (f i)) :
    MacField (fun x => ∑ i, f i x) :=
  ⟨(show Ev (∀ i, FieldOK (f i)) from
    eventually_all.mpr fun i => mac_ok (h i)).mono fun g => (FieldOK.total g).per,
   fun x => .sum fun i _ => (h i).jet x⟩

lemma hull_sea {a : Hy Coeff} (h : MacField a) : Hull (sea a) where
  mac w := by
    induction w using Wd.split with
    | nil => exact .zero
    | one j => exact mac_total fun i => mac_map (mac_pd h i) ((matEntry i j).smulRight 1)
    | two i j => exact mac_map h ((matEntry i j).smulRight 1)

lemma wave_ok {a : Hy Coeff} (h : MacField a) {v : Hy Vec} (hv : Ev (Firm v)) :
    Ev (FieldOK (wave a v)) := by
  simp only [wave_eq]
  exact ((hull_sea h).solid.and hv).mono fun e => e.1.run e.2

lemma solid_foam {a : Hy Coeff} (h : MacField a) {M : Hy MatFn}
    (hp : Ev (TPer M)) (hc : Ev (ContDiff ℝ 2 M)) : Ev (Solid (foam a M)) := by
  have g : Ev (∀ i, FieldOK (pd i a)) := eventually_all.mpr fun i => mac_ok (mac_pd h i)
  filter_upwards [mac_ok h, g, hp, hc] with _ f d p c
  have b (i) : ContDiff ℝ 1 (pd i M) := c.pd i le_rfl
  have m (i) : FieldOK (pd i M) := ⟨p.pd i, (b i).continuous⟩
  have n (i j) : FieldOK (pd i (pd j M)) :=
    ⟨(m j).per.pd i, ((b j).pd (m:=0) i le_rfl).continuous⟩
  constructor
  intro w
  induction w using Wd.split with
  | nil =>
    exact .total fun i => .total fun j =>
      (((d i).comp (matEntry i j).continuous).smul (m j)).add
        ((f.comp (matEntry i j).continuous).smul (n i j))
  | one j =>
    exact .total fun i =>
      ((f.comp (matEntry i j).continuous).add (f.comp (matEntry j i).continuous)).smul (m i)
  | two => exact .const _

end

section

variable [Zoom]

/-- Weight compatible with graph estimates. -/
structure Lane (g : Hy Coeff) (W : Hy Weight) (k δ : Hy ℝ) : Prop where
  temp : Temper subp k W
  slice : sliceMax (fun x => √(W x)) ≲g[subp, L2 qvol] 1
  good : GoodTor g
  inv : Macro g⁻¹
  high : Ev (40 ≤ k)
  step : 1 ≲[subp] δ*k

/-- Matrix multiplier, with two amplitudes. -/
structure Signet (W : Hy Weight) (δ a d : Hy ℝ) (M : Hy MatFn) : Prop where
  rise : a ≲[subp] d
  size (x : Hy X4) : ‖M x‖ ≲[subp] a
  third : Third subp W (d/δ^2) M
  grad (i) (x : Hy X4) : ‖pd i M x‖ ≲[subp] d * W x
  hess (i j) (x : Hy X4) : ‖pd i (pd j M) x‖ ≲[subp] (d/δ)*W x

variable {g : Hy Coeff} {W : Hy Weight} {δ k a d : Hy ℝ}

lemma Lane.one (h : Lane g W k δ) : Ev (1 ≤ k) := by ugrow [h.high]

namespace Signet

variable {M : Hy MatFn} (h : Signet W δ a d M)
include h

lemma cd : Ev (ContDiff ℝ 2 M) := h.third.cd.mono (·.of_le (by decide))

lemma ok : Ev (FieldOK M) := (h.third.per.and h.cd).mono fun e => ⟨e.1, e.2.continuous⟩

lemma postFirm {u : Hy Vec} (hu : Ev (Firm u)) : Ev (Firm (post M u)) := by
  filter_upwards [h.ok, h.cd, hu] with _ m c f
  exact ⟨(m.post f.ok).per, c.cm f.cd⟩

lemma mass1 {u : Hy Vec} (hu : Ev (FieldOK u)) :
    mass 1 (post M u) ≲[subp] a * mass 1 u := by
  refine Mass.same (.of_forall (.const _)) hu ?_
  intro x
  unfold post
  ugrow [Trail.act_bound (M x) (u x), h.size x]

lemma foam_load (t : Lane g W k δ) : Load subp k W (d*k) (foam g⁻¹ M) where
  cost w x := by
    have f (i j) : (g⁻¹ x) i j ≲[subp] 1 := by
      have l : ‖(g⁻¹ x) i j‖ ≲[subp] 1 :=
        ((mac_map t.inv.toMacField (matEntry i j)).jet x).val
      ugrow [l]
    have e (i j) : pd i g⁻¹ x i j ≲[subp] 1 := by
      have l : ‖pd i g⁻¹ x i j‖ ≲[subp] 1 :=
        ((mac_map (mac_pd t.inv.toMacField i) (matEntry i j)).jet x).val
      ugrow [l]
    induction w using Wd.split <;> simp [foam, Wd.len, Wd.l]
    · refine mag_sum fun i _ => mag_sum fun j _ => mag_add ?_ ?_
      · ugrow [mag_smul (e i j) (h.grad j x), t.one]
      · ugrow [mag_smul (f i j) (h.hess i j x), t.step]
    · rename_i j
      refine mag_sum fun i _ => ?_
      ugrow [mag_smul ((f i j).add (f j i)) (h.grad i x), t.one]
    · ugrow []

end Signet

lemma slice_mass {z : Hy Vec} (hz : Ev (FieldOK z)) (hw : PositiveWeight W)
    (f : sliceMax (fun x => √(W x)) ≲g[subp, L2 qvol] 1)
    (g : ∀ q : Hy ℝ, (fun x => z (tx q x)) ≲g[subp, L2 tvol] a) :
    mass W z ≲[subp] a := by
  suffices tint W z ≲g[subp, L2 tvol] a*1 from
    ((Mass.ball hw.ok hz).mp this).trans (by ugrow [])
  apply sliced_product g f
  · exact (hz.and hw.ok).mono fun e => (e.1.tint e.2).cont
  · intro x
    simp only [norm_tint]
    have p : Ev (‖√(W x)‖ ≤ sliceMax (fun y => √(W y)) (x 0)) :=
      hw.ok.mono fun e => le_sliceMax e.cont.sqrt (e.comp Real.continuous_sqrt).per x
    ugrow [p]

lemma witness (v : Hy CV) : ∃ w : CV, ‖v‖ ≲[subp] ⟪w, v⟫ := by
  let e := stdOrthonormalBasis ℝ CV
  have aux (s : Finset _) : ∃ w : CV, ∀ i ∈ s, ⟪e i, v⟫ ≲[subp] ⟪w, v⟫ := by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨w, hw⟩ := ih
      by_cases h : ⟪e i, v⟫ ≲[subp] ⟪w, v⟫
      · exact ⟨w, (Finset.forall_mem_insert ..).mpr ⟨h, hw⟩⟩
      · exact ⟨e i, (Finset.forall_mem_insert ..).mpr ⟨by ugrow [], fun j hj => by ugrow [h, hw j hj]⟩⟩
  obtain ⟨w, hw⟩ := aux Finset.univ
  refine ⟨w, mag_eq (show Ev (v = ∑ i, ⟪e i, v⟫ • e i) from
    .of_forall (e.sum_repr' v).symm) (mag_sum fun i j => ?_)⟩
  simp only [norm_smul]
  ugrow [hw i j]

omit [Zoom] in
lemma test_inner {z : Weight} (hz : Continuous z) {u : Vec} (hu : Continuous u) (w : CV) :
    ⟪w, test z u⟫ = tp (fun x => z x • w) u := by
  rw [tp_eq (u:=fun x => z x • w) (hz.smul continuous_const) hu]
  have hi : Integrable (fun x => z x • u x) tvol :=
    (hz.smul hu).continuousOn.integrableOn_compact isCompact_Icc
  unfold test
  refine ((innerSL ℝ w).integral_comp_comm hi).symm.trans ?_
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    (real_inner_smul_right w (u x) (z x)).trans (real_inner_smul_left ..).symm

lemma test_select {z : Hy Weight} {b : Hy Coeff} {C : ℝ} {m : Hy ℝ}
    (hz : Ev (Atom b C k m z)) {u : Hy Vec} (hu : Ev (FieldOK u)) :
    ∃ v : Hy Vec, AtomBd b C k m v 1 ∧ ‖test z u‖ ≲[subp] tp v u := by
  obtain ⟨w, h⟩ := witness (test z u)
  refine ⟨fun x => z x • w, (AtomBd.ofAtom hz).clm (.toSpanSingleton ℝ w), ?_⟩
  ugrow [h, show Ev (⟪w, test z u⟫ = tp (fun x => z x • w) u) from
    (hz.and hu).mono fun e => test_inner e.1.band.continuous e.2.cont w]

variable [TorAPI]

lemma wave_tp {b : Hy Coeff} (hb : Macro b) {u v : Hy Vec}
    (hu : Ev (Firm u)) (hv : Ev (Firm v)) :
    Ev (tp (wave b u) v = tp u (wave b v)) := by
  filter_upwards [hu, hv, wave_ok hb.toMacField hu, wave_ok hb.toMacField hv,
    hb.per, hb.symm, hb.toMacField.cd 1] with _ f g l r p q c
  rw [tp_eq l.cont g.ok.cont, tp_eq f.ok.cont r.cont]
  exact bands.wave_ibp (innerSL ℝ) p q c f.per g.per f.cd g.cd

omit [TorAPI] in
lemma tp_plain {u v : Hy Vec} (hu : Ev (FieldOK u)) (hv : Ev (FieldOK v)) :
    tp u v ≲[subp] mass 1 u * mass 1 v := by
  simpa using PositiveWeight.one.cs subp hu hv

variable [WaveAPI] [Early]

namespace Lane

variable (h : Lane g W k δ) {m n l A : Hy ℝ} {u v : Hy Vec} {C : ℝ}
include h

omit [TorAPI] in
lemma atom_mass (hc : 1 ≤ C) (hv : AtomBd g⁻¹ C l m v A) :
    mass W v ≲[subp] A/√l :=
  slice_mass (hv.band.mono Spaces.Band.ok) h.temp.toPositiveWeight h.slice
    (WaveAPI.est h.good hc hv).slice

lemma packet_mass (hc : 1 ≤ C) (hl : Ev (1 ≤ l)) (hv : Ev (Band C l v))
    (cost : v ≲g[subp, Xt g⁻¹ 1] A) :
    mass W v ≲[subp] A*logFee l/√l :=
  slice_mass (hv.mono Spaces.Band.ok) h.temp.toPositiveWeight h.slice
    (packet_slice h.good h.inv hl hc hv cost)

lemma wave_mass (hc : 1 ≤ C) (hv : AtomBd g⁻¹ C l m v A) (same : l ≐ k) :
    mass W (wave g⁻¹ v) ≲[subp] A*k^2/√k := by
  simp only [wave_eq]
  refine ((hull_sea h.inv.toMacField).mass hv.k1 (h.temp.mono ?_ ?_) hc hv.band).trans ?_
  · ugrow [hv.k1]
  · ugrow [same]
  · ugrow [h.atom_mass hc hv, same, h.one, hv.k1]

lemma atom_wave (hc : 1 ≤ C) (hu : AtomBd g⁻¹ C k m u A)
    (hv : AtomBd g⁻¹ 4 l n v 1) (same : l ≐ k)
    {M : Hy MatFn} (p : Signet W δ a d M) :
    tp (wave g⁻¹ v) (post M u) ≲[subp] d*A := by
  have hu' := hu.band.mono Spaces.Band.ok
  have hv' := hv.band.mono Spaces.Band.ok
  have a4 : (1:ℝ) ≤ 4 := by norm_num
  by_cases e : n ≲[subp] m
  · have w := wave_ok h.inv.toMacField (hv.band.mono Spaces.Band.firm)
    refine (tp_plain w ((p.ok.and hu').mono fun f => f.1.post f.2)).trans ?_
    ugrow [p.mass1 hu', (Mass.plain w).mp hv.waveSize, (Mass.plain hu').mp hu.size,
      e, same, p.rise, h.one, hv.k1, hu.m1, hv.m1]
  · have z : tp v (post M (wave g⁻¹ u)) ≲[subp] d*A := by
      have w := wave_ok h.inv.toMacField (hu.band.mono Spaces.Band.firm)
      refine (tp_plain hv' ((p.ok.and w).mono fun f => f.1.post f.2)).trans ?_
      ugrow [p.mass1 w, (Mass.plain w).mp hu.waveSize, (Mass.plain hv').mp hv.size,
        e, same, p.rise, h.one, hv.k1, hu.m1, hv.m1]
    have y : tp v ((foam g⁻¹ M).run u) ≲[subp] d*A := by
      have s := solid_foam h.inv.toMacField p.third.per p.cd
      refine (h.temp.cs subp hv' ((s.and hu.band).mono fun f => f.1.run f.2.firm)).trans ?_
      ugrow [(p.foam_load h).down h.temp hc hu.band s, h.atom_mass hc hu,
        h.atom_mass a4 hv, same, h.one, hv.k1]
    have t : Ev (tp (wave g⁻¹ v) (post M u) =
        tp v (post M (wave g⁻¹ u)) + tp v ((foam g⁻¹ M).run u)) := by
      filter_upwards [wave_tp h.inv (hv.band.mono Spaces.Band.firm)
          (p.postFirm (hu.band.mono Spaces.Band.firm)), p.cd, hu.band] with _ eq c b
      rw [eq, wave_post c b.firm.cd, map_add]
    ugrow [t, z, y]

end Lane

end

def pane (k : ℝ) := shape (collar 8) k

lemma pane_tune (b : Budget) {k : Hy ℝ} (hk : Ev (0 < k)) : Tune b k (pane k) :=
  (collar_good (show (1:ℝ) ≤ 8 by norm_num)).toNice.tune b hk

lemma pane_band {u : Vec} (hu : FieldOK u) {k : ℝ} (hk : 1 ≤ k) :
    Band 64 k (filterOp (pane k) u) := by
  have p : (1:ℝ) ≤ 8 := by norm_num
  rw [show (64:ℝ) = 8*8 by norm_num]
  exact ((collar_good p).toNice.shape_ok (one_pos.trans_le hk)).band hu fun _ => collar_supp p hk

section

variable [Zoom] {g : Hy Coeff} {W : Hy Weight} {δ k a d : Hy ℝ}

namespace Lane

variable (h : Lane g W k δ) {M : Hy MatFn} (p : Signet W δ a d M) {u v : Hy Vec}
include h p

lemma missed (hu : Ev (Band 8 k u)) :
    mass W⁻¹ (filterOp (pane k) (post M u) - post M u) ≲[subp]
      (d/(δ^2*k^3))*mass W u := by
  have t := pane_tune subp h.temp.kp
  have eq : Ev (filterOp (pane k) (post M u) - post M u = spill (flag (pane k)) M u) := by
    filter_upwards [t.nice, hu, p.cd, h.high] with _ f g c k40
    refine plateau_error (fun x => (f.ready 8).slice x) ?_ c g.built
    intro x ξ hξ
    filter_upwards [collar_on (by norm_num) (by linarith) hξ] with _ e
    simp [flag, pane, diag, e]
  have mm := eq.mono fun e => congrArg (mass W⁻¹) e
  ugrow [mm, (t.trail.spilled h.temp p.third (hu.mono Spaces.Band.ok)).2]

lemma test_project (hu : Ev (Band 8 k u)) {F : Hy Vec} (hf : Ev (FieldOK F)) :
    tp F (filterOp (pane k) (post M u)) - tp F (post M u) ≲[subp]
      mass W F * ((d/(δ^2*k^3))*mass W u) := by
  simp only [← map_sub]
  have ok := (p.postFirm (hu.mono Spaces.Band.firm)).mono Firm.ok
  refine (h.temp.cs subp hf (((pane_tune subp h.temp.kp).ok ok).and ok |>.mono
    fun e => e.1.sub e.2)).trans ?_
  ugrow [h.missed p hu]

variable [TorAPI] [WaveAPI] [Early]

lemma projected_atom {m n l A : Hy ℝ} (hu : AtomBd g⁻¹ 8 k m u A)
    (hv : AtomBd g⁻¹ 4 l n v 1) (same : l ≐ k) :
    tp (wave g⁻¹ v) (filterOp (pane k) (post M u)) ≲[subp] d*A := by
  have w := wave_ok h.inv.toMacField (hv.band.mono Spaces.Band.firm)
  have e : (1:ℝ) ≤ 8 := by norm_num
  ugrow [h.test_project p hu.band w, h.atom_wave e hu hv same p,
    h.wave_mass (by norm_num) hv same, h.atom_mass e hu, h.one, h.step]

end Lane

end

def tossed (s : X4) (M : MatFn) : Vec →ₗ[ℝ] Vec where
  toFun u := post M (slide s u)
  map_add' u v := post_add ..
  map_smul' a u := by ext; simp [post, slide]

def sent (k : ℝ) (s : X4) (M : MatFn) : Vec →ₗ[ℝ] Vec :=
  ((filterOp (pane k)).restrictScalars ℝ).comp (tossed s M)

lemma linear_probe (f : Vec →ₗ[ℝ] ℝ) : WeakProbe (fun u => |f u|) := by
  simp only [← Real.norm_eq_abs]
  exact .of_linear (fun _ _ _ _ => map_add ..) (fun _ _ _ => map_smul ..)

section

variable [Zoom]

structure Packet (g : Hy Coeff) (C : ℝ) (k A : Hy ℝ) (u : Hy Vec) : Prop where
  band : Ev (Band C k u)
  graph : u ≲g[subp, Xt g⁻¹ 1] A

namespace Packet

variable {g : Hy Coeff} {C : ℝ} {k A A' : Hy ℝ} {u : Hy Vec}
    (h : Packet g C k A u)
include h

lemma ok : Ev (FieldOK u) := h.band.mono Spaces.Band.ok
lemma firm : Ev (Firm u) := h.band.mono Spaces.Band.firm
lemma mono (l : A ≲[subp] A') : Packet g C k A' u := ⟨h.band, h.graph.trans l⟩

lemma smul (t : Hy ℝ) : Packet g C k (t*A) (t • u) :=
  ⟨h.band.mono (·.smul t), EvValid.smul (.of_forall xt_valid) (by ugrow []) h.graph⟩

variable [TorAPI]

lemma mass1 (hk : Ev (1 ≤ k)) (hc : 1 ≤ C) :
    mass 1 u ≲[subp] A/√k := by
  have j := (tor.ht_band_iff hk hc h.band Moderate.one).mp (xt_iff.mp h.graph).1
  simpa [Real.sqrt_eq_rpow] using (Mass.plain h.ok).mp j

lemma select (hg : Macro g⁻¹) (hk : Ev (1 ≤ k)) (hc : 1 ≤ C)
    (f : Hy (Vec →ₗ[ℝ] ℝ)) :
    ∃ (m : Hy ℝ) (z : Hy Vec), AtomBd g⁻¹ (2*C) k m z 1 ∧
      f u ≲[subp] A * logFee k * f z := by
  obtain ⟨m, z, hz, c⟩ := tor.packet_select hg hk hc h.band h.graph
    (N:=fun v => |f v|) (.of_forall (linear_probe _))
  exact ⟨m, z, .ofAtom hz, by ugrow [c]⟩

omit h in
lemma of_atom (hg : Macro g⁻¹) (hc : 1 ≤ C) {m : Hy ℝ} (h : AtomBd g⁻¹ C k m u A) :
    Packet g C k A u := ⟨h.band, tor.atom_xt hg hc h⟩

end Packet

namespace Lane

variable {g : Hy Coeff} {W : Hy Weight} {k δ a d A : Hy ℝ}
    (h : Lane g W k δ)
    {M : Hy MatFn} (p : Signet W δ a d M)
    {u : Hy Vec} (hu : Packet g 4 k A u)
    (s : Hy X4)

include h p hu

omit h in
lemma toss_ok : Ev (FieldOK (tossed s M u)) :=
  (p.ok.and hu.ok).mono fun e => e.1.post (e.2.slide s)

lemma sent_band : Ev (Band 64 k (sent k s M u)) :=
  ((toss_ok p hu s).and h.one).mono fun e => pane_band e.1 e.2

lemma sent_mass : mass 1 (sent k s M u) ≲[subp] a * mass 1 u := by
  refine ((pane_tune subp h.temp.kp).plain (toss_ok p hu s)).trans ?_
  refine (p.mass1 (hu.ok.mono (·.slide s))).trans ?_
  have e : Ev (mass 1 (slide s u) = mass 1 u) :=
    hu.ok.mono fun b => mass_slide (.const 1) b s
  ugrow [e]

variable [TorAPI]

omit h p hu [Zoom] in
lemma slide_band {u : Vec} {C k} (hu : Band C k u) (s) : Band C k (slide s u) := by
  unfold slide
  simpa only [sub_eq_add_neg] using bands.band_shift hu (-s)

lemma sent_test {F : Hy Vec} (hf : Ev (FieldOK F)) :
    tp F (sent k s M u) - tp F (tossed s M u) ≲[subp]
      mass W F * (rc k s^5 * (d/(δ^2*k^3)) * mass W u) := by
  have m : Ev (Band 8 k (slide s u)) :=
    (hu.band.and h.temp.kp).mono fun e =>
      (slide_band e.1 s).mono e.2.le (by norm_num) (by norm_num)
  refine (h.test_project p m hf).trans ?_
  ugrow [h.temp.slide hu.ok s]

variable [WaveAPI] [Early]

lemma sent_graph :
    Packet g 64 k (rc k s * d * logFee k * A) (sent k s M u) := by
  have b := h.sent_band p hu s
  refine ⟨b, tor.packet h.inv h.one (by norm_num) b ?_ ?_⟩
  · apply (Mass.plain (b.mono Spaces.Band.ok)).mpr
    ugrow [h.sent_mass p hu s, p.rise, hu.mass1 h.one (by norm_num),
      rc_one h.temp.kp s, h.one.mono one_le_logFee]
  · intro l n z hz same
    obtain ⟨v, hv, pick⟩ := test_select hz (wave_ok h.inv.toMacField (b.mono Spaces.Band.firm))
    let f : Hy (Vec →ₗ[ℝ] ℝ) := (tp (wave g⁻¹ v)).comp (sent k s M)
    obtain ⟨m, w, hw, fee⟩ := hu.select h.inv h.one (by norm_num) f
    rw [show (2:ℝ)*4 = 8 by norm_num] at hw
    have hs : AtomBd g⁻¹ 8 k m (slide s w) (rc k s) := by
      unfold slide rc
      simpa only [sub_eq_add_neg, norm_neg, mul_one] using tor.shiftAtom h.inv (by norm_num) hw (-s)
    have cost : f w ≲[subp] d * rc k s := h.projected_atom p hs hv same
    have e : Ev (f u = tp v (wave g⁻¹ (sent k s M u))) :=
      wave_tp h.inv (hv.band.mono Spaces.Band.firm) (b.mono Spaces.Band.firm)
    ugrow [cost, pick, e, fee]

end Lane

end

def back (M : MatFn) (s : X4) : MatFn := fun x => star (M (x+s))

lemma pd_back (M : MatFn) (s : X4) (i : Ix4) :
    pd i (back M s) = back (pd i M) s := by
  funext x
  change pd i (starL' ℝ ∘ fun y => M (y+s)) x = _
  unfold pd
  rw [ContinuousLinearEquiv.comp_fderiv, fderiv_comp_add_right]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma tp_back {M : MatFn} {u v : Vec} (hm : FieldOK M)
    (hu : FieldOK u) (hv : FieldOK v) (s : X4) :
    tp u (tossed s M v) = tp v (tossed (-s) (back M s) u) := by
  change tp u (post M (slide s v)) = _
  rw [tp_post, tp_comm _ (slide s v), ←tp_slide (hv.slide s)
    ((hm.comp continuous_star).post hu) (-s)]
  have i : slide (-s) (slide s v) = v := by ext; simp [slide]
  rw [i]
  congr 1
  ext; simp [slide, post, tossed, back]

@[simp] lemma rc_neg (k : ℝ) (s : X4) : rc k (-s) = rc k s := by simp [rc]

section

variable [Zoom] {W : Hy Weight} {k δ a d : Hy ℝ}

lemma Signet.reverse {M : Hy MatFn} (p : Signet W δ a d M) (t : Temper subp k W) (s : Hy X4) :
    Signet W δ a (d * rc k s^10) (back M s) := by
  have price (x : Hy X4) : W (x+s) ≲[subp] rc k s^10 * W x := by
    simpa only [add_sub_cancel_right] using t.shift (x+s) s
  refine ⟨by ugrow [p.rise, rc_one t.kp s], ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    simpa [back] using p.size (x+s)
  · refine p.ok.mono fun e => ?_
    have g := ((e.slide (-s)).comp continuous_star).per
    unfold back
    simpa [slide] using g
  · exact p.third.cd.mono fun e => (starL' ℝ).contDiff.comp
      (e.comp (contDiff_id.add contDiff_const))
  · intro i j l x
    simp only [pd_back]
    simp only [back, norm_star]
    ugrow [p.third.bound i j l (x+s), price x]
  · intro i x
    simp only [pd_back]
    simp only [back, norm_star]
    ugrow [p.grad i (x+s), price x]
  · intro i j x
    simp only [pd_back]
    simp only [back, norm_star]
    ugrow [p.hess i j (x+s), price x]

/-- Kernel-symbol sizes for packet multiplier estimates. The larger
amplitude pays for wave-graph interactions. -/
structure Ticket (W : Hy Weight) (δ k a d : Hy ℝ) (A : Hy Code) : Prop where
  rise : a ≲[subp] d
  cost : Ledger subp δ k 90 1 a A
  derivative (i : Ix4) : Ledger subp δ k 90 W d (dx i A)

namespace Ticket

variable {A : Hy Code} (h : Ticket W δ k a d A)
include h

lemma signet (s : Hy X4) :
    Signet W δ (a*rain k 80 s) (d*rain k 80 s) (kern A s) := by
  have one (i) : Ev (pd i (kern A s) = kern (dx i A) s) :=
    h.cost.ready.mono fun f => f.pd_kern (by decide) ..
  have two (i j) : Ev (pd j (pd i (kern A s)) = kern (dx j (dx i A)) s) := by
    filter_upwards [one i, (h.derivative i).ready] with _ e f
    rw [e, f.pd_kern (by decide)]
  refine ⟨by ugrow [h.rise], ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [Pi.one_apply, mul_one] using h.cost.trail.bound s
  · exact h.cost.trail.per.mono (· s)
  · exact h.cost.ready.mono fun f => (f.cd_kern.of_le (show (3:ℕ∞ω) ≤ ↑(90:ℕ) by decide)).comp
      (contDiff_const.prodMk contDiff_id)
  · intro i j l x
    have y := (h.derivative i).dx j (j:=81)
    refine mag_eq (show Ev (_ = kern (dx l (dx j (dx i A))) s x) from ?_) ?_
    · filter_upwards [two i j, y.ready] with _ e g
      rw [e, g.pd_kern (by decide)]
    · ugrow [(y.dx l (j:=80)).trail.bound s x]
  · intro i x
    refine mag_eq ((one i).mono fun e => congrFun e x) ?_
    ugrow [(h.derivative i).trail.bound s x]
  · intro j i x
    refine mag_eq ((two i j).mono fun e => congrFun e x) ?_
    ugrow [((h.derivative i).dx j (j:=80)).trail.bound s x]

end Ticket

omit [Zoom] in
lemma rain_select_aux {k : ℝ} (p : 0 < k) (f : Weight) :
    ∃ s, |∫ x, f x| ≤ (1 + |∫ x, rain k 6 x|) * |f s| / rain k 6 s := by
  let m := |∫ x, f x|
  let r := rain k 6
  let q := 1 + |∫ x, r x|
  have qp : 0 < q := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
  have rp (s) : 0 < r s := rain_pos p ..
  change ∃ s, m ≤ q*|f s| / r s
  by_contra! g
  have mp : 0 < m := lt_of_le_of_lt (div_nonneg (mul_nonneg qp.le (abs_nonneg _)) (rp _).le) (g 0)
  have i : m ≤ (m/q) * ∫ x, r x := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (f:=f) ((rain_int p).const_mul _) (.of_forall ?_)
    intro x
    change |f x| ≤ m/q*r x
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' qp).mpr ((div_lt_iff₀ (rp x)).mp (g x)).le
  have j : (∫ x, r x) < q := (le_abs_self _).trans_lt (lt_add_of_pos_left _ one_pos)
  exact (not_lt.mpr i) (calc
    _ < m/q * q := mul_lt_mul_of_pos_left j (div_pos mp qp)
    _ = m := div_mul_cancel₀ m qp.ne')

lemma shot_select {A : Hy Code} {u v : Hy Vec}
    (t : Trail subp k W a A) (hu : Ev (FieldOK u)) (hv : Ev (FieldOK v)) :
    ∃ s : Hy X4, tp v (paint A u) ≲[subp] tp v (shot A u s) / rain k 6 s := by
  have c : (∫ x, rain k 6 x) ≲[subp] 1 := rain_int_real t.kp (fun x => by ugrow [])
  have eq : Ev (tp v (paint A u) = ∫ s, tp v (shot A u s)) :=
    ((t.beam hu).ripe.and hv).mono fun e => by unfold paint; exact e.1.test e.2
  obtain ⟨s, h⟩ := ev_exists.mp (t.kp.mono fun p =>
    rain_select_aux p (fun x => tp v (shot A u x)))
  exact ⟨s, by ugrow [eq, c, h]⟩

variable {g : Hy Coeff} {A : Hy Code} {u F : Hy Vec} {X y : Hy ℝ}

/-- Cost of a raw pair is controlled by one packet graph test + spill. -/
def Sale (g : Hy Coeff) (W : Hy Weight) (δ k a d X : Hy ℝ) (u F : Hy Vec) (y : Hy ℝ) : Prop :=
  ∃ v : Hy Vec,
    Packet g 64 k (d * logFee k * X) v ∧
    mass 1 v ≲[subp] a * mass 1 u ∧
    y ≲[subp] |tp F v| + |mass W F * (d/(δ^2*k^3)) * mass W u|

namespace Lane

variable [TorAPI] [WaveAPI] [Early] (h : Lane g W k δ)
    (hu : Packet g 4 k X u) (hf : Ev (FieldOK F))
include h hu hf

lemma close_sale {M : Hy MatFn} {a' d' : Hy ℝ} {s : Hy X4}
    (p : Signet W δ a' d' M)
    (ca : a' ≲[subp] a*rain k 20 s)
    (cd : d' ≲[subp] d*rain k 20 s)
    (t : y ≲[subp] tp F (tossed s M u) / rain k 6 s) :
    Sale g W δ k a d X u F y := by
  let v : Hy Vec := sent k s M u
  let q : Hy ℝ := (rain k 6 s)⁻¹
  have r := rc_one h.temp.kp s
  have kp := h.temp.kp
  have b := h.sent_graph p hu s
  refine ⟨q • v, (b.smul q).mono ?_, ?_, ?_⟩
  · unfold q rain at *
    ugrow [cd, r, kp]
  · have eq : Ev (mass 1 (q • v) = |q| * mass 1 v) :=
      b.ok.mono fun f => mass_smul (.const _) f q
    have e : mass 1 v ≲[subp] a' * mass 1 u := h.sent_mass p hu s
    unfold q rain at *
    ugrow [ca, r, kp, e, eq]
  · simp only [map_smul, smul_eq_mul]
    have e : tp F v - _ ≲[subp] _ := h.sent_test p hu s hf
    unfold q rain at *
    ugrow [t, e, cd, r, kp]

lemma purchase (t : Ticket W δ k a d A) :
    Sale g W δ k a d X u F (tp F (paint A u)) := by
  obtain ⟨s, hs⟩ := shot_select t.cost.trail hu.ok hf
  refine h.close_sale hu hf (t.signet s) ?_ ?_ hs <;>
    (unfold rain; ugrow [rc_one h.temp.kp s, h.temp.kp])

lemma return_sale (t : Ticket W δ k a d A) :
    Sale g W δ k a d X u F (tp u (paint A F)) := by
  obtain ⟨s, hs⟩ := shot_select t.cost.trail hf hu.ok
  refine h.close_sale hu hf (s:=-s) ((t.signet s).reverse h.temp s) ?_ ?_ ?_
  · simp only [rain, rc_neg]; ugrow [rc_one h.temp.kp s, h.temp.kp]
  · simp only [rain, rc_neg]; ugrow [rc_one h.temp.kp s, h.temp.kp]
  · have e : Ev (tp u (shot A F s) = tp F (tossed (-s) (back (kern A s) s) u)) := by
      filter_upwards [(t.signet s).ok, hu.ok, hf] with _ m g f
      exact tp_back m g f s
    unfold rain at *
    simp only [rc_neg]
    ugrow [hs, e]

end Lane

end

section

variable [Zoom] [Depth] [Early] {c : Mode} {k : Hy ℝ}

/-- Cost ratio of wave-graph to mass estimate. -/
def Mode.tax (c : Mode) : Hy (ℝ → ℝ) := fun t => 1 + c.E/(c.δ * t)

lemma Mode.High.tax_one (h : c.High k) : Ev (1 ≤ c.tax k) := by
  unfold Mode.tax; ugrow [c.E_tick, c.δpos, h.pos]

lemma Mode.High.surplus (h : c.High k) :
    (c.tax k)*(c.L k)^2 ≲[subp] (c.δ*k)^2 := by
  have e := h.e
  have l := h.l_sub.2
  unfold Mode.q at *
  unfold Mode.tax
  ugrow [e, l, c.δpos, h.pos, h.l]

lemma Ledger.pay {A : Hy Code} {n : ℕ} {W : Hy Weight} {a : Hy ℝ}
    (h : Ledger (c.cost k) c.δ k n W a A) (t : c.High k) :
    Ledger subp c.δ k n W (a*c.L k) A :=
  ⟨h.toStow, h.dp, h.weight, fun z =>
    ⟨(h.sj z).jet.cd, by ugrow [(h.sj z).jet.bound, t.l]⟩⟩

variable [Slow] {s : Hy Seat}

namespace Session

variable (h : Session c s k)
include h

variable {g : Hy Coeff}

lemma lane (hg : GoodTor g) (ha : Macro g⁻¹) :
    Lane g s.d.W k c.δ :=
  ⟨h.stage.temp_sub, h.data.W_slice, hg, ha, (h.big 40).mono le_of_lt,
    by ugrow [h.high.surplus, h.high.tax_one, h.high.l]⟩

variable [Render.Gravity.API]

local notation "amp" => s.w.σ k ^ 2 * c.L k
local notation "bigAmp" => amp * c.tax k

lemma ticket_left :
    Ticket s.d.W c.δ k amp bigAmp ((s.sy c.L).left k) :=
  ⟨by ugrow [h.high.tax_one],
   (h.stage.left.pay h.high).lower,
   fun i => (((h.stage.left_dx i).pay h.high).mono (by ugrow [h.high.tax_one])).lower⟩

lemma ticket_right :
    Ticket s.d.W c.δ k amp bigAmp ((s.sy c.L).right k) :=
  ⟨by ugrow [h.high.tax_one],
   (h.stage.right.pay h.high).lower,
   fun i => (((h.stage.right_dx i).pay h.high).mono (by unfold Mode.tax; ugrow [])).lower⟩

lemma P_load : Load subp k 1 (k^2) s.d.P where
  cost w x := by simpa using (h.data.coeff_high h.high x w).1.val

local notation "u" => dyad k s.u
local notation "F" => s.d.P.run (Q k s.u)

variable [TorAPI]

lemma run_budget :
    mass s.d.W F ≲[subp] k^2 * s.aim k := by
  refine (h.P_load.keep h.stage.temp_sub (by norm_num [Qc]) h.QBand
    (h.gravity.mono GravityData.toSolid)).trans ?_
  ugrow [h.wide]

omit [Render.Gravity.API] in
lemma plain : mass 1 u ≲[subp] s.aim k := by
  have e : mass 1 u ≲[subp] 1 * mass s.d.W u := by
    refine Mass.scale h.stage.temp_sub.ok h.dyadOK fun x => ?_
    simp only [Pi.one_apply]
    ugrow [h.data.W_one x]
  ugrow [e, h.dya]

variable [WaveAPI]

theorem pay (hg : GoodTor g) (ha : Macro g⁻¹) {X : Hy ℝ}
    (hx : u ≲g[subp, Xt g⁻¹ 1] X)
    (test : ∀ v : Hy Vec, Packet g 64 k (bigAmp * logFee k * X) v →
      mass 1 v ≲[subp] c.L k * s.w.σ k / √k →
      tp v F ≲[subp] (c.L k)⁻¹) :
    s.spent c.L k ≲[c.cost k] (c.L k)⁻¹ := by
  have f : Ev (FieldOK F) :=
    (h.gravity.and h.QBand).mono fun e => e.1.run e.2.firm
  have p : Packet g 4 k X u :=
    ⟨(h.dyadBand.and h.kp).mono (fun e => e.1.mono e.2.le (by norm_num) (by norm_num)), hx⟩
  have g' := h.lane hg ha
  have close {y : Hy ℝ} (r : Sale g s.d.W c.δ k amp bigAmp X u F y) :
      y ≲[subp] (c.L k)⁻¹ := by
    obtain ⟨v, b, m, t⟩ := r
    have low := test v b (by ugrow [m, h.plain, h.balance, h.kp])
    have e : Ev (tp F v = tp v F) := .of_forall (tp_comm ..)
    ugrow [e, low, t, h.run_budget, h.dya, h.balance, h.high.surplus,
      h.kp, c.δpos, h.high.l]
  have i := close (g'.purchase p f h.ticket_left)
  have j := close (g'.return_sale p f h.ticket_right)
  have e : Ev (tp F (paint ((s.sy c.L).left k) u) = tp (paint ((s.sy c.L).left k) u) F) :=
    .of_forall (tp_comm ..)
  unfold Seat.spent
  ugrow [e, i, j, c.subp_cost k]

end Session

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
