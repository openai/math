module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Light
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Slew
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Fusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI

/-!
# Wall records: final assembly

Here we assemble all three recording families as in ADq, in both
modes. The studio gives
support and slope for masks. This already suffices for cube and pointwise
selection. For a prescription sequence we sort by optical height. A mask
peaked around the privileged foot enables changing any one jet while
protecting all lower heights (and tie-broken equals); this order-triangular
support property feeds the reverse fusion procedure. Some auxiliary samples
have their values filled in to encode the label, ensuring recoverability.
Then realizing whole families geometrically, with distinction of members as
secured (in smooth mode) by the window stage, gives all the requested comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Release
open SmoothBranching.Extensions
open scoped RealArith

open TopologicalSpace Future

/-! ## One global recording map -/

lemma read_eq (C : Screen) (x) {t u : Signal} (eq : t (C.e x) = u (C.e x)) :
    C.read t x = C.read u x := by rw [Screen.read, Screen.read, eq]

lemma target {C : Screen} (v : C.Valid) {x} (hx : x ∈ C.D) :
    Tendsto C.e (𝓝 x) (𝓝 (C.e x)) :=
  v.cd.continuousOn.continuousAt (v.isOpen.mem_nhds hx)

lemma jet_eq {C : Screen} (v : C.Valid) {x} (hx : x ∈ C.D) (m : ℕ)
    {t u : Signal} (eq : t =ᶠ[𝓝 (C.e x)] u) :
    C.jet m t x = C.jet m u x :=
  have h : C.read t =ᶠ[𝓝 x] C.read u :=
    ((target v hx).eventually eq).mono fun y => read_eq C y
  funext fun _ => funext fun _ => h.pds_eq

lemma off {M : Mfd 4} {W : Wall M} {U} {q} (hq : q ∉ W.dom U) :
    W.stress U q = 0 := by
  unfold Wall.stress
  split
  · exact indicator_of_notMem hq _
  · rfl

variable {M : Mode}

lemma reg_one (M : Mode) : 1 ≤ M.reg := by
  unfold Mode.reg Mode.level
  split
  · exact WithTop.coe_le_coe.mpr (le_top (a := (1 : ℕ∞)))
  · exact_mod_cast Nat.succ_pos M.k

lemma reg_ma (M : Mode) : M.reg ≤ ∞ := by
  unfold Mode.reg Mode.level
  split
  · exact le_rfl
  · exact WithTop.coe_le_coe.mpr le_top

lemma reg_three (M : Mode) : M.reg + 3 ≤ M.wall := by
  unfold Mode.reg Mode.wall Mode.level Mode.w
  split
  · exact WithTop.coe_le_coe.mpr (show (⊤ : ℕ∞) + 3 ≤ ⊤ from le_top)
  · exact_mod_cast (show M.k+1+3 ≤ M.k+1000 by omega)

lemma wall_min (M : Mode) : 16 ≤ M.wall := by
  unfold Mode.wall Mode.level Mode.w
  split
  · exact WithTop.coe_le_coe.mpr (le_top (a := (16 : ℕ∞)))
  · exact_mod_cast (show 16 ≤ M.k + 1000 by omega)

lemma wall_max (M : Mode) : M.wall ≤ ∞ := by
  unfold Mode.wall Mode.level
  split
  · exact le_rfl
  · exact WithTop.coe_le_coe.mpr le_top

lemma restrict_family {I : Type} [TopologicalSpace I] {D W} {t : I → Signal}
    (f : Recording M D t) (op : IsOpen W) (s : W ⊆ D) :
    Recording M W t where
  stress i := {
    isOpen := op
    tensorAt := fun _ x => (f.stress i).tensorAt _ (s x)
    symm := fun _ x => (f.stress i).symm _ (s x)
    trace := fun _ x => (f.stress i).trace _ (s x)
    div := fun _ x => (f.stress i).div _ (s x)
  }
  admissible i C v x hx h := f.admissible i C v x hx (s h)
  continuous := f.continuous
  plays i C v x hx h := f.plays i C v x hx (s h)

variable {X : Universe} {r : Runaway X} {b : sph 2 → ℝ}
    {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

set_option genSizeOf false
set_option genInjectivity false

structure Plant (r : Runaway X) (b : sph 2 → ℝ)
    (E : Type) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] where
  L : Lens
  setup : Setup L.mode r
  S : Studio E
  N : Set cyl
  f : L.Focus
  s : S.Sound L
  w : Window r L S.vent (S.σ / 4) b N

namespace Plant

variable (P : Plant r b E)

def τ (u : E) : Signal := by
  classical
  exact P.N.piecewise (P.S.τ P.L u) (X.W.stress X.U)

open scoped Classical in
lemma on (u) : EqOn (P.τ u) (P.S.τ P.L u) P.N :=
  fun _ h => piecewise_eq_of_mem _ _ _ h

open scoped Classical in
lemma outside (u) : EqOn (P.τ u) (X.W.stress X.U) P.Nᶜ :=
  fun _ h => piecewise_eq_of_notMem _ _ _ h

lemma realize {I : Type} {c : I → E} (e : I ↪ ℝ) (m : ∀ i, c i ∈ P.S.U) :
    ∃ Y : I → Arm X.M, (∀ i, Extension P.L.mode r b (Y i)) ∧
      (fun i => (Y i).τ) = P.τ ∘ c ∧
      (P.L.mode.smooth → Separated (-3) (fun i => (Y i).physical)) ∧
      ∀ i, EqOn (Y i).τ (X.W.stress X.U) X.dom := by
  obtain ⟨Y, ext, eq, sep⟩ := P.w.realize e (P.S.play ∘ c) (fun i => P.s.perfect _ (m i))
  refine ⟨Y, ext, ?_, sep, fun i => (eq i).1⟩
  funext i q
  change _ = P.τ (c i) q
  by_cases h : q ∈ P.N
  · exact ((eq i).2 h).trans (P.on _ h).symm
  rw [P.outside _ h]
  by_cases h' : q ∈ X.dom
  · exact (eq i).1 h'
  exact (off (by rw [(ext i).dom, P.w.span]; exact not_or.mpr ⟨h', h⟩)).trans (off h').symm

section Family
variable [Wall.FGAPI]

lemma genuine {u} (m : u ∈ P.S.U) :
    IsStress P.L.mode.reg (spanDom r b) (P.τ u) ∧ EqOn (P.τ u) (X.W.stress X.U) X.dom := by
  obtain ⟨Y, ext, eq, _, old⟩ := P.realize (c := fun _ : Unit => u)
    ⟨fun _ => 0, Function.injective_of_subsingleton _⟩ (fun _ => m)
  have e : (Y ()).τ = P.τ u := congrFun eq ()
  rw [← e, ← (ext ()).dom]
  exact ⟨(ext ()).good.isStress (wall_min _) (reg_three _), old ()⟩

variable [WardAPI] [Selection]

lemma smooth {I : Type} [TopologicalSpace I] {c : I → E}
    (cont : Continuous c) (m : ∀ i, c i ∈ P.S.U) :
    Recording P.L.mode (spanDom r b) (P.τ ∘ c) where
  stress i := (P.genuine (m i)).1
  admissible i _ v _ hx h :=
    Selection.admissible (WardAPI.read (reg_one _) (reg_ma _) (P.genuine (m i)).1 v) _ ⟨hx, h⟩
  continuous := by
    refine continuous_iff_continuousAt.mpr fun i =>
      UniformFun.tendsto_iff_tendstoUniformly.mpr fun V hV => ?_
    have t := P.s.uniform.continuousAt (P.s.open_control.mem_nhds (m i))
    filter_upwards [UniformFun.tendsto_iff_tendstoUniformly.mp
      (t.tendsto.comp (cont.tendsto i)) V hV] with j hj q
    change (P.τ (c i) q, P.τ (c j) q) ∈ V
    by_cases h : q ∈ P.N
    · rw [P.on _ h, P.on _ h]
      exact hj ⟨q, P.w.available h⟩
    · rw [P.outside _ h, P.outside _ h]
      exact refl_mem_uniformity hV
  plays i C v x hx h := by
    rw [P.w.span] at h
    rcases h with a|a
    · have old : IsStress P.L.mode.reg X.dom (X.W.stress X.U) :=
        P.setup.mg.toGood.isStress ((wall_min P.L.mode).trans (wall_max _))
          ((reg_three _).trans (wall_max _))
      have w := WardAPI.read (reg_one _) (reg_ma _) old v
      have e := (target v hx).eventually (old.isOpen.eventually_mem a)
      refine (w.cd.contDiffAt (w.isOpen.mem_nhds ⟨hx, a⟩)).tendsCAt.congr ?_ ?_
      · exact (tendsto_snd.eventually e).mono fun z hz =>
          read_eq C _ ((P.genuine (m z.1)).2 hz).symm
      · exact e.mono fun _ hz => read_eq C _ ((P.genuine (m i)).2 hz).symm
    · have e := (target v hx).eventually (P.w.isOpen.eventually_mem a)
      have w := P.s.regular _ (m i) C v _ hx (P.w.available a)
      exact (w.1.reindex (cont.tendsto i)).congr
        ((tendsto_snd.eventually e).mono fun _ hz => read_eq C _ (P.on _ hz).symm)
        (e.mono fun _ hz => read_eq C _ (P.on _ hz).symm)

end Family

lemma jets_congr {C : Screen} (v : C.Valid) {x} (hx : x ∈ C.D) (h : C.e x ∈ P.N)
    (u : E) (n : ℕ) :
    sampleJets P.τ C n =ᶠ[𝓝 (u, x)] sampleJets (P.S.τ P.L) C n := by
  have e := (v.isOpen.eventually_mem hx).and
    ((target v hx).eventually (P.w.isOpen.eventually_mem h))
  exact (continuousAt_snd.eventually e).mono fun _ hy =>
    jet_eq v hy.1 n ((P.w.isOpen.eventually_mem hy.2).mono fun _ hz => P.on _ hz)

abbrev D (_P : Plant r b E) := strip r.d b

def spot (q : cyl) := P.L.station q

lemma spotK {q} (h : q ∈ P.D) : P.spot q ∈ P.L.B.K :=
  Lens.inside_K (P.w.available (P.w.strip_subset h)).1

lemma gap_pos {q} (h : q ∈ P.D) : 0 < P.L.B.gap (P.spot q) :=
  (P.w.gap_eq q).symm ▸ h.1

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma radial {C : Screen} (v : C.Valid) {x} (hx : x ∈ C.D) (h : C.e x ∈ P.D)
    {u : E} (hu : u ∈ P.S.U) {m} (mk : Box.Mask P.S.σ m)
    (lo : let z := P.L.B.foot (P.S.g u) (P.spot (C.e x)); m z < P.L.B.A z)
    {B : Submodule ℝ E} (s : P.S.directions m ≤ B) :
    Radial P.L.mode (B.prod ⊥) (sampleJets P.τ C) (u, x) := by
  have a := P.w.strip_subset h
  intro n hn
  obtain ⟨W, op, hit⟩ :=
    P.s.radial u hu C v _ hx (P.w.available a) (P.gap_pos h) _ mk lo n hn
  refine ⟨W, op, fun ξ hξ => ?_⟩
  obtain ⟨T, i, k⟩ := hit ξ hξ
  refine ⟨T, i, fun j n r hr hm => ?_⟩
  obtain ⟨z, nz, az⟩ := k j n r hr hm
  exact ⟨z, nz, Slew.mono (Slew.congr_attain az (P.jets_congr v hx a u n))
    (fun _ t => ⟨s t.1, t.2⟩)⟩

end Plant

/-! ## Masks and optical protection -/

lemma mask_dip {h σ : ℝ} (hp : 0 < h) (hs : h < σ / 4) (f : V 3) :
    ∃ m, Box.Mask (σ/2) m ∧ m f = h ∧ ∀ x, x ≠ f → h < m x := by
  -- a distance tent
  let d x := min (dist x f) 1
  have le (x y) : d x ≤ dist x y + d y := by
    unfold d
    rw [add_min]
    exact le_min ((min_le_left ..).trans (dist_triangle ..))
      ((min_le_right ..).trans (le_add_of_nonneg_left dist_nonneg))
  refine ⟨fun x => h + h * d x, ⟨?_, ?_⟩, by simp [d], fun x hx => ?_⟩
  · intro x
    rw [abs_of_nonneg (by unfold d; positivity)]
    rarith [mul_le_of_le_one_right hp.le (show d x ≤ 1 from min_le_right ..), hs]
  · intro x y
    rw [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hp]
    refine mul_le_mul (by rarith [hp, hs]) (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
      (abs_nonneg _) (by rarith [hp, hs])
    · exact sub_le_iff_le_add.mpr (le x y)
    · rw [dist_comm]; exact sub_le_iff_le_add.mpr (le y x)
  · exact lt_add_of_pos_right _ (mul_pos hp (lt_min (dist_pos.mpr hx) zero_lt_one))

namespace Plant

variable (P : Plant r b E)

variable (c₀ : P.S.U)

def h := P.L.B.w (P.S.g c₀)
def foot := P.L.B.foot (P.S.g c₀)

lemma agrees : P.L.B.Agrees 4 (P.S.g c₀) :=
  (P.s.perfect _ c₀.prop).agrees

lemma ready : P.L.B.Ready (P.S.g c₀) :=
  P.f.safe.ready (P.agrees c₀).three.toFits

/-- Separation of a past from a mask at the reference sweep persists. -/
lemma margin [Geometry.TubeAPI] {m : V 3 → ℝ} (cm : Continuous m) {y : V 4}
    (h : ∀ x, tx 0 x ∈ P.L.B.Past (P.S.g c₀) y → P.L.B.A x < m x) :
    ∀ᶠ z in 𝓝 (((0 : ℝ), (c₀ : E)), y), ∀ x,
      tx 0 x ∈ P.L.B.Past (P.S.g z.1.2) z.2 → P.L.B.A x < m x - z.1.1 := by
  refine ev_all_ultra fun u hu x => Ultrafilter.eventually_imp.mpr fun reach => ?_
  have id' := tendsto_id.mono_left hu
  have tg := (P.s.tends _ c₀.prop).reindex id'.fst_nhds.snd_nhds
  have mem := id'.fst_nhds.snd_nhds.eventually (P.s.open_control.eventually_mem c₀.prop)
  obtain ⟨a, ha, xa⟩ := compact_lim (compact_rho_upper 0) (reach.mono fun _ hc =>
    show 0 ≤ rho _ by rw [← depth_tx 0]; exact (Lor.Causal.left_mem hc).2.1)
  have c := (P.ready c₀).causal_limit
    (mem.mono fun _ k => (P.s.perfect _ k).agrees.three.toFits)
    tg (((continuous_const.tx continuous_id).tendsto a).comp xa) id'.snd_nhds reach
  have ak := (P.ready c₀).K_band c.left_mem
  have ac := (P.ready c₀).graph_cd a (by rw [← depth_tx 0]; exact ak.2)
  exact (ac.continuousAt.tendsto.comp xa).eventually_lt
    (((cm.tendsto a).comp xa).sub id'.fst_nhds.fst_nhds) (by simpa using h a c)

variable [Lor.PathTheory] [Eikonal.API]

lemma h_pos {q} (hq : q ∈ P.D) : 0 < P.h c₀ (P.spot q) :=
  (P.agrees c₀).three.w_pos P.f.safe (P.spotK hq) (P.gap_pos hq)

lemma strict {q} (hq : q ∈ P.D)
    {y} (ky : y ∈ P.L.B.K) (wall : depth y = 0)
    (le : P.h c₀ y ≤ P.h c₀ (P.spot q)) (ne : y ≠ P.spot q) :
    tx 0 (P.foot c₀ (P.spot q)) ∉ P.L.B.Past (P.S.g c₀) y := by
  intro hc
  let a := (P.ready c₀)
  let f := P.foot c₀ (P.spot q)
  have k := P.spotK hq
  have b := a.foot_past k
  have e : P.h c₀ (tx 0 f) = P.h c₀ (P.spot q) :=
    (a.bottom a.fits f b.left_mem).trans (a.w_foot k).symm
  have e' : P.h c₀ (tx 0 f) = P.h c₀ y :=
    le_antisymm (a.front_w.le hc) (le.trans_eq e.symm)
  exact ne (a.front_w.back_inj_wall a ky k wall (P.f.depth_zero q)
    ((a.front_w.back_eq a hc e').symm.trans (a.front_w.back_eq a b e)))

variable [Geometry.TubeAPI]

lemma mask {q} (hq : q ∈ P.D) {C : Set (V 4)} (k : IsCompact C)
    (parts : ∀ y ∈ C, y ∈ P.L.B.K ∧ depth y = 0 ∧
      P.h c₀ y ≤ P.h c₀ (P.spot q) ∧ y ≠ P.spot q) :
    ∃ m, Box.Mask P.S.σ m ∧ m (P.foot c₀ (P.spot q)) < P.h c₀ (P.spot q) ∧
      ∃ O, (∀ y ∈ C, O ∈ 𝓝 y) ∧ ∀ᶠ u in 𝓝 (c₀ : E), ∀ z ∈ O, ∀ x,
        tx 0 x ∈ P.L.B.Past (P.S.g u) z → P.L.B.A x < m x := by
  have low : P.h c₀ (P.spot q) < P.S.σ / 4 :=
    ((P.ready c₀).w_foot (P.spotK hq)).trans_lt (P.w.low q hq _ ((P.agrees c₀).link
      ((P.ready c₀).foot_past (P.spotK hq))))
  obtain ⟨m, mk, dip, hi⟩ := mask_dip (P.h_pos c₀ hq) low (P.foot c₀ (P.spot q))
  have ev : {((0 : ℝ), (c₀ : E))} ×ˢ C ⊆ interior {z | ∀ x,
      tx 0 x ∈ P.L.B.Past (P.S.g z.1.2) z.2 → P.L.B.A x < m x - z.1.1} := by
    rintro ⟨p, y⟩ ⟨hp, hy⟩
    obtain rfl := mem_singleton_iff.mp hp
    obtain ⟨ky, wall, le, ne⟩ := parts y hy
    have lt x (hc : (Lor.ofSlice (P.S.g c₀)).Causal P.L.B.K (tx 0 x) y) :
        P.L.B.A x < m x := by
      rw [← (P.ready c₀).bottom (P.ready c₀).fits x hc.left_mem]
      refine ((P.ready c₀).front_w.le hc).trans_lt (le.trans_lt (hi x ?_))
      rintro rfl
      exact P.strict c₀ hq ky wall le ne hc
    exact mem_interior_iff_mem_nhds.mpr (P.margin c₀ mk.continuous lt)
  obtain ⟨W, O, o₁, o₂, e₁, e₂, s₁⟩ :=
    generalized_tube_lemma isCompact_singleton k isOpen_interior ev
  obtain ⟨U, u, V, v, s⟩ := mem_nhds_prod_iff.mp (o₁.mem_nhds (e₁ rfl))
  obtain ⟨a, ua, ap, as⟩ := (eventually_mem_set.mpr (inter_mem (mem_nhdsWithin_of_mem_nhds u)
    (Ioo_mem_nhdsGT (half_pos P.s.pos)))).exists
  refine ⟨_, (mk.shift a).mono ?_, by rw [dip]; exact sub_lt_self _ ap, ?_⟩
  · rw [abs_of_pos ap]
    rarith [as]
  · refine ⟨O, fun _ hy => o₂.mem_nhds (e₂ hy), ?_⟩
    exact (eventually_mem_set.mpr v).mono fun w hw z hz =>
      interior_subset (@s₁ ((a, w), z) ⟨s ⟨ua, hw⟩, hz⟩)

end Plant

/-! ## Row ordering -/

variable {ι : Type}

lemma high_finite {h : ι → ℝ} (lim : Tendsto h cofinite (𝓝 0)) {t} (pos : 0 < t) :
    {j | t ≤ h j}.Finite := by
  have k : {j | h j < t}ᶜ.Finite := lim (gt_mem_nhds pos)
  exact k.subset fun j hy => not_lt_of_ge (show t ≤ h j from hy)

lemma row_order' [Infinite ι] {h : ι → ℝ} (pos : ∀ i, 0 < h i)
    (lim : Tendsto h cofinite (𝓝 0)) :
    ∃ e : ι ≃ ℕ, ∀ i j, e i < e j → h j ≤ h i := by
  obtain ⟨_, _⟩ := Cardinal.exists_ord_eq_type_lt ι
  let w i := toLex (h i, i)
  have le {i j} (a : w i ≤ w j) : h i ≤ h j :=
    (Prod.Lex.le_iff.mp a).elim le_of_lt (fun b => b.1.le)
  have inj : Function.Injective w := fun _ _ a => congrArg Prod.snd (toLex.injective a)
  obtain ⟨e, c⟩ := row_order inj (fun i => (high_finite lim (pos i)).subset (fun _ => le))
  exact ⟨e, fun i j a => le (c i j a).le⟩

namespace Plant

variable (P : Plant r b E) {s : ι → Sample}

def point (s : ι → Sample) (i : ι) := P.spot (s i).q

variable (c₀ : P.S.U)

def weight (s : ι → Sample) (i : ι) := P.h c₀ (P.point s i)

lemma cont_h {y} (k : y ∈ P.L.B.K) : ContinuousAt (P.h c₀) y :=
  ((P.ready c₀).front_w.sol _ k).cd.continuousAt

variable [Lor.PathTheory] [Eikonal.API]

lemma weight_pos (hs : Requests P.L.mode r.d b s) (i) : 0 < P.weight c₀ s i :=
  P.h_pos c₀ (hs.valid i).q_mem

lemma weight_lim (hs : Requests P.L.mode r.d b s) : Tendsto (P.weight c₀ s) cofinite (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => ?_
  obtain ⟨y, k, t⟩ := compact_lim (u := u) (x := P.point s) (P.ready c₀).compact_K
    (.of_forall fun i => P.spotK (hs.valid i).q_mem)
  have a := tendsto_nhds_unique_of_eventuallyEq (((P.ready c₀).cont_gap k).tendsto.comp t)
    (hs.tends.mono_left hu) (.of_forall fun _ => P.w.gap_eq _)
  have z : P.h c₀ y = 0 := ((P.agrees c₀).three.horizon P.f.safe ⟨k, a⟩).1
  rw [← z]; exact (P.cont_h c₀ k).tendsto.comp t

lemma envelope (hs : Requests P.L.mode r.d b s) (i : ι) :
    ∃ C, IsCompact C ∧
      (∀ y ∈ C, y ∈ P.L.B.K ∧ depth y = 0 ∧ P.h c₀ y ≤ P.weight c₀ s i ∧ y ≠ P.point s i) ∧
      (∀ j, P.weight c₀ s j ≤ P.weight c₀ s i → j ≠ i → P.point s j ∈ C) := by
  let t := P.weight c₀ s i / 2
  have pos := half_pos (P.weight_pos c₀ hs i)
  have lt := half_lt_self (P.weight_pos c₀ hs i)
  let W := P.L.B.K ∩ (P.h c₀) ⁻¹' Iic t
  let J := {j | P.weight c₀ s j ∈ Icc t (P.weight c₀ s i) ∧ j ≠ i}
  have k : J.Finite := (high_finite (P.weight_lim c₀ hs) pos).subset (fun _ j => j.1.1)
  have c : ContinuousOn (P.h c₀) P.L.B.K := fun _ a => (P.cont_h c₀ a).continuousWithinAt
  have wk : IsCompact W := (P.ready c₀).compact_K.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed P.L.B.closed_K isClosed_Iic) inter_subset_left
  have p j := P.spotK (hs.valid j).q_mem
  refine ⟨(W ∩ {y | depth y = 0}) ∪ P.point s '' J,
    (wk.inter_right (isClosed_eq continuous_depth continuous_const)).union
      (k.image _).isCompact, ?_, ?_⟩
  · rintro y (a|⟨j, hj, rfl⟩)
    · have l : P.h c₀ y < P.weight c₀ s i := lt_of_le_of_lt a.1.2 lt
      exact ⟨a.1.1, a.2, l.le, ne_of_apply_ne (P.h c₀) l.ne⟩
    · have inj : Function.Injective (P.point s) :=
        have f : Function.LeftInverse P.L.mark P.L.station := P.f.mark_station
        f.injective.comp hs.injective
      exact ⟨p j, P.f.depth_zero _, hj.1.2, inj.ne hj.2⟩
  · intro j a n
    rcases le_total (P.weight c₀ s j) t with e|e
    · exact Or.inl ⟨⟨p j, e⟩, P.f.depth_zero _⟩
    · exact Or.inr ⟨j, ⟨⟨e, a⟩, n⟩, rfl⟩

end Plant

/-! ## Rows and prescription -/

def proj (m : ℕ) : Pages m →L[ℝ] Ward m :=
  ((Ward m).projectionOnto _ (Ward m).exists_isCompl.choose_spec).toContinuousLinearMap

lemma proj_id {m} (x : Ward m) : proj m x.val = x :=
  Submodule.projectionOnto_apply_left _ _

namespace Plant

variable (P : Plant r b E)

def row (s : Sample) (u : E) : Ward s.m :=
  proj s.m (s.S.jet s.m (P.τ u) s.x)

variable [Wall.FGAPI] [WardAPI] [Selection]

lemma family : Recording P.L.mode P.D (fun u : P.S.U => P.τ u) :=
  restrict_family (P.smooth continuous_subtype_val Subtype.property) P.w.taper.open_strip
    (fun _ h => P.w.span.symm ▸ Or.inr (P.w.strip_subset h))

lemma row_eq {s : Sample} (v : s.Valid P.L.mode P.D) {u} (hu : u ∈ P.S.U) :
    (P.row s u).val = s.S.jet s.m (P.τ u) s.x :=
  congrArg Subtype.val (proj_id ⟨_, P.family.admissible ⟨u, hu⟩ _ v.valid _ v.x_mem v.q_mem _ v.allows⟩)

variable [Lor.PathTheory] [Eikonal.API]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Geometry.TubeAPI]

lemma tuned (u) (hu : u ∈ P.S.U) {s : ι → Sample} (hs : Requests P.L.mode r.d b s) :
    Tuned P.τ u s := by
  let c₀ : P.S.U := ⟨u, hu⟩
  have o := P.s.open_control.eventually_mem hu
  refine ⟨_, P.weight_pos c₀ hs, P.weight_lim c₀ hs, fun i => ?_⟩
  obtain ⟨C, k, parts, mem⟩ := P.envelope c₀ hs i
  have v := hs.valid i
  obtain ⟨m, mk, lo, O, jo, ev⟩ := P.mask c₀ v.q_mem k parts
  refine ⟨P.S.directions m, P.N ∩ P.L.station ⁻¹' O, ?access, ?_, ?_⟩
  case access =>
    have dip := lo.trans_eq ((P.ready c₀).w_foot (P.spotK v.q_mem))
    have a := P.radial v.valid v.x_mem v.q_mem hu mk dip le_rfl
    refine Selection.ample a (fun n hn => ?_) _ v.allows
    have t := (v.valid.isOpen.eventually_mem v.x_mem).and
      ((target v.valid v.x_mem).eventually (P.w.taper.open_strip.eventually_mem v.q_mem))
    filter_upwards [continuousAt_fst.eventually o,
      continuousAt_snd.eventually t] with z hz hx
    exact P.family.admissible ⟨_, hz⟩ _ v.valid _ hx.1 hx.2 n hn
  · intro j le ne
    exact inter_mem (P.w.isOpen.mem_nhds (P.w.strip_subset (hs.valid j).q_mem))
      ((P.f.station_cd _).continuousAt.tendsto (jo _ (mem j le ne)))
  · filter_upwards [continuousAt_fst.eventually (ev.and o),
      continuousAt_snd.eventually o] with z z₁ z₂ d q h
    rw [P.on _ h.1, P.on _ h.1]
    exact P.s.support _ z₁.2 _ z₂ _ mk d q (P.w.available h.1) (z₁.1 _ h.2)

lemma medium : Medium P.L.mode P.S.U P.τ P.D where
  open_control := P.s.open_control
  zero := P.s.zero
  open_region := P.w.taper.open_strip
  family := P.family
  stable u hu C v x hx h m hm :=
    have a := P.w.strip_subset h
    Slew.congr_stable ((P.s.regular u hu C v x hx (P.w.available a)).2 m hm)
      (P.jets_congr v hx a u m)
  tuning u hu _ _ s valid inj :=
    P.tuned u hu ⟨valid, inj, by simp⟩

lemma row_cont {s : Sample} (v : s.Valid P.L.mode P.D) :
    ContinuousOn (P.row s) P.S.U := by
  intro u hu
  have c := P.medium.stable u hu _ v.valid _ v.x_mem v.q_mem s.m v.allows
  exact (((proj _).continuous.continuousAt.comp c.continuousAt).comp (f := fun a => (a, s.x))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

lemma row_attain {s : Sample} (v : s.Valid P.L.mode P.D)
    {B : Submodule ℝ E}
    (a : ∀ j ∈ Ward s.m, Attain (B.prod ⊥) (sampleJets P.τ s.S s.m) (0, s.x) j)
    (y : Ward s.m) : Attain B (P.row s) 0 y := by
  have h := a y y.prop
  have c := P.medium.stable 0 P.s.zero _ v.valid _ v.x_mem v.q_mem s.m v.allows
  rw [← proj_id y]
  refine Slew.post (Attain.comp (G := fun u => (u, s.x)) h c ?_)
    (c.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)) (Moves.clm (proj s.m))
  rintro ⟨u, x⟩ ⟨hu, hx⟩
  obtain rfl : x = 0 := hx
  exact ⟨u, hu, Moves.id.prod (Moves.const _)⟩

lemma assign [Infinite ι] [IsCompletelyMetrizableSpace E]
    {s : ι → Sample} (hs : Requests P.L.mode r.d b s) :
    ∃ (R : Range s) (c : R.Track → E), Continuous c ∧
      (∀ l, c l ∈ P.S.U) ∧
      ∀ l i, (s i).S.jet (s i).m (P.τ (c l)) (s i).x = (l i).val.val := by
  obtain ⟨w, pos, lim, data⟩ := P.tuned 0 P.s.zero hs
  obtain ⟨e, he⟩ := row_order' pos lim
  choose B O a j p using data
  obtain ⟨_, _, h⟩ := fusionG (F := fun i => P.row (s i)) e
    (P.s.open_control.mem_nhds P.s.zero) (fun i => P.row_cont (hs.valid i)) B
    (fun i => P.row_attain (hs.valid i) (a i))
    (fun i => (p i).mono fun _ t d k ik =>
      congrArg (proj _) (jet_eq (hs.valid k).valid (hs.valid k).x_mem _
        (mem_of_superset (j i k (he i k ik) (ne_of_apply_ne e ik.ne')) fun _ h => t d h)))
  obtain ⟨r, c, pos, cont, hc⟩ := h univ isOpen_univ.isGδ (subset_univ _)
  refine ⟨⟨_, r, pos⟩, c, cont, fun l => (hc l).1.1, fun l i => ?_⟩
  rw [← P.row_eq (hs.valid i) (hc l).1.1, (hc l).2 i]

end Plant

open Cardinal

/-! ## Auxiliary samples and labels -/

lemma requests_countable {d} {s : ι → Sample} (hs : Requests M d b s) : Countable ι := by
  cases finite_or_infinite ι
  · infer_instance
  · exact (row_order' (lim := hs.tends) (fun i => (hs.valid i).q_mem.1)).choose.injective.countable

lemma fresh {d} {s : ι → Sample} (hs : Requests M d b s) {θ} (hp : 0 < b θ) :
    ∃ u : ℕ → cyl,
      Tendsto u atTop (𝓝 (d θ, θ)) ∧
      (∀ n, u n ∈ strip d b) ∧ (∀ n i, u n ≠ (s i).q) ∧
      Function.Injective u ∧ Tendsto (fun n => gap d (u n)) cofinite (𝓝 0) := by
  have := requests_countable hs
  have h : Dense (range (fun i => gap d (s i).q))ᶜ := by
    intro x
    refine mem_closure_iff_nhds.mpr fun V hx => ?_
    obtain ⟨a, c, hx, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx
    by_contra hn
    have e := (countable_range (fun i => gap d (s i).q)).mono
      (fun y (hy : y ∈ Ioo a c) => not_not.mp fun k => hn ⟨y, sub hy, k⟩)
    have m := mk_le_aleph0_iff.mpr e
    rw [mk_Ioo_real (hx.1.trans hx.2)] at m
    exact aleph0_lt_continuum.not_ge m
  obtain ⟨t, inj, v, lim⟩ := h.exists_seq_strictAnti_tendsto_of_lt hp
  let u : ℕ → cyl := fun n => (t n + d θ, θ)
  have e (n) : gap d (u n) = t n := add_sub_cancel_right ..
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · have l := lim.add_const (d θ)
    rw [zero_add] at l
    exact l.prodMk_nhds tendsto_const_nhds
  · intro n
    change 0 < gap _ _ ∧ gap _ _ < _
    rw [e]
    exact (v n).1
  · exact fun n i g => (v n).2 ⟨i, (congrArg _ g.symm).trans (e n)⟩
  · exact fun i j h => inj.injective (by rw [← e, ← e, h])
  · simpa only [e, Nat.cofinite_eq_atTop]

lemma append {d} {s : ι → Sample} {s' : ℕ → Sample}
    (hs : Requests M d b s) (hs' : Requests M d b s')
    (ne : ∀ n i, (s' n).q ≠ (s i).q) :
    Requests M d b (Sum.elim s s') where
  valid
    | .inl i => hs.valid i
    | .inr n => hs'.valid n
  injective := by
    rintro (i|i) (j|j) e
    · exact congrArg _ (hs.injective e)
    · exact (ne j i e.symm).elim
    · exact (ne i j e).elim
    · exact congrArg _ (hs'.injective e)
  tends := by
    intro U hU
    have a : {i | gap d (s i).q ∉ U}.Finite := hs.tends hU
    have b : {i | gap d (s' i).q ∉ U}.Finite := hs'.tends hU
    refine ((a.image Sum.inl).union (b.image Sum.inr)).subset ?_
    rintro (i|i) h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr ⟨i, h, rfl⟩

lemma line_segment [Selection] (s : Sample) (h : s.m = 0) (y : Ward s.m)
    {r : ℝ} (hr : 0 < r) :
    ∃ f : unitInterval → Metric.closedBall y r, Continuous f ∧ Function.Injective f := by
  have : Nontrivial (Ward s.m) := h.symm ▸ Selection.nontrivial
  obtain ⟨v, e⟩ := exists_norm_eq (Ward s.m) hr.le
  have mem (t : unitInterval) : y + (t : ℝ) • v ∈ Metric.closedBall y r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, e, Real.norm_eq_abs,
      abs_of_nonneg t.prop.1]
    exact mul_le_of_le_one_left hr.le t.prop.2
  refine ⟨fun t => ⟨_, mem t⟩,
    (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk mem, ?_⟩
  have n : v ≠ 0 := norm_pos_iff.mp (e.symm ▸ hr)
  exact fun _ _ g => Subtype.ext (smul_left_injective ℝ n
    (add_left_cancel (congrArg Subtype.val g)))

lemma serial {L : Type} [TopologicalSpace L] [SecondCountableTopology L] [CompactSpace L] [T2Space L] :
    ∃ f : ℕ → L → unitInterval, (∀ n, Continuous (f n)) ∧
      (∀ k x y, (∀ n, f (n+k) x = f (n+k) y) → x = y) := by
  let := metrizableSpaceMetric L
  obtain ⟨g, hg⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := L)
  refine ⟨fun n x => g x n.unpair.1,
    fun n => (continuous_apply _).comp hg.continuous, ?_⟩
  intro k x y e
  apply hg.injective
  funext i
  specialize e (Nat.pair i k - k)
  dsimp only at e
  rwa [Nat.sub_add_cancel (Nat.right_le_pair ..), Nat.unpair_pair] at e

variable {s : ι → Sample} {s' : ℕ → Sample}

def cut (R : Range (Sum.elim s s')) : Range s where
  center i := R.center (.inl i)
  radius i := R.radius (.inl i)
  positive i := R.positive (.inl i)

local instance ballCompact {m} (y : Ward m) (r : ℝ) : CompactSpace (Metric.closedBall y r) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

lemma encode [Selection] [Countable ι] (R : Range (Sum.elim s s')) (low : ∀ n, (s' n).m = 0) :
    ∃ f : (cut R).Label → R.Track,
      Continuous f ∧ (∀ x i, f x (.inl i) = x.1 i) ∧
      (∀ k x y, (∀ n, f x (.inr (n+k)) = f y (.inr (n+k))) → x = y) := by
  choose p cp inj using fun n => line_segment (s' n) (low n) (R.center (.inr n)) (R.positive _)
  obtain ⟨g, cg, uniq⟩ := serial (L := (cut R).Label)
  refine ⟨fun x => Sum.rec x.1 (fun n => p n (g n x)),
    continuous_pi ?_, fun _ _ => rfl, fun k x y e => uniq k x y (fun n => inj _ (e n))⟩
  rintro (i|n)
  · exact (continuous_apply i).comp continuous_fst
  · exact (cp n).comp (cg n)

lemma orderZero (s : Sample) (hm : s.m = 0) (t u : Signal)
    (e : t s.q = u s.q) : s.S.jet s.m t s.x = s.S.jet s.m u s.x := by
  rw [hm]
  funext i l
  fin_cases i
  exact read_eq _ _ e

/-! ## Uniform norms -/

section Uniform

variable {I : Type} [TopologicalSpace I]

lemma moving {n : ℕ} {f : I → V 3 → Mat 3 3} {i : I} {x}
    (h : TendsCAt n (𝓝 i) f (f i) x) :
    ContinuousAt (fun z : I × V 3 => jet n (f z.1) z.2) (i, x) := by
  rw [ContinuousAt, nhds_prod_eq]
  simp only [jet, tendsto_pi_nhds]
  intro k l
  have hk : (k.val : ℕ∞ω) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [pds_ofFn (h.contDiffAt.of_le hk)]
  exact ((h.tendsto_jet k hk).eval tendsto_const_nhds).congr'
    ((h.eventually_contDiffAt hk (by simp)).mono fun _ hy => (pds_ofFn hy l).symm)

lemma steady {τ : I → Signal} {D : Set cyl} {n : ℕ}
    (h : ∀ C : Screen, C.Valid → ∃ f,
      (∀ i, ∀ x ∈ C.D, C.e x ∈ D → f i =ᶠ[𝓝 x] C.read (τ i)) ∧
      ∀ i, ∀ x ∈ C.D, C.e x ∈ closure D → TendsCAt n (𝓝 i) f (f i) x) :
    Steady D n τ := by
  intro C v K k s V
  obtain ⟨f, eq, t⟩ := h C v
  let L := K ∩ C.e ⁻¹' closure D
  have c : IsCompact L := k.of_isClosed_subset
    ((v.cd.continuousOn.mono s).preimage_isClosed_of_isClosed k.isClosed isClosed_closure)
    inter_subset_left
  have sub : V ⊆ L := fun _ a => ⟨a.1, subset_closure a.2⟩
  have e i : EqOn (C.jet n (τ i)) (jet n (f i)) V := fun x a =>
    funext fun _ => funext fun _ => (eq i x (s a.1) a.2).symm.pds_eq
  have tcp i x (a : x ∈ L) := moving (t i x (s a.1) a.2)
  have tc i x (a : x ∈ L) : ContinuousAt (jet n (f i)) x :=
    (tcp i x a).comp (continuousAt_const.prodMk continuousAt_id)
  constructor
  · intro i
    obtain ⟨R, b⟩ := c.exists_bound_of_continuousOn fun x a => (tc i x a).continuousWithinAt
    exact ⟨R, fun _ a => by rw [e i a]; exact b _ (sub a)⟩
  · refine continuous_iff_continuousAt.mpr fun i =>
      UniformFun.tendsto_iff_tendstoUniformly.mpr fun U hU => ?_
    have u : ∀ᶠ j in 𝓝 i, ∀ x ∈ L, (jet n (f i) x, jet n (f j) x) ∈ U :=
      c.eventually_forall_of_forall_eventually fun x a =>
        (Tendsto.prodMk_nhds ((tc i x a).tendsto.comp (continuous_snd.tendsto (i, x))) (tcp i x a))
          (nhds_le_uniformity _ hU)
    filter_upwards [u] with j hj x
    change (C.jet n (τ i) x, C.jet n (τ j) x) ∈ U
    rw [e i x.prop, e j x.prop]
    exact hj _ (sub x.prop)

end Uniform

lemma cover [AtlasAPI] {D K : Set cyl} (k : IsCompact K) (s : D ⊆ K) :
    Covered D := by
  choose C v x h eq using AtlasAPI.atlas
  choose L kl xl sl using fun q => exists_compact_subset (v q).isOpen (h q)
  have mem q : (C q).e '' L q ∈ 𝓝 q := by
    have e := ((v q).cd.cdAt ((v q).isOpen.mem_nhds (h q))).map_nhds_eq
      (by simp) ((v q).det _ (h q))
    rw [eq] at e
    rw [← e]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp (xl q))
  obtain ⟨t, _, st⟩ := k.elim_nhds_subcover _ (fun q _ => mem q)
  refine ⟨t, inferInstance, fun i => C i, fun i => L i, fun _ => ⟨v _, kl _, sl _⟩, ?_⟩
  intro q hq
  obtain ⟨i, it, a⟩ := mem_iUnion₂.mp (st (s hq))
  exact mem_iUnion.mpr ⟨⟨i, it⟩, a⟩

lemma Plant.covered [AtlasAPI] (P : Plant r b E) : Covered P.D :=
  cover (P.f.safe.compact_K.image_of_continuousOn
    (P.f.mark_cd.continuousOn.mono P.f.safe.K_band)) <|
      fun q a => ⟨_, P.spotK a, P.f.mark_station q⟩

lemma thick {D : Set cyl} (o : IsOpen D) (ne : D.Nonempty) : Thick D := by
  have a : (interior (Prod.fst '' (outline '' D))).Nonempty := by
    rw [image_image]
    change (interior (Prod.fst '' D)).Nonempty
    simpa [(isOpenMap_fst _ o).interior_eq]
  refine lt_of_lt_of_le ?_ (LipschitzWith.prod_fst.dimH_image_le _)
  rw [Real.dimH_of_nonempty_interior a]
  simp

lemma away (θ : sph 2) : ∃ φ, φ ≠ θ := by
  let φ : sph 2 := ⟨-θ.1, by simp [θ.2]⟩
  refine ⟨φ, fun e => ?_⟩
  have h : φ.1 ⬝ᵥ θ.1 = 1 := by rw [e]; exact θ.prop
  norm_num [φ, θ.prop] at h

/-! ## Families -/

lemma cantor_many : 𝔠 ≤ #Cantor := by simp [Cantor]

lemma cube_many : 𝔠 ≤ #Hilbert :=
  le_trans (mk_Icc_real zero_lt_one).ge (mk_le_of_injective
    (f := fun x _ => x) (fun _ _ e => congrFun e 0))

namespace Plant

variable (P : Plant r b E)
include P
variable [Wall.FGAPI] [WardAPI] [Selection]
    [ComparisonAPI] [CountAPI] [MaximalAPI]

section Release

variable {I : Type} [TopologicalSpace I] [SecondCountableTopology I] [T2Space I] {c : I → E}

lemma release {A : Type} (label : I → A) (hc : #A ≤ 𝔠)
    (many : ∀ a, 𝔠 ≤ #{i // label i = a})
    (cont : Continuous c) (mem : ∀ i, c i ∈ P.S.U) :
    ∃ Y : I → Arm X.M, Family P.L.mode r b label Y ∧ (fun i => (Y i).τ) = P.τ ∘ c := by
  obtain ⟨e⟩ := show #I ≤ #ℝ from (small_card _).trans mk_real.ge
  obtain ⟨Y, ext, t, sep, -⟩ := P.realize e mem
  have sm := P.smooth cont mem
  refine ⟨Y, ⟨ext, t.symm ▸ sm, ?_, ?_, fun a => (sep a).distinction label hc many⟩, t⟩
  · rw [t]
    refine steady fun C v => ?_
    obtain ⟨f, eq, tend⟩ := P.s.through C v
    refine ⟨f ∘ c, ?_, ?_⟩
    · intro i x hx h
      filter_upwards [v.isOpen.eventually_mem hx,
        (target v hx).eventually (P.w.isOpen.eventually_mem (P.w.strip_subset h))] with y hy a
      exact (eq _ (mem i) ⟨hy, P.w.available a⟩).trans (read_eq C _ (P.on _ a).symm)
    · intro i x hx h
      exact (tend _ (mem i) x hx (closure_mono (P.w.strip_subset.trans P.w.available) h)).reindex
        (cont.tendsto i)
  · intro U s k n hn
    rw [t]
    refine steady fun C v => ⟨_, fun _ _ _ _ => EventuallyEq.rfl, ?_⟩
    rw [k.isClosed.closure_eq]
    exact fun i x hx h => (sm.plays i C v x hx
      (P.w.span.symm ▸ Or.inr (P.w.strip_subset (s h)))).of_le hn

lemma singleton (many : 𝔠 ≤ #I) (cont : Continuous c) (mem : ∀ i, c i ∈ P.S.U) :
    ∃ Y : I → Arm X.M, Family P.L.mode r b (fun _ => ()) Y ∧ (fun i => (Y i).τ) = P.τ ∘ c :=
  P.release _ (small_card _) (fun _ => many.trans (mk_le_of_injective
    (f := fun i => ⟨i, rfl⟩) fun _ _ e => congrArg Subtype.val e)) cont mem

end Release

variable [AtlasAPI] [Lor.PathTheory] [Eikonal.API] [Geometry.TubeAPI]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsCompletelyMetrizableSpace E]

lemma prescription (hs : Requests P.L.mode r.d b s) :
    ∃ (R : Range s) (Y : R.Label → Arm X.M),
      Family P.L.mode r b Prod.fst Y ∧ Prescribes r.scar r.d b R (fun l => (Y l).τ) := by
  -- Double the requests
  have := requests_countable hs
  obtain ⟨θ, diff⟩ := away r.scar
  have hp := P.w.taper.positive θ (fun _ => diff)
  obtain ⟨u, lim, mem, ne, inj, tends⟩ := fresh hs hp
  choose S v x on eq using fun n => AtlasAPI.atlas (u n)
  let s' (n) : Sample := ⟨S n, x n, 0⟩
  have e (n) : (s' n).q = u n := eq n
  have a : Requests P.L.mode r.d b s' := {
    valid := fun n => ⟨v n, on n, (e n).symm ▸ mem n, by simp [s', Mode.Allows]⟩
    injective := by simpa only [e]
    tends := by simpa only [e]
  }
  obtain ⟨R, c, cont, C, value⟩ := P.assign (append hs a (fun n i => by rw [e]; exact ne n i))
  -- Use an encoding for the new requests
  obtain ⟨f, cf, main, aux⟩ := encode R (fun _ => rfl)
  have many (x) : 𝔠 ≤ #{l : (cut R).Label // l.1 = x} :=
    cube_many.trans (mk_le_of_injective (f := fun j => ⟨(x, j), rfl⟩)
      fun _ _ h => congrArg Prod.snd (congrArg Subtype.val h))
  obtain ⟨Y, g, τ⟩ := P.release Prod.fst (small_card _) many (cont.comp cf) (fun _ => C _)
  refine ⟨_, Y, g, ?_, θ, u, diff, hp, lim, mem, ne, inj, ?_⟩
  · intro l i
    rw [show (Y l).τ = _ from congrFun τ l, ← main]
    exact value (f l) (.inl i)
  · intro k
    have ord := UniformFun.uniformContinuous_toFun.continuous.comp g.stresses.continuous
    have t := continuous_pi (fun n => (continuous_apply (u (n+k))).comp ord)
    refine (t.isClosedEmbedding ?_).isEmbedding
    intro i j h
    refine aux k _ _ fun n => Subtype.ext (Subtype.ext ?_)
    rw [← value, ← value]
    refine orderZero (s' (n+k)) rfl _ _ ?_
    have ij : (Y i).τ (u (n+k)) = (Y j).τ (u (n+k)) := congrFun h n
    rw [show (Y i).τ = _ from congrFun τ i, show (Y j).τ = _ from congrFun τ j] at ij
    rw [e]
    exact ij

lemma supports : Supports P.L.mode r b := by
  obtain ⟨⟨c, cc, C, h⟩, ⟨d, cd, D, k⟩⟩ := Selection.select P.medium
  refine ⟨AtlasAPI.atlas, P.w.taper, P.covered,
    thick P.w.taper.open_strip P.w.taper.nonempty_strip, fun _ => P.prescription, ?_, ?_⟩
  · obtain ⟨Y, g, t⟩ := P.singleton cantor_many cc C
    exact ⟨Y, g, t.symm ▸ h⟩
  · obtain ⟨Y, g, t⟩ := P.singleton cube_many cd D
    exact ⟨Y, g, t.symm ▸ k⟩

end Plant

end Release

public section

open Future in
theorem makeTheorem [WindowAPI] [StudioAPI] [AtlasAPI] [Wall.FGAPI] [WardAPI] [Selection]
    [Lor.PathTheory] [Eikonal.API] [Geometry.TubeAPI]
    [ComparisonAPI] [CountAPI] [MaximalAPI] : Theorem where
  records {X r k} mg collapse full := by
    suffices ∀ M, Setup M r → ∃ b, Supports M r b from
      ⟨this _ ⟨mg, collapse, full⟩, this _ ⟨mg, collapse, full⟩⟩
    intro M setup
    obtain ⟨L, rfl, f, h⟩ := WindowAPI.choose setup
    obtain ⟨E, i, j, k, t, u, z, S, s⟩ := StudioAPI.build f
    obtain ⟨b, N, w⟩ := h _ s.vent _ (div_pos s.pos (by norm_num : (0:ℝ) < 4))
    let P : Release.Plant r b E := ⟨L, setup, S, N, f, s, w⟩
    exact ⟨_, P.supports⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.makeTheorem

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
