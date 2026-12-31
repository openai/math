module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.ContinuationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Continue.ContinuationWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalHorizon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Maximal.CausalMaximalExistence
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.LorGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel

/-!
# Extensions of the physical solution

Take a window in the exterior chamber and fill using a local repair
of high finite regularity. Use properness for Hausdorff gluing, the
emitter for sparks. Invoke local window variations, gluing in two
distinct ways.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix

section
namespace Physical.Continue
open SmoothBranching

open SmoothBranching.Lor

/-!
## Weld two vacuum regions along an isometric embedding
-/

lemma realize [CurvatureAPI] {k : ℕ∞ω} (hk : 2 ≤ k)
    {I : Type} [Countable I] (A : I → Region) (hA : ∀ i, (A i).Vacuum k)
    (R : ∀ i j, (A i).M → (A j).M → Prop)
    (cc : Glue.OpenCocycle (fun i => (A i).U) R)
    (compat : ∀ i j, ∃ V f, (A i).g.IsoEmb (A j).g k V (A j).U f ∧
      ∀ x ∈ (A i).U, ∀ y ∈ (A j).U, R i j x y → x ∈ V ∧ y = f x) :
    ∃ (Z : Region) (p : ∀ i, (A i).M → Z.M), Z.RicciFlat k ∧
      (∀ i, (A i).IsoEmb Z k (p i)) ∧ (∀ z ∈ Z.U, ∃ i, z ∈ p i '' (A i).U) ∧
      ∀ i j x, x ∈ (A i).U → ∀ y ∈ (A j).U, p i x = p j y ↔ R i j x y := by
  obtain ⟨Y, top, sc, t2, e, he⟩ := cc.realize fun i => (hA i).nonempty
  have changeSheet (i j) :
      let d := (e i).trans (e j).symm
      (A i).g.IsoEmb (A j).g k d.source d.target d := by
    intro d
    obtain ⟨V, f, iso, hh⟩ := compat i j
    have step (x) (hx : x ∈ d.source) : x ∈ V ∧ d x = f x := by
      have hxu := (he.source i).subset hx.1
      have hyu := (he.source j).subset ((e j).map_target hx.2)
      exact hh x hxu (d x) hyu ((he.eq hxu hyu).mp ((e j).right_inv hx.2).symm)
    exact ((iso.restrict d.open_source (fun x hx => (step x hx).1)).congr
      (fun x hx => (step x hx).2)).maps d.mapsTo
  have hk' : 2 ≤ k + 1 := hk.trans le_self_add
  let G : Glue Y (k + 1) (fun i => (A i).M) :=
    ⟨e, he.cover, le_trans (by decide) hk', fun i j => (changeSheet i j).cd⟩
  obtain ⟨g, hg⟩ := G.lor (fun i => (A i).g) changeSheet
  have iso (i) : (A i).g.IsoEmb g k (A i).U univ (e i) := by
    rw [← he.source i]
    exact (hg i).maps (mapsTo_univ ..)
  have cover (x) : ∃ i, x ∈ (e i) '' (A i).U := by
    obtain ⟨i, hx⟩ := he.cover x
    exact ⟨i, _, (he.source i).subset ((e i).map_target hx), (e i).right_inv hx⟩
  refine ⟨⟨G.mfd, g, univ⟩, fun i => e i, ?_, iso, fun x _ => cover x, fun _ _ _ hx _ hy => he.eq hx hy⟩
  have reg := G.reg.of_le hk'
  refine Lor.ricciFlat_of_locally reg isOpen_univ fun x _ => ?_
  obtain ⟨i, hi⟩ := cover x
  exact ⟨_, hi, (iso i).ricciFlat_image hk (hA i).toRicciFlat reg⟩

abbrev sheets (X Y : Region) : Bool → Region
  | false => X
  | true => Y

lemma weld [CurvatureAPI] {k : ℕ∞ω} (hk : 2 ≤ k)
    {X Y : Region} (hX : X.Vacuum k) (hY : Y.Vacuum k)
    {V : Set X.M} (neV : V.Nonempty) (sub : V ⊆ X.U) {f : X.M → Y.M}
    (iso : X.g.IsoEmb Y.g k V Y.U f)
    (closed : ∀ x ∈ X.U, ∀ y ∈ Y.U, ¬(x ∈ V ∧ f x = y) →
      ∀ᶠ z in 𝓝 (x, y), ¬(z.1 ∈ V ∧ f z.1 = z.2)) :
    ∃ (Z : Region), ∃ p q, Z.Vacuum k ∧ X.IsoEmb Z k p ∧ Y.IsoEmb Z k q ∧
      Z.U = p '' X.U ∪ q '' Y.U ∧
      ∀ x ∈ X.U, ∀ y ∈ Y.U, p x = q y ↔ x ∈ V ∧ f x = y := by
  let A := sheets X Y
  let R : ∀ i j, (A i).M → (A j).M → Prop
    | false, false => Eq
    | true, true => Eq
    | false, true => fun x y => x ∈ V ∧ f x = y
    | true, false => fun y x => x ∈ V ∧ f x = y
  have hA (i) : (A i).Vacuum k := by cases i; exact hX; exact hY
  have : Nonempty X.M := ⟨neV.choose⟩
  let g := Function.invFunOn f V
  have left : LeftInvOn g f V := iso.injOn.leftInvOn_invFunOn
  have cc : Glue.OpenCocycle (fun i => (A i).U) R := by
    constructor
    · exact fun i => (hA i).isOpen
    · rintro (_|_) <;> intros <;> rfl
    · rintro (_|_) (_|_) x _ y _ r
      · exact Eq.symm r
      · exact r
      · exact r
      · exact Eq.symm r
    · rintro (_|_) (_|_) (_|_) x _ y _ z _ a b
      all_goals simp only [R] at a b ⊢
      all_goals try subst y; assumption
      · exact iso.injOn a.1 b.1 (a.2.trans b.2.symm)
      · exact a.2.symm.trans b.2
    · rintro (_|_) (_|_)
      · exact fun {_} _ {_} _ e => ⟨id, e, continuousAt_id, Eventually.of_forall fun _ => rfl⟩
      · rintro x _ y _ ⟨hx, rfl⟩
        exact ⟨f, rfl, iso.continuousAt hx, (iso.isOpen.eventually_mem hx).mono fun _ hz => ⟨hz, rfl⟩⟩
      · rintro y _ x _ ⟨hx, rfl⟩
        have hy := mem_image_of_mem f hx
        refine ⟨g, left hx, (iso.inverse left).continuousAt hy, ?_⟩
        refine (iso.isOpen_image.eventually_mem hy).mono ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [left hx]
        exact ⟨hx, rfl⟩
      · exact fun {_} _ {_} _ e => ⟨id, e, continuousAt_id, Eventually.of_forall fun _ => rfl⟩
    · rintro (_|_) (_|_) x hx y hy n
      · exact (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds n
      · exact closed x hx y hy n
      · exact (continuous_swap.continuousAt (x := (x, y))).eventually (closed y hy x hx n)
      · exact (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds n
  obtain ⟨Z, p, ric, ii, cover, eq⟩ := realize hk A hA R cc (by
    rintro (_|_) (_|_)
    · exact ⟨_, id, hX.isoEmb_id, fun _ h _ _ e => ⟨h, Eq.symm e⟩⟩
    · exact ⟨_, f, iso, fun _ _ _ _ h => ⟨h.1, h.2.symm⟩⟩
    · refine ⟨_, g, (iso.inverse left).maps ((iso.inverse left).mapsTo.mono_right sub), ?_⟩
      rintro _ _ x _ ⟨hx, rfl⟩
      exact ⟨mem_image_of_mem f hx, (left hx).symm⟩
    · exact ⟨_, id, hY.isoEmb_id, fun _ h _ _ e => ⟨h, Eq.symm e⟩⟩)
  have union : Z.U = p false '' X.U ∪ p true '' Y.U := by
    refine Subset.antisymm ?_ (union_subset (ii false).mapsTo.image_subset (ii true).mapsTo.image_subset)
    intro z hz
    obtain ⟨(_|_), h⟩ := cover z hz
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨Z, p false, p true, ⟨ric, ?_⟩, ii false, ii true, union, eq false true⟩
  rw [union]
  refine IsConnected.union ?_ (hX.connected.image _ (ii false).continuousOn)
    (hY.connected.image _ (ii true).continuousOn)
  obtain ⟨x, hx⟩ := neV
  exact ⟨_, mem_image_of_mem _ (sub hx), _, iso.mapsTo hx,
    ((eq false true x (sub hx) _ (iso.mapsTo hx)).mpr ⟨hx, rfl⟩).symm⟩

/-!
## Join across the null edge of a window
-/

lemma advances {M : Mfd 4} {g : Lor M} {f : M → ℝ} {p : ℝ → M}
    {I : Set ℝ} {t} (ht : t ∈ I) (hp : g.TimelikeGerm p (I ∩ Ici t) t)
    (hf : g.OpticAt f (p t)) :
    ∀ᶠ s in 𝓝[I] t, t < s → f (p t) < f (p s) := by
  obtain ⟨q, e, cd, c, cp, v⟩ := hp
  have eq := e.self_of_nhdsWithin ⟨ht, self_mem_Ici⟩
  rw [eq] at hf ⊢
  let r := (jac M line f (q t) *ᵥ vel M q t) 0
  have pos : 0 < r := by
    unfold r
    rw [optRay_eq hf.good, neg_pos]
    exact hf.good.bil_causal_time hf.causal ((hf.good.time_smul_iff cp).mp v) hf.ne
  have d : HasDerivAt (f ∘ q) r t := (hasVelAt_iff_hasDerivAt line).mp
    ((hf.cd.hasJacAt (by decide)).comp_hasVelAt t (cd.hasVelAt le_rfl))
  have slope := (hasDerivAt_iff_tendsto_slope.mp d).eventually (lt_mem_nhds pos)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp slope), mem_nhdsWithin_of_mem_nhds
    (eventually_nhdsWithin_iff.mp e)] with s hs h e' l
  rw [e' ⟨hs, l.le⟩]
  specialize h l.ne'
  rwa [slope_def_field, lt_div_iff₀ (sub_pos.mpr l), zero_mul, sub_pos] at h

lemma past_of_optic [PathTheory] [PushAPI] {M : Mfd 4} {g : Lor M}
    {U S : Set M} (hg : g.Regular 1 U) (ho : IsOpen S)
    (fr : ∀ x ∈ U ∩ frontier S, ∃ f : M → ℝ, g.OpticAt f x ∧ f x = 0 ∧
      (∀ᶠ y in 𝓝 x, y ∈ S ↔ f y < 0)) :
    g.PastSet U S := by
  suffices h : ∀ x y, g.Chron U x y → y ∈ S → x ∈ S by
    intro x y c hy
    obtain ⟨z, yz, hz⟩ := ((hg.frequent_chron (hg.isOpen.mem_nhds c.right_mem)).1.and_eventually
      (ho.eventually_mem hy)).exists
    exact h _ _ (hg.pushUp.right c yz) hz
  rintro _ _ ⟨p, hp, m, rfl, rfl⟩
  refine chain_Icc (fun a b => p b ∈ S → p a ∈ S) zero_lt_one
    (fun h k a => h (k a)) ?_
  intro t ht
  have ct := hp.continuousOn t ht
  by_cases h : p t ∈ S
  · filter_upwards [ct.eventually (ho.eventually_mem h)] with s a
    exact ⟨fun _ _ => a, fun _ _ => h⟩
  suffices k : ∀ᶠ s in 𝓝[Icc 0 1] t, t < s → p s ∉ S from
    k.mono fun _ a => ⟨fun _ b => (h b).elim, fun lt b => (a lt b).elim⟩
  by_cases cl : p t ∈ closure S
  · obtain ⟨f, optic, z, e⟩ := fr (p t) ⟨m ht, cl, fun i => h (interior_subset i)⟩
    filter_upwards [advances ht (hp.right t ht) optic, ct.eventually e] with s a b l hs
    exact (b.mp hs).not_ge ((a l).le.trans' z.ge)
  · filter_upwards [ct.eventually (isClosed_closure.isOpen_compl.eventually_mem cl)] with s a
    exact fun _ b => a (subset_closure b)

namespace Window
variable {w : Window} {g : Metric} {j : ℕ}

lemma Filled.optic (h : w.Filled j g) {x} (hx : x ∈ w.edge) :
    (ofSlice g).OpticAt w.d x := by
  have he : (ofSlice g).optRay w.d x = w.normal g x := optRay_flat ..
  obtain ⟨z, pos⟩ := h.null x hx
  rw [← he] at z pos
  have hs := h.sliced x hx.1
  exact ⟨hs.good, (cdAt_iff_contDiffAt (flat 4) line).mpr
    ((h.regD x hx.1).of_le (by decide)), hs.causal_iff.mpr ⟨z.le, pos.le⟩,
    fun e => pos.ne' (congrFun e 0), z⟩

lemma Filled.approach (h : w.Filled j g) {x} (hx : x ∈ w.edge) :
    ∃ᶠ y in 𝓝 x, y ∈ w.pre := by
  intro n
  have m : IsLocalMin w.d x := by
    filter_upwards [h.openW.eventually_mem hx.1, n] with y a b
    rw [hx.2]
    exact le_of_not_gt fun e => b ⟨a, e⟩
  exact h.deriv_ne hx m.fderiv_eq_zero

open scoped Matrix.Norms.Elementwise in
lemma Filled.ricciFlat (h : w.Filled j g) : (ofSlice g).RicciFlat j w.W :=
  ricciFlat_flat.mpr ⟨regular_ofSlice h.sliced h.openW
    (fun x hx => (h.reg x hx).contDiffWithinAt), h.ric⟩

lemma Filled.edge_of_limit (h : w.Filled j g) {x} (hx : x ∈ w.W) (n : x ∉ w.pre)
    (fr : ∃ᶠ y in 𝓝 x, y ∈ w.pre) : x ∈ w.edge :=
  ⟨hx, le_antisymm (le_of_not_gt fun l =>
    fr (((h.regD x hx).continuousAt.eventually (lt_mem_nhds l)).mono
      fun _ k hy => hy.2.not_gt k)) (le_of_not_gt fun l => n ⟨hx, l⟩)⟩

variable {M : Mfd 4} {h : Lor M} {f : V 4 → M}

structure Slot (w : Window) (g : Metric) (h : Lor M) (f : V 4 → M) : Prop where
  iso : (ofSlice g).IsoEmb h 2 w.pre univ f
  sep : ∀ x ∈ w.edge, ∀ y, ∃ U ∈ 𝓝 y, ∀ᶠ z in 𝓝[w.pre] x, f z ∉ U

structure Join (w : Window) (j : ℕ) (g : Metric) (h : Lor M) (f : V 4 → M)
    (O : Set (V 4)) (Z : Region) (p : V 4 → Z.M) (i : M → Z.M) : Prop where
  high : 30 ≤ (j : ℕ∞ω)
  fill : w.Filled j g
  vac : Z.Vacuum j
  sub : O ⊆ w.W
  patch : (ofSlice g).IsoEmb Z.g j O Z.U p
  iso : h.IsoEmb Z.g j univ Z.U i
  cover : Z.U = p '' O ∪ i '' univ
  eq : ∀ x ∈ O, ∀ y, p x = i y ↔ x ∈ w.pre ∧ f x = y

variable {O : Set (V 4)}

lemma Slot.closed (s : w.Slot g h f) (fill : w.Filled j g)
    (sub : O ⊆ w.W) (x) (hx : x ∈ O) (y) (n : ¬(x ∈ O ∩ w.pre ∧ f x = y)) :
    ∀ᶠ z in 𝓝 (x, y), ¬(z.1 ∈ O ∩ w.pre ∧ f z.1 = z.2) := by
  by_cases pre : x ∈ w.pre
  · have ct : ContinuousAt (fun z => f z.1) (x, y) :=
      (s.iso.continuousAt pre).comp (continuousAt_fst (p := (x, y)))
    have ev := (ct.prodMk_nhds continuousAt_snd).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem
        (fun e => n ⟨⟨hx, pre⟩, e⟩))
    exact ev.mono fun _ e a => e a.2
  by_contra fr
  have fr' : ∃ᶠ y in 𝓝 x, y ∈ w.pre :=
    fun e => fr ((continuousAt_fst.eventually e).mono fun _ n a => n a.1.2)
  obtain ⟨U, hU, ev⟩ := s.sep x (fill.edge_of_limit (sub hx) pre fr') y
  apply fr
  filter_upwards [continuousAt_fst.eventually (eventually_nhdsWithin_iff.mp ev),
    continuousAt_snd hU] with z ez hz
  exact fun a => ez a.1.2 (a.2.symm ▸ hz)

lemma Slot.join [CurvatureAPI] (s : w.Slot g h f) (fill : w.Filled j g)
    (hh : h.Vacuum j univ) (order : 30 ≤ (j : ℕ∞ω))
    (sub : O ⊆ w.W) (op : IsOpen O) (conn : IsConnected O)
    (ex : (O ∩ w.edge).Nonempty) :
    ∃ Z p i, w.Join j g h f O Z p i := by
  have iso := (s.iso.of_le (by decide : (1:ℕ∞ω) ≤ 2)).upgrade (k := j) (by simp)
    (fill.ricciFlat.toRegular.mono fill.open_pre (fun _ a => a.1)) hh.toRegular
  obtain ⟨x, hx, e⟩ := ex
  obtain ⟨y, hy⟩ := ((fill.approach e).and_eventually (op.eventually_mem hx)).exists
  obtain ⟨Z, p, i, vac, patch, emb, cover, eq⟩ := weld (X := ⟨flat 4, ofSlice g, O⟩) (Y := ⟨M, h, univ⟩)
    (le_trans (by decide) order) ⟨fill.ricciFlat.mono op sub, conn⟩ hh
    (V := O ∩ w.pre) ⟨y, hy.2, hy.1⟩ inter_subset_left
    (iso.restrict (op.inter fill.open_pre) inter_subset_right)
    (fun x hx y _ => s.closed fill sub x hx y)
  exact ⟨Z, p, i, order, fill, vac, sub, patch, emb, cover, fun x hx y =>
    (eq x hx y trivial).trans ⟨fun a => ⟨a.1.2, a.2⟩, fun a => ⟨⟨hx, a.1⟩, a.2⟩⟩⟩

namespace Join
variable {Z : Region} {p : V 4 → Z.M} {i : M → Z.M}
variable (s : w.Join j g h f O Z p i)
include s
lemma order : 2 ≤ (j : ℕ∞ω) := le_trans (by decide) s.high

lemma mem {x} (hx : x ∈ O) : p x ∈ i '' univ ↔ x ∈ w.pre :=
  ⟨fun ⟨y, _, e⟩ => ((s.eq x hx y).mp e.symm).1,
    fun a => ⟨f x, trivial, ((s.eq x hx _).mpr ⟨a, rfl⟩).symm⟩⟩

lemma edge : Z.U ∩ frontier (i '' univ) = p '' (O ∩ w.edge) := by
  rw [s.iso.isOpen_image.frontier_eq]
  apply Subset.antisymm
  · rintro z ⟨hz, cl, n⟩
    obtain ⟨x, hx, rfl⟩ := (s.cover.subset hz).resolve_right n
    refine ⟨x, ⟨hx, s.fill.edge_of_limit (s.sub hx) (mt (s.mem hx).mpr n) ?_⟩, rfl⟩
    rw [mem_closure_iff_frequently, ← s.patch.map_nhds hx, frequently_map] at cl
    exact (cl.and_eventually (s.patch.isOpen.eventually_mem hx)).mono
      fun _ a => (s.mem a.2).mp a.1
  · rintro _ ⟨x, ⟨hx, e⟩, rfl⟩
    refine ⟨s.patch.mapsTo hx, ?_, fun a => ((s.mem hx).mp a).2.ne e.2⟩
    rw [mem_closure_iff_frequently, ← s.patch.map_nhds hx, frequently_map]
    exact ((s.fill.approach e).and_eventually (s.patch.isOpen.eventually_mem hx)).mono
      fun _ a => (s.mem a.2).mpr a.1

lemma fronts (z) (hz : z ∈ Z.U ∩ frontier (i '' univ)) :
    ∃ F : Z.M → ℝ, CdAt Z.M line 30 F z ∧ Z.g.OpticAt F z ∧ F z = 0 ∧
      (∀ᶠ y in 𝓝 z, y ∈ i '' univ ↔ F y < 0) := by
  let q := Function.invFunOn p O
  have left : LeftInvOn q p O := s.patch.injOn.leftInvOn_invFunOn
  have iq := s.patch.inverse left
  obtain ⟨x, ⟨hx, e⟩, rfl⟩ := s.edge.subset hz
  have eq : q (p x) ∈ w.edge := (left hx).symm ▸ e
  have m := mem_image_of_mem p hx
  have hd := (cdAt_iff_contDiffAt (flat 4) line).mpr (s.fill.regD _ eq.1)
  have hq := (iq.cdAt m).of_le (s.high.trans le_self_add)
  refine ⟨w.d ∘ q, hd.comp _ hq, (s.fill.optic eq).pull (hq.of_le (by decide))
    (iq.det _ m) (iq.cone _ m), eq.2, ?_⟩
  refine (iq.isOpen.eventually_mem m).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [Function.comp_apply, left hy, s.mem hy]
  exact ⟨fun a => a.2, fun a => ⟨s.sub hy, a⟩⟩

lemma past [PathTheory] [PushAPI] : Z.g.PastSet Z.U (i '' univ) :=
  past_of_optic (s.vac.toRegular.of_le (le_trans (by decide) s.order))
    s.iso.isOpen_image (fun z hz => let ⟨F, _, h⟩ := s.fronts z hz; ⟨F, h⟩)

end Join
end Window

/-!
## Sparks

Recognition of the domain of dependence by high curvature signals capable
of reaching the exit.
-/

namespace Window
variable {M : Mfd 4}

def Spark (w : Window) (h : Lor M) (f : V 4 → M) :=
  ∃ a, ∀ k : ℝ, ∃ b, k < h.kretsch b ∧ h.Causal univ a b ∧
    ∀ x ∈ w.edge, ∀ᶠ y in 𝓝[w.pre] x, h.Chron univ b (f y)

variable {h : Lor M} {f : V 4 → M} {w v : Window} {g g' : Metric} {φ : V 4 → V 4}

lemma Over.tendsto (s : w.Over g v g' φ) {x} (hx : x ∈ w.edge) :
    Tendsto φ (𝓝[w.pre] x) (𝓝[v.pre] (φ x)) :=
  ((s.cont x hx.1).mono (fun _ a => a.1)).tendsto_nhdsWithin s.iso.mapsTo

lemma Over.slot (s : w.Over g v g' φ) (a : v.Slot g' h f) :
    w.Slot g h (f ∘ φ) := by
  refine ⟨a.iso.comp s.iso, fun x hx y => ?_⟩
  obtain ⟨U, hU, e⟩ := a.sep _ (s.exits hx) y
  exact ⟨U, hU, (s.tendsto hx).eventually e⟩

lemma Over.spark (s : w.Over g v g' φ) (a : v.Spark h f) :
    w.Spark h (f ∘ φ) := by
  obtain ⟨x, H⟩ := a
  refine ⟨x, fun k => ?_⟩
  obtain ⟨b, r, c, e⟩ := H k
  exact ⟨b, r, c, fun _ hy => (s.tendsto hy).eventually (e _ (s.exits hy))⟩

namespace Join
variable [PathTheory] [PushAPI] {Z : Region} {p : V 4 → Z.M} {i : M → Z.M}
  {O : Set (V 4)} {j : ℕ}
variable (s : w.Join j g h f O Z p i)
include s

/-- Spark can illuminate the relative frontier. -/
lemma reaches {b} (r : ∀ x ∈ w.edge, ∀ᶠ y in 𝓝[w.pre] x, h.Chron univ b (f y))
    {z} (hz : z ∈ Z.U ∩ frontier (i '' univ)) :
    Z.g.Chron Z.U (i b) z := by
  have fr := (s.vac.frequent_chron (s.vac.isOpen.mem_nhds hz.1)).2
  obtain ⟨x, ⟨hx, e⟩, rfl⟩ := s.edge.subset hz
  rw [← s.patch.map_nhds hx, frequently_map] at fr
  obtain ⟨y, yz, hy, ry⟩ := (fr.and_eventually ((s.patch.isOpen.eventually_mem hx).and
    (eventually_nhdsWithin_iff.mp (r x e)))).exists
  have good := s.vac.toGoodOn
  obtain ⟨a, ha, ya⟩ := ((mem_closure_iff_frequently.mp hz.2.1).and_eventually
    (yz.eventually_right good s.vac.isOpen)).exists
  have pre := (s.mem hy).mp (s.past (ya.causal good) ha)
  rw [(s.eq y hy (f y)).mpr ⟨pre, rfl⟩] at yz
  exact (s.iso.map_chron (ry pre)).trans yz

lemma continuation [KAPI] [LimitAPI] {σ : V 3 → M}
    (hc : h.Cauchy univ (range σ)) (spark : w.Spark h f) {x} (hx : x ∈ O ∩ w.edge) :
    Continuation h univ (range σ) j Z i (p x) := by
  let D := i '' univ
  let σ' := i ∘ σ
  have eq : i '' range σ = range σ' := (range_comp i σ).symm
  have d : Z.g.PastDev Z.U D (range σ') :=
    ⟨s.vac.toGoodOn, s.vac.isOpen, s.iso.isOpen_image, s.iso.mapsTo.image_subset, s.past,
      eq ▸ Cau.Maximal.copy_cauchy s.iso hc⟩

  obtain ⟨a, H⟩ := spark
  choose b high ca r using (fun t : ℝ => H (-t⁻¹))
  let γ : ℝ → Tangent Z.M := fun t => ⟨i (b t), 0⟩
  have esc (K) (hk : IsCompact K) (sub : K ⊆ Z.U) :
      ∀ᶠ t in 𝓝[<] 0, (γ t).base ∉ K := by
    have reg := s.vac.toRegular.of_le s.order
    obtain ⟨k, hk⟩ := hk.bddAbove_image (f := Z.g.kretsch)
      (fun _ hm => (reg.kretsch_continuousAt (sub hm)).continuousWithinAt)
    filter_upwards [tendsto_inv_nhdsLT_zero.eventually (eventually_le_atBot (-k))] with t ht
    intro hm
    have le : Z.g.kretsch (i (b t)) ≤ k := hk (mem_image_of_mem _ hm)
    rw [(s.iso.of_le s.order).kretsch_iso reg (mem_univ _)] at le
    exact (high t).not_ge (le.trans (le_neg_of_le_neg ht))
  have sig : Z.g.Signal D σ' Z.U (Z.U ∩ frontier D) ∅ (-1) γ := by
    refine ⟨fun K h k => esc K h (by rwa [union_empty] at k), ?_,
      fun t _ _ hy => s.reaches (r t) hy⟩
    have good := d.good.mono d.sub
    have cap := d.cauchy.isCompact_future_inter_past good d.om isCompact_singleton
      (singleton_subset_iff.mpr (mem_image_of_mem i (mem_univ a)))
    filter_upwards [esc _ cap (inter_subset_left.trans (future_subset.trans d.sub))] with t ht
    by_contra n
    apply ht
    rw [d.cauchy.past_eq_diff good d.om]
    have c := s.iso.map_causal' Subset.rfl (mapsTo_image ..) (ca t)
    exact ⟨⟨_, rfl, c⟩, c.right_mem, n⟩
  have dom := sig.depend_eq d rfl (by norm_num)
  have exit := s.edge.symm.subset (mem_image_of_mem p hx)
  refine ⟨s.vac, s.iso, s.past, eq.symm ▸ d.acausal, eq.symm ▸ dom, ?_, ?_, exit,
    ⟨_, trivial, s.reaches (r 0) exit⟩⟩
  · rw [eq, d.acausal.horizon_eq d.good d.op (dom.symm ▸ d.om) (dom.symm ▸ d.past), dom]
  · intro z hz
    obtain ⟨F, cd, o, hz, e⟩ := s.fronts z hz
    exact ⟨F, cd, e, hz, o.causal, o.null, o.ne⟩

end Join
end Window

/-!
## Two joins
-/

section
variable {M N : Mfd 4} {h : Lor M} {l : Lor N}
variable {g g₁ g₂ : Metric} {w : Window} {j : ℕ} {x : V 4} {O : Set (V 4)}

lemma post {p} {U} (hx : x ∈ O) (hp : (ofSlice g).LocalIso h 2 O U p)
    {q D E} (hq : h.LocalIso l 2 D E q) (hm : p x ∈ D) :
    Occurs g x l E := by
  have op : IsOpen (O ∩ p ⁻¹' D) := hp.continuousOn.isOpen_inter_preimage hp.isOpen hq.isOpen
  exact ⟨O ∩ p ⁻¹' D, ⟨hx, hm⟩, _, hq.comp ((hp.restrict op inter_subset_left).maps (fun _ a => a.2))⟩

lemma via {p} {U} (hx : x ∈ O) (hp : (ofSlice g).LocalIso h 2 O U p)
    {q D E} (hq : l.IsoEmb h 2 D U q) (sub : D ⊆ E) (hm : p x ∈ q '' D) :
    Occurs g x l E :=
  let ⟨_, hx', _, _, iso, _⟩ := hq.exists_section hm
  post hx hp (iso.toLocalIso.maps (iso.mapsTo.mono_right sub)) hx'

variable [CurvatureAPI] [PathTheory] [PushAPI] [LimitAPI] [KAPI]
variable {σ : V 3 → M} {f : V 4 → M}

lemma distinct {Z Z' p i p' i'}
    (s : w.Join j g₁ h f O Z p i) (t : w.Join j g₂ h f O Z' p' i')
    (hc : h.Cauchy univ (range σ)) (spark : w.Spark h f) (hx : x ∈ O ∩ w.edge)
    (no : ¬ Occurs g₁ x h univ) (no' : ¬ Occurs g₁ x (ofSlice g₂) w.W) :
    DistinctExtensions h univ (range σ) j := by
  refine ⟨_, _, _, _, _, _, s.continuation hc spark hx, t.continuation hc spark hx, ?_, ?_⟩
  · rw [mem_closure_iff_frequently]
    intro n
    have fr := s.fill.approach hx.2
    have ct := (s.patch.continuousAt hx.1).prodMk_nhds (t.patch.continuousAt hx.1)
    refine fr (((ct.eventually n).and (s.patch.isOpen.eventually_mem hx.1)).mono ?_)
    exact fun y a b => a.1 ⟨f y, trivial, Prod.ext ((s.eq y a.2 _).mpr ⟨b, rfl⟩).symm
      ((t.eq y a.2 _).mpr ⟨b, rfl⟩).symm⟩
  · intro D sub m q iso
    have up := iso.upgrade (by decide : (2 : ℕ∞ω) ≠ ω)
      ((s.vac.toRegular.of_le s.order).mono iso.isOpen sub) (t.vac.toRegular.of_le t.order)
    obtain ⟨_, a, _, r⟩ := post hx.1 (s.patch.of_le s.order).toLocalIso up m
    rcases t.cover.subset (r.mapsTo a) with b | b
    · exact no' (via a r (t.patch.of_le t.order) t.sub b)
    · exact no (via a r (t.iso.of_le t.order) Subset.rfl b)

lemma pair [WindowAPI] (hj : 200 ≤ j)
    (vac : h.Vacuum j univ) (hc : h.Cauchy univ (range σ))
    (fill : w.Filled (j + 5) g) (edge : w.edge.Nonempty)
    (slot : w.Slot g h f) (spark : w.Spark h f) :
    DistinctExtensions h univ (range σ) j := by
  have high : 3 ≤ (j : ℕ∞ω) := by exact_mod_cast (show 3 ≤ j by omega)
  have hi : 30 ≤ (j : ℕ∞ω) := by exact_mod_cast (show 30 ≤ j by omega)
  obtain ⟨v, φ, a, b, y, e, af, bf, ao, bo, no, no'⟩ :=
    WindowAPI.pair hj fill edge (vac.toRegular.of_le high)
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp af.openW y e.1
  have m := Metric.mem_ball_self (x := y) hr
  have op := Metric.isOpen_ball (x := y) (ε := r)
  have conn := (convex_ball y r).isConnected ⟨y, m⟩
  obtain ⟨_, _, _, s⟩ := (ao.slot slot).join af vac hi sub op conn ⟨y, m, e⟩
  obtain ⟨_, _, _, t⟩ := (bo.slot slot).join bf vac hi sub op conn ⟨y, m, e⟩
  exact distinct s t hc (ao.spark spark) ⟨m, e⟩ no no'
end

/-! ## Starting window -/

open SmoothBranching.World
open scoped Matrix.Norms.Elementwise

lemma gap_normal {H : Graph.Horizon} {g : Metric} (b : H.Basic 30 (Iic 0))
    (n : H.Null g (Iic 0)) {x : V 4} (t : x 0 ∈ Iic (0:ℝ)) (e : H.gap x = 0) (s : Sliced (g x)) :
    let v := -((g x)⁻¹ *ᵥ fun i => pd i H.gap x)
    bil (g x) v v = 0 ∧ 0 < v 0 := by
  let p := fun i => pd i H.gap x
  intro v
  have eq (u) : p ⬝ᵥ u = fderiv ℝ H.gap x u := by
    rw [dotProduct_comm, fderiv_apply_eq_sum_pd]; rfl
  have id (u) : bil (g x) v u = -fderiv ℝ H.gap x u := by
    unfold v
    rw [bil_neg_left, s.bil_raise_left, ← eq]
  have cv : (Cone.ofSlice (g x)).causal v :=
    s.good.mono_iff.mp (fun u c => (eq u).symm ▸ n.outflow t e c)
  constructor
  · have c := n.causal t (b.rad_mark t)
    have z := b.deriv_gap_cyl (by decide) (uniqueDiffOn_Iic _) t (b.rad_mark t)
    have u0 := b.deriv_cyl_time (by decide) t (b.rad_mark t)
    rw [b.cyl_mark t e] at c z
    refine s.good.bil_zero cv (fun tim => ?_)
    have k := s.good.bil_time_causal tim c (fun u => zero_ne_one ((congrFun u 0).symm.trans u0))
    exact k.ne (by change bil (g x) v _ = _; rw [id, z, neg_zero])
  · refine s.causal_pos cv fun h => ?_
    have r := RadGraph.fderiv_gap_ray (b.reg.sp_ne t e)
      ((b.reg.cd_gap_zero t e).differentiableAt (by decide))
    have i := id (tx 0 (angle (sp x)))
    rw [h, bil_zero_left, r] at i
    norm_num at i

variable {f : News}

lemma chamber_window (a : Hearth) {j : ℕ} (cert : ∃ k ≥ 100, CoreOut.Cert k a.c)
    (zero : a.c.lam = 0) (high : CoreOut.Windowable a.c j) :
    ∃ g W, let w : Window := ⟨W, a.c.h.gap⟩
      W ⊆ eCoords ∧ w.edge.Nonempty ∧ w.Filled (j + 5) g ∧
      EqOn (ofSlice g).cone (ofSlice a.c.repaired).cone w.pre := by
  obtain ⟨k, hk, cert⟩ := cert
  have H := cert.horizon.of_le
    (by exact_mod_cast (by omega : 30 ≤ k+1) : (30:ℕ∞ω) ≤ _)
  obtain ⟨g, x, env, e, cd, good⟩ := high
  rw [zero] at good
  obtain ⟨W, sub, o, m⟩ := mem_nhds_iff.mp
    (inter_mem env ((cd.eventually (WithTop.coe_injective.ne (WithTop.natCast_ne_top _))).and good))
  refine ⟨g, W, fun _ hy => (sub hy).1, ⟨x, m, e⟩, ⟨o, ?_,
    fun _ hy => (sub hy).2.1, fun _ hy => (sub hy).2.2.1,
    fun _ hy => (sub hy).2.2.2.1.trans (zero_smul ..), ?_⟩, ?_⟩
  · intro y hy
    have h := (sub hy).1
    exact H.reg.cd_gap h.1 (rad_pos_iff.mp (rim_pos.trans_le h.2.1))
  · rintro y ⟨hy, e⟩
    change a.c.h.gap y = 0 at e
    have s := (sub hy).2.2.1
    unfold Window.normal
    rw [(sub hy).2.2.2.2 e.le] at s ⊢
    exact gap_normal H cert.null_ge (sub hy).1.1 e s
  · rintro y ⟨hy, e⟩
    exact congrArg Cone.ofSlice (((sub hy).2.2.2.2 e.le).trans
      (cert.agrees (sub hy).1 e.le).symm)

lemma slot_spark [PathTheory] [PushAPI] [KAPI]
    {S : Scene} {p : Place S.N} {d : Deck S}
    (r : S.Restored p f) (proper : d.Proper p) (em : Emission S.g S.R S.a S.γ)
    {w : Window} {g : Metric} {e : V 4 → S.N}
    (iso : (ofSlice g).IsoEmb S.g 2 w.pre S.R e)
    (edge : MapsTo e w.edge S.CH)
    (ct : ∀ x ∈ w.edge, ContinuousAt e x) :
    w.Slot g p.g (p.e ∘ e) ∧ w.Spark p.g (p.e ∘ e) := by
  have tends (x) (hx : x ∈ w.edge) : Tendsto e (𝓝[w.pre] x) (𝓝[S.R] (e x)) :=
    (ct x hx).continuousWithinAt.tendsto_nhdsWithin iso.mapsTo
  have i := r.iso.of_le (by decide : (2 : ℕ∞ω) ≤ 40)
  refine ⟨⟨i.comp iso, ?_⟩, ?_⟩
  · intro x hx y
    have h := edge hx
    obtain ⟨U, hy, ev⟩ := proper.separated y (e x)
      ⟨S.EA h.1.2, fun k => h.2 ((S.D_early h.1.2).mp k.1)⟩
    exact ⟨U, hy, (tends x hx).eventually ev⟩
  · obtain ⟨t, ht⟩ : (S.I true).Nonempty := nonempty_Ioo.mpr (r.a_neg true)
    refine ⟨p.e (S.emit true t), fun k => ?_⟩
    obtain ⟨s, ks, h⟩ := ((em.high true k).and_eventually
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2))).exists
    have hs : s ∈ S.I true := ⟨ht.1.trans h.1, h.2⟩
    have m := em.emits true
    have ms : S.emit true s ∈ S.R := m.mem _ hs
    refine ⟨p.e (S.emit true s), ?_, ?_, ?_⟩
    · rw [i.kretsch_iso (r.regularM.of_le (by decide)) ms]
      exact ks
    · exact i.map_causal ((m.geo.causalOn m.causal).causal_of_le m.mem h.1.le
        (ordConnected_Ioo.out ht hs))
    · intro x hx
      have ev := r.outflow.eventually_right (r.reaches true s hs _ (edge hx))
      filter_upwards [((tends x hx).mono_right (nhdsWithin_mono _ r.RA)).eventually ev,
        self_mem_nhdsWithin] with y c hy
      apply i.map_chron
      rw [← r.same.chron]
      exact r.pastR.chron r.goodOn c (iso.mapsTo hy)

public theorem continuationAPI [PathTheory] [PushAPI] [LimitAPI] [CurvatureAPI]
    [KAPI] [WindowAPI] : ContinuationAPI where
  distinct {j a beacon b u f m p σ} hj zero high h r mg proper := by
    obtain ⟨g, W, sub, ex, fill, eq⟩ := chamber_window a h.cert zero high
    let w : Window := ⟨W, a.c.h.gap⟩
    have incl : w.pre ⊆ interior a.trim.phys :=
      interior_maximal (fun _ x => ⟨sub x.1, x.2⟩) fill.open_pre
    have iso := (h.isoE.mono fill.open_pre incl
      (h.isoE.mapsTo.mono incl u.scene.dawnR)).of_le
      (by decide : (2:ℕ∞ω) ≤ 40)
    have iso := iso.congr_cone eq (fun _ _ => rfl)
    have edge : MapsTo u.rear w.edge u.scene.CH := by
      rw [h.incidence.eq_edge]
      exact fun x hx => Or.inl (Or.inl ⟨x, ⟨sub hx.1, hx.2⟩, rfl⟩)
    have ct (x) (hx : x ∈ w.edge) : ContinuousAt u.rear x :=
      (u.seat.panel.continuousAt (h.seat.source_panel
        (Panel.switch_core ⟨sub hx.1, hx.2.le⟩))).comp continuous_switch.continuousAt
    obtain ⟨slot, spark⟩ := slot_spark r proper h.emission iso edge ct
    exact pair hj (mg.toVacuum.of_le (WithTop.coe_le_coe.mpr le_top)) mg.cauchy fill ex slot spark

end Physical.Continue
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Physical.Continue.continuationAPI
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
