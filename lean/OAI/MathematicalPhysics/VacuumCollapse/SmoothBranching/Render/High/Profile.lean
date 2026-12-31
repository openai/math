module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Ghost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.HighMacroAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev

/-!
# Compact family of reference patches
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith

open Ultra Cyl Filter Set Damping
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

/-- Slightly weaker tracking condition, useful in parameter choices by
diagonalization. -/
abbrev Ambient (c : Mode) (p k : ℕ) (K : Set Data) (d : Hy Data) :=
  Tracks p (dataC c (baseReg c k - 1)) K d

/-- Common domain of estimates for the high part of the parametrix
(data and principal increment). -/
structure Field (c : Mode) (p k : ℕ) (K : Set Data) (d : Hy Data) (j : Hy Tensor) : Prop where
  near : Ambient c p k K d
  tiny : j ≺₀g[metricH baseLevel] 1

/-- Set of reference patches. -/
def shelf (K : Set Data) : Set Page :=
  {P | ∃ d ∈ K, ∃ i : ℤ, page d 0 i = P}

variable {c : Mode} {p k : ℕ} {K : Set Data} {d : Hy Data} {j : Hy Tensor}
  {n : ℕ}

lemma ambient_of (h : NearData c p k K d) : Ambient c p k K d :=
  h.drop (dataC_drop (Nat.sub_le _ _))

lemma field_zero (h : Ambient c p k K d) : Field c p k K d 0 :=
  ⟨h, hLoc_valid.evValid.zero⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma TracksField.ascoli {f : Hy (V 4 → E)} {g : V 4 → E}
    (hf : f ≲g[cdGauge (n+1)] 1) (hn : Near (𝓝 g) f) :
    TracksField uf n @f g := by
  obtain ⟨_, _, h⟩ := cdGauge_solid.valid.evValid.bound_one.mp hf
  exact ⟨fun hx => cd_ascoli hn h _ hx,
    h.mono fun h x hx => ((CdBall.lower h n.le_succ).isCd.2 hx)⟩

end

/-- Raw tracking (before establishing metric/gauge conditions). -/
structure Raw (n : ℕ) (P : Hy Page) (Q : Page) : Prop where
  g : TracksField uf (n+1) (fun _ => P.g) Q.g
  h : TracksField uf n (fun _ => P.h) Q.h
  b : TracksField uf (n+1) (fun _ => P.b) Q.b

lemma Field.raw [SpaceHAPI] (hf : Field c p k K d j) (hs : Setup c p k K)
    (i : Hy ℤ) (hn : n + 5 ≤ baseLevel) :
    ∃ Q ∈ shelf K, Raw n (page d j i) Q := by
  obtain ⟨r, _, a, ha, ht⟩ := hf.near.shadow_any dataC_solid hs.hp i
  have ht' : Tendsto (fun (_ : UIdx) => scroll i d) uf (𝓝 (scroll r a)) := ht
  have hb := (dataC_drop (c := c) (m := n+1+1)
    (by have := hs.le_baseReg; omega)).gbound (dataC_solid.gbound_scroll hf.near.bound i)
  refine ⟨page a 0 r, ⟨a, ha, r, rfl⟩,
    .ascoli (hb.map (.of_forall fun _ h => h.1.1)) ht'.fst_nhds.fst_nhds,
    ?_, .ascoli (hb.map (.of_forall fun _ h => h.2.2)) ht'.snd_nhds.snd_nhds⟩
  have hj := cdGauge_solid.gbound_scroll ((drop_hLoc_cd (k := n+1)
    (by exact_mod_cast (show n + 1 + 4 ≤ baseLevel + 1 by omega))).gbound hf.tiny) i
  change TracksField uf n _ (scroll r 0)
  rw [map_zero]
  exact .ascoli hj.bound (cdGauge_solid.near_zero hj)

abbrev Pixel := EAlg.Ten ℝ × EAlg.Ten ℝ × Block

def pixel (d : Data) (j : Tensor) (x : V 4) : Pixel :=
  (d.1.1 x, j x, d.2.2 x)

def Page.pixel (P : Page) (x : V 4) : Pixel :=
  (P.g x, P.h x, P.b x)

lemma page_pixel (d : Data) (j : Tensor) (i : ℤ) (x : V 4) :
    (page d j i).pixel x = pixel d j (dy i x) := rfl

def palette (K : Set Data) : Set Pixel :=
  {r | ∃ d ∈ K, ∃ x, x ≠ 0 ∧ pixel d 0 x = r}

lemma shelf_pixel {Q : Page} (hQ : Q ∈ shelf K) {x : V 4} (hx : x ≠ 0) :
    Q.pixel x ∈ palette K := by
  obtain ⟨a,ha,i,rfl⟩ := hQ
  exact ⟨a, ha, dy i x, by simpa, rfl⟩

lemma Raw.pixel {P : Hy Page} {Q : Page} (h : Raw n P Q) {x : Hy (V 4)}
    {y : V 4} (hx : Near (𝓝 y) x) (hy : y ≠ 0) :
    Near (𝓝 (Q.pixel y)) (P.pixel x) :=
  ((h.g.tends hy).tendsto_apply hx).prodMk_nhds
    (((h.h.tends hy).tendsto_apply hx).prodMk_nhds ((h.b.tends hy).tendsto_apply hx))

section
variable {E : Type*} [TopologicalSpace E] {S : Set E}

lemma cluster (hc : IsCompact S) {x : Hy E} (hx : Ev (x ∈ S)) :
    ∃ y ∈ S, Near (𝓝 y) x :=
  isCompact_iff_ultrafilter_le_nhds'.mp hc (ultra.map @x) hx

lemma compact_of_cluster [TopologicalSpace.PseudoMetrizableSpace E]
    (h : ∀ x : Hy E, Ev (x ∈ S) → ∃ y ∈ S, Near (𝓝 y) x) :
    IsCompact S := by
  refine isCompact_iff_isSeqCompact.mpr fun x hx => ?_
  obtain ⟨y,hy,ht⟩ := h (x UIdx.index) (.of_forall (hx _))
  exact ⟨y,hy,(MapClusterPt.of_comp (tendsto_atTop.2 ev_index)
    (Tendsto.mapClusterPt ht)).tendsto_subseq⟩
end

lemma Field.pixel_near [SpaceHAPI] (hf : Field c p k K d j) (hs : Setup c p k K)
    {x : Hy (V 4)} (hx : Ev (x ≠ 0)) :
    ∃ r ∈ palette K, Near (𝓝 r) (pixel d j x) := by
  obtain ⟨m,hm⟩ := ev_exists.mp (hx.mono fun h => exists_dy_mem_band h 0 zero_lt_one)
  obtain ⟨y,hy,ht⟩ := cluster (isCompact_band ..) hm
  obtain ⟨Q,hQ,h⟩ := hf.raw hs (-(m*1)) (n := 0) (by rw [baseLevel_eq]; decide)
  exact ⟨_, shelf_pixel hQ (mem_band.mp hy).1,
    by simpa only [page_pixel, dy_neg_dy] using h.pixel ht (mem_band.mp hy).1⟩

lemma compact_palette [SpaceHAPI] (hs : Setup c p k K) : IsCompact (palette K) := by
  refine compact_of_cluster fun r hr => ?_
  obtain ⟨d,h⟩ := ev_exists.mp hr
  obtain ⟨x,hx⟩ := ev_exists.mp h.right
  obtain ⟨s,h₁,h₂⟩ :=
    (field_zero (ambient_of (hs.near h.left))).pixel_near hs hx.left
  exact ⟨s,h₁,Tendsto.congr' hx.right h₂⟩

def Color (q : Pixel) :=
  Lorentz (EAlg.mat q.1) ∧ Lorentz (EAlg.mat (q.1 + q.2.1)) ∧ q.2.2.Pos

lemma isOpen_color : IsOpen {q | Color q} := by
  have h : IsOpen {g | Lorentz (EAlg.mat g)} := by
    simpa only [preimage_ofPred_eq, EAlg.isSymm_mat, true_implies] using
      isOpen_lorentz.preimage EAlg.mat.continuous
  exact (h.preimage continuous_fst).inter
    ((h.preimage (continuous_fst.add continuous_snd.fst)).inter
      (Block.isOpen_pos.preimage continuous_snd.snd))

lemma color_palette (hs : Setup c p k K) {q : Pixel} (hq : q ∈ palette K) :
    Color q := by
  obtain ⟨a,ha,x,hx,rfl⟩ := hq
  have h := (hs.good ha x hx).toLorentz
  exact ⟨h, by simpa [pixel], hs.pos ha hx⟩

lemma shelf_color (hs : Setup c p k K) {P : Page} (hP : P ∈ shelf K)
    {x : V 4} (hx : x ≠ 0) : Color (P.pixel x) :=
  color_palette hs (shelf_pixel hP hx)

lemma Field.pixel_eventually [SpaceHAPI] (hf : Field c p k K d j)
    (hs : Setup c p k K) {S : Set Pixel} (h : palette K ⊆ interior S) :
    Ev (∀ x, x ≠ 0 → pixel d j x ∈ S) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨q,hq,ht⟩ := hf.pixel_near hs hx
  exact ht (mem_interior_iff_mem_nhds.mp (h hq))

/-- A compact range of fiber data for all general (non-reference) patches. -/
structure Swatch (S : Set Pixel) : Prop where
  compact : IsCompact S
  color {q} : q ∈ S → Color q

structure Scene (K : Set Data) (S : Set Pixel) : Prop extends Swatch S where
  contains : palette K ⊆ interior S

lemma scene [SpaceHAPI] (hs : Setup c p k K) : ∃ S, Scene K S := by
  obtain ⟨S,hc,hp,h⟩ := exists_compact_between (compact_palette hs)
    isOpen_color (fun _ => color_palette hs)
  exact ⟨S,⟨hc,fun hp => h hp⟩,hp⟩

lemma Field.page_mem [SpaceHAPI] (hf : Field c p k K d j)
    (hs : Setup c p k K) (i : Hy ℤ) {S : Set Pixel} (h : Scene K S) :
    Ev (∀ x, x ≠ 0 → (page d j i).pixel x ∈ S) :=
  (hf.pixel_eventually hs h.contains).mono fun h x hx =>
    page_pixel .. ▸ h _ (by simpa)

def Page.Lit (P : Page) : Prop :=
  ∀ x, x ≠ 0 → Color (P.pixel x)

lemma shelf_lit (hs : Setup c p k K) {P : Page} (hP : P ∈ shelf K) : P.Lit :=
  fun _ hx => shelf_color hs hP hx

lemma Page.Lit.domain {P : Page} (h : P.Lit) {x} (hx : x ≠ 0) : Fiber.Valid (P.g x) (P.b x) :=
  Fiber.valid (h x hx).1 (h x hx).2.2

lemma Page.Lit.aligned {P : Page} (h : P.Lit) : P.Aligned :=
  fun x hx => Fiber.valid (h x hx).2.1 (h x hx).2.2

lemma Raw.tracks {u : Hy Page} {P : Page} (h : Raw n u P)
    (hn : P.replaceB = none) (hn' : ∀ i, (@u i).replaceB = none)
    (hp : P.Lit) (hu : Ev u.Lit) :
    Page.Tracks uf n @u P :=
  .of_raw h.g h.h h.b (fun _ hx => (hp.domain hx).nd)
    (hu.mono fun hu _ hx => (hu.domain hx).nd)
    hn hn' hp.aligned (hu.mono fun hu => hu.aligned)

/-- Pointwise passage to a reference patch. -/
lemma Field.tracks [SpaceHAPI] (hf : Field c p k K d j) (hs : Setup c p k K)
    (i : Hy ℤ) (hn : n + 5 ≤ baseLevel) :
    ∃ P ∈ shelf K, Page.Tracks uf n (fun _ => page d j i) P := by
  obtain ⟨S,h⟩ := scene hs
  obtain ⟨P,hp,hP⟩ := hf.raw hs i hn
  have hn : P.replaceB = none := by
    obtain ⟨_, _, _, rfl⟩ := hp
    rfl
  exact ⟨P,hp,hP.tracks hn (fun _ => rfl) (shelf_lit hs hp)
    ((hf.page_mem hs i h).mono fun hu x hx => h.color (hu x hx))⟩

structure Reference (n : ℕ) (P : Page) : Prop where
  g : IsCd n P.g
  b : IsCd n P.b
  zero : P.h = 0
  lit : P.Lit
  noneB : P.replaceB = none

lemma reference (hs : Setup c p k K) (hn : ∀ a ∈ K, (dataC c n).mem a)
    {P : Page} (hp : P ∈ shelf K) :
    Reference n P := by
  have hl := shelf_lit hs hp
  obtain ⟨a,ha,i,rfl⟩ := hp
  obtain ⟨_,hb⟩ := hn a ha
  exact ⟨(CdBall.isCd hb.1.1).recenter i, (CdBall.isCd hb.2.2).recenter i,
    map_zero (scroll i), hl, rfl⟩

lemma shelf_reference (hs : Setup c p k K) {P} (hp : P ∈ shelf K) :
    Reference (baseReg c k) P :=
  reference hs (fun _ => hs.mem) hp

lemma Reference.of_le {P : Page} (h : Reference n P) {n'} (hn : n' ≤ n) :
    Reference n' P :=
  ⟨h.g.of_le (by exact_mod_cast hn), h.b.of_le (by exact_mod_cast hn), h.zero, h.lit, h.noneB⟩

lemma Reference.fixed {P : Page} (h : Reference (n+1) P) :
    Page.Tracks uf n (fun _ => P) P :=
  Raw.tracks (u := P)
    ⟨.fixed (fun _ => h.g.contDiffAt),
      .fixed (fun _ _ => by rw [h.zero]; exact contDiffAt_const),
      .fixed (fun _ => h.b.contDiffAt)⟩
    h.noneB (fun _ => h.noneB) h.lit (.of_forall h.lit)

lemma Reference.flux [Gravity.API] {P : Page} (h : Reference 1 P) (cfg : Config) :
    (P.model cfg).Flux := by
  rcases P with ⟨g,t,b,B⟩
  have hB : B = none := h.noneB
  subst B
  have he : t = 0 := h.zero
  subst t
  exact Page.flux (fun _ => h.lit.domain) (by simpa using h.g)
    (by simpa using h.b) cfg

lemma shelf_damping [HamAPI] (hs : Setup c p k K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ P ∈ shelf K, HamiltonBound δ C k P.met := by
  let L := (fun a : Data => a.1.1) '' K
  have h₂ : 2 ≤ baseReg c k := by have := hs.le_baseReg; omega
  have hL : (cdGauge 2).Compact L :=
    ((dataC_drop h₂).compact hs.compact).image
      (fun _ ha => by obtain ⟨r,h⟩ := (dataC_drop h₂).mem (hs.mem ha); exact ⟨r,h.1.1⟩)
      (fun _ _ ε hε => ⟨ε,hε,fun _ _ h => h.1.1⟩)
  obtain ⟨δ,C,hδ,hC,h⟩ := HamAPI.hamilton_compact (k := k) hL (by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨(hs.damped ha).of_le (by omega), p, hs.hp, (hs.loops ha).fst.fst.echo⟩)
  refine ⟨δ,C,hδ,hC,fun P hp => ?_⟩
  rw [Page.met, (shelf_reference hs hp).zero, add_zero]
  obtain ⟨a,ha,i,rfl⟩ := hp
  exact h a.1.1 ⟨_,ha,rfl⟩ i

lemma roster [SpaceHAPI] [Gravity.API] [HamAPI] (hs : Setup c p k K) :
    Roster k (shelf K) := by
  have := hs.le_baseReg
  refine ⟨?_, ?_,
    (fun _ hp => ((shelf_reference hs hp).of_le (by omega)).fixed),
    ?_⟩
  · intro u hu
    choose a ha i hi using hu
    rw [← funext hi]
    exact (field_zero (ambient_of (hs.near (.of_forall (ha ‹_›))))).tracks (n := 4) hs (i ‹_›)
      (by rw [baseLevel_eq]; decide)
  · let f := fun q : Pixel => (q.1 + q.2.1, q.2.2)
    refine ⟨f '' palette K, (compact_palette hs).image (by unfold f; fun_prop), ?_,
      (fun _ hp _ hx => ⟨_, shelf_pixel hp hx, rfl⟩)⟩
    rintro _ ⟨q,hq,rfl⟩
    exact Fiber.valid (color_palette hs hq).2.1 (color_palette hs hq).2.2
  · obtain ⟨a,C,ha,hC,h⟩ := shelf_damping hs
    exact ⟨a,C,ha,hC,fun _ hp => ⟨_, Insured.unit
      ((shelf_reference hs hp).of_le (by omega)).flux (h _ hp)⟩⟩

/-- Transfer target for every reference patch (per sign, at all levels). -/
structure Aim (k : ℕ) (K : Set Data) (δ : ℝ) (cfg : Config) : Prop where
  pos : 0 < δ
  valid : cfg.Valid
  target (P : Page) : P ∈ shelf K → ∀ s ∈ Icc 0 (k : ℝ), Transfer P cfg s (δ / (cfg.w + 1))

lemma aim [SpaceHAPI] [Gravity.API] [HamAPI] (hs : Setup c p k K) {δ : ℝ} (hδ : 0 < δ)
    (st : Micro.Stencil 4) : ∃ cfg, Aim k K δ cfg ∧ cfg.stencil = st := by
  obtain ⟨cfg,hv,he,h⟩ := (roster hs).choose hδ st
  exact ⟨_,⟨hδ,hv,h⟩,he⟩

/-! ## Countable envelope

The reference condition uses infinitesimal tracking of all values.
To diagonalize uniform parameters we need a countable set of tests. -/

open TopologicalSpace

private lemma by_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [SeparableSpace X] [Nonempty X] {f g : X → Y} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ n, f (denseSeq X n) = g (denseSeq X n)) :
    f x = g x := by
  by_contra hn
  obtain ⟨_,he,n,rfl⟩ := mem_closure_iff_nhds.mp (denseRange_denseSeq X x)
    _ ((hf.prodMk_nhds hg).eventually (isOpen_ne_fun continuous_fst continuous_snd
      |>.eventually_mem hn))
  exact he (h n)

private abbrev Code := ℕ → (EAlg.Ten ℝ × ℝ) × EAlg.Ten ℝ × Block

private def readout (a : Data) (t : ℕ) :=
  let x := denseSeq (V 4) t
  let z := denseSeq (V 3 × V 3) t
  ((a.1.1 x, a.1.2 z.1 z.2), a.2.1 x, a.2.2 x)

private lemma read_continuous : Continuous readout :=
  continuous_pi fun _ =>
    ((continuous_apply _ |>.comp continuous_fst.fst).prodMk
      (continuous_apply _ |>.comp (continuous_apply _ |>.comp continuous_fst.snd))).prodMk
      ((continuous_apply _ |>.comp continuous_snd.fst).prodMk
        (continuous_apply _ |>.comp continuous_snd.snd))

private lemma read_inj {a b : Data} (ha : (dataC c n).mem a) (hb : (dataC c n).mem b)
    (h : readout a = readout b) : a = b := by
  have field {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f g : V 4 → E} {r s} (hf : CdBall n f r) (hg : CdBall n g s)
      (h : ∀ k, f (denseSeq _ k) = g (denseSeq _ k)) : f = g := by
    funext x
    by_cases hx : x = 0
    · rw [hx, hf.isCd.at_zero, hg.isCd.at_zero]
    · exact by_dense (hf.isCd.continuousAt hx) (hg.isCd.continuousAt hx) h
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  refine Prod.ext (Prod.ext (field ha.1.1 hb.1.1
    (fun k => congrArg (·.1.1) (congrFun h k))) ?_) (Prod.ext
      (field ha.2.1.2 hb.2.1.2 (fun k => congrArg (·.2.1) (congrFun h k)))
      (field ha.2.2 hb.2.2 (fun k => congrArg (·.2.2) (congrFun h k))))
  have a' := ha.1.2.2.isPhase
  have b' := hb.1.2.2.isPhase
  funext x
  by_cases hx : x = 0
  · subst x
    exact a'.at_zero.trans b'.at_zero.symm
  · exact funext fun y => by_dense (x := (x,y))
      (a'.contDiffAt hx).continuousAt (b'.contDiffAt hx).continuousAt
      (fun k => congrArg (·.1.2) (congrFun h k))

structure Envelope (c : Mode) (p k : ℕ) (K : Set Data) (t : ℝ → Data → Prop) : Prop where
  outer {d : Hy Data} : NearData c p k K d → ∀ ε > (0:ℝ), Ev (t ε d)
  inner {d : Hy Data} {ε : Hy ℝ} : ε ≺ 1 → Ev (t ε d) → Ambient c p k K d

private lemma envelope_aux (hs : Setup c p k K) (C : ℝ)
    (hb : ∀ ⦃d : Hy Data⦄, NearData c p k K d → Ev (dataC c (baseReg c k - 1) d C))
    (extract : ∀ ⦃d : Hy Data⦄, d ≲g[dataC c (baseReg c k - 1)] 1 →
      ∃ b, (dataC c 0).mem b ∧ Near (𝓝 b) d) :
    ∃ t, Envelope c p k K t := by
  let := metrizableSpaceMetric Code
  let w := fun a => (readout a : Code)
  refine ⟨(fun ε d => dataC c (baseReg c k - 1) d C ∧
    ∀ i : ℤ, ∃ a ∈ K, dist (w (scroll (i*p) d)) (w a) < ε), ?_, ?_⟩
  · intro d hd ε he
    refine (hb hd).and (ev_forall.mpr fun i => ?_)
    obtain ⟨a,ha,h⟩ := hd.shadow i
    exact ev_exists.mpr ⟨a, (.and (.of_forall ha) ((read_continuous.tendsto a).comp h
      (Metric.ball_mem_nhds (w a) he)))⟩
  · intro d ε he hd

    have h : d ≲g[dataC c (baseReg c k - 1)] 1 :=
      (GBound.of_ball hd.left).trans_base (.const _)
    refine ⟨h, fun i => ?_⟩
    obtain ⟨b,hb,tb⟩ := extract (dataC_solid.gbound_scroll h (i*p))
    obtain ⟨x,hx⟩ := ev_exists.mp (ev_forall.mp hd.right i)
    obtain ⟨a,ha,ta⟩ := (hs.near hx.left).here
    have h' : b = a :=
      read_inj hb ((dataC_drop (by omega)).mem (hs.mem ha))
        (dist_le_zero.mp (le_of_tendsto_of_tendsto
          (((read_continuous.tendsto _).comp tb).dist ((read_continuous.tendsto _).comp ta))
          ((Asymptotics.isLittleO_one_iff _).mp he.little.littleO) (hx.right.mono fun h => h.le)))
    exact ⟨b,h' ▸ ha,tb⟩

theorem envelope (hs : Setup c p k K) : ∃ t, Envelope c p k K t := by
  obtain ⟨C, -, hb⟩ := hs.uniform_bound
  exact envelope_aux hs C hb (fun _ h => (dataC_localPair (by have := hs.le_baseReg; omega)).extract h)

/-! ## Box regularity in parameter fields -/

open Chart Micro
open scoped SystemCache

variable {q : Hy SqBox} {s t : ℝ}

namespace SqOp

lemma sum {ι : Type} {F : Hy (Cu (ι → Endo))} (T : Finset ι)
    (hd : Budget.base.PowClosed q.dim)
    (h : ∀ i, SqOp q s t (F i)) : SqOp q s t (∑ i ∈ T, F i) := by
  classical
  induction T using Finset.induction with
  | empty => simpa using const (a := s) (b := t) hd RBd.zero
  | insert i T hi ht => simpa [hi] using (h i).add ht

variable [QuantAPI] [SignCompareAPI] [SignSymbolAPI]

lemma pmul (hd : Budget.base.PowClosed q.dim) (s : ℝ) (p : ParaCfg 4)
    {a : Hy (Cu (V 4 → RM))}
    (ha : a ≲g[(torGauge (sob 50000)).box q] 1) :
    SqOp q s s (p.pmul (fun x => cpx (a x))) := by
  let L := (p.pmul.restrictScalars ℝ) ∘ₗ cpx.toLinearMap.compLeft (V 4)
  exact ⟨hd, ha.box_map (opGauge_evValid ..) L (fun f hf =>
    BOp.of_ord (quant_pmul (.standard p _) le_rfl (cpx_tor hf)).ord)⟩

lemma para (hd : Budget.base.PowClosed q.dim) (s : ℝ) (p : ParaCfg 4)
    {D : Hy (Cu DiffOp)}
    (ha : ∀ i j, D.a i j ≲g[(torGauge (sob 50000)).box q] 1)
    (hb : ∀ i, D.b i ≲g[(torGauge (sob 50000)).box q] 1) :
    SqOp q (s+2) s (D.op p) := by
  have v (i : Slot) : OrdOp Budget.base 1 (vdiffOp (I := Pol) i) :=
    (Quant.vdiff (g := 0) i).ord
  have vn (i : Slot) : SqOp q (s+1) s (-vdiffOp i) :=
    const hd (.of_ord (Quant.vdiff (g := 0) i).neg.ord)
  simp only [DiffOp.op_def]
  refine add (sum _ hd (fun i => sum _ hd (fun j => ?_))) (sum _ hd (fun i => ?_))
  · exact (pmul hd s p (ha i j)).comp ((vn i).comp (const hd (.of_ord (v j))))
  · exact (pmul hd s p (hb i)).comp (vn i).down

end SqOp

lemma coeff_map {E F : Type} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (q : SqBox) (L : E →ₗ[ℝ] F) (u : Finset ℕ) (x : Cu E) :
    q.coeff u (L x) = L (q.coeff u x) := by
  rw [Ultra.Box.coeff, Ultra.Box.coeff, map_smul, map_cdif]

private lemma coeff_class {q : SqBox} {u : Finset ℕ} (hu : u ⊆ q.axes)
    {a : Cu Sym} {m : ℝ} (ha : q.At (HClass 0 m a)) :
    HClass 0 m (q.coeff u a) := by
  refine HClass.const_smul (f := cdif u a) ?_ (q.step u)⁻¹
  unfold cdif
  rw [Finset.sum_fn]
  refine HClass.sum fun v hv => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact (@ha ⟨v⟩ ((Finset.mem_powerset.mp hv).trans hu)).const_smul (((-1 : ℤ) ^ (u \ v).card : ℤ) : ℝ)

private lemma sqRequant [QuantAPI] {m : ℝ} {a : Hy (Cu Sym)} {C : ℝ}
    (hd : Budget.base.PowClosed q.dim)
    (ha : Ev (q.At (HClass 0 m a)))
    (hb : Ev (∀ z : Phase, rad z.2 = 1 → Gauge.ofNorm.box q (a z) C))
    (hl : t + m ≤ s) :
    SqOp q s t (requant a) := by
  refine ⟨hd, (opGauge_evValid ..).box_of_coeff hd (fun u hu => ?_)⟩
  refine GBound.congr ?_ (.of_forall (coeff_map q (requant.restrictScalars ℝ) u a).symm)
  have h : Ev (HClass 0 m (q.coeff u a)) :=
    filter_all _ => coeff_class ¡hu ¡ha
  apply BOp.of_ord _ hl
  refine (ps_requant (UnitGrade.exterior ⟨h, fun z hz => ?_⟩)).ord
  refine ⟨?_, ?_⟩
  · filter_upwards [h,hz] with _ h hz using h.cd (rad_pos_iff.mp (hz ▸ zero_lt_one))
  simp only [jnorm_zero, Budget.bound_base, bound_one_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hu, hb, hz] with _ hu hb hz
  rw [abs_norm]
  rw [← show q.coeff u (a z) = q.coeff u a z from
    coeff_map q (LinearMap.proj z : Sym →ₗ[ℝ] CM) u a]
  exact Gauge.box_coeff (hb z hz) hu

open Gauge

local notation "N" => 50000

/-- Uniform field bounds on the vertices (including range), plus
mixed differences. -/
structure Pane (S : Set Pixel) (q : SqBox) (P : Cu Page) (r : ℝ) : Prop where
  met : (cdGauge (N+1)).box q P.met r
  g : (cdGauge (N+1)).box q P.g r
  b : (cdGauge (N+1)).box q P.b r
  range (x : V 4) (hx : x ≠ 0) : q.At (P.pixel x ∈ S)

abbrev Lens := EAlg.Ten ℝ × Block

private def lens (u : Pixel) : Lens := (u.1 + u.2.1, u.2.2)

private lemma ofNorm_box_pair {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : SqBox} {e : Cu E} {f : Cu F} {r : ℝ}
    (he : ofNorm.box q e r) (hf : ofNorm.box q f r) :
    ofNorm.box q (e, f) r := by
  have : (ofNorm : Gauge (E × F)) = ofNorm.prod ofNorm :=
    Gauge.ext fun _ _ => max_le_iff
  rw [this, box_prod_iff]
  exact ⟨he,hf⟩

variable {S : Set Pixel} {r : ℝ}

private lemma lens_box {q : SqBox} {P : Cu Page} (h : Pane S q P r)
    (x : V 4) : ofNorm.box q (P.atFiber x) r := by
  refine ofNorm_box_pair ?_ ?_
  · exact box_map h.met (LinearMap.proj x) (fun _ hb => CdBall.eval hb x)
  · exact box_map h.b (LinearMap.proj x) (fun _ hb => CdBall.eval hb x)

private lemma lens_valid (hs : Swatch S) {u : Lens} (hu : u ∈ lens '' S) :
    Fiber.Domain u.1 u.2 := by
  obtain ⟨v,hv,rfl⟩ := hu
  exact (Fiber.valid (hs.color hv).2.1 (hs.color hv).2.2).toDomain

private abbrev Via (F : Phase → Lens → CM) (P : Page) : Phase → CM :=
  fun z => F z (P.atFiber z.1)

private def ViaOK (F : Phase → Lens → CM) : Prop :=
  ∀ z u, z.1 ≠ 0 → z.2 ≠ 0 → Fiber.Domain u.1 u.2 →
    ContDiffAt ℝ ∞ (Function.uncurry F) (z,u)

variable {F : Phase → Lens → CM} {χ : V 4 → ℝ} {m : ℝ}

private lemma pane_shell_class (hs : Swatch S) (hχ : Mask χ) (hF : ViaOK F)
    {q : SqBox} {P : Cu Page} (h : Pane S q P r) :
    q.At (HClass 0 m (shell m χ (Via F P))) := by
  intro _ hv
  refine shell_hClass _ hχ (fun {z} hx hz => ?_)
  have hok := lens_valid hs (show P.atFiber z.1 ∈ lens '' S from
    ⟨_, h.range z.1 hx hv, rfl⟩)
  apply ((hF z _ hx hz hok).of_le (by norm_num)).comp z
    (f := fun z => (z, P.atFiber z.1))
  apply contDiffAt_id.prodMk
  exact (((CdBall.isCd (box_at h.met hv)).contDiffAt hx).prodMk
    ((CdBall.isCd (box_at h.b hv)).contDiffAt hx)).of_le
      (by norm_num) |>.comp z contDiffAt_fst

private lemma pane_shell_bound (hs : Swatch S) (hχ : Mask χ) (hF : ViaOK F)
    (m r : ℝ) (n : ℕ) :
    ∃ C, ∀ (q : SqBox), q.dim ≤ n → ∀ (P : Cu Page), Pane S q P r →
      ∀ z : Phase, rad z.2 = 1 → ofNorm.box q (shell m χ (Via F P) z) C := by
  obtain ⟨U, hU, hx, hsub⟩ := hχ.annular
  let Z : Set Phase := U ×ˢ {ξ | rad ξ = 1}
  have hc : IsCompact Z := hU.prod (isCompact_rad_eq _)
  let T := lens '' S
  have tc : IsCompact T := hs.compact.image ((continuous_fst.add
    continuous_snd.fst).prodMk continuous_snd.snd)
  let G := fun a : Phase × Lens => χ a.1.1 • F a.1 a.2
  have hg : ∀ a ∈ Z ×ˢ T, ContDiffAt ℝ n G a := by
    rintro ⟨z,u⟩ ⟨⟨hz,hy⟩,hu⟩
    refine ContDiffAt.of_le (ContDiffAt.fun_smul ?_ (hF z u ?_ ?_ (lens_valid hs hu)))
      (WithTop.coe_le_coe.mpr le_top)
    · exact hχ.smooth.contDiffAt.comp _ contDiffAt_fst.fst
    · exact ne_of_mem_of_not_mem hz hx
    · exact rad_pos_iff.mp ((show rad _ = _ from hy) ▸ zero_lt_one)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C,hC,H⟩ := Gravity.box_post (hc.prod tc).isClosed n hg (max D r)
  refine ⟨C, fun q hd P hp z hz => ?_⟩
  simp only [shell, freqRad, hz, Real.one_rpow, mul_one]
  by_cases hn : χ (wrap z.1) = 0
  · simp only [hn, zero_smul]
    exact (ofNorm_valid.box q).mono (ofNorm_valid.box q).zero hC.le
  let z' := (wrap z.1, dir z.2)
  have hm : z' ∈ Z := ⟨hsub hn, rad_dir (rad_pos_iff.mp (hz ▸ zero_lt_one))⟩
  refine H hd (u := (z', P.atFiber z'.1))
    (ofNorm_box_pair (ofNorm_valid.box_const ((hD _ hm).trans (le_max_left ..)) _)
      ((ofNorm_valid.box q).mono (lens_box hp _) (le_max_right ..))) ?_
  intro _ hv
  exact ⟨hm, _, hp.range z'.1 (ne_of_mem_of_not_mem hm.1 hx) hv, rfl⟩

variable {P : Hy (Cu Page)}

private lemma paneShell [QuantAPI] (hs : Swatch S) (hd : Ev (q.dim ≤ n))
    (hp : Ev (Pane S q P r)) (hχ : Mask χ)
    (F : Phase → Lens → CM) (hF : ViaOK F) (hl : t + m ≤ s) :
    SqOp q s t (requant (shell m χ (Via F P))) := by
  obtain ⟨_, hb⟩ := pane_shell_bound hs hχ hF m r n
  exact sqRequant (.of_le (.const n) hd)
    (hp.mono (fun h => pane_shell_class hs hχ hF h))
    (filter_all _ => hb _ ¡hd _ ¡hp) hl

private lemma paneV [QuantAPI] (hs : Swatch S) (hd : Ev (q.dim ≤ n))
    (hp : Ev (Pane S q P r)) (a : Config) (s : ℝ) :
    SqOp q s (s+1) (requant (P.v a)) := by
  refine paneShell hs hd hp (mask_ν _) (m := -1)
    (fun z u => rad z.1 • Fiber.residue u.1 u.2 z.2) ?_ (by rarith)
  intro z u hx hz h
  unfold Function.uncurry
  apply ContDiffAt.fun_smul
  · exact (contDiffAt_rad hx).comp (f := fun a => a.1.1) (z,u) contDiffAt_fst.fst
  · exact Fiber.residue_cd contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst.snd h hz

variable {a : Config}

private lemma paneW [QuantAPI] (hs : Swatch S) (hd : Ev (q.dim ≤ n))
    (hp : Ev (Pane S q P r)) (ha : a.Valid) (s : ℝ) :
    SqOp q s (s+2) (P.Wcore a) := by
  refine paneShell hs hd hp (mask_ν _) (m := -2)
    (fun z u => Fiber.post u.1 u.2 a.μ z.2) ?_ (by rarith)
  intro z u hx hz h
  unfold Function.uncurry
  exact Fiber.post_cd contDiffAt_snd.fst contDiffAt_snd.snd contDiffAt_fst.snd h hz ha.aperture

private lemma paneSign [QuantAPI] (hs : Swatch S) (hd : Ev (q.dim ≤ n))
    (hp : Ev (Pane S q P r)) (ha : a.Valid) (s : ℝ) (e) :
    SqOp q s s (P.signOp a e) := by
  let f := fun (z : Phase) (u : Lens) => Fiber.forward u.1 a.c z.1 z.2 • (1 : CM)
  have he (P : Page) (z : Phase) :
      P.forward a z • (1 : CM) = shell 0 (ν a.w) (Via f P) z := by
    simp only [Page.forward, shell, smul_eq_mul, mul_smul]
    rfl
  have hf : ViaOK f := by
    intro z u hx hz h
    unfold Function.uncurry f
    apply ContDiffAt.fun_smul _ contDiffAt_const
    apply Fiber.forward_cd
    · exact contDiffAt_snd.fst
    · exact contDiffAt_fst.snd
    · exact contDiffAt_fst.fst
    · exact h.nd
    · exact hx
    · exact ha.threshold
    · exact le_rfl
  have H := paneShell hs hd hp (mask_ν a.w) f hf (le_of_eq (add_zero s))
  simp only [Page.signOp, he]
  cases e
  · exact (SqOp.const H.dim BOp.id).sub H
  · exact H

open Gravity

/-- Cylindrical coefficients. -/
def Page.A (P : Page) (i j : Slot) : V 4 → RM :=
  puncture fun x => P.coeffA x i j

def Page.B (P : Page) (j : Slot) : V 4 → RM :=
  puncture fun x => P.coeffB x j

lemma look_puncture {E : Type} [AddCommGroup E] [Module ℝ E]
    {χ : V 4 → ℝ} (hc : Mask χ) (f : V 4 → E) (y : V 4) :
    look 0 χ (puncture f) y = χ (wrap y) • f (wrap y) := by
  by_cases h : wrap y = 0
  · simp [look_apply, h, hc.at_zero]
  · simp [look_apply, puncture, h]

lemma Page.diff_a (P : Page) (a : Config) (i j : Slot) :
    (P.diff a).a i j = look 0 (coat a.w) (P.A i j) :=
  funext fun y => (look_puncture (mask_coat a.w) (fun x => P.coeffA x i j) y).symm

lemma mask_div (w : ℕ) : Mask (fun x => coat w x / rad x) :=
  (mask_coat _).mul_off fun _ hx => (contDiffAt_rad hx).inv (rad_pos_iff.mpr hx).ne'

lemma Page.diff_b (P : Page) (a : Config) (j : Slot) :
    (P.diff a).b j = look 0 (fun x => coat a.w x / rad x) (P.B j) +
      ∑ i, look 0 (pd i (coat a.w)) (P.A i j) := by
  funext x
  simp only [A, B, Pi.add_apply, Finset.sum_apply,
    look_puncture ((mask_coat a.w).pd _), look_puncture (mask_div a.w)]
  rfl

private abbrev srcCoeff (l : ℕ) : Source (Tensor × BlockField) :=
  (Source.metric l).withRight (.field l)

private lemma ctrlA (l : ℕ) (i j : Slot) :
    Controls (srcCoeff l) l (fun a => puncture fun x => linA (a.1 x) (a.2 x) i j) := by
  refine ((Controls.metricFst _ _).pair (Controls.fieldSnd _ _)).post_metric
    (fun y => linA y.1 y.2 i j) Prod.fst continuous_fst ?_ (fun _ _ _ _ h => h)
  intro y h
  have e := linA_cd (x := y) (k := ∞) contDiffAt_fst contDiffAt_snd h
  exact contDiffAt_pi.mp (contDiffAt_pi.mp e i) j

private lemma ctrlB (l : ℕ) (j : Slot) :
    Controls (srcCoeff (l+1)) l
      (fun a => puncture fun x => linB (rj1 a.1 x) (rj1 a.2 x) j) := by
  refine ((Controls.metricFst _ _).rj1.pair (Controls.fieldSnd _ _).rj1).post_metric
    (fun y => linB y.1 y.2 j) (fun y => y.1.1) continuous_fst.fst ?_ (fun _ _ _ _ h => h)
  intro y h
  exact contDiffAt_pi.mp (linB_cd (x := y) (k := ∞) contDiffAt_fst contDiffAt_snd h) j

private lemma inv_bound (hs : Swatch S) (f : Pixel → EAlg.Ten ℝ)
    (hf : Continuous f) (h : ∀ x ∈ S, Lorentz (EAlg.mat (f x))) :
    ∃ M : ℝ, ∀ x ∈ S, 1 ≤ M * |(EAlg.mat (f x)).det| := by
  obtain ⟨M,hM⟩ := hs.compact.exists_bound_of_continuousOn
    (((EAlg.mat.continuous.comp hf).matrix_det.continuousOn).inv₀
      (fun x hx => (h x hx).det_ne))
  refine ⟨M, fun x hx => (div_le_iff₀ (abs_pos.mpr (h x hx).det_ne)).mp ?_⟩
  simpa using hM x hx

lemma Swatch.safe (hs : Swatch S) :
    ∃ M : ℝ, ∀ x ∈ S, 1 ≤ M * |(EAlg.mat x.1).det| :=
  inv_bound hs Prod.fst continuous_fst fun _ hx => (hs.color hx).1

lemma a_box (hs : Swatch S) (hd : Ev (q.dim ≤ n))
    (hp : Ev (Pane S q P r)) (i j : Slot) :
    P.A i j ≲g[(cdGauge N).box q] 1 := by
  obtain ⟨M,hM⟩ := inv_bound hs _ (continuous_fst.add continuous_snd.fst)
    (fun _ hx => (hs.color hx).2.1)
  obtain ⟨C, -, h⟩ := (ctrlA N i j).box n r M
  refine ⟨_, ?_, Budget.Bound.const C⟩
  filter_upwards [hd,hp] with _ hd hp
  have hm : (cdGauge N).box q P.met r :=
    fun f hf => CdBall.lower (hp.met f hf) (by decide)
  have hb : (cdGauge N).box q P.b r :=
    fun f hf => CdBall.lower (hp.b f hf) (by decide)
  have ht : ((cdGauge N).prod (cdGauge N)).box q (P.met,P.b) r :=
    box_prod_iff.mpr ⟨hm,hb⟩
  refine h hd (a := (P.met,P.b)) ht ?_
  intro x hx _ hv
  change 1 ≤ M * |(EAlg.mat ((P.pixel x).1 + (P.pixel x).2.1)).det|
  exact hM _ (hp.range x hx hv)

lemma b_box (hs : Swatch S) (hd : Ev (q.dim ≤ n))
    (hp : Ev (Pane S q P r)) (j : Slot) :
    (puncture (fun x => linB (rj1 P.g x) (rj1 P.b x) j)) ≲g[(cdGauge N).box q] 1 := by
  obtain ⟨M,hM⟩ := hs.safe
  obtain ⟨C, -, h⟩ := (ctrlB N j).box n r M
  refine ⟨_, ?_, Budget.Bound.const C⟩
  filter_upwards [hd,hp] with _ hd hp
  refine h hd (a := (P.g,P.b)) (box_prod_iff.mpr ⟨hp.g,hp.b⟩) ?_
  intro x hx _ hv
  change 1 ≤ M * |(EAlg.mat (P.pixel x).1).det|
  exact hM _ (hp.range x hx hv)

private lemma box_look {l : ℕ} {f : Hy (Cu (V 4 → RM))}
    (hχ : Mask χ) (hf : f ≲g[(cdGauge l).box q] 1) :
    look 0 χ f ≲g[(torGauge (sob l)).box q] 1 := by
  obtain ⟨C, -, h⟩ := look_cd_bound (E := RM) hχ l
  refine hf.box_map (torGauge_valid _).evValid (look 0 χ) (fun g hg => ?_)
  obtain ⟨_, hg, b⟩ := hg
  refine ⟨_, ?_, (Budget.Bound.const ((((4:ℕ):ℝ)+1)^l)).mul_left ((Budget.Bound.const C).mul_left b)⟩
  exact hg.mono (fun h' => torBall_of_jnorm (tPer_look _ _ _)
    (contDiff_look hχ (WithTop.coe_le_coe.mpr le_top) _ (CdBall.isCd h')) (h _ _ _ h'))

lemma box_sum {E ι : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {x : Hy (Cu (ι → E))} {t : Finset ι}
    (hp : p.Valid) (h : ∀ i ∈ t, x i ≲g[p.box q] 1) :
    (∑ i ∈ t, x i) ≲g[p.box q] 1 := by
  refine ((hp.evValid.box q).sum (z := fun i => x i) h).congr (.of_forall ?_)
  intro _
  funext _
  rw [Finset.sum_apply]

lemma pane (hg : P.g ≲g[(cdGauge (N+1)).box q] 1)
    (hy : P.h ≲g[(cdGauge (N+1)).box q] 1)
    (hb : P.b ≲g[(cdGauge (N+1)).box q] 1)
    (hR : Ev (q.At (∀ x, x ≠ 0 → P.pixel x ∈ S))) :
    ∃ r : ℝ, Ev (Pane S q P r) := by
  have hm : P.met ≲g[(cdGauge (N+1)).box q] 1 :=
    ((cdGauge_valid _).evValid.box q).add hg hy
  obtain ⟨A,-,hm⟩ := ((cdGauge_valid _).evValid.box q).bound_one.mp hm
  obtain ⟨B,-,hg⟩ := ((cdGauge_valid _).evValid.box q).bound_one.mp hg
  obtain ⟨C,-,hb⟩ := ((cdGauge_valid _).evValid.box q).bound_one.mp hb
  refine ⟨max A (max B C), ?_⟩
  filter_upwards [hm,hg,hb,hR] with _ hm hg hb hR
  exact ⟨((cdGauge_valid _).box q).mono hm (le_max_left ..),
    ((cdGauge_valid _).box q).mono hg (le_max_of_le_right (le_max_left ..)),
    ((cdGauge_valid _).box q).mono hb (le_max_of_le_right (le_max_right ..)),
    fun x hx _ hv => hR hv x hx⟩

variable [QuantAPI] [SignCompareAPI] [SignSymbolAPI]

lemma paneNominal (hs : Swatch S) (hd : Ev (q.dim ≤ n))
    (hp : Ev (Pane S q P r)) (hb : ∀ j, P.B j ≲g[(cdGauge N).box q] 1) (ha : a.Valid) :
    SqNominal q P a where
  para s := by
    refine SqOp.para (.of_le (.const n) hd) s a.para ?_ ?_
    · intro i j
      simp only [Page.diff_a]
      exact_mod_cast box_look (mask_coat _) (a_box hs hd hp i j)
    · intro j
      simp only [Page.diff_b]
      refine ((torGauge_valid _).evValid.box q).add ?_ (box_sum (torGauge_valid _) (fun i _ => ?_))
      · exact_mod_cast box_look (mask_div _) (hb j)
      · exact_mod_cast box_look ((mask_coat _).pd _) (a_box hs hd hp i j)
  v := paneV hs hd hp _
  w := paneW hs hd hp ha
  sign := paneSign hs hd hp ha

lemma pages_sqNominal [SpaceHAPI] {d : Hy (Cu Data)} {j : Hy (Cu Tensor)}
    (hs : Setup c p k K) (hf : ∀ v : Hy (Finset ℕ), Ev (v ⊆ q.axes) →
      Field c p k K (vertex v d) (vertex v j))
    (hq : Ev (q.dim ≤ n))
    (hd : d ≲g[(dataC c (N+1)).box q] 1)
    (hj : j ≲g[(metricH baseLevel).box q] 1)
    (ha : a.Valid) (i : Hy ℤ) :
    SqNominal q (page d j i) a := by
  obtain ⟨S,hS⟩ := scene hs
  let P : Hy (Cu Page) := page d j i
  have hR : Ev (q.At (∀ x, x ≠ 0 → P.pixel x ∈ S)) :=
    ev_at.mpr fun v hv => (hf v hv).page_mem hs i hS
  have hg : P.g ≲g[(cdGauge (N+1)).box q] 1 :=
    hd.box_map (cdGauge_valid _).evValid (scroll i ∘ₗ LinearMap.fst .. ∘ₗ LinearMap.fst ..)
      (fun _ h => cdGauge_solid.gbound_scroll (h.map (.of_forall fun _ h => h.1.1)) i)
  have hb : P.b ≲g[(cdGauge (N+1)).box q] 1 :=
    hd.box_map (cdGauge_valid _).evValid (scroll i ∘ₗ LinearMap.snd .. ∘ₗ LinearMap.snd ..)
      (fun _ h => cdGauge_solid.gbound_scroll (h.map (.of_forall fun _ h => h.2.2)) i)
  have hy : P.h ≲g[(cdGauge (N+1)).box q] 1 :=
    hj.box_map (cdGauge_valid _).evValid (scroll i) (fun _ h =>
      cdGauge_solid.gbound_scroll ((drop_hLoc_cd (by rw [baseLevel_eq]; norm_num)).gbound h) i)
  obtain ⟨r,hp⟩ := pane hg hy hb hR
  exact paneNominal hS.toSwatch hq hp (fun j => b_box hS.toSwatch hq hp j) ha

lemma Field.scan [SpaceHAPI] (hf : Field c p k K d j) (hs : Setup c p k K)
    (ha : a.Valid) (i : Hy ℤ) :
    ∃ P ∈ shelf K, Scan (page d j i) P a := by
  obtain ⟨P,hP,h⟩ := hf.tracks hs i (n := N) (by rw [baseLevel_eq]; decide)
  exact ⟨P,hP,h.scan ha⟩

lemma Field.nominal [SpaceHAPI] [EgAPI] (hf : Field c p k K d j) (hs : Setup c p k K)
    (ha : a.Valid) (i : Hy ℤ) :
    Nominal (page d j i) a := by
  obtain ⟨_, -, h⟩ := hf.scan hs ha i
  exact h.nominal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High
