module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.PartitionOfUnity

/-!
# Tags and periodic stencils

We first encode what is needed for low-frequency prescription at the ends.
A compact tag records behavior on countably many test controls. At any shift
far out the tag is close to the tag of the corresponding periodic profile,
and is also almost invariant on moving a bounded number of periods.
The test controls are enough for equality on the subspace used: controls with
finite sufficiently high cost. This avoids choosing a topology for systems.
By countable saturation and passage via these properties, a single reel for
a tag suffices in an open neighborhood of tags. Compactness then selects
a finite list with partition of unity.

Also here are support propagation lemmas for these reels and for
other ingredients of the assembled solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll

open Render Render.High Ultra Micro Cyl Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache JetCache

open Render.LowFreq Set

attribute [local irreducible] GBound

variable {c : Mode} {p k : ℕ} {b : Bank}

section Profiles
open TopologicalSpace
private abbrev NZ (n : ℕ) := ↥(({0}ᶜ : Set (V n)))

private local instance nz_lcs (n : ℕ) : LocallyCompactSpace (NZ n) :=
  isClosed_singleton.isOpen_compl.locallyCompactSpace

/-! ## Countably many test controls -/

private def Codable {X : Type} [TopologicalSpace X] (s : X → Prop) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z), SecondCountableTopology Z ∧
    ∃ f : Z → X, Continuous f ∧ ∀ x, s x → x ∈ range f

private lemma Codable.prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : X → Prop} {t : Y → Prop} (hs : Codable s) (ht : Codable t) :
    Codable (fun z : X × Y => s z.1 ∧ t z.2) :=
  let ⟨Z, _, _, f, hf, hr⟩ := hs
  let ⟨W, _, _, g, hg, hq⟩ := ht
  ⟨Z × W, _, inferInstance, Prod.map f g, hf.prodMap hg,
    fun z hz => let ⟨a, ha⟩ := hr z.1 hz.1; let ⟨b, hb⟩ := hq z.2 hz.2
                ⟨(a, b), Prod.ext ha hb⟩⟩

private lemma Codable.test {X : Type} [TopologicalSpace X] {s : X → Prop} (hs : Codable s)
    (t : X → Prop) (ht : ∃ x, t x) (h : ∀ x, t x → s x) :
    ∃ probe : ℕ → X, (∀ n, t (probe n)) ∧ ∀ x, t x → ∃ n : Hy ℕ, Near (𝓝 x) (probe n) := by
  obtain ⟨Z, _, _, f, hf, hr⟩ := hs
  let Y := ↥({z : Z | t (f z)})
  have hit x (hx : t x) : ∃ y : Y, f y.val = x :=
    let ⟨z, e⟩ := hr x (h x hx); ⟨⟨z, show t (f z) from e.symm ▸ hx⟩, e⟩
  have : Nonempty Y := ⟨(hit _ ht.choose_spec).choose⟩
  refine ⟨fun n => f (denseSeq Y n).val, fun n => (denseSeq Y n).property, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hit x hx
  have : (comap (denseSeq Y) (𝓝 y)).NeBot := comap_neBot_iff_frequently.mpr
    (mem_closure_iff_frequently.mp (denseRange_denseSeq Y y))
  obtain ⟨n, hn⟩ := exists_near (comap (denseSeq Y) (𝓝 y))
  have hd : Near (𝓝 y) (denseSeq Y n) := hn.map map_comap_le
  exact ⟨n, hd.map_nhds (hf.comp continuous_subtype_val).continuousAt⟩

private lemma field_code {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Codable (fun g : V 4 → E => IsCd plenty g) := by
  classical
  refine ⟨C(NZ 4, E), _, inferInstance, (fun f x => if hx : x ≠ 0 then f ⟨x, hx⟩ else 0),
    continuous_pi fun x => ?_, fun g hg => ?_⟩
  · split_ifs
    · exact continuous_eval_const _
    exact continuous_const
  · refine ⟨⟨(fun x : NZ 4 => g x), continuous_iff_continuousAt.mpr fun x =>
      (hg.contDiffAt x.property).continuousAt.comp continuous_subtype_val.continuousAt⟩,
      funext fun x => ?_⟩
    beta_reduce
    split_ifs with hx
    · exact rfl
    · rw [not_not.mp hx, hg.at_zero]

private lemma launch_code (l : ℕ) :
    Codable (fun g : Launch => Gas.IsPhase l plenty g) := by
  classical
  refine ⟨C(NZ 3 × V 3, ℝ), _, inferInstance,
    (fun f x p => if hx : x ≠ 0 then f (⟨x, hx⟩, p) else 0),
    continuous_pi fun x => continuous_pi fun p => ?_, fun g hg => ?_⟩
  · split_ifs
    · exact continuous_eval_const _
    exact continuous_const
  · refine ⟨⟨(fun x => g x.1 x.2), continuous_iff_continuousAt.mpr fun x =>
      (hg.contDiffAt (p := x.2) x.1.property).continuousAt.comp
        (f := fun x : NZ 3 × V 3 => (x.1.val, x.2))
        (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt)⟩,
      funext fun x => funext fun p => ?_⟩
    beta_reduce
    split_ifs with hx
    · exact rfl
    · rw [not_not.mp hx, hg.at_zero]
      rfl

private lemma probes (c : Mode) (n : ℕ) :
    ∃ f : ℕ → Ctrl, (∀ i, ctrlC c plenty (f i) n) ∧
      ∀ x, ctrlC c plenty x n → ∃ i : Hy ℕ, Near (𝓝 x) (f i) :=
  ((field_code.prod (launch_code _)).prod (field_code.prod field_code)).test
    (fun x => ctrlC c plenty x n)
    ⟨0, ctrlC_solid.valid.zero_of_nonneg (by positivity)⟩
    (fun _ h => ⟨⟨h.1.1.1, h.1.2.2.1⟩, h.2.1.2.1, h.2.2.1⟩)

private def probe (c : Mode) (n : ℕ) := (probes c n).choose

private lemma probe_good (c : Mode) (n i : ℕ) : ctrlC c plenty (probe c n i) n :=
  (probes c n).choose_spec.1 i

/-! ## The tag -/

private abbrev Value := EAlg.Ten ℝ × V 4

private def shown : Value → ℕ → unitInterval :=
  Metric.PiNatEmbed.exists_embedding_to_hilbert_cube.choose

private lemma shown_good : Topology.IsEmbedding shown :=
  Metric.PiNatEmbed.exists_embedding_to_hilbert_cube.choose_spec

private def pin (f : Force) : ℕ → ℕ → unitInterval :=
  fun i => shown (f.1 (denseSeq (V 4) i), f.2 (denseSeq (V 4) i))

private lemma pin_cont : Continuous pin :=
  continuous_pi fun _ => shown_good.continuous.comp
    (((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_snd))

abbrev Tag := ℕ → ℕ → ℕ → ℕ → unitInterval

@[no_expose] def tag (c : Mode) (L : Ctrl → Force) : Tag :=
  fun n i => pin (L (probe c n i))

private lemma pin_eq {f g : Force} {m : ℕ}
    (hf : (forceC c m).mem f) (hg : (forceC c m).mem g)
    (e : pin f = pin g) : f = g := by
  have h n := shown_good.injective (congrFun e n)
  obtain ⟨_, hf⟩ := (forceC_drop (Nat.zero_le _)).mem hf
  obtain ⟨_, hg⟩ := (forceC_drop (Nat.zero_le _)).mem hg
  exact Prod.ext
    (cd_ext ⟨_, hf.1⟩ ⟨_, hg.1⟩ (fun n => congrArg Prod.fst (h n)))
    (cd_ext ⟨_, hf.2.2⟩ ⟨_, hg.2.2⟩ (fun n => congrArg Prod.snd (h n)))

variable {P : Hy Pattern} {i₀ i : Hy ℤ} {Q Q' : Pattern}
section
variable [Gravity.API] [SpaceHAPI] [DilationAPI] [MoserAPI]

lemma Site.output_mem (h : Site c p k Q) {x : Ctrl} (hx : (ctrlC c plenty).mem x) :
    (forceC c (middle+1)).mem (Q.L x) :=
  ev_const.mp (h.lineup.transfer_bound (ctrlC_solid.valid.bound_const hx)).mem

lemma same_tag (h : Site c p k Q) (h' : Site c p k Q')
    (e : tag c Q.L = tag c Q'.L)
    {x : Ctrl} (hx : (ctrlC c plenty).mem x) : Q.L x = Q'.L x := by
  obtain ⟨n, hn⟩ := exists_nat_gt hx.choose
  obtain ⟨j, hj⟩ : ∃ j : Hy ℕ, Near (𝓝 x) (probe c n j) :=
    (probes c n).choose_spec.2 _ (ctrlC_solid.valid.mono hx.choose_spec hn.le)
  have hb : probe c n j ≲g[ctrlC c plenty] 1 :=
    (GBound.of_ball (filter_all _ => probe_good _ _ _)).trans_base (.const _)
  exact pin_eq (h.output_mem hx) (h'.output_mem hx)
    (((h.self_output hb hx hj).map_nhds pin_cont.continuousAt).eq_of_eq
      ((h'.self_output hb hx hj).map_nhds pin_cont.continuousAt)
      (filter_all _ => congrFun (congrFun e n) j))

end

/-! ## Low-frequency problem centered on the possibly nonperiodic profile -/

abbrev Channel := Ctrl →ₗ[ℝ] Force

def pan (B : Channel) (j : ℤ) : Channel :=
  scroll j ∘ₗ B ∘ₗ scroll (-j)

lemma pan_shift (B : Channel) (j : ℤ) (x : Ctrl) :
    pan B j (scroll j x) = scroll j (B x) := by
  change scroll _ (B (scroll _ _)) = _
  rw [scroll_neg_scroll]

lemma pan_pan (B : Channel) (i j : ℤ) :
    pan (pan B i) j = pan B (i+j) := by
  refine LinearMap.ext fun x => ?_
  simp only [pan, LinearMap.comp_apply, ← scroll_add, neg_add, add_comm j i]

def Visits (c : Mode) (B : Hy Channel) (Q : Pattern) : Prop :=
  ∀ ⦃x : Hy Ctrl⦄ ⦃y : Ctrl⦄, (x ≲g[ctrlC c plenty] 1) → (ctrlC c plenty).mem y →
    Near (𝓝 y) x → Near (𝓝 (Q.L y)) (B x)

structure Region (c : Mode) (p k : ℕ) (A : Hy Channel) : Prop where
  hp : 0 < p
  bound {x : Hy Ctrl} : (x ≲g[ctrlC c plenty] 1) →
    A x ≲g[forceC c (test + 1)] 1
  central : ∃ Q, Visits c A Q ∧ (CompactDense c Q ∨ Site c p k Q)
  abroad {i : Hy ℤ} : Abroad i →
    ∃ Q, Visits c (pan A (i*p)) Q ∧ Site c p k Q

variable {A B : Hy Channel}

lemma Region.pan_bound (h : Region c p k A) (j : Hy ℤ) {x : Hy Ctrl}
    (hx : x ≲g[ctrlC c plenty] 1) :
    pan A j x ≲g[forceC c (test+1)] 1 :=
  forceC_solid.gbound_scroll (h.bound (ctrlC_solid.gbound_scroll hx _)) _

lemma Visits.zero (hv : Visits c B Q) : Q.L 0 = 0 :=
  let v := ctrlC_solid (c := c) (k := plenty) |>.valid
  (hv v.evValid.zero v.zero_mem (.const _)).eq_of_const (filter_all _ => map_zero _)

lemma Visits.tag_near (hv : Visits c B Q) : Near (𝓝 (tag c Q.L)) (tag c B) := by
  refine near_pi.mpr fun n => near_pi.mpr fun i => ?_
  have hx : (ctrlC c plenty).mem (probe c n i) := ⟨_, probe_good ..⟩
  exact (hv (ctrlC_solid.valid.bound_const hx) hx (.const _)).map_nhds pin_cont.continuousAt

lemma scroll_mem {x : Ctrl} (hx : (ctrlC c plenty).mem x) (j : ℤ) :
    (ctrlC c plenty).mem (scroll j x) :=
  ⟨_, ctrlC_solid.scroll _ hx.choose_spec⟩

section
variable [Gravity.API]

lemma Site.shift_many (h : Site c p k Q) {x : Ctrl} (hx : (ctrlC c plenty).mem x)
    (j : ℤ) : Q.L (scroll (j*p) x) = scroll (j*p) (Q.L x) := by
  have he (i : ℤ) := h.slides ((ctrlC_drop eight_plenty).mem (scroll_mem hx i))
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [add_comm _ 1, add_mul, one_mul, scroll_add, he, ih, scroll_add]
  | pred j ih =>
    suffices ∀ x y : Force, scroll p x = scroll p y → x = y by
      apply this
      rw [← he, ← scroll_add, ← scroll_add, ← one_add_mul, add_comm 1, sub_add_cancel, ih]
    intro x y he
    rw [← scroll_neg_scroll p x, he, scroll_neg_scroll]

lemma Visits.shift (hv : Visits c B Q) (hq : Site c p k Q) (j : ℤ) :
    Visits c (pan B (j*p)) Q := by
  intro x y hx hy ht
  let i := j*(p:ℤ)
  have ht' := hv (ctrlC_solid.gbound_scroll hx (-i)) (scroll_mem hy _)
    (ht.map_nhds (ctrlC_solid (c := c) (k := plenty) |>.continuous_scroll _).continuousAt)
  have ho := ht'.map_nhds (forceC_solid (c := c) (k := test) |>.continuous_scroll i).continuousAt
  rw [← hq.shift_many (scroll_mem hy _) j, scroll_scroll_neg] at ho
  exact ho
end

lemma Stock.region [SlantAPI] [Gravity.API] [SpaceHAPI] [DilationAPI] [MoserAPI]
    (h : Stock c p k i₀ P) :
    ∃ A : Hy Channel, Ev (∀ x, (ctrlC c plenty).mem x → A x = P.L x) ∧
      Region c p k (pan A i₀) := by
  obtain ⟨A, he⟩ : ∃ A : Hy Channel, Ev (∀ x, (ctrlC c plenty).mem x → A x = P.L x) := by
    refine (ev_exists (P := fun A : Channel => ∀ x, (ctrlC c plenty).mem x → A x = P.L x)).mp
      (h.lineup.linear_L.mono fun hl => ?_)
    obtain ⟨A, he⟩ := hl.extension
    exact ⟨A, fun _ hx => he ((ctrlC_drop eight_plenty).mem hx)⟩
  have eqn {x : Hy Ctrl} (hx : x ≲g[ctrlC c plenty] 1) (i : Hy ℤ) :
      Ev (scroll i (P.L (scroll (-i) x)) = pan A i x) := by
    filter_upwards [he, hx.mem] with _ he hx
    rw [← he _ (scroll_mem hx _)]
    rfl
  have visit {Q : Pattern} {i : Hy ℤ} (hq : Sample c k P i Q) :
      Visits c (pan A i) Q := fun _ _ hx hy ht =>
    (hq.output h.lineup (ctrlC_solid.gbound_scroll hx (-i)) hy
      (by simpa only [scroll_scroll_neg])).congr (eqn hx i)
  refine ⟨A, he, h.hp, fun hx => ?_, ?_, ?_⟩
  · exact ((forceC_drop (Nat.add_le_add_right test_ok _)).gbound (forceC_solid.gbound_scroll
      (h.lineup.transfer_bound (ctrlC_solid.gbound_scroll hx _)) _)).congr (eqn hx i₀)
  · obtain ⟨Q, hq, hs⟩ := h.central
    exact ⟨Q, visit hq, hs.imp_right (fun hs => hs.site h hq)⟩
  · intro i hi
    obtain ⟨Q, hq, hs⟩ := h.abroad i hi
    exact ⟨Q, by simpa only [pan_pan] using visit hq, hs.site h hq⟩

/-! ## Choosing stencils -/

abbrev Signal (b : Bank) := Tape b.Chan
abbrev Bus (b : Bank) := Signal b →ₗ[ℝ] Ctrl

def Clears (c : Mode) (p : ℕ) (L : Ctrl → Force) (R : Bus b) (ε : ℝ) : Prop :=
  ∀ x, tape b.Chan x 1 →
    LowFreq.center c p test (b.write x - L (R x)) ε

lemma reel_bound {R : Bus b} (hr : Reel c p R) {x : Hy (Signal b)} {r : Hy ℝ}
    (hx : x ≲g[tape b.Chan] r) (n : ℕ) : R x ≲g[ctrlC c n] r := by
  simpa only [one_mul] using
    ((tape_valid.op ctrlC_solid.valid).bound_const (hr.bound n)).apply hx

lemma write_bound (hb : b.Good c) {x : Hy (Signal b)} {r : Hy ℝ}
    (hx : x ≲g[tape b.Chan] r) (n : ℕ) : b.write x ≲g[forceC c n] r := by
  simpa only [one_mul] using
    ((tape_valid.op forceC_solid.valid).bound_const (hb.write_bound n)).apply hx

lemma reel_mem {R : Bus b} (hr : Reel c p R) {x : Signal b}
    (hx : tape b.Chan x 1) (n : ℕ) : (ctrlC c n).mem (R x) :=
  ⟨_, (hr.bound n).choose_spec.2 hx⟩

variable {ε : ℝ}

private lemma clears_transfer (h : Region c p k A) (hb : b.Good c)
    (hv : Visits c (pan A i) Q) {R : Bus b}
    (hr : Reel c p R) (hc : Clears c p Q.L R (ε/2)) (he : 0 < ε) :
    Ev (Clears c p (pan A i) R ε) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨y, hy, ht⟩ := tape_extract hx
  have hg : x ≲g[tape b.Chan] 1 := GBound.of_ball hx
  have hu := reel_bound hr hg plenty
  exact center_transfer
    (forceC_solid.valid.evValid.sub (write_bound hb hg _) (h.pan_bound i hu))
    ((ht.map_nhds hb.continuous_write.continuousAt).sub
      (hv hu (reel_mem hr hy _) (ht.map_nhds hr.cont.continuousAt)))
    (hc y hy) (half_lt_self he)

private abbrev away : Filter ℤ := comap Int.natAbs atTop

private lemma abroad_iff : Abroad i ↔ Near away i :=
  ⟨fun h => tendsto_comap_iff.mpr (tendsto_atTop.mpr fun b => (h b).mono fun h => h.le),
   fun h b => tendsto_atTop.mp (tendsto_comap_iff.mp h.tendsto) (b+1)⟩

private lemma exists_abroad : ∃ i : Hy ℤ, Abroad i := by
  obtain ⟨n, hn⟩ := exists_near (atTop (α := ℕ))
  refine ⟨n, fun b => ?_⟩
  simp only [Int.natAbs_natCast]
  exact tendsto_atTop.mp hn.tendsto (b+1)

private lemma widen (p : Hy (ℤ → Tag → Prop)) (t : Tag)
    (hp : ∀ (i : Hy ℤ) (x : Hy Tag), Abroad i → Near (𝓝 t) x → Ev (p i x)) :
    ∃ U, IsOpen U ∧ t ∈ U ∧ ∀ (i : Hy ℤ) (x : Hy Tag),
      Abroad i → Ev (x ∈ U) → Ev (p i x) := by
  obtain ⟨s, hs, h⟩ := exists_set_of_near (l := away ×ˢ 𝓝 t) (fun z => p z.1 z.2)
    (fun z hz => hp _ _ (abroad_iff.mpr (hz.map tendsto_fst)) (hz.map tendsto_snd))
  obtain ⟨v, hv, u, hu, sub⟩ := mem_prod_iff.mp hs
  refine ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, fun i x hi hx => ?_⟩
  filter_upwards [h, (abroad_iff.mp hi).mem hv, hx] with _ h hi hx
  exact h (i, x) (sub ⟨hi, interior_subset hx⟩)

section
variable [SpaceHAPI] [Gravity.API] [DilationAPI] [MoserAPI] [ParaAPI] [LowAPI] [Cap.HighAPI]
  [TorBoxAPI] [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI] [Chart.SharpAPI] [SlantAPI]

private lemma plays_tag (h : Region c p k A) (hb : b.Good c) (he : 0 < ε) (t : Tag) :
    ∃ R : Bus b, Reel c p R ∧
      ∀ Q, Site c p k Q → tag c Q.L = t → Clears c p Q.L R ε := by
  by_cases ht : ∃ Q, Site c p k Q ∧ tag c Q.L = t
  · obtain ⟨Q, hq, rfl⟩ := ht
    obtain ⟨R, hr, hc⟩ := hq.frozen hb he
    refine ⟨R, hr, fun Q' hq' e x hx => ?_⟩
    rw [same_tag hq' hq e (reel_mem hr hx _)]
    exact hc x hx
  · obtain ⟨i, hi⟩ := exists_abroad
    obtain ⟨Q, -, hq⟩ := h.abroad hi
    obtain ⟨R, hr, _⟩ := hq.frozen hb he
    exact ⟨R, hr, fun Q' hq' e => (ht ⟨Q', hq', e⟩).elim⟩

private lemma plays_near (h : Region c p k A) (hb : b.Good c) (he : 0 < ε) (t : Tag) :
    ∃ (R : Bus b) (U : Set Tag), Reel c p R ∧ IsOpen U ∧ t ∈ U ∧
      ∀ (i : Hy ℤ), Abroad i → Ev (tag c (pan A (i*p)) ∈ U) →
        Ev (Clears c p (pan A (i*p)) R ε) := by
  obtain ⟨R, hr, hc⟩ := plays_tag h hb (half_pos he) t
  obtain ⟨U, ho, ht, hw⟩ := widen
    (fun i x => tag c (pan A (i*p)) = x → Clears c p (pan A (i*p)) R ε) t
    (fun i x hi hx => ev_imp.mpr fun eq => by
      obtain ⟨Q, hv, hq⟩ := h.abroad hi
      exact clears_transfer h hb hv hr (hc Q hq (hv.tag_near.eq_of_eq hx eq)) he)
  exact ⟨R, U, hr, ho, ht, fun i hi hu => (hw i _ hi hu).mono fun h => h rfl⟩

end

/-- A finite list of reels with blending weights. -/
structure Playlist (c : Mode) (p : ℕ) (b : Bank) where
  Idx : Type
  [finite : Fintype Idx]
  play : Idx → Bus b
  reel (a) : Reel c p (play a)
  knob : Idx → Tag → ℝ
  cont (a) : Continuous (knob a)
  range (a t) : knob a t ∈ Icc (0 : ℝ) 1
  sum (t) : ∑ a, knob a t = 1

attribute [instance] Playlist.finite

/-- Target accuracy on the ends for each active reel. -/
def Playlist.Passes (F : Playlist c p b) (A : Hy Channel) (ε : ℝ) : Prop :=
  ∀ (i : Hy ℤ), Abroad i → Ev (∀ a, F.knob a (tag c (pan A (i*p))) ≠ 0 →
    Clears c p (pan A (i*p)) (F.play a) ε)

variable [SpaceHAPI] [Gravity.API] [DilationAPI] [MoserAPI] [ParaAPI] [LowAPI] [Cap.HighAPI]
  [TorBoxAPI] [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI] [Chart.SharpAPI] [SlantAPI]

lemma Region.list (h : Region c p k A) (hb : b.Good c) (he : 0 < ε) :
    ∃ F : Playlist c p b, F.Passes A ε := by
  choose R U hr ho ht hw using plays_near h hb he
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun t _ => mem_iUnion.mpr ⟨t, ht t⟩)
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun a : s => U a) (fun _ => ho _) (fun t ht => by
      obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp (hs ht)
      exact mem_iUnion.mpr ⟨⟨a, ha⟩, h⟩)
  refine ⟨⟨s, fun a => R a, fun a => hr a, fun a => f a, fun a => (f a).continuous,
    fun a t => ⟨f.nonneg _ _, f.le_one a t⟩, fun t => ?_⟩, fun i hi => ?_⟩
  · simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (mem_univ t)
  · exact eventually_all.mpr fun a => ev_imp.mpr fun ha =>
      hw a.val i hi (ha.mono fun ha => hf a (subset_closure ha))

end Profiles

/-!
# Keeping tails quiet

Support propagation across the reels, across the forcing screens,
and for the high-frequency tiles.
-/

inductive End where
  | right
  | left

def End.tail : End → Filter ℤ
  | .right => atTop
  | .left => atBot

def Muted (s : End) {E : Type} [Zero E] (f : ℤ → E) : Prop :=
  ∀ᶠ i in s.tail, f i = 0

variable {s : End}

section
variable {n : ℕ} {E : Type}

def Quiet (s : End) [Zero E] (f : V n → E) : Prop :=
  match s with
  | .right => Silent f
  | .left => Hush f

variable [Zero E] {f : V n → E}

lemma Quiet.zero : Quiet s (0 : V n → E) := by
  cases s
  exact Silent.zero
  exact Hush.zero

private lemma two_strict : StrictMono fun i : ℤ => (2:ℝ)^i :=
  zpow_right_strictMono₀ one_lt_two

private lemma Quiet.band (hf : Quiet s f) (a b : ℝ) :
    ∀ᶠ i in s.tail, ∀ x ∈ band a b, f (dy i x) = 0 := by
  cases s with
  | right =>
    obtain ⟨R, hf⟩ := hf
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / Real.exp a) one_lt_two
    refine eventually_atTop.mpr ⟨n, fun i hi x hx => hf _ ?_⟩
    rw [rad_dy]
    rw [← zpow_natCast, div_lt_iff₀ (Real.exp_pos _)] at hn
    exact hn.le.trans (mul_le_mul (two_strict.monotone hi)
      (mem_band_iff.mp hx).1 (Real.exp_pos _).le (by positivity))
  | left =>
    obtain ⟨R, hp, hf⟩ := hf
    obtain ⟨n, hn, _⟩ := exists_mem_Ico_zpow (div_pos hp (Real.exp_pos b)) one_lt_two
    refine eventually_atBot.mpr ⟨n, fun i hi x hx => hf _ ?_⟩
    rw [rad_dy]
    exact (mul_le_mul (two_strict.monotone hi) (mem_band_iff.mp hx).2
      (rad_nonneg _) (by positivity)).trans ((le_div_iff₀ (Real.exp_pos _)).mp hn)

private lemma quiet_of_mute (hp : 0 < p)
    (hm : ∀ᶠ i in s.tail, MuteField p (f ∘ dy (i*p))) : Quiet s f := by
  have hp' : 0 < (p:ℤ) := Int.natCast_pos.mpr hp
  have cover {x : V n} (hx : x ≠ 0) :
      ∃ (i : ℤ), ∃ y ∈ band 0 (shift p), dy (i*p) y = x := by
    obtain ⟨i, h⟩ := exists_dy_mem_band hx 0 hp'
    rw [zero_add] at h
    exact ⟨-i, _, h, by rw [neg_mul, dy_neg_dy]⟩
  cases s with
  | right =>
    obtain ⟨N, h⟩ := eventually_atTop.mp hm
    let B := Real.exp (shift p)
    have hb : 0 < B := Real.exp_pos _
    refine ⟨2^(N*p)*B, fun x hx => ?_⟩
    obtain ⟨i, y, hy, rfl⟩ := cover (rad_pos_iff.mp (lt_of_lt_of_le (by positivity) hx))
    refine h i ?_ y (.inr hy)
    rw [rad_dy] at hx
    exact (mul_le_mul_iff_left₀ hp').mp (two_strict.le_iff_le.mp ((mul_le_mul_iff_left₀ hb).mp
      (hx.trans (mul_le_mul_of_nonneg_left (mem_band_iff.mp hy).2 (by positivity)))))
  | left =>
    obtain ⟨N, h⟩ := eventually_atBot.mp hm
    refine ⟨2^(N*p)*Real.exp 0, by positivity, fun x hx => ?_⟩
    by_cases hx' : x = 0
    · subst x
      simpa using h N le_rfl 0 (.inl rfl)
    obtain ⟨i, y, hy, rfl⟩ := cover hx'
    refine h i ?_ y (.inr hy)
    rw [rad_dy] at hx
    exact (mul_le_mul_iff_left₀ hp').mp (two_strict.le_iff_le.mp
      ((mul_le_mul_iff_left₀ (Real.exp_pos 0)).mp
      ((mul_le_mul_of_nonneg_left (mem_band_iff.mp hy).1 (by positivity)).trans hx)))

private lemma quiet_of_one (hm : ∀ᶠ i in s.tail, MuteField 1 (f ∘ dy i)) :
    Quiet s f :=
  quiet_of_mute Nat.zero_lt_one (hm.mono fun _ h => by simpa)

private lemma Quiet.shift (hf : Quiet s f) (i : ℤ) :
    Quiet s (f ∘ dy i) := by
  cases s with
  | right =>
    obtain ⟨R, h⟩ := hf
    refine ⟨R / 2^i, fun x hx => h _ ?_⟩
    rw [rad_dy]
    exact (div_le_iff₀' (by positivity)).mp hx
  | left =>
    obtain ⟨R, hp, h⟩ := hf
    refine ⟨R / 2^i, by positivity, fun x hx => h _ ?_⟩
    rw [rad_dy]
    exact (le_div_iff₀' (by positivity)).mp hx
end

def QuietCtrl : End → Ctrl → Prop
  | .right => SilentCtrl
  | .left => HushCtrl

def QuietForce : End → Force → Prop
  | .right => SilentForce
  | .left => HushForce

lemma quiet_ctrl {x : Ctrl} : QuietCtrl s x ↔
    Quiet s x.1.1 ∧ Quiet s x.1.2 ∧ Quiet s x.2.1 ∧ Quiet s x.2.2 := by
  cases s <;>
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

lemma quiet_force {x : Force} : QuietForce s x ↔ Quiet s x.1 ∧ Quiet s x.2 := by
  cases s <;> exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

namespace QuietCtrl
variable {x y : Ctrl}

lemma zero : QuietCtrl s 0 := quiet_ctrl.mpr ⟨.zero, .zero, .zero, .zero⟩

lemma add (hx : QuietCtrl s x) (hy : QuietCtrl s y) : QuietCtrl s (x + y) := by
  cases s
  exact SilentCtrl.add hx hy
  exact HushCtrl.add hx hy

lemma smul (hx : QuietCtrl s x) (r : ℝ) : QuietCtrl s (r • x) := by
  cases s
  exact SilentCtrl.smul hx r
  exact HushCtrl.smul hx r

lemma sum {I : Type} {u : I → Ctrl} {t : Finset I} (h : ∀ a ∈ t, QuietCtrl s (u a)) :
    QuietCtrl s (∑ a ∈ t, u a) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma shift (hx : QuietCtrl s x) (i : ℤ) : QuietCtrl s (scroll i x) :=
  let ⟨a, b, c, d⟩ := quiet_ctrl.mp hx
  quiet_ctrl.mpr ⟨a.shift i, b.shift i, c.shift i, d.shift i⟩

end QuietCtrl

lemma QuietForce.sub {x y : Force} (hx : QuietForce s x) (hy : QuietForce s y) :
    QuietForce s (x - y) := by
  cases s
  exact SilentForce.sub hx hy
  exact HushForce.sub hx hy

lemma Abroad.away {i : Hy ℤ} (hi : Abroad i) : ∃ s : End, Near s.tail i := by
  by_cases h : Ev (0 ≤ i)
  · refine ⟨.right, tendsto_atTop.mpr fun n => ?_⟩
    filter_upwards [hi n.natAbs, h] with _ hi h
    change n ≤ i
    omega
  · refine ⟨.left, tendsto_atBot.mpr fun n => ?_⟩
    filter_upwards [hi n.natAbs, ev_not.mpr h] with _ hi h
    change i ≤ n
    omega

private lemma quiet_away {n : ℕ} {E : Type} [TopologicalSpace E] [Zero E] {f : V n → E}
    (hf : ∀ s, Quiet s f) {i : Hy ℤ} (hi : Abroad i) :
    Near (𝓝 (0 : V n → E)) (f ∘ dy i) := by
  refine near_pi.mpr fun x => (Near.const 0).congr ?_
  by_cases hx : x = 0
  · obtain ⟨R, hp, h⟩ := hf .left
    exact filter_all _ => by simp [hx, h 0 (by simpa using hp.le)]
  obtain ⟨s, hs⟩ := hi.away
  exact (hs.ev ((hf s).band (ell x) (ell x))).mono fun h => (h x ⟨hx, le_rfl, le_rfl⟩).symm

lemma ctrl_away {x : Ctrl} (hx : ∀ s, QuietCtrl s x) {i : Hy ℤ} (hi : Abroad i) :
    Near (𝓝 0) (scroll i x) :=
  let h s := quiet_ctrl.mp (hx s)
  ((quiet_away (fun s => (h s).1) hi).prodMk
    (quiet_away (fun s => (h s).2.1) hi)).prodMk
    ((quiet_away (fun s => (h s).2.2.1) hi).prodMk
      (quiet_away (fun s => (h s).2.2.2) hi))

lemma force_away {x : Force} (hx : ∀ s, QuietForce s x) {i : Hy ℤ} (hi : Abroad i) :
    Near (𝓝 0) (scroll i x) :=
  let h s := quiet_force.mp (hx s)
  (quiet_away (fun s => (h s).1) hi).prodMk (quiet_away (fun s => (h s).2) hi)

/-! ## Tape and reels -/

private lemma add_tail (s : End) (j : ℤ) : Tendsto (fun i => j+i) s.tail s.tail := by
  cases s
  exact tendsto_atTop_add_const_left _ _ tendsto_id
  exact tendsto_atBot_add_const_left _ _ tendsto_id

private lemma mul_tail (s : End) (hp : 0 < p) :
    Tendsto (fun i => i*(p:ℤ)) s.tail s.tail := by
  have hp' : 1 ≤ (p:ℤ) := by omega
  cases s with
  | right =>
    exact tendsto_atTop_mono' _
      ((eventually_ge_atTop (0:ℤ)).mono fun i hi => le_mul_of_one_le_right hi hp') tendsto_id
  | left =>
    refine tendsto_atBot_mono' _ ?_ tendsto_id
    filter_upwards [eventually_le_atBot 0] with i hi
    simpa using mul_le_mul_of_nonpos_left hp' hi

lemma Muted.slide {x : Signal b} (hx : Muted s x) (j : ℤ) : Muted s (slide j x) :=
  ((add_tail s j).eventually hx).mono fun i hi => show x (i+j) = 0 by rw [add_comm]; exact hi

private lemma Muted.on {E : Type} [Zero E] {x : ℤ → E} (hx : Muted s x)
    {t : Set ℤ} (ht : t.Finite) : ∀ᶠ i in s.tail, ∀ j ∈ t, x (j+i) = 0 :=
  ht.eventually_all.mpr (fun j _ => (add_tail s j).eventually hx)

lemma quiet_reel (hp : 0 < p) {R : Bus b} (hr : Reel c p R)
    {x : Signal b} (hx : Muted s x) : QuietCtrl s (R x) := by
  obtain ⟨r, hm⟩ := hr.mute
  have h : ∀ᶠ i in s.tail, Mute p (scroll (i*p) (R x)) := by
    filter_upwards [(mul_tail s hp).eventually (hx.on (finite_Icc (-(r:ℤ)) r))] with i hi
    rw [← hr.shift_many]
    exact hm _ fun j hj => hi j (abs_le.mp hj)
  exact quiet_ctrl.mpr
    ⟨quiet_of_mute hp (h.mono fun _ h => h.1), quiet_of_mute hp (h.mono fun _ h => h.2.1),
      quiet_of_mute hp (h.mono fun _ h => h.2.2.1), quiet_of_mute hp (h.mono fun _ h => h.2.2.2)⟩

lemma quiet_write (hb : b.Good c) {x : Signal b} (hx : Muted s x) :
    QuietForce s (b.write x) := by
  obtain ⟨r, h⟩ := hb.write_local 1
  have hm : ∀ᶠ i in s.tail, ∀ y, y = 0 ∨ y ∈ core 1 →
      (scroll i (b.write x)).1 y = 0 ∧ (scroll i (b.write x)).2 y = 0 := by
    filter_upwards [hx.on (finite_Icc (-(r:ℤ)) r)] with i hi
    rw [← hb.write_slide]
    rintro y (rfl | hy)
    · exact ⟨(hb.stress.write_smooth _).at_zero, (hb.div.write_smooth _).at_zero⟩
    specialize h (slide i x) 0 (fun j hj => hi j (abs_le.mp hj)) y hy
    rw [map_zero] at h
    exact ⟨h.1.eq_of_nhds, h.2.eq_of_nhds⟩
  exact quiet_force.mpr
    ⟨quiet_of_one (hm.mono fun _ h x hx => (h x hx).1),
     quiet_of_one (hm.mono fun _ h x hx => (h x hx).2)⟩

private lemma Quiet.look_zero {E : Type} [AddCommMonoid E] [Module ℝ E]
    {f : V 4 → E} (hf : Quiet s f) {η} (hm : Mask η) : ∀ᶠ i in s.tail, look i η f = 0 := by
  obtain ⟨a, b, h⟩ := hm.annular.band
  filter_upwards [hf.band a b] with i hi
  funext x
  rw [look_apply]
  by_cases hx : η (wrap x) = 0
  · rw [hx, zero_smul, Pi.zero_apply]
  · rw [hi _ (h (subset_tsupport _ hx)), smul_zero, Pi.zero_apply]

lemma read_muted (hb : b.Good c) {f : Force} (hf : QuietForce s f) :
    Muted s (b.read f) := by
  obtain ⟨ha, hd⟩ := quiet_force.mp hf
  filter_upwards [ha.look_zero mask_spotIn, hd.look_zero mask_spotIn] with i ha hd
  change Sum.elim (b.stress.read f.1 i) (b.div.read f.2 i) = 0
  rw [hb.stress.read_local _ _ ha, hb.div.read_local _ _ hd]
  exact funext fun j => by cases j <;> rfl

/-! ## High tiles -/

open Render.High.Chart

private lemma lay_quiet {η} (hm : Mask η) {z : Tiles} (hz : Muted s z) :
    Quiet s (lay η z) := by
  have ha := hm.annular
  obtain ⟨t, ht⟩ := ha.overlaps (isCompact_band 0 (shift 1)) (fun h => h.1 rfl)
  rw [lay_apply]
  refine quiet_of_one ?_
  filter_upwards [hz.on t.finite_toSet] with i hi
  change MuteField _ (recenter i (patchSum η (fun j => realize (z j))))
  rw [recenter_patchSum ha]
  rintro x (rfl|hx)
  · exact patchSum_at_zero ha _
  · rw [patchSum_eq ha _ (fun j => ht j x hx)]
    exact Finset.sum_eq_zero fun j hj => by rw [hi j hj, map_zero, map_zero]; rfl

private lemma filter_zero {f : Force} (h : f.2 = 0) : (b.filter f).2 = 0 := by
  change b.div.filter f.2 = 0
  rw [h, map_zero]

private lemma post_zero {f : Force} (h : f.2 = 0) : (post b f).2 = 0 := by
  change f.2 - (b.filter f).2 = 0
  rw [filter_zero h, h, sub_zero]

private lemma tile_muted {L : Loom} (hb : L.b.Good c) (Y : SceneCard) (Δ : Changes)
    {f : Force} (hf : QuietForce s f) (h : f.2 = 0) :
    Muted s (L.tile Y Δ (post L.b f)) := by
  have hq : QuietForce s (post L.b f) := hf.sub (quiet_write hb (read_muted hb hf))
  have hp : Quiet s (poured L.pipe (post L.b f)) := by
    rw [poured_apply, post_zero h, map_zero, add_zero]
    exact (quiet_force.mp hq).1
  filter_upwards [hp.look_zero (mask_src L.cfg.w)] with i hi
  rw [Machine.tile, LinearMap.comp_apply, tiles_apply, feed_apply, hi,
    map_zero, map_zero, map_zero]

/-- End support property as required of the low prescription. -/
def Restrained (R : Force →ₗ[ℝ] Ctrl) : Prop :=
  ∀ ⦃s : End⦄ ⦃f⦄, QuietForce s f → QuietCtrl s (R f)

lemma solve_quiet {L : Loom} (hb : L.b.Good c)
    {R : Force →ₗ[ℝ] Ctrl} (hr : Restrained R) (Y : SceneCard) (Δ : Changes)
    {f : Force} (hf : QuietForce s f) (h : f.2 = 0) :
    QuietCtrl s (L.solve Y R Δ f) := by
  rw [Loom.solve_apply, Machine.raw_apply, contribution_apply, post_zero h, map_zero]
  exact (hr hf).add (quiet_ctrl.mpr
    ⟨lay_quiet (mask_γ _) (tile_muted hb Y Δ hf h), .zero, .zero, .zero⟩)

lemma kit_quiet {L : Loom} (hb : L.b.Good c) {d : Data}
    {U : Pre} (hu : Restrained (U d)) (line : Data → SceneCard) (τ C : ℝ) :
    SilentKit d (L.kit U line τ C) where
  low f hf := by
    rw [Loom.kit_low, Loom.rebate_apply, filter_zero rfl, map_zero]
    rw [show inject (0, 0) = 0 from map_zero _, sub_zero]
    exact hu (s := .right) ⟨hf, .zero⟩
  high Δ _ hf := tile_muted (s := .right) hb (line d) Δ ⟨hf, .zero⟩ rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine
