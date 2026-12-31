module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureMaximal
public import Mathlib.Tactic.ScopedNS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.LorGlue
import Mathlib.Order.DirectedInverseSystem

/-!
# Existence of maximal enlargements

As in the manuscript use chain unions and the
**openness** of admissible geodesic-flight data.

Streamlining: only *sequential* chains are needed, by deciding countably many tests.

* Union by direct limit along isometric open embeddings. This stays Hausdorff,
  second-countable and connected; glue atlas and vacuum metric.
* Given stage X, find an enlargement X → Y where the open set of admissible initial
  data from X for one unit-parameter geodesic flight cannot grow further. Indeed,
  test each basis open in TX in turn: if possible, enlarge so the whole test set
  becomes admissible. At the sequential union no further growth is possible.
* Iterate this saturation step countably many times. The sequential union is maximal:
  in any enlargement its image contains the endpoints of one-segment flights
  starting there, hence is everything by normal neighborhoods and connectedness.

Thus we avoid size questions for Zorn and second countability of transfinite unions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-- A directed union along open embeddings. The topology here is simply Mathlib's quotient
topology on `DirectLimit`; each stage embeds openly, and any two points are separated
already in a common stage. -/
private theorem topologicalUnion {I : Type} [Preorder I] [IsDirectedOrder I] [Countable I]
    (F : I → Type) [∀ i, TopologicalSpace (F i)] [∀ i, SecondCountableTopology (F i)]
    [∀ i, T2Space (F i)] (f : ∀ i j : I, i ≤ j → C(F i, F j))
    [DirectedSystem F (f · · ·)] (hf : ∀ i j h, IsOpenEmbedding (f i j h)) :
    ∃ (U : Type) (_ : TopologicalSpace U) (g : ∀ i, F i → U),
      SecondCountableTopology U ∧ T2Space U ∧ (∀ i, IsOpenEmbedding (g i)) ∧
      (∀ i j h, g j ∘ f i j h = g i) ∧ (∀ y, ∃ i x, y = g i x) := by
  let g (i : I) (x : F i) : DirectLimit F f := ⟦⟨i, x⟩⟧
  have cocone : ∀ i j h, g j ∘ f i j h = g i := fun i j h =>
    funext fun x => DirectLimit.mk_apply i j x h
  have ginj : ∀ i, Injective (g i) := DirectLimit.mk_injective f (fun i j h => (hf i j h).injective)
  have gopen (i) : IsOpenMap (g i) := by
    intro s hs
    refine isOpen_sigma_iff.mpr fun j => ?_
    change IsOpen (g j ⁻¹' (g i '' s))
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    rw [← cocone i k hi, ← cocone j k hj, image_comp, preimage_comp, preimage_image_eq _ (ginj k)]
    exact ((hf _ _ hi).isOpenMap _ hs).preimage (f _ _ hj).continuous
  refine ⟨_, inferInstance, g, ?_, ?_, ?_, cocone, DirectLimit.exists_eq_mk f⟩
  · exact Quotient.secondCountableTopology (isOpenMap_sigma.mpr gopen)
  · refine ⟨fun a b hab => ?_⟩
    obtain ⟨i, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ f a b
    obtain ⟨s, t, hs, ht, hx, hy, hd⟩ :=
      t2_separation (show x ≠ y from fun h => hab (congrArg (g i) h))
    exact ⟨_, _, gopen i _ hs, gopen i _ ht, mem_image_of_mem _ hx, mem_image_of_mem _ hy,
      hd.image (ginj i).injOn (subset_univ _) (subset_univ _)⟩
  · intro i
    have cg : Continuous (g i) := continuous_quotient_mk'.comp continuous_sigmaMk
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap cg (ginj i) (gopen i)

private theorem sequentialTopologicalUnion
    (F : ℕ → Type) [∀ i, TopologicalSpace (F i)] [∀ i, SecondCountableTopology (F i)]
    [∀ i, T2Space (F i)] (f : ∀ i, F i → F (i + 1)) (hf : ∀ i, IsOpenEmbedding (f i)) :
    ∃ (U : Type) (_ : TopologicalSpace U) (g : ∀ i, F i → U),
      SecondCountableTopology U ∧ T2Space U ∧ (∀ i, IsOpenEmbedding (g i)) ∧
      (∀ i, g (i + 1) ∘ f i = g i) ∧ (∀ y, ∃ i x, y = g i x) := by
  let m (i j : ℕ) (h : i ≤ j) : C(F i, F j) := Nat.leRec (ContinuousMap.id _)
    (fun n _ g => ContinuousMap.comp ⟨_, (hf n).continuous⟩ g) h
  have refl (i) : m i i le_rfl = ContinuousMap.id _ := Nat.leRec_self ..
  have succ (i j) (h : i ≤ j) :
      m i (j + 1) (Nat.le_succ_of_le h) =
        ContinuousMap.comp ⟨_, (hf j).continuous⟩ (m i j h) := Nat.leRec_succ _ _ h
  have hm (i j) (h : i ≤ j) : IsOpenEmbedding (m i j h) := by
    induction j, h using Nat.le_induction with
    | base => rw [refl]; exact IsOpenEmbedding.id
    | succ j h ih => rw [succ _ _ h]; exact (hf j).comp ih
  have : DirectedSystem F (m · · ·) := by
    constructor
    · intro i x
      rw [refl]; rfl
    · intro k j i hij hjk x
      induction k, hjk using Nat.le_induction with
      | base => rw [refl]; rfl
      | succ k hjk ih =>
        rw [succ _ _ hjk, succ _ _ (hij.trans hjk)]
        exact congrArg (f k) ih
  obtain ⟨U, t, g, h₁, h₂, hg, hc, hs⟩ := topologicalUnion F m hm
  refine ⟨U, t, g, h₁, h₂, hg, fun i => ?_, hs⟩
  rw [← hc i (i + 1) (Nat.le_succ i), succ _ _ le_rfl, refl]
  rfl

private theorem openSequentialUnion
    (F : ℕ → Type) [∀ i, TopologicalSpace (F i)] [∀ i, SecondCountableTopology (F i)]
    [∀ i, T2Space (F i)] (s : ∀ i, Set (F i)) (hs : ∀ i, IsOpen (s i)) (hs' : ∀ i, (s i).Nonempty)
    (f : ∀ i, F i → F (i + 1)) (hf : ∀ i, IsOpenEmbedding ((s i).domRestrict (f i)))
    (hm : ∀ i, MapsTo (f i) (s i) (s (i + 1))) :
    ∃ (U : Type) (_ : TopologicalSpace U) (e : ∀ i, OpenPartialHomeomorph (F i) U),
      SecondCountableTopology U ∧ T2Space U ∧ (∀ i, (e i).source = s i) ∧
      (∀ i, EqOn (e (i + 1) ∘ f i) (e i) (s i)) ∧ (∀ y, ∃ i, y ∈ (e i).target) := by
  obtain ⟨U, t, g, h₁, h₂, hg, hc, hs''⟩ := sequentialTopologicalUnion (fun i => s i)
    (fun i => (hm i).restrict _ _ _) fun i =>
      IsOpenEmbedding.of_comp _ (hs _).isOpenEmbedding_subtypeVal (hf i)
  have hne (i) : Nonempty (s i) := (hs' i).to_subtype
  let a (i) : OpenPartialHomeomorph (s i) (F i) :=
    Opens.openPartialHomeomorphSubtypeCoe ⟨s i, hs i⟩ (hne i)
  let e (i) := (a i).symm.trans ((hg i).toOpenPartialHomeomorph _)
  have he i : (e i).source = s i := by
    change (a i).target ∩ (a i).symm ⁻¹' univ = _
    rw [preimage_univ, inter_univ]
    exact Opens.openPartialHomeomorphSubtypeCoe_target ⟨s i, hs i⟩ (hne i)
  have eq i (x) (hx : x ∈ s i) : e i x = g i ⟨x, hx⟩ :=
    congrArg (g i) ((a i).left_inv (x := ⟨x, hx⟩) trivial)
  refine ⟨U, t, e, h₁, h₂, he, ?_, ?_⟩
  · intro i x hx
    rw [comp_apply, eq _ _ (hm _ hx), eq _ _ hx]
    exact congrFun (hc i) ⟨x, hx⟩
  · intro y
    obtain ⟨i, ⟨x, hx⟩, rfl⟩ := hs'' y
    rw [← eq i x hx]
    exact ⟨i, (e i).map_source ((he i).symm ▸ hx)⟩

/-- An ω-chain-complete preorder with monotone open scores in a second countable space
admits an element beyond which the score cannot improve. Decide one basis test per step. -/
private theorem stabilizeOpen {A T : Type*} [TopologicalSpace T] [SecondCountableTopology T]
    (a₀ : A) (R : A → A → Prop) (D : A → Set T)
    (refl : ∀ a, R a a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (chain : ∀ a : ℕ → A, (∀ n, R (a n) (a (n + 1))) → ∃ b, ∀ n, R (a n) b)
    (mono : ∀ {a b}, R a b → D a ⊆ D b) (op : ∀ a, IsOpen (D a)) :
    ∃ b, ∀ c, R b c → D c ⊆ D b := by
  obtain ⟨test, cover⟩ := countable_iff_exists_subset_range.mp (countable_countableBasis T)
  have step (n : ℕ) (a) : ∃ b, R a b ∧ ((∃ z, R a z ∧ test n ⊆ D z) → test n ⊆ D b) := by
    by_cases h : ∃ z, R a z ∧ test n ⊆ D z
    · obtain ⟨z, hz, hz'⟩ := h
      exact ⟨z, hz, fun _ => hz'⟩
    · exact ⟨a, refl a, fun h' => (h h').elim⟩
  choose f hf hf' using step
  let a : ℕ → A := Nat.rec a₀ f
  obtain ⟨b, hb⟩ := chain a (fun n => hf n (a n))
  refine ⟨b, fun c hc x hx => ?_⟩
  obtain ⟨s, hs, hxs, hsc⟩ := (isBasis_countableBasis T).exists_subset_of_mem_open hx (op c)
  obtain ⟨n, rfl⟩ := cover hs
  exact mono (hb (n + 1)) (hf' n (a n) ⟨c, trans (hb n) hc, hsc⟩ hxs)

/-! ### Sequential union of smooth vacuum enlargements -/

variable {Λ : ℝ}

private structure Space (Λ : ℝ) extends Region where
  vac : toRegion.Einstein Λ ∞
  connected : IsConnected toRegion.U

private abbrev Emb (X Y : Space Λ) (f : X.M → Y.M) := X.toRegion.IsoEmb Y.toRegion ∞ f

private theorem embId (X : Space Λ) : Emb X X id := X.vac.isoEmb_id

private theorem embComp {X Y Z : Space Λ} {f g} (hg : Emb Y Z g) (hf : Emb X Y f) :
    Emb X Z (g ∘ f) := hg.comp hf

private theorem union [CurvatureAPI] (X : ℕ → Space Λ) (f : ∀ i, (X i).M → (X (i + 1)).M)
    (hf : ∀ i, Emb (X i) (X (i + 1)) (f i)) :
    ∃ (Y : Space Λ) (g : ∀ i, (X i).M → Y.M), (∀ i, Emb (X i) Y (g i)) ∧
      (∀ i, EqOn (g (i + 1) ∘ f i) (g i) (X i).U) ∧
      (∀ y ∈ Y.U, ∃ i, y ∈ g i '' (X i).U) := by
  obtain ⟨U, _, e, _, _, he, hc, hcover⟩ := openSequentialUnion
    (fun i => (X i).M) (fun i => (X i).U) (fun i => (hf i).isOpen)
    (fun i => (X i).connected.nonempty)
    f (fun i => by
      have : Nonempty (X i).M := ⟨(X i).connected.nonempty.some⟩
      exact (hf i).toOpenPartialHomeomorph.isOpenEmbedding_restrict) (fun i => (hf i).mapsTo)
  have emb i j (h : i ≤ j) :
      ∃ g, Emb (X i) (X j) g ∧ EqOn (e j ∘ g) (e i) (X i).U := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨_, embId _, fun _ _ => rfl⟩
    | succ j h ih =>
      obtain ⟨g, hg, eg⟩ := ih
      exact ⟨_, embComp (hf j) hg, fun _ hx => (hc j (hg.mapsTo hx)).trans (eg hx)⟩
  have image i : e i '' (X i).U = (e i).target := by
    rw [← he]; exact (e i).image_source_eq_target
  have conn : IsConnected (univ : Set U) := by
    rw [← show (⋃ i, (e i).target) = univ from eq_univ_of_forall fun y =>
      mem_iUnion.mpr (hcover y)]
    apply IsConnected.iUnion_of_chain
    · intro i
      rw [← image]
      exact (X i).connected.image _ (he i ▸ (e i).continuousOn)
    · intro i
      obtain ⟨x, hx⟩ := (X i).connected.nonempty
      rw [← image, ← image]
      exact ⟨e i x, mem_image_of_mem _ hx, f i x, (hf i).mapsTo hx, hc i hx⟩
  let d i j := (e i).trans (e j).symm
  have step i j (h : i ≤ j) :
      (X i).g.IsoEmb (X j).g ∞ (d i j).source (d i j).target (d i j) := by
    obtain ⟨g, hg, eg⟩ := emb i j h
    have sub : (d i j).source ⊆ (X i).U := he i ▸ inter_subset_left
    have eq : EqOn (d i j) g (d i j).source := by
      intro x hx
      change (e j).symm (e i x) = _
      rw [← eg (sub hx)]
      exact (e j).left_inv ((he j).symm ▸ hg.mapsTo (sub hx))
    exact ((hg.restrict (d i j).open_source sub).congr eq).maps (d i j).mapsTo
  have overlap i j : (X i).g.IsoEmb (X j).g ∞ (d i j).source (d i j).target (d i j) := by
    rcases le_total i j with h | h
    · exact step i j h
    · exact (step j i h).symm
  let G : Glue U (∞ + 1) (fun i => (X i).M) :=
    ⟨e, hcover, by decide, fun i j => (overlap i j).cd⟩
  obtain ⟨g, hg⟩ := G.lor (fun i => (X i).g) overlap
  have reg : Reg G.mfd 2 := G.reg.of_le (by decide)
  have vac : g.Einstein Λ ∞ univ := by
    refine Lor.einstein_of_locally reg isOpen_univ ?_
    intro y _
    obtain ⟨i, hy⟩ := hcover y
    refine ⟨_, hy, ?_⟩
    have hi := (hg i).symm
    have hx : (X i).g.Einstein Λ ∞ (G.e i).source := (he i).symm ▸ (X i).vac
    exact hi.einstein (by decide) hx reg
  refine ⟨⟨⟨G.mfd, g, univ⟩, vac, conn⟩, fun i => e i, ?_, hc, ?_⟩
  · intro i
    have hi : (X i).g.IsoEmb g ∞ (e i).source univ (e i) :=
      (hg i).maps (mapsTo_univ ..)
    rw [he] at hi
    exact hi
  · intro y _
    obtain ⟨i, hy⟩ := hcover y
    exact ⟨i, (image i).symm ▸ hy⟩

/-! ### Saturation -/

private structure Enlarge (X : Space Λ) where
  Y : Space Λ
  e : X.M → Y.M
  he : Emb X Y e

variable {X : Space Λ}

private def below (a b : Enlarge X) : Prop :=
  ∃ f, Emb a.Y b.Y f ∧ EqOn (f ∘ a.e) b.e X.U

private theorem below_refl (a : Enlarge X) : below a a := ⟨id, embId _, fun _ _ => rfl⟩

private theorem below_trans {a b c : Enlarge X} (hab : below a b) (hbc : below b c) :
    below a c := by
  obtain ⟨f, hf, ef⟩ := hab
  obtain ⟨g, hg, eg⟩ := hbc
  exact ⟨_, embComp hg hf, fun _ hx => (congrArg g (ef hx)).trans (eg hx)⟩

private theorem below_complete [CurvatureAPI] (a : ℕ → Enlarge X) (ha : ∀ n, below (a n) (a (n + 1))) :
    ∃ b, ∀ n, below (a n) b := by
  choose f hf hc using ha
  obtain ⟨Z, g, hg, hc', -⟩ := union (fun i => (a i).Y) f hf
  refine ⟨⟨Z, _, embComp (hg 0) (a 0).he⟩, fun n => ⟨_, hg n, fun x hx => ?_⟩⟩
  change g n ((a n).e x) = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← hc n hx]
    exact (hc' n ((a n).he.mapsTo hx)).trans ih

private def Reaches (Z : Space Λ) (x y : Z.M) : Prop :=
  ∃ v, Z.g.Lives Z.U ⟨x, v⟩ 1 ∧ Z.g.exp Z.U ⟨x, v⟩ = y

private theorem Space.reg (X : Space Λ) : X.g.Regular 2 X.U := X.vac.toRegular.two

private def score (a : Enlarge X) : Set (Tangent X.M) :=
  {p | p.base ∈ X.U ∧ a.Y.g.Lives a.Y.U (tangentMap X.M a.Y.M a.e p) 1}

variable [Lor.GeoAPI]

private theorem score_open (a : Enlarge X) : IsOpen (score a) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨hp, hl⟩
  have ht := continuousAt_tangentMap (p := p) (a.he.cdAt_one hp)
  exact (Tangent.continuous_base.continuousAt.eventually (X.vac.isOpen.eventually_mem hp)).and
    (ht.eventually (hl.eventually_phase a.Y.reg))

private theorem score_mono {a b : Enlarge X} (hab : below a b) : score a ⊆ score b := by
  obtain ⟨f, hf, ef⟩ := hab
  rintro p ⟨hp, hl⟩
  refine ⟨hp, ?_⟩
  have heq : tangentMap X.M b.Y.M (f ∘ a.e) p = tangentMap X.M b.Y.M b.e p := by
    unfold tangentMap
    rw [ef hp, jac_congr (ef.eventuallyEq_of_mem (X.vac.isOpen.mem_nhds hp))]
  rw [← heq, tangentMap_comp p (hf.cdAt_one (a.he.mapsTo hp)) (a.he.cdAt_one hp)]
  exact (hf.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).lives a.Y.reg b.Y.reg hl

/-- Saturate so unit-time flights in any further enlargement, starting over X,
have their endpoints in this enlargement already. -/
private theorem saturate [CurvatureAPI] (X : Space Λ) :
    ∃ a : Enlarge X, ∀ (Z : Space Λ) f, Emb a.Y Z f →
      ∀ x ∈ X.U, ∀ y, Reaches Z (f (a.e x)) y → y ∈ f '' a.Y.U := by
  obtain ⟨a, ha⟩ := stabilizeOpen (show Enlarge X from ⟨X, _, embId _⟩) below score
    below_refl below_trans below_complete score_mono score_open
  refine ⟨a, ?_⟩
  rintro Z f hf x hx y ⟨v, hl, rfl⟩
  let b : Enlarge X := ⟨Z, _, embComp hf a.he⟩
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_det_ne.mpr (b.he.det _ hx) v
  let p : Tangent X.M := ⟨x, u⟩
  have hp : p ∈ score b := ⟨hx, hl⟩
  have hr := (ha b ⟨f, hf, fun _ _ => rfl⟩ hp).2
  change Z.g.exp Z.U (tangentMap X.M Z.M (f ∘ a.e) p) ∈ _
  rw [tangentMap_comp p (hf.cdAt_one (a.he.mapsTo hx)) (a.he.cdAt_one hx)]
  exact ⟨_, hr.pos_mem, (hf.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).map_exp a.Y.reg Z.reg hr⟩

private theorem closed (Z : Space Λ) {s : Set Z.M}
    (hs : s.Nonempty) (hsu : s ⊆ Z.U)
    (hreach : ∀ x ∈ s, ∀ y, Reaches Z x y → y ∈ s) :
    Z.U ⊆ s := by
  obtain ⟨x, hx⟩ := hs
  intro y hy
  refine Z.connected.isPreconnected.induction₂' (fun a b => a ∈ s → b ∈ s) ?_
    (fun _ _ _ _ _ _ h h' ha => h' (h ha)) (hsu hx) hy hx
  intro z hz
  obtain ⟨Ω, hn, hz, hΩ⟩ := Z.reg.exists_normal hz Filter.univ_mem
  have sub : Ω ⊆ Z.U := fun _ ha => (hΩ ha).1
  have step {a b} (ha : a ∈ Ω) (hb : b ∈ Ω) (has : a ∈ s) : b ∈ s :=
    let hl := hn.lives_log ha hb
    hreach a has b ⟨_, hl.mono sub, (hl.pos_mono Z.reg sub).trans (hn.exp_log ha hb)⟩
  exact mem_nhdsWithin_of_mem_nhds ((hn.isOpen.eventually_mem hz).mono fun _ hw =>
    ⟨step hz hw, step hw hz⟩)

public theorem makeMaximalAPI [CurvatureAPI] : MaximalAPI := by
  constructor
  intro Λ X hX hcX
  choose a ha using saturate (Λ := Λ)
  let W : ℕ → Space Λ := Nat.rec ⟨X, hX, hcX⟩ (fun _ w => (a w).Y)
  obtain ⟨Y, g, hg, hc, hcover⟩ := union W (fun n => (a (W n)).e) (fun n => (a (W n)).he)
  refine ⟨Y.toRegion, Y.vac, Y.connected, ?_, g 0, hg 0⟩
  intro Z hZ hcZ f hf
  let Z' : Space Λ := ⟨Z, hZ, hcZ⟩
  have hf' : Emb Y Z' f := hf
  refine closed Z' (Y.connected.nonempty.image f) hf.mapsTo.image_subset ?_
  rintro _ ⟨y, hy, rfl⟩ z hr
  obtain ⟨n, x, hx, rfl⟩ := hcover y hy
  rw [← hc n hx] at hr
  obtain ⟨v, hv, rfl⟩ := ha (W n) Z' _ (embComp hf' (hg (n + 1))) x hx z hr
  exact ⟨_, (hg (n + 1)).mapsTo hv, rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.makeMaximalAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
