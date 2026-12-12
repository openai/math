import OAI.Geometry.ExoticSphere.PageCuts.BeltSystems
import OAI.Geometry.ExoticSphere.Pages.ParallelCircles
import OAI.Geometry.Manifold.PlanarMulticurve.CheckerboardColoring

/-!
The checkerboard rule makes the legs of a system of belts alternate at each edge.
-/

/-! The seam leg lists of a `BeltSystem` for one label and choice of levels. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

private lemma toggles {α : Type} (u : Set α) (fin : u.Finite)
    (f : α → ℝ) (inj : Injective f) (bit : α → Bool) (c : ℝ → ZMod 2)
    (far : ∀ᶠ x in cocompact ℝ, c x = 0)
    (quiet : ∀ x, x ∉ f '' u → ∀ᶠ y in 𝓝 x, c y = c x)
    (change : ∀ i ∈ u,
      (∀ᶠ x in 𝓝[<] (f i), c x = if bit i then 0 else 1) ∧
      (∀ᶠ x in 𝓝[>] (f i), c x = if bit i then 1 else 0)) :
    Even u.ncard ∧
    ∀ i ∈ u, (bit i = true ↔ Even {j | j ∈ u ∧ f j < f i}.ncard) := by
  -- Choose left limit.
  have lt (x) : ∃ a, ∀ᶠ y in 𝓝[<] x, c y = a := by
    by_cases m : x ∈ f '' u
    · obtain ⟨i, m, rfl⟩ := m
      exact ⟨_, (change i m).1⟩
    · exact ⟨_, (quiet x m).filter_mono nhdsWithin_le_nhds⟩
  choose g h using lt
  have same {x} (m : x ∉ f '' u) : g x = c x :=
    (((h x).and ((quiet x m).filter_mono nhdsWithin_le_nhds)).mono
      fun _ k => k.1.symm.trans k.2).exists.choose_spec

  have wall (i) (m : i ∈ u) : g (f i) = if bit i then 0 else 1 := by
    obtain ⟨_, p, q⟩ := ((h _).and (change i m).1).exists
    exact p.symm.trans q

  let L (x) := {j | j ∈ u ∧ f j < x}
  have gap (x : ℝ) :
      ∀ᶠ y in 𝓝 x, (y ≠ x → y ∉ f '' u) ∧
        ∀ j ∈ u, f j ≠ x → (f j < y ↔ f j < x) := by
    refine Eventually.and ?_ ((eventually_all_finite fin).mpr ?_)
    · have m : x ∉ f '' u \ {x} := fun h => h.2 rfl
      filter_upwards [((fin.image f).sdiff).isClosed.compl_mem_nhds m] with _ k n p
      exact k ⟨p, n⟩
    · intro j _
      rcases lt_trichotomy (f j) x with p|p|p
      · exact (eventually_gt_nhds p).mono fun _ t _ => iff_of_true t p
      · exact Eventually.of_forall fun _ k => (k p).elim
      · exact (eventually_lt_nhds p).mono fun _ t _ => iff_of_false t.not_gt p.not_gt

  have lc : IsLocallyConstant (fun x => g x - (L x).ncard) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases m : x ∈ f '' u
    swap
    · filter_upwards [gap x, quiet x m] with y k e
      by_cases eq : y = x
      · exact eq ▸ rfl
      have s : L y = L x := Set.ext fun j =>
        and_congr_right fun z => k.2 j z (fun p => m ⟨j, z, p⟩)
      rw [s, same (k.1 eq), same m, e]
    obtain ⟨i, m, rfl⟩ := m
    filter_upwards [gap (f i), eventually_nhdsWithin_iff.mp (h _),
      eventually_nhdsWithin_iff.mp (change i m).2] with y k a b
    rcases lt_trichotomy y (f i) with p|rfl|p
    · have s : L y = L (f i) := by
        ext j
        apply and_congr_right
        intro q
        by_cases l : f j = f i
        · rw [l]
          exact iff_of_false p.not_gt (lt_irrefl _)
        exact k.2 j q l
      rw [s, same (k.1 p.ne), a p]
    · rfl
    · have s : L y = insert i (L (f i)) := by
        ext j
        rw [mem_insert_iff]
        by_cases e : j = i
        · subst j; exact iff_of_true ⟨m, p⟩ (.inl rfl)
        rw [or_iff_right e]
        exact and_congr_right fun q => k.2 j q (inj.ne e)

      have e : c y = g (f i) + 1 := by rw [b p,wall i m]; split <;> decide
      rw [s, ncard_insert_of_notMem (show i ∉ L (f i) from fun h => lt_irrefl _ h.2)
        (fin.subset fun _ h => h.1), same (k.1 p.ne'), e, Nat.cast_add, Nat.cast_one]
      abel

  have far' : ∀ᶠ x in cocompact ℝ, g x = 0 := by
    filter_upwards [far, (fin.image f).isCompact.compl_mem_cocompact]
      with x e k using (same k).trans e
  have count (x) : g x = (L x).ncard := by
    obtain ⟨y, e, h⟩ := ((far'.filter_mono atBot_le_cocompact).and
      ((eventually_all_finite fin).mpr fun j _ => eventually_lt_atBot (f j))).exists
    have s : L y = ∅ := eq_empty_iff_forall_notMem.mpr fun j m => (h j m.1).not_gt m.2
    apply sub_eq_zero.mp
    simpa [e, s] using lc.apply_eq_of_preconnectedSpace x y
  constructor
  · obtain ⟨y, e, h⟩ := ((far'.filter_mono atTop_le_cocompact).and
      ((eventually_all_finite fin).mpr fun j _ => eventually_gt_atTop (f j))).exists
    have s : L y = u := Subset.antisymm (fun _ m => m.1) (fun j q => ⟨q, h j q⟩)
    rw [count, s] at e
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff ..).mp e)
  · intro i m
    change _ ↔ Even (L (f i)).ncard
    rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, ← count, wall i m]
    cases bit i <;> decide

lemma band_sm (y : Band) : |y.val| < 1 := abs_lt.mpr y.property

def signBand (b : Bool) (y : Band) : Band :=
  ⟨orientHeight b y.val, abs_lt.mp (by rw [orientHeight_abs]; exact band_sm y)⟩

lemma signBand_signBand (b) : Involutive (signBand b) :=
  fun _ => Subtype.ext (orientHeight_orientHeight _ _)

variable {n : ℕ} {ι : Type}

structure PageDiagram (C : BeltSystem n ι) where
  batch : ClassMultiplicity
  gen : CompatibleClasses n batch
  vanishes_at_punctures : EvenAtPunctures n batch
  covers : C.covers batch
  level (i : ι) : Fin (batch (C.ribbonLabel i)) → Band
  inc (i) : StrictMono (level i)

namespace PageDiagram

variable {C : BeltSystem n ι} (S : PageDiagram C)

abbrev CombinedEndpoints (i) := Fin (S.batch (C.ribbonLabel i))

abbrev Leg := Σ x : C.Track, S.CombinedEndpoints x.1

def tau (d : Bool) (x : S.Leg) : S.Leg := ⟨C.mark d x.1, x.2⟩

lemma twice (d) : Involutive (S.tau d) := by
  rintro ⟨⟨i, x⟩, j⟩
  exact congrArg (fun y => (⟨⟨i, y⟩, j⟩ : S.Leg)) ((C i).twice d x)

lemma moves (d) (x) : S.tau d x ≠ x :=
  by
    intro e
    have q : C.mark d x.1 = x.1 := by
      have := congrArg Sigma.fst e
      exact this
    exact C.leaves d x.1 (by rw [q])

lemma used {i} (j : S.CombinedEndpoints i) : i ∈ C.used S.batch :=
  (C.used_iff _ _).mpr (Nat.zero_le _ |>.trans_lt j.isLt).ne'

def y (x : S.Leg) := signBand (C.sign x.1) (S.level _ x.2)

def a (x : S.Leg) := C.reach x.1 (S.y x).val

def port (x : S.Leg) := portIndex n (C.pos x.1)

lemma a_in (x) : S.a x ∈ portInterval n (S.port x) :=
  C.window_sub x.1 (C.reach_mem _ (band_sm _).le)

lemma a_inj : Injective S.a := by
  rintro ⟨x, r⟩ ⟨z, s⟩ e
  obtain ⟨q, k⟩ := C.reach_unique (band_sm _).le (band_sm _).le e
  change x = z at q
  subst z
  exact congrArg (Sigma.mk x) ((S.inc _).injective
    ((signBand_signBand (C.sign x)).injective (Subtype.ext k)))

abbrev word (i) := alternatingWord n S.batch (C.ribbonLabel i)

def bit (x : S.Leg) : Bool :=
  if C.sign x.1 then (S.word x.1.1).sign x.2 else !(S.word x.1.1).sign x.2

lemma spans : Spans (C.slice S.gen) S.batch := by
  intro _ m
  obtain ⟨i, rfl⟩ := S.covers _ m
  exact ⟨⟨i, m⟩, rfl⟩

def ruling : Heights (C.slice S.gen) S.batch where
  height i := S.level i.val
  mono i := S.inc i.val

abbrev diagram := S.ruling.draw

lemma diagram_loop {z} : z ∈ S.diagram ↔
    ∃ i, ∃ j : S.CombinedEndpoints i, ∃ θ, (C i).belt (θ, (S.level i j).val) = z := by
  unfold diagram Heights.draw DisjointAnnuli.union
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, m⟩
    obtain ⟨_, ⟨j, rfl⟩, θ, u⟩ := (AnnularChart.mem_circleFamily _).mp m
    exact ⟨i.val, j, θ, u⟩
  · rintro ⟨i, j, θ, u⟩
    exact ⟨⟨i, S.used j⟩, (AnnularChart.mem_circleFamily _).mpr ⟨_, ⟨j, rfl⟩, θ, u⟩⟩

lemma diagram_real {r : ℝ} (m : (r : ℂ) ∈ S.diagram) : r ∈ range S.a := by
  obtain ⟨i, j, θ, e⟩ := S.diagram_loop.mp m
  have k := (band_sm (S.level i j)).le
  obtain ⟨x, t⟩ := (C i).taps_of k (by rw [e]; exact (C i).height_at_zero)
  rw [e, Complex.ofReal_im] at t
  rw [t, (C i).hit x (C i).height_at_zero k] at e
  exact ⟨⟨⟨i, x⟩, j⟩, congrArg Complex.re e⟩

variable [Finite ι]

lemma plate : Multicurve n S.diagram :=
  ((C.slice S.gen).essentialMulticurve S.ruling.finite).toMulticurve

lemma diagram_label : label n S.diagram = S.batch :=
  ((C.slice S.gen).label_union S.ruling.finite).trans (S.ruling.batch_eq S.spans)

private lemma colors_under_reparametrization (b l : Bool) (f : ℝ → ℝ) (hf : StrictMono f)
    (paint : ℝ → ZMod 2) (a : ℝ)
    (left : ∀ᶠ x in 𝓝[<] a, paint (f (orientHeight b x)) = if l then 0 else 1)
    (right : ∀ᶠ x in 𝓝[>] a, paint (f (orientHeight b x)) = if l then 1 else 0)
    (openMap : IsOpenMap f) :
    (∀ᶠ y in 𝓝[<] (f (orientHeight b a)), paint y = if (if b then l else !l) then 0 else 1) ∧
    (∀ᶠ y in 𝓝[>] (f (orientHeight b a)), paint y = if (if b then l else !l) then 1 else 0) := by
  have op : IsOpenMap (f ∘ orientHeight b) := by
    cases b
    · exact openMap.comp (isOpenMap_neg ℝ)
    · exact openMap
  constructor <;> rw [eventually_nhdsWithin_iff] <;>
    refine op.nhds_le a (eventually_map.mpr ?_)
  all_goals
    filter_upwards [eventually_nhdsWithin_iff.mp left, eventually_nhdsWithin_iff.mp right]
      with x p q h
    simp only [mem_Iio, mem_Ioi] at p q
    simp only [comp_apply, mem_Iio, mem_Ioi, hf.lt_iff_lt] at h ⊢
    cases b
  · rw [q (neg_lt_neg_iff.mp h)]; cases l <;> rfl
  · exact p h
  · rw [p (neg_lt_neg_iff.mp h)]; cases l <;> rfl
  · exact q h

private lemma crossing (L : ParityLaw n) (w : S.Leg) :
    (∀ᶠ r : ℝ in 𝓝[<] (S.a w), insideParity S.diagram r = if S.bit w then 0 else 1) ∧
    (∀ᶠ r : ℝ in 𝓝[>] (S.a w), insideParity S.diagram r = if S.bit w then 1 else 0) := by
  obtain ⟨⟨i, x⟩, j⟩ := w
  let A := C i
  let θ := A.tap x 0
  have eq : ∀ᶠ t : ℝ in 𝓝 (S.level i j).val,
      (A.reach x (orientHeight (A.sign x) t) : ℂ) = A.belt (θ, t) := by
    filter_upwards [Icc_mem_nhds (S.level i j).property.1 (S.level i j).property.2]
      with t ht using (A.hit x A.height_at_zero (abs_le.mpr ht)).symm
  let f := Manifold.Collars.IncreasingDiffeo.affine A.width x.val A.width_pos
  have f_eq : A.reach x = f.fn := funext fun _ => add_comm _ _
  refine colors_under_reparametrization (A.sign x) ((S.word i).sign j) (A.reach x)
    (f_eq.symm ▸ f.strict)
    (fun r => insideParity S.diagram r) (S.level i j).val ?_ ?_ ?_
  · filter_upwards [S.ruling.black_left L S.spans S.vanishes_at_punctures ⟨i, S.used j⟩ j,
      eq.filter_mono nhdsWithin_le_nhds] with t p e
    rw [e]
    exact (p θ).2

  · filter_upwards [S.ruling.black_right L S.spans S.vanishes_at_punctures ⟨i, S.used j⟩ j,
      eq.filter_mono nhdsWithin_le_nhds] with t p e
    rw [e]
    exact (p θ).2
  · rw [f_eq]
    exact f.positive.regular.isOpenMap

lemma alternate (L : ParityLaw n) (j : ℕ) :
    Even {x | S.port x = j}.ncard ∧
    ∀ x : S.Leg, S.port x = j →
      (S.bit x = true ↔ Even {z | S.port z = j ∧ S.a z < S.a x}.ncard) := by
  classical
  let c (x : ℝ) := if x ∈ portInterval n j then insideParity S.diagram x else 0
  have loc {x : ℝ} (m : x ∈ portInterval n j) :
      ∀ᶠ y in 𝓝 x, c y = insideParity S.diagram y := by
    filter_upwards [(portInterval_open n j).mem_nhds m] with y h using ite_eq_left h
  refine toggles _ (toFinite _) S.a S.a_inj S.bit c ?_ ?_ ?_
  · have far := Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.eventually
      S.plate.insideParity_far
    filter_upwards [far] with x h
    simp [c, h]
  · intro x hx
    by_cases m : x ∈ portInterval n j
    · have r : (x : ℂ) ∉ S.diagram := by
        intro h
        obtain ⟨z, rfl⟩ := S.diagram_real h
        exact hx ⟨z, (S.a_in z).2.symm.trans m.2, rfl⟩
      filter_upwards [loc m, Complex.continuous_ofReal.continuousAt.eventually
        (S.plate.insideParity_local r)] with y h e
      rw [h, e, (loc m).self_of_nhds]

    by_cases hole : x ∈ PageCuts.punctures n
    · have w : insideParity S.diagram x = 0 :=
        S.plate.evenAtPunctures_iff.mp (by rw [S.diagram_label]; exact S.vanishes_at_punctures) _ hole
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
        (S.plate.insideParity_local (show (x : ℂ) ∉ S.diagram from fun h => S.plate.sub h hole))]
        with y hy
      simp [c, m, hy, w]
    · filter_upwards [(portInterval_open n (portIndex n x)).mem_nhds (show x ∈
            portInterval n _ from ⟨hole, rfl⟩)]
        with y hy
      have ny : y ∉ portInterval n j := fun k => m ⟨hole, hy.2.symm.trans k.2⟩
      simp [c, m, ny]
  · intro x e
    have n := loc (x := S.a x) (e ▸ S.a_in x)
    constructor
    · exact ((n.filter_mono nhdsWithin_le_nhds).and (S.crossing L x).1).mono
        fun _ k => k.1.trans k.2
    · exact ((n.filter_mono nhdsWithin_le_nhds).and (S.crossing L x).2).mono
        fun _ k => k.1.trans k.2

end PageDiagram

end PageCuts

end

end OAI.Geometry.ExoticSphere
