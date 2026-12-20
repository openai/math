module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Study
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.StrictCutAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagCone
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic

/-!
# Finite flag joins and masked generators

The masks for geometric testing are first-class simplex generators
(after splitting into sufficiently fine colors). Thus their finite
joins belong to our listed grammar.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Jet Filter Topology

variable {E : Curve} {g : ℕ} {ι : Type*}

section
variable {X : Type*} [Flags X]

/-- Finite flag join (including zero). -/
def pool (s : Finset ι) (f : ι → X) : X := s.fold (· ⊔ ·) 0 f

@[simp] lemma pool_empty (f : ι → X) : pool ∅ f = 0 := Finset.fold_empty

lemma pool_insert [DecidableEq ι] {s : Finset ι} {i} (hi : i ∉ s) (f : ι → X) :
    pool (insert i s) f = f i ⊔ pool s f :=
  Finset.fold_insert hi

lemma pool_nonneg (s : Finset ι) (f : ι → X) : 0 ≤ pool s f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih =>
    rw [pool_insert hi]
    exact ih.trans le_sup_right

lemma pool_cap {s : Finset ι} {f : ι → X} {b} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, InCap 0 b (f i)) : InCap 0 b (pool s f) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact ⟨by simp, anchor_nonneg hb⟩
  | insert _ _ hi ih =>
    rw [pool_insert hi]
    exact (h _ (by simp)).sup (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma strictCut_pool [CutTheory X] (s : Finset ι) (f : ι → X) {t} (ht : 0 ≤ t) :
    strictCut (pool s f) t = ⨆ i ∈ s, strictCut (f i) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [strictCut_zero, ht.not_gt]
  | insert _ _ hi ih => rw [pool_insert hi, strictCut_sup, ih, Finset.iSup_insert]

/-- Finite flag join over the whole type (including zero). -/
def pond [Finite ι] (f : ι → X) : X :=
  let := Fintype.ofFinite ι
  pool Finset.univ f

lemma pond_nonneg [Finite ι] (f : ι → X) : 0 ≤ pond f :=
  pool_nonneg _ _

lemma pond_cap [Finite ι] {f : ι → X} {b} (hb : 0 ≤ b)
    (h : ∀ i, InCap 0 b (f i)) : InCap 0 b (pond f) :=
  pool_cap hb (fun i _ => h i)

lemma strictCut_pond [CutTheory X] [Finite ι] (f : ι → X) {t} (ht : 0 ≤ t) :
    strictCut (pond f) t = ⨆ i, strictCut (f i) t := by
  simp [pond, strictCut_pool _ _ ht]

lemma flag_ext {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ t, 0 ≤ t → strictCut x t = strictCut y t) : x = y := by
  apply strictCut_ext
  intro t
  by_cases ht : 0 ≤ t
  · exact h t ht
  have h1 := strictCut_mono hx t
  have h2 := strictCut_mono hy t
  rw [strictCut_zero, ite_eq_left (not_le.mp ht), top_le_iff] at h1 h2
  rw [h1, h2]

end

section
variable {X : ℕ → Type 1} [∀ n, Flags (X n)]
variable {s : ∀ n, Find.Tuner E g (X n)} {W : ℝ}

lemma Generated.zero : Generated s W (fun _ => 0) := by
  simpa using (Generated.const (s := s) (W := W) 0)

lemma Generated.pool {t : Finset ι} {f : ∀ n, ι → X n}
    (h : ∀ i ∈ t, Generated s W (fun n => f n i)) :
    Generated s W (fun n => pool t (f n)) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using (Generated.zero (s := s) (W := W))
  | insert _ _ hi ih =>
    simp_rw [pool_insert hi]
    exact (h _ (by simp)).sup (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma Generated.pond [Finite ι] {f : ∀ n, ι → X n}
    (h : ∀ i, Generated s W (fun n => f n i)) :
    Generated s W (fun n => pond (f n)) :=
  Generated.pool (fun i _ => h i)

variable {Ω : Type} {l : Filter Ω} [l.NeBot] {L : Type 1} [RankLat L] {k n : Ω → ℕ}
variable {c : RankCone l (fun i => Obj (X (n i))) L}

lemma Listed.zero : Listed s W k n c 0 := by
  refine ⟨fun _ _ => 0, fun _ => .zero, ?_⟩
  simp_rw [canonical_zero]
  exact ⟨RankCone.uniform_zero, c.limF_zero⟩

lemma Listed.sup {x y} (hx : Listed s W k n c x) (hy : Listed s W k n c y) :
    Listed s W k n c (x ⊔ y) := by
  obtain ⟨a, ha, ua, rfl⟩ := hx
  obtain ⟨b, hb, ub, rfl⟩ := hy
  refine ⟨fun k n => a k n ⊔ b k n, fun j => (ha j).sup (hb j), ?_⟩
  simp_rw [canonical_sup]
  exact ⟨ua.sup ub, c.limF_sup ua ub⟩

lemma Listed.pool {t : Finset ι} {f : ι → OAI.NumberTheory.ShaFiniteness.F L}
    (h : ∀ i ∈ t, Listed s W k n c (f i)) :
    Listed s W k n c (pool t f) := by
  classical
  induction t using Finset.induction with
  | empty => rw [pool_empty]; exact .zero
  | insert _ _ hi ih =>
    rw [pool_insert hi]
    exact (h _ (by simp)).sup (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

lemma Listed.pond [Finite ι] {f : ι → OAI.NumberTheory.ShaFiniteness.F L}
    (h : ∀ i, Listed s W k n c (f i)) : Listed s W k n c (pond f) :=
  Listed.pool (fun i _ => h i)

end

namespace Study
variable (s : Study)

/-- Source two-stage flag. -/
abbrev Mesh := ℕ → ∀ n, (s.source n).X s.p.W

abbrev meshAt (x : s.Mesh) (i : s.Ω) := x (s.k i) (s.n i)

/-- Ambient profile from a mesh. -/
def read (x : s.Mesh) : OAI.NumberTheory.ShaFiniteness.F s.L :=
  s.X.cone.limF (fun i => canonical (s.meshAt x i))

/-- Witness for reading a listed flag. -/
structure MeshOK (x : s.Mesh) : Prop where
  gen : ∀ᶠ k in atTop, Generated s.tuner s.p.W (x k)
  cap : ∃ a b : ℝ, ∀ᶠ i in s.U, InCap a b (s.meshAt x i)

variable {s} {x : s.Mesh}

private lemma MeshOK.uniform (h : s.MeshOK x) :
    RankCone.Uniform s.U (fun i => canonical (s.meshAt x i)) := by
  obtain ⟨a, b, e⟩ := h.cap
  refine ⟨a, b, e.mono fun i hi => ⟨?_, ?_⟩⟩
  · rw [← canonical_anchor, canonical_le_canonical]
    exact hi.1
  · rw [← canonical_anchor, canonical_le_canonical]
    exact hi.2

lemma MeshOK.listed (h : s.MeshOK x) : s.Z (s.read x) := by
  classical
  let good k := Generated s.tuner s.p.W (x k)
  let y : s.Mesh := fun k => if good k then x k else fun _ => 0
  have e : ∀ᶠ i in s.U, canonical (s.meshAt x i) = canonical (s.meshAt y i) :=
    (s.k_top.eventually h.gen).mono fun i hi => by
      dsimp only [meshAt, y]
      rw [ite_eq_left (show good _ from hi)]
  refine ⟨y, fun k => ?_, h.uniform.congr e, (s.X.cone.limF_congr e).symm⟩
  dsimp only [y]
  split
  · assumption
  · exact .zero

private lemma strict_canonical {X : Type 1} [Flags X] (f : X) (t) :
    strictCut (canonical f) t = strictCut f t := by simp only [strictCut, cut_canonical]

lemma MeshOK.read_strict (h : s.MeshOK x) (t) :
    strictCut (s.read x) t =
      ⨆ u > t, s.X.cone.lim (fun i => strictCut (s.meshAt x i) u) := by
  rw [read, s.X.cone.strictCut_limF h.uniform]
  simp_rw [strict_canonical]

lemma MeshOK.strict_le (h : s.MeshOK x) (t) :
    strictCut (s.read x) t ≤ s.X.cone.lim (fun i => strictCut (s.meshAt x i) t) := by
  rw [h.read_strict]
  exact iSup₂_le fun u hu => s.X.cone.monotone (fun _ => antitone_strictCut _ hu.le)

lemma MeshOK.le_strict (h : s.MeshOK x) {t u : ℝ} (hu : t < u) :
    s.X.cone.lim (fun i => strictCut (s.meshAt x i) u) ≤ strictCut (s.read x) t := by
  rw [h.read_strict]
  exact le_iSup₂_of_le u hu le_rfl

end Study

/-- The strict cuts read geometric levels, including at zero by continuity. -/
lemma strict_simplex {T : First} {J : Type} [Fintype J] [DecidableEq J]
    {p : Page T E J} (h : p.Geometry)
    {w : ℝ} {B : Box} (hw : B.mass ≤ w) (C)
    {P b} (hP : Named T P) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    strictCut (p.simplex w B C P b) t = p.level w B C P b (B.h - t) := by
  apply tendsto_nhds_unique (tendsto_cut_right _ _)
  apply ((h.continuous_level hw C hP hb).continuousAt.tendsto.comp
    (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (h.cut_simplex hw C hP hb (ht.trans_lt hu)).symm

private lemma simplex_iUnion {T : First} {J : Type} [Fintype J] [DecidableEq J]
    {p : Page T E J} (h : p.Geometry)
    {w : ℝ} {B : Box} (hw : B.mass ≤ w) [Finite ι] (C : ι → Set T.Color)
    {P b} (hP : Named T P) (hb : 0 ≤ b) :
    p.simplex w B (⋃ j, C j) P b = pond (fun j => p.simplex w B (C j) P b) := by
  apply flag_ext (by simpa using (p.simplex_cap w B (⋃ j, C j) P b).1) (pond_nonneg _)
  intro t ht
  simp_rw [strictCut_pond _ ht, strict_simplex h hw _ hP hb ht]
  exact p.event_iUnion ..

lemma colors_all (T : First) : colorsOf (E := E) T .all = Set.univ := rfl

lemma colors_single (T : First) (k) (σ : FA.Color E k) :
    colorsOf T (.single k σ) = colorsOver T σ := rfl

private lemma colors_split (c : Find.Color E) {k} (hk : c.depth ≤ k) :
    ∃ (I : Type) (_ : Finite I) (f : I → FA.Color E k),
      ∀ T, colorsOf T c = ⋃ i, colorsOver T (f i) := by
  cases c with
  | all =>
    exact ⟨FA.Color E k, inferInstance, id, fun _ => (colorsOver_all ..).symm⟩
  | single j σ =>
    have h := E.packetField_mono (show j ≤ k from hk)
    exact ⟨{r // NF.restrictGal h r = σ}, inferInstance, Subtype.val,
      fun T => colorsOver_split T h σ⟩

namespace Study
variable (s : Study)

lemma names_eventually {P : s.Ax → s.Pt} (hP : ∀ j, P j ∈ s.E.labels) :
    ∀ᶠ n in atTop, Named (s.T n) (fun _ => P) := by
  filter_upwards [eventually_all.mpr fun j =>
    s.stage_top.eventually (s.E.eventually_label (hP j))] with n hn
  intro _ j
  rw [s.field]
  exact hn j

lemma gen_simplex [GeometryAPI]
    {B : Box} (hw : B.mass ≤ s.p.W) (c : Find.Color s.E)
    {P : s.Ax → s.Pt} {b} (hP : ∀ j, P j ∈ s.E.labels) (hb : 0 ≤ b) :
    Generated s.tuner s.p.W
      (fun n => (s.source n).simplex s.p.W B (colorsOf _ c) (fun _ => P) b) := by
  rcases B.h_nonneg.eq_or_lt with hh | hh
  · apply Generated.zero.congr
    refine .of_forall fun n => ?_
    obtain ⟨h1, h2⟩ := (s.source n).simplex_cap s.p.W B (colorsOf _ c) (fun _ => P) b
    rw [← hh] at h2
    simpa using le_antisymm h1 h2
  obtain ⟨k, hk, hPk⟩ := ((eventually_ge_atTop c.depth).and
    (eventually_all.mpr fun j => s.E.eventually_label (hP j))).exists
  obtain ⟨I, hI, f, hf⟩ := colors_split c hk
  have g (i : I) :
      Generated s.tuner s.p.W
        (fun n => (s.source n).simplex s.p.W B (colorsOver _ (f i)) (fun _ => P) b) := by
    simp_rw [Page.simplex_vertical _ s.Rpos hh _ hPk]
    exact (Generated.sim _ (Page.vertical_fixed s.Rpos hh hw _ hPk hb)).dil hh
  apply (Generated.pond g).congr
  filter_upwards [s.names_eventually hP] with n hn
  rw [hf]
  exact (simplex_iUnion (s.source_valid n).geo hw _ hn hb).symm

end Study


namespace Mask
variable {P : Type}

@[expose] def coef (a : Mask g P) (β : ℝ) (i : Fin g) : ℝ :=
  if i ∈ a.active then β else 0

lemma coef_nonneg (a : Mask g P) {β} (hb : 0 ≤ β) : 0 ≤ a.coef β := by
  intro i; simp [coef]; split <;> simp [hb]

lemma coef_sum (a : Mask g P) (β) (y : Fin g → ℝ) :
    ∑ i, a.coef β i * y i = β * a.score y := by
  simp [coef, score, ite_mul, Finset.mul_sum]

@[simp] lemma coef_empty [Zero P] (β) :
    (empty : Mask g P).coef β = 0 := by
  ext; simp [coef]

@[simp] lemma coef_single [Zero P] (i : Fin g) (v : P) (β) :
    (single i v).coef β = Pi.single i β := by
  ext; simp [coef, Pi.single_apply]

lemma coef_pair [Zero P] {i j : Fin g} (h : i ≠ j) (v y : P) (β) :
    (pair i j v y).coef β = Pi.single i β + Pi.single j β := by
  ext k
  by_cases hk : k = i
  · simp [coef, hk, h]
  · simp [coef, hk, Pi.single_apply]

variable {T : First}
variable (a : Mask g (E.Point KB)) (p : Page T E (Fin g))
variable (w : ℝ) (B : Box) (C : Set T.Color)

abbrev level (β t : ℝ) : p.L w :=
  p.level w B C (fun _ => a.label) (a.coef β) t

abbrev pure (t : ℝ) : p.L w :=
  p.pureCut w B C (fun _ => a.label) (a.coef 1) t

abbrev simplex (β : ℝ) : p.X w :=
  p.simplex w B C (fun _ => a.label) (a.coef β)

end Mask

namespace Spray
variable {T : First}
variable (sp : Spray E g) (p : Page T E (Fin g)) (w : ℝ)
variable (B : Box) (C : Set T.Color) (q : Query g (E.Point KB))

/-- Query score flag on a page, joining all masks of the spray test. -/
def plate (β : ℝ) : p.X w :=
  pool (sp.emit q) (fun a => a.simplex p w B C β)

/-- All masks emitted have field of definition in bounds. -/
@[expose] def Safe (T : First) (q : Query g (E.Point KB)) : Prop :=
  ∀ a ∈ sp.emit q, a.All (· ∈ E.rational T.K)

lemma plate_cap (β) : InCap 0 B.h (sp.plate p w B C q β) :=
  pool_cap B.h_nonneg (fun _ _ => p.simplex_cap ..)

variable {p w B sp q} {β : ℝ}

lemma strict_plate (h : p.Geometry) (hw : B.mass ≤ w) (hs : sp.Safe T q)
    (hb : 0 ≤ β) {t} (ht : 0 ≤ t) :
    strictCut (sp.plate p w B C q β) t =
      ⨆ a ∈ sp.emit q, a.level p w B C β (B.h - t) := by
  rw [plate, strictCut_pool _ _ ht]
  exact iSup_congr fun a => iSup_congr fun ha =>
    strict_simplex h hw C (named_const (hs a ha)) (a.coef_nonneg hb) ht

end Spray

namespace Query

structure Test (q : Query g (E.Point KB)) : Prop where
  valid : q.Valid
  labels : q.All (· ∈ E.labels)

lemma test_empty : Test (axis .empty : Query g (E.Point KB)) :=
  ⟨trivial, Mask.all_empty E.labels.zero_mem⟩

lemma test_ray {v} (hv : Ray g v) {p} (hp : p ∈ E.labels) : Test (g := g) (ray v p) :=
  ⟨hv, hp⟩

lemma test_pair {u v} (hu : u ∈ E.labels) (hv : v ∈ E.labels) (i j : Fin g) :
    Test (axis (.pair i j u v)) :=
  ⟨trivial, Mask.all_pair E.labels.zero_mem hu hv i j⟩

lemma Test.attached {r : Frame g} {q : Query g (E.Point KB)} (h : q.Test)
    {a} (ha : q.Attached r a) : a.All (· ∈ E.labels) := by
  rcases ha with he | ⟨i, _, p, rfl, _, rfl⟩
  · exact he.all h.labels E.labels.zero_mem
  · exact Mask.all_single E.labels.zero_mem (E.labels.neg_mem h.labels) i

end Query

namespace Study

variable (s : Study)

abbrev Addr := Query s.p.g s.Pt
abbrev Patch := Mask s.p.g s.Pt

variable {q : s.Addr}

lemma mask_labels (hq : q.Test) (k) {a} (ha : a ∈ (s.spray k).emit q) :
    a.All (· ∈ s.E.labels) :=
  s.closed k s.E.labels (fun l =>
    (s.E.grid_le_packetField l).trans (s.E.packetField_labels l)) q hq.valid hq.labels a ha

lemma mask_eventually {a : s.Patch} (ha : a.All (· ∈ s.E.labels)) :
    ∀ᶠ n in atTop, a.All (· ∈ s.E.rational (s.T n).K) := by
  filter_upwards [eventually_all.mpr fun j =>
    s.stage_top.eventually (s.E.eventually_label (ha j))] with n hn
  rw [s.field]
  exact hn

lemma safe_eventually (hq : q.Test) (k) :
    ∀ᶠ n in atTop, (s.spray k).Safe (s.T n) q :=
  (eventually_all_finset _).mpr fun _ ha =>
    s.mask_eventually (s.mask_labels hq k ha)

lemma safe (hq : q.Test) :
    ∀ᶠ i in s.U, (s.spray (s.k i)).Safe (s.tape i) q :=
  s.late_event (P := fun k n => (s.spray k).Safe (s.T n) q) (s.safe_eventually hq)

lemma mask_safe {a : s.Patch} (ha : a.All (· ∈ s.E.labels)) :
    ∀ᶠ i in s.U, a.All (· ∈ s.E.rational (s.tape i).K) :=
  s.n_top.eventually (s.mask_eventually ha)

/-- Constant parameters through the two scales give the profile. -/
abbrev portrait (B : Box) (c : Find.Color s.E) (q : s.Addr) (β : ℝ) : s.Mesh :=
  fun k n => (s.spray k).plate (s.source n) s.p.W B (colorsOf _ c) q β

@[expose] def profile (B : Box) (c : Find.Color s.E) (q : s.Addr) (β : ℝ) : OAI.NumberTheory.ShaFiniteness.F s.L :=
  s.read (s.portrait B c q β)

variable [GeometryAPI] {B : Box} {β : ℝ}

lemma gen_plate (hw : B.mass ≤ s.p.W) (c : Find.Color s.E)
    (hq : q.Test) (hb : 0 ≤ β) (k) :
    Generated s.tuner s.p.W (s.portrait B c q β k) :=
  Generated.pool (fun a ha =>
    s.gen_simplex hw c (s.mask_labels hq k ha) (a.coef_nonneg hb))

lemma portrait_ok (hw : B.mass ≤ s.p.W) (c : Find.Color s.E)
    (hq : q.Test) (hb : 0 ≤ β) :
    s.MeshOK (s.portrait B c q β) :=
  ⟨.of_forall (s.gen_plate hw c hq hb), 0, B.h, .of_forall fun _ => Spray.plate_cap ..⟩

lemma profile_listed (hw : B.mass ≤ s.p.W) (c : Find.Color s.E)
    (hq : q.Test) (hb : 0 ≤ β) :
    s.Z (s.profile B c q β) :=
  (s.portrait_ok hw c hq hb).listed

end Study

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
