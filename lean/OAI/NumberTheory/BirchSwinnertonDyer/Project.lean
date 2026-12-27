module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
public import OAI.NumberTheory.BirchSwinnertonDyer.Bus
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter Topology Set

namespace BSD.CAT

/-!
# Isometries, projections and centers
-/

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {s s' : Set X} {r : Set Y} {f : X → Y}

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Isometry.catIsMix (hf : Isometry f) {x y z : X} {t : ℝ}
    (h : IsMix t x y z) : IsMix t (f x) (f y) (f z) := by
  simpa only [IsMix, hf.dist_eq] using h

section Busemann
variable [Busemann X] [Busemann Y]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Isometry.catMix (hf : Isometry f) (t : ℝ) (x y : X) :
    f (mix t x y) = mix t (f x) (f y) := by
  simpa only [mix_clip] using (hf.catIsMix (isMix_mix_clip t x y)).eq_mix (clip_mem _)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Isometry.catMid (hf : Isometry f) (x y : X) :
    f (mid x y) = mid (f x) (f y) := hf.catMix ..

lemma MixClosed.image (hs : MixClosed s)
    (hf : ∀ t x y, f (mix t x y) = mix t (f x) (f y)) : MixClosed (f '' s) := by
  constructor
  rintro t _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨_, hs.mem hx hy _, hf ..⟩

lemma MixClosed.preimage (hr : MixClosed r)
    (hf : ∀ t x y, f (mix t x y) = mix t (f x) (f y)) : MixClosed (f ⁻¹' r) := by
  constructor
  rintro t _ x y hx hy
  rw [mem_preimage, hf]
  exact hr.mem hx hy t

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.Isometry.catRange (hf : Isometry f) : MixClosed (range f) := by
  rw [← image_univ]
  exact MixClosed.univ.image hf.catMix

instance : MixClosed (∅ : Set X) := ⟨fun _ _ _ _ hx _ ↦ hx.elim⟩

instance (x : X) : MixClosed ({x} : Set X) := by
  constructor
  rintro t _ y z rfl rfl
  simp

lemma MixClosed.iUnion {ι : Sort*} {s : ι → Set X}
    (hd : Directed (· ⊆ ·) s) (hs : ∀ i, MixClosed (s i)) : MixClosed (⋃ i, s i) := by
  constructor
  intro t _ x y hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  obtain ⟨k,hik,hjk⟩ := hd i j
  exact mem_iUnion.mpr ⟨k, (hs k).mem (hik hi) (hjk hj) t⟩

lemma MixClosed.fixed {f : X → X} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    MixClosed {x | f x = x} := by
  constructor
  intro t ht x y hx hy
  change f x = x at hx; change f y = y at hy
  refine IsMix.eq_mix ⟨?_,?_⟩ ht
  · simpa only [hx, dist_mix_left ht] using hf x (mix t x y)
  · simpa only [hy, dist_mix_right ht] using hf (mix t x y) y

/-- Closed convex hull. -/
def mixHull (s : Set X) : Set X :=
  ⋂ (s' : Set X) (_ : IsClosed s') (_ : MixClosed s') (_ : s ⊆ s'), s'

instance (s : Set X) : IsClosed (mixHull s) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ h

instance (s : Set X) : MixClosed (mixHull s) :=
  .iInter fun _ ↦ .iInter fun _ ↦ .iInter fun h ↦ .iInter fun _ ↦ h

lemma closed_mixHull (s : Set X) : IsClosed (mixHull s) := inferInstance

lemma mixClosed_mixHull (s : Set X) : MixClosed (mixHull s) := inferInstance

lemma subset_mixHull (s : Set X) : s ⊆ mixHull s := by
  simp only [mixHull, subset_iInter_iff]
  exact fun _ _ _ h ↦ h

lemma mixHull_min (hc : IsClosed s') (hm : MixClosed s') (h : s ⊆ s') : mixHull s ⊆ s' := by
  intro x hx
  simp only [mixHull, mem_iInter] at hx
  exact hx _ hc hm h

lemma mixHull_mono (h : s ⊆ s') : mixHull s ⊆ mixHull s' :=
  mixHull_min inferInstance inferInstance (h.trans (subset_mixHull _))

lemma mapsTo_mixHull (h : MapsTo f s r) (hc : Continuous f)
    (hf : ∀ t x y, f (mix t x y) = mix t (f x) (f y)) :
    MapsTo f (mixHull s) (mixHull r) :=
  mixHull_min ((closed_mixHull _).preimage hc) ((mixClosed_mixHull _).preimage hf)
    fun _ hx ↦ subset_mixHull _ (h hx)

lemma bounded_mixHull (h : Bornology.IsBounded s) : Bornology.IsBounded (mixHull s) := by
  rcases isEmpty_or_nonempty X with _|⟨x⟩
  · rw [show mixHull s = ∅ by ext x; exact isEmptyElim x]
    exact Bornology.isBounded_empty
  obtain ⟨r,hr⟩ := h.subset_closedBall (Classical.choice x)
  exact Metric.isBounded_closedBall.subset
    (mixHull_min Metric.isClosed_closedBall (.closedBall _ _) hr)

open TopologicalSpace in
lemma separable_mixHull (h : IsSeparable s) : IsSeparable (mixHull s) := by
  let F (p : ℝ × X × X) := mix p.1 p.2.1 p.2.2
  let H : ℕ → Set X := Nat.rec s (fun _ z ↦ F '' (univ ×ˢ z ×ˢ z))
  have hm : Monotone H :=
    monotone_nat_of_le_succ fun i x hx ↦
      ⟨(0,x,x), ⟨trivial,hx,hx⟩, mix_self ..⟩
  have hc : MixClosed (⋃ i, H i) := by
    constructor
    intro t _ x y hx hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨max i j + 1, (t,x,y),
      ⟨trivial,hm (le_max_left i j) hi, hm (le_max_right i j) hj⟩, rfl⟩
  have hs : IsSeparable (⋃ i, H i) := by
    rw [isSeparable_iUnion]
    intro i
    induction i with
    | zero => exact h
    | succ i hi =>
      show IsSeparable (F '' (univ ×ˢ H i ×ˢ H i))
      exact ((isSeparable_univ_iff.mpr inferInstance).prod (hi.prod hi)).image (by unfold F; fun_prop)
  exact hs.closure.mono (mixHull_min isClosed_closure hc.closure fun x hx ↦
    subset_closure (mem_iUnion.mpr ⟨0,hx⟩))

end Busemann

/-- Strong nearest-point property. -/
structure Nearest (s : Set X) (x p : X) : Prop where
  mem : p ∈ s
  pyth {y} : y ∈ s → dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2

open Classical in
/-- Nearest-point projection, falling back to identity. -/
def project (s : Set X) (x : X) : X :=
  if h : ∃ p, Nearest s x p then h.choose else x

variable {x y p q : X}

lemma Nearest.self (hx : x ∈ s) : Nearest s x x := ⟨hx, fun _ ↦ by simp⟩

lemma Nearest.dist_le (h : Nearest s x p) (hy : y ∈ s) : dist x p ≤ dist x y :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.pyth hy)) dist_nonneg

lemma Nearest.eq_of_le (h : Nearest s x p) (hy : y ∈ s) (hle : dist x y ≤ dist x p) :
    p = y := by
  have hle' : dist x y ^ 2 ≤ dist x p ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [h.pyth hy, sq_nonneg (dist p y)]))

lemma Nearest.unique (h : Nearest s x p) (h' : Nearest s x q) : p = q :=
  h.eq_of_le h'.mem (h'.dist_le h.mem)

lemma Nearest.project_eq (h : Nearest s x p) : project s x = p := by
  have H : ∃ p, Nearest s x p := ⟨_,h⟩
  rw [project, _root_.dite_eq_left H]
  exact H.choose_spec.unique h

@[simp]
lemma project_eq_self (hx : x ∈ s) : project s x = x := (Nearest.self hx).project_eq

lemma Nearest.map (hf : Isometry f) (h : Nearest s x p) :
    Nearest (f '' s) (f x) (f p) := by
  refine ⟨mem_image_of_mem _ h.mem, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  simpa only [hf.dist_eq] using h.pyth hy

section
variable [CAT0 X]

lemma Nearest.short (h : Nearest s x p) (h' : Nearest s y q) : dist p q ≤ dist x y := by
  rcases dist_nonneg (x := p) (y := q) |>.eq_or_lt with hz|hz
  · rw [← hz]; exact dist_nonneg
  have a := quad x y q p
  have b := h'.pyth h.mem
  rw [dist_comm q p] at a b
  apply le_of_mul_le_mul_right _ hz
  linarith [h.pyth h'.mem]

variable [CompleteSpace X]

/-- Nonempty closed convex region. Optional shorthand. -/
structure Region (s : Set X) : Prop where
  closed : IsClosed s
  mixClosed : MixClosed s
  nonempty : s.Nonempty

namespace Region

variable (hs : Region s)
include hs

lemma nearest_project (x : X) : Nearest s x (project s x) := by
  obtain ⟨p,hp,H⟩ := hs.mixClosed.exists_project hs.closed hs.nonempty x
  have h : Nearest s x p := ⟨hp, H _⟩
  rwa [h.project_eq]

lemma project_mem (x : X) : project s x ∈ s := (hs.nearest_project x).mem

lemma project_lipschitz : LipschitzWith 1 (project s) :=
  .mk_one fun x y ↦ (hs.nearest_project x).short (hs.nearest_project y)

lemma project_image (hf : Isometry f) (x : X) : project (f '' s) (f x) = f (project s x) :=
  ((hs.nearest_project x).map hf).project_eq

lemma map_project_of_short {g : X → X} (hg : ∀ x y, dist (g x) (g y) ≤ dist x y)
    (h : MapsTo g s s) (hx : g x = x) : g (project s x) = project s x :=
  ((hs.nearest_project x).eq_of_le (h (hs.project_mem _))
    (by simpa only [hx] using hg x (project s x))).symm

lemma nearest_of_le (hp : p ∈ s) (h : ∀ y ∈ s, dist x p ≤ dist x y) : Nearest s x p := by
  rw [← (hs.nearest_project x).eq_of_le hp (h _ (hs.project_mem _))]
  exact hs.nearest_project _

lemma project_mix (x : X) (t : ℝ) : project s (mix t x (project s x)) = project s x := by
  refine (hs.nearest_of_le (hs.project_mem _) (fun y hy ↦ ?_)).project_eq
  have a := dist_triangle x (mix t x (project s x)) y
  have b := isMix_mix_clip t x (project s x)
  rw [b.left] at a
  rw [b.right]
  linarith [(hs.nearest_project x).dist_le hy]

end Region
end

/-- Asymptotic circumcenter data for a filter (`b` is radius squared). -/
structure AtCenter (L : Filter X) (x : X) (b : ℝ) : Prop where
  radius : ∀ c > b, ∀ᶠ z in L, dist z x ^ 2 ≤ c
  variance {y c} : (∀ᶠ z in L, dist z y ^ 2 ≤ c) → b + dist x y ^ 2 ≤ c

lemma exists_atCenter [CompleteSpace X] [CAT0 X] {L : Filter X} [L.NeBot]
    {o : X} {R : ℝ} (h : ∀ᶠ z in L, dist z o ≤ R) : ∃ x b, AtCenter L x b := by
  let ι := {p : X × ℝ // ∀ᶠ z in L, dist z p.1 ^ 2 ≤ p.2}
  have : Nonempty ι := ⟨(⟨(o,R^2), h.mono fun z hz ↦ pow_le_pow_left₀ dist_nonneg hz 2⟩ : ι)⟩
  let f (i : ι) := i.val.2
  let g (i : ι) := i.val.1
  have hb : BddBelow (range f) := by
    use 0
    rintro _ ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := i.property.exists
    exact (sq_nonneg (dist z (g i))).trans hz
  have step (i j : ι) (t : ℝ) (ht : t ∈ Icc 0 1) :
      ∃ k, f k ≤ (1-t)*f i + t*f j - t*(1-t)*dist (g i) (g j) ^ 2 := by
    refine ⟨⟨(mix t (g i) (g j),_), ?_⟩, le_rfl⟩
    filter_upwards [i.property, j.property] with z hi hj
    exact (dist_mix_sq_le ht z (g i) (g j)).trans (sub_le_sub_right
      (add_le_add (mul_le_mul_of_nonneg_left hi (in_flip ht).1)
        (mul_le_mul_of_nonneg_left hj ht.1)) _)
  obtain ⟨x,⟨u,hu,hv⟩,hx⟩ := exists_center g f hb step
  refine ⟨x,⨅ i, f i, ?_, fun {y c} hy ↦ hx ⟨(y,c),hy⟩⟩
  intro c hc
  have hL : Tendsto (fun n ↦ f (u n) + (2*(R + dist o x))*dist (g (u n)) x) atTop
      (𝓝 (⨅ i, f i)) := by
    simpa using hv.add ((hu.dist (tendsto_const_nhds (x := x))).const_mul (2*(R + dist o x)))
  obtain ⟨n,hn⟩ := (hL.eventually (gt_mem_nhds hc)).exists
  filter_upwards [h, (u n).property] with z hz hz'
  refine le_trans ?_ (show _ < c from hn).le
  set y := g (u n)
  change dist z y ^ 2 ≤ f (u n) at hz'
  have hx' : dist z x ≤ R + dist o x := (dist_triangle z o x).trans (add_le_add_left hz _)
  linarith only [mul_le_mul_of_nonneg_right hx' (dist_nonneg (x := y) (y := x)),
    hz', sq_nonneg (dist z x - dist z y),
    mul_le_mul_of_nonneg_left (dist_triangle z y x) (dist_nonneg (x := z) (y := x))]

namespace AtCenter

variable {L : Filter X} {b c : ℝ}

lemma compare (h : AtCenter L x b) (hy : ∀ a > c, ∀ᶠ z in L, dist z y ^ 2 ≤ a) :
    b + dist x y ^ 2 ≤ c :=
  le_of_forall_gt_imp_ge_of_dense fun a ha ↦ h.variance (hy a ha)

lemma eq (h : AtCenter L x b) (hy : ∀ a > b, ∀ᶠ z in L, dist z y ^ 2 ≤ a) : x = y :=
  dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [h.compare hy, sq_nonneg (dist x y)]))

lemma unique (h : AtCenter L x b) (hy : AtCenter L y c) : x = y ∧ b = c := by
  have e : b = c := le_antisymm
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.compare hy.radius))
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (hy.compare h.radius))
  subst e
  exact ⟨h.eq hy.radius, rfl⟩

lemma fixed_of_short (h : AtCenter L x b) {g : X → X}
    (hg : ∀ x y, dist (g x) (g y) ≤ dist x y) (hm : L ≤ L.map g) : g x = x := by
  symm
  refine h.eq (fun a ha ↦ hm ?_)
  change ∀ᶠ z in L, dist (g z) (g x) ^ 2 ≤ a
  filter_upwards [h.radius a ha] with z hz
  exact (pow_le_pow_left₀ dist_nonneg (hg z x) 2).trans hz

lemma neBot (h : AtCenter L x b) : L.NeBot := by
  constructor
  rintro rfl
  linarith [h.variance (y := x) (c := b-1) (by simp), sq_nonneg (dist x x)]

lemma mem [CAT0 X] [CompleteSpace X] (h : AtCenter L x b)
    (hc : IsClosed s) (hm : MixClosed s) (hs : s ∈ L) : x ∈ s := by
  have := h.neBot
  have hr : Region s := ⟨hc, hm, Filter.nonempty_of_mem hs⟩
  have e : x = project s x := h.eq fun a ha ↦ by
    filter_upwards [hs,h.radius a ha] with z hz hz'
    have hle := (hr.nearest_project z).short (hr.nearest_project x)
    rw [project_eq_self hz] at hle
    exact (pow_le_pow_left₀ dist_nonneg hle 2).trans hz'
  exact e.symm ▸ hr.project_mem x

lemma map [CAT0 X] [CompleteSpace X] [CAT0 Y] [CompleteSpace Y] (h : AtCenter L x b)
    (hf : Isometry f) : AtCenter (L.map f) (f x) b := by
  have := h.neBot
  obtain ⟨y,c,hy⟩ := exists_atCenter (L := L.map f) (o := f x) (R := b+2) (by
    simp only [eventually_map, hf.dist_eq]
    exact (h.radius (b+1) (by linarith)).mono fun z hz ↦
      by linarith [sq_nonneg (dist z x - 1/2)])
  obtain ⟨p,rfl⟩ := hy.mem hf.isClosedEmbedding.isClosed_range hf.catRange
    (mem_map.mpr (by simp))
  have hp : AtCenter L p c := by
    constructor
    · simpa only [eventually_map, hf.dist_eq] using hy.radius
    · intro y d hd
      rw [← hf.dist_eq p y]
      exact hy.variance (by simpa only [eventually_map, hf.dist_eq])
  obtain ⟨rfl,rfl⟩ := h.unique hp
  exact hy

lemma fixed [CAT0 X] [CompleteSpace X] (h : AtCenter L x b) {g : X → X}
    (hg : Isometry g) (hm : Tendsto g L L) : g x = x :=
  (h.map hg).eq (fun a ha ↦ (h.radius a ha).filter_mono hm)

end AtCenter

variable [CAT0 X] [CompleteSpace X]

lemma exists_circumcenter (hne : s.Nonempty) (hb : Bornology.IsBounded s) :
    ∃ x b, AtCenter (𝓟 s) x b := by
  have : (𝓟 s).NeBot := principal_neBot_iff.mpr hne
  obtain ⟨o,_⟩ := hne
  obtain ⟨R,hR⟩ := hb.subset_closedBall o
  exact exists_atCenter (o := o) (R := R) (eventually_principal.mpr fun _ hz ↦ hR hz)

lemma fixed_of_bounded (hne : s.Nonempty) (hb : Bornology.IsBounded s) :
    ∃ x ∈ mixHull s, ∀ g : X → X, Isometry g → MapsTo g s s → g x = x := by
  obtain ⟨x,b,h⟩ := exists_circumcenter hne hb
  exact ⟨x, h.mem inferInstance inferInstance (mem_principal.mpr (subset_mixHull _)),
    fun _ hg hm ↦ h.fixed hg (tendsto_principal_principal.mpr hm)⟩

lemma Region.iInter {ι : Sort*} {s : ι → Set X} (hd : Directed (· ⊇ ·) s)
    (hs : ∀ i, Region (s i)) (hb : ∃ i, Bornology.IsBounded (s i)) :
    Region (⋂ i, s i) := by
  refine ⟨isClosed_iInter fun i ↦ (hs i).closed,
    .iInter fun i ↦ (hs i).mixClosed, ?_⟩
  obtain ⟨i,hi⟩ := hb
  have : Nonempty ι := ⟨i⟩
  let L := ⨅ i, 𝓟 (s i)
  have hm (i) : s i ∈ L := le_principal_iff.mp (iInf_le _ i)
  have : L.NeBot := iInf_neBot_of_directed' (fun j k ↦ by
      obtain ⟨l,h1,h2⟩ := hd j k
      exact ⟨l,principal_mono.mpr h1, principal_mono.mpr h2⟩)
    (fun j ↦ principal_neBot_iff.mpr (hs j).nonempty)
  obtain ⟨o,_⟩ := (hs i).nonempty
  obtain ⟨R,hR⟩ := hi.subset_closedBall o
  obtain ⟨x,b,h⟩ := exists_atCenter (L := L) (o := o) (R := R) (mem_of_superset (hm i) hR)
  exact ⟨x, mem_iInter.mpr fun j ↦ h.mem (hs j).closed (hs j).mixClosed (hm j)⟩

end BSD.CAT

end OAI.NumberTheory.BirchSwinnertonDyer
