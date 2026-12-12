import OAI.Geometry.ExoticSphere.Disk.BarrelBoundary
import OAI.Geometry.Skein.FramedCurve.TubularCharts

/-!
Separated charts at regular radii yield complete local presentations of a disk tangle.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

structure TubularNeighborhood (m : ColoredLink M) (g : M.X → Skein.Euclidean 2) (K : Set M.X) :
    Prop where
  definingMap : DefiningMap M m.red g
  compact : IsCompact K
  inside : TangleCategory.support m.red ⊆ interior K
  away : Disjoint K (TangleCategory.support m.blue)
  zero (x) : x ∈ K → g x = 0 → x ∈ TangleCategory.support m.red
  smoothAt (x) : x ∈ K → SmoothAt M (TangleCategory.Euclidean 2) g x
  surj (x) : x ∈ K → Surjective (derivAt M (TangleCategory.Euclidean 2) g x)

/-- Clear for radius r. -/
structure RegularRadius (m : ColoredLink M) (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ) :
    Prop extends TubularNeighborhood m g K where
  pos : 0 < r
  clear (x) : x ∈ K → ‖g x‖ ≤ r → x ∈ interior K

open Classical in
/-- Level in K at v, with frame scaled by `a`. -/
def level (g : M.X → Skein.Euclidean 2) (K : Set M.X) (a : ℝ) (v : Skein.Euclidean 2) : Frame M :=
  fun x => if x ∈ K ∧ g x = v then a • derivAt M (TangleCategory.Euclidean 2) g x else 0

def radial (p : Solid) := zip2 (p.2, -p.1.2)

def strandY (i : Fin 2) : ℝ := if i = 0 then -(1/2) else 1/2

def offset (i : Fin 2) := zip2 (0, -strandY i)

abbrev strand (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ) (i : Fin 2) :=
  level g K r⁻¹ (r • offset i)

abbrev doubleStrand (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ) :=
  strand g K r 0 + strand g K r 1

abbrev parallelFrame (m : ColoredLink M) (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ) :=
  m.blue + doubleStrand g K r

structure AlignedChart (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ)
    (c : Chart o) : Prop where
  inside : c.area ⊆ interior K
  align : ∀ᶠ p in 𝓝ˢ barrel, g (c.f p) = r • radial p

def doubleBoundary : Boundary :=
  Boundary.pins strandY
    (fun i => by unfold strandY; split <;> norm_num)
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [strandY])
    (fun _ => true)

abbrev doubleEnds : Ends := Ends.through doubleBoundary

variable {I : Type}

structure SeparatedCharts (m : ColoredLink M) (g : M.X → Skein.Euclidean 2) (K : Set M.X) (r : ℝ)
    (c : I → Chart o) : Prop extends RegularRadius m g K r where
  apart : Pairwise fun i j => Disjoint (c i).area (c j).area
  alignedChart (i) : AlignedChart g K r (c i)

abbrev midpoint (c : Chart o) : M.X := c.f 0

abbrev centers (c : I → Chart o) := midpoint ∘ c

def Hits (m : ColoredLink M) (x : I → M.X) : Prop :=
  ∀ y ∈ TangleCategory.support m.red, ∃ i, x i ∈ connectedComponentIn (TangleCategory.support m.red) y

def CompletePresentation (m : ColoredLink M) (c : I → Chart o) (w : Frame M) : Prop :=
  Hits m (centers c) ∧ ∃ g K r, SeparatedCharts m g K r c ∧ parallelFrame m g K r = w

lemma SeparatedCharts.completePresentation {c : I → Chart o} (h : SeparatedCharts m g K r c)
    (k : Hits m (centers c)) :
    CompletePresentation m c (parallelFrame m g K r) :=
  ⟨k, _, _, _, h, rfl⟩

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

variable {x : M.X} {a : ℝ} {v : Skein.Euclidean 2}

lemma level_here (h : x ∈ K) (e : g x = v) :
    level g K a v x = a • derivAt M (TangleCategory.Euclidean 2) g x := ite_eq_left ⟨h, e⟩

lemma of_mem_level (h : x ∈ TangleCategory.support (level g K a v)) :
    x ∈ K ∧ g x = v := by
  by_contra e; exact h (ite_eq_right e)

lemma TubularNeighborhood.level_surj (w : TubularNeighborhood m g K) (ha : a ≠ 0) (h : x ∈ K)
    (e : g x = v) :
    Surjective (level g K a v x) := by
  intro y
  obtain ⟨z, hz⟩ := w.surj _ h (a⁻¹ • y)
  exact ⟨z, by erw [level_here h e, smul_apply, hz, smul_inv_smul₀ ha]⟩

lemma TubularNeighborhood.mem_level (w : TubularNeighborhood m g K) (ha : a ≠ 0) :
    x ∈ TangleCategory.support (level g K a v) ↔ x ∈ K ∧ g x = v := by
  refine ⟨of_mem_level, fun ⟨h, e⟩ z => ?_⟩
  obtain ⟨p, np⟩ := exists_ne (0 : Skein.Euclidean 2)
  obtain ⟨u, q⟩ := w.level_surj ha h e p
  exact np (q.symm.trans (DFunLike.congr_fun z u))

lemma TubularNeighborhood.level_zero (w : TubularNeighborhood m g K) :
    level g K 1 0 = m.red := by
  funext x
  by_cases hx : x ∈ TangleCategory.support m.red
  · rw [level_here (interior_subset (w.inside hx)) (w.definingMap _ hx).zero,
      (w.definingMap _ hx).jet, one_smul]
  refine (ite_eq_right ?_).trans (zero_of_off hx).symm
  exact fun ⟨m, e⟩ => hx (w.zero _ m e)

variable [T2Space M.X]

lemma family_level {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {f : P.X → M.X → Skein.Euclidean 2}
    {r a : P.X → ℝ} {v : P.X → Skein.Euclidean 2}
    (w : ∀ p ∈ s, RegularRadius m (f p) K (r p))
    (sf : ∀ p ∈ s, ∀ x ∈ K, SmoothAt (P.prod M) (TangleCategory.Euclidean 2) (uncurry f) (p, x))
    (sa : ∀ p ∈ s, SmoothAt P R a p ∧ a p ≠ 0)
    (sv : ∀ p ∈ s, SmoothAt P (TangleCategory.Euclidean 2) v p ∧ ‖v p‖ ≤ r p) :
    CompactFamily P M s (fun p => level (f p) K (a p) (v p)) := by
  constructor
  swap
  · rcases s.eq_empty_or_nonempty with rfl|⟨p,i⟩
    · exact ⟨∅, isCompact_empty, by simp⟩
    exact ⟨K, (w p i).compact, fun _ _ _ h => (of_mem_level h).1⟩
  rintro ⟨p, x⟩ i
  by_cases h : x ∈ K
  swap
  · refine regularFamilyAt_zero.congr ?_
    filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually
      ((w p i).compact.isClosed.isOpen_compl.mem_nhds h))]
      with z hz using (ite_eq_right (fun a => hz a.1)).symm
  have su := (sf p i x h).sub (smoothAt_fst.comp_smoothMap (sv p i).1)
  refine ⟨fun z => a z.1 • (f z.1 z.2 - v z.1),
    (smoothAt_fst.comp_smoothMap (sa p i).1).smul su, ?_⟩

  have key : ∀ᶠ z in 𝓝 (p, x), f z.1 z.2 = v z.1 → z.2 ∈ K := by
    by_cases e : f p x = v p
    · have b := (w p i).clear x h (e ▸ (sv p i).2)
      have ev : ∀ᶠ z in 𝓝 (p, x), z.2 ∈ K :=
        continuous_snd.continuousAt (mem_interior_iff_mem_nhds.mp b)
      exact ev.mono fun _ hy _ => hy
    have ct : ContinuousAt (fun z => f z.1 z.2 - v z.1) (p, x) := su.continuous
    exact (ct.eventually_ne (sub_ne_zero.mpr e)).mono
      fun _ hy k => (hy (sub_eq_zero.mpr k)).elim
  filter_upwards [key]
  rintro ⟨t, y⟩ k j
  have n := (sa t j).2
  constructor
  · rw [smul_eq_zero_iff_right n, sub_eq_zero]
    refine Iff.trans ?_ ((w t j).mem_level n).symm
    exact ⟨fun e => ⟨k e, e⟩, And.right⟩
  intro hy
  obtain ⟨m, e⟩ := of_mem_level hy
  refine ⟨(w t j).level_surj n m e, ?_⟩
  have d := (w t j).smoothAt y m
  refine ((smoothAt_const (B := R) (a t)).d_smul (d.sub (smoothAt_const (v t)))).trans ?_
  erw [d.d_sub (smoothAt_const (v t)), d_const, sub_zero, d_const]
  rw [level_here m e]; simp

  rfl

lemma RegularRadius.tidy_level (w : RegularRadius m g K r) (ha : a ≠ 0) (hv : ‖v‖ ≤ r) :
    CompactFraming M (level g K a v) := by
  have f := family_level (P := R) (s := univ) (fun _ _ => w)
    (fun _ _ x z => smoothAt_snd.comp_smoothMap (w.smoothAt x z))
    (fun _ _ => ⟨smoothAt_const (B := R) a, ha⟩) (fun _ _ => ⟨smoothAt_const (B := TangleCategory.Euclidean 2) v, hv⟩)
  have n := fun x => (f.1 ((0 : ℝ), x) trivial).slice trivial
  exact ⟨n, w.compact.of_isClosed_subset ⟨isOpen_iff_mem_nhds.mpr fun x => (n x).off⟩
    (fun _ h => (of_mem_level h).1)⟩

lemma RegularRadius.charge_level [SecondCountableTopology M.X] (w : RegularRadius m g K r)
    (ha : 0 < a) (hv : ‖v‖ ≤ r) :
    cohomologyClass M (level g K a v) = cohomologyClass M m.red := by
  let : LocallyCompactSpace M.X := locallyCompact M
  let A := fun t : ℝ => 1 - t + t * a
  let V := fun t : ℝ => t • v
  have f : CompactFamily R M seg (fun t => level g K (A t) (V t)) := by
    refine family_level (fun _ _ => w) (fun _ _ x z => smoothAt_snd.comp_smoothMap (w.smoothAt x z))
      ?_ ?_
    · intro t h
      have s : SmoothAt R R id t := smoothAt_id
      refine ⟨((smoothAt_const (B := R) _).sub s).add (s.mul (smoothAt_const (B := R) a)), ?_⟩
      unfold A
      change ℝ at t
      change 0 ≤ (t : ℝ) ∧ t ≤ 1 at h
      exact ne_of_gt (by rcases h.1.lt_or_eq with ht|ht <;> nlinarith [h.1,h.2])

    · intro t h
      refine ⟨(smoothAt_id (A := R)).smul (smoothAt_const (B := TangleCategory.Euclidean 2) v), ?_⟩
      unfold V; rw [norm_smul, Real.norm_of_nonneg h.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans hv
  have e := cohomologyClass_path f continuous_subtype_val (fun t => t.property) 1 0
  simpa [A, V, w.level_zero] using e

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

lemma offset_injective : Injective offset := by
  intro i j h
  replace h := congrArg (fun v : Skein.Euclidean 2 => v 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [offset,strandY,zip2_snd] at h

lemma offset_norm (i) : ‖offset i‖ = 1/2 := by
  have e : offset i = EuclideanSpace.single 1 (-strandY i) := by
    ext j
    fin_cases j <;> simp [offset, zip2_fst, zip2_snd]
  rw [e]
  fin_cases i <;> norm_num [strandY]

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

lemma offset_short (h : 0 < r) (i) : ‖r • offset i‖ ≤ r := by
  rw [norm_smul, Real.norm_of_nonneg h.le, offset_norm]
  linarith

variable {x : M.X}

lemma strand_apart (h : 0 < r) :
    Disjoint (TangleCategory.support (strand g K r 0)) (TangleCategory.support (strand g K r 1)) := by
  refine Set.disjoint_left.mpr fun x t u => ?_
  have e := (of_mem_level t).2.symm.trans (of_mem_level u).2
  exact (by decide : (0 : Fin 2) ≠ 1) (offset_injective (smul_right_injective _ h.ne' e))

lemma of_mem_doubleStrand (h : x ∈ TangleCategory.support (doubleStrand g K r)) :
    x ∈ K ∧ ∃ i, g x = r • offset i := by
  by_cases a : x ∈ TangleCategory.support (strand g K r 0)
  · exact ⟨(of_mem_level a).1, _, (of_mem_level a).2⟩
  by_cases b : x ∈ TangleCategory.support (strand g K r 1)
  · exact ⟨(of_mem_level b).1, _, (of_mem_level b).2⟩
  exact (h (by rw [doubleStrand, Pi.add_apply, zero_of_off a, zero_of_off b, zero_add])).elim

lemma doubleStrand_here (h : 0 < r) (m : x ∈ K) (e : ∃ i, g x = r • offset i) :
    doubleStrand g K r x = r⁻¹ • derivAt M (TangleCategory.Euclidean 2) g x := by
  obtain ⟨i, e⟩ := e
  have z (j) (n : i ≠ j) : strand g K r j x = 0 :=
    ite_eq_right fun s => n (offset_injective (smul_right_injective _ h.ne' (e.symm.trans s.2)))
  rw [doubleStrand, Pi.add_apply]
  fin_cases i
  · rw [z 1 (by decide), add_zero]; exact level_here m e
  · rw [z 0 (by decide), zero_add]; exact level_here m e

namespace RegularRadius
variable (w : RegularRadius m g K r)
include w

lemma apart_doubleStrand : Disjoint (TangleCategory.support m.blue) (TangleCategory.support (doubleStrand g K r)) :=
  w.away.symm.mono_right fun _ h => (of_mem_doubleStrand h).1

lemma inside_ref (h : x ∈ K) :
    parallelFrame m g K r x = doubleStrand g K r x := by
  rw [parallelFrame, Pi.add_apply, zero_of_off (Set.disjoint_left.mp w.away h), zero_add]

lemma mem_doubleStrand :
    x ∈ TangleCategory.support (doubleStrand g K r) ↔ x ∈ K ∧ ∃ i, g x = r • offset i := by
  refine ⟨of_mem_doubleStrand, ?_⟩
  rw [doubleStrand, supp_join (strand_apart w.pos)]
  rintro ⟨h, i, e⟩
  have a := (w.mem_level (inv_ne_zero w.pos.ne')).mpr ⟨h, e⟩
  fin_cases i
  · exact .inl a
  · exact .inr a

lemma supp_ref :
    TangleCategory.support (parallelFrame m g K r) = TangleCategory.support m.blue ∪ TangleCategory.support (doubleStrand g K r) :=
  supp_join w.apart_doubleStrand

variable [T2Space M.X]

lemma tidy_strand (i) : CompactFraming M (strand g K r i) :=
  w.tidy_level (inv_ne_zero w.pos.ne') (offset_short w.pos i)

lemma tidy_doubleStrand : CompactFraming M (doubleStrand g K r) :=
  (w.tidy_strand 0).add (w.tidy_strand 1) (strand_apart w.pos)

lemma tidy : CompactFraming M (parallelFrame m g K r) :=
  m.compactFramingBlue.add w.tidy_doubleStrand w.apart_doubleStrand

lemma charge_eq [SecondCountableTopology M.X] :
    cohomologyClass M (parallelFrame m g K r) = m.charge := by
  have e (i) : cohomologyClass M (strand g K r i) = cohomologyClass M m.red :=
    w.charge_level (inv_pos.mpr w.pos) (offset_short w.pos i)
  rw [parallelFrame, m.compactFramingBlue.cohomologyClass_add w.tidy_doubleStrand
      w.apart_doubleStrand,
    doubleStrand, (w.tidy_strand 0).cohomologyClass_add (w.tidy_strand 1) (strand_apart w.pos), e, e]

end RegularRadius

variable [T2Space M.X]

lemma family_ref {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {f : P.X → M.X → Skein.Euclidean 2} {r : P.X → ℝ}
    (w : ∀ p ∈ s, RegularRadius m (f p) K (r p))
    (sf : ∀ p ∈ s, ∀ x ∈ K, SmoothAt (P.prod M) (TangleCategory.Euclidean 2) (uncurry f) (p, x))
    (sr : ∀ p ∈ s, SmoothAt P R r p) :
    CompactFamily P M s (fun p => parallelFrame m (f p) K (r p)) := by
  have l (i) : CompactFamily P M s (fun p => strand (f p) K (r p) i) :=
    family_level w sf
      (fun p j => ⟨(sr p j).inv (w p j).pos.ne', inv_ne_zero (w p j).pos.ne'⟩)
      (fun p j => ⟨(sr p j).smul (smoothAt_const (B := TangleCategory.Euclidean 2) _), offset_short (w p j).pos i⟩)
  exact family_add (family_const _ m.compactFramingBlue)
    (family_add (l 0) (l 1) (fun p j => strand_apart (w p j).pos))
    (fun p j => (w p j).apart_doubleStrand)

variable {I : Type} {c : I → Chart o} {w : Frame M}

lemma CompletePresentation.tidy (h : CompletePresentation m c w) : CompactFraming M w := by
  obtain ⟨_, _, _, _, s, rfl⟩ := h; exact s.toRegularRadius.tidy

lemma CompletePresentation.charge_eq [SecondCountableTopology M.X]
    (h : CompletePresentation m c w) : cohomologyClass M w = m.charge := by
  obtain ⟨_, _, _, _, s, rfl⟩ := h; exact s.toRegularRadius.charge_eq

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

lemma radial_zero : radial 0 = 0 := by simp [radial, zip2_zero]

lemma radial_smul (a : ℝ) (x : Solid) : radial (a • x) = a • radial x := by
  simp [radial, ← map_smul]

lemma radial_baton (x : Solid) :
    radial x = Boundary.signedFrame true (normalCoords x) := by
  simp [radial, normalCoords, Boundary.signedFrame_apply, zip2_fst, zip2_snd]

lemma smoothAt_radial (x) : SmoothAt ambientSpace (TangleCategory.Euclidean 2) radial x := by
  rw [funext radial_baton]
  exact (smoothAt_normalCoords _).post _ (Boundary.signedFrame true).contDiff _

lemma d_radial (x v) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) radial x v = radial v := by
  rw [funext radial_baton]
  refine (DFunLike.congr_fun ((smoothAt_normalCoords x).d_post
    (Boundary.signedFrame true).toContinuousLinearMap _) v).trans ?_
  exact congrArg (Boundary.signedFrame true) (d_normalCoords x v)

/-- Same lanes in a larger barrel (scale b). -/
structure DoubleBoundaryLine (b : ℝ) (μ : Boundary) : Prop where
  lanes (x) : x ∈ TangleCategory.support μ.line ↔ ∃ i, b • radial x = offset i
  frame (x) : x ∈ TangleCategory.support μ.line → ∀ v, μ.line x v = b • radial v

lemma doubleBoundary_plus (i) : doubleBoundary.plus i = true := Boundary.pins_plus ..

lemma doubleBoundary_line : DoubleBoundaryLine 1 doubleBoundary where
  lanes x := by
    rw [Boundary.line_iff]; simp_rw [one_smul, radial, offset, zip2.injective.eq_iff,
      Prod.mk.injEq, neg_inj]
    exact exists_congr (fun i => and_comm)
  frame := by
    rintro ⟨⟨x, y⟩, z⟩ h v
    obtain ⟨i, rfl, rfl⟩ := (doubleBoundary.line_iff _).mp h
    rw [Boundary.line_at, show doubleBoundary.frame i =
        Boundary.signedFrame true from Boundary.pins_frame .. , one_smul, radial_baton]

variable {b : ℝ}

def scaledAxis (e : Bool) (h : 0 < b) :=
  Units.mk0 b h.ne' • Boundary.signedFrame e

lemma scaledAxis_apply (e) (h : 0 < b) (v) :
    scaledAxis e h v = b • Boundary.signedFrame e v := rfl

lemma batonScale_bb (e) (h : 0 < b) :
    0 < scaledAxis e h SignedDisk.vertical 0 ∧ scaledAxis e h SignedDisk.vertical 1 = 0 := by
  simp [scaledAxis_apply, Boundary.signedFrame_vertical, firstUnit, zip2_fst, zip2_snd, h]

def doubleBoundaryWide (h : 1 ≤ b) : Boundary :=
  Boundary.make (fun i => strandY i / b) (by
    intro i
    have p := one_pos.trans_le h
    rw [abs_div, abs_of_pos p, div_lt_one p]
    exact (doubleBoundary.abs_y i).trans_le h) (by
    intro i j k
    exact div_lt_div_of_pos_right (doubleBoundary.y_strict k) (one_pos.trans_le h))
    (fun _ => scaledAxis true (one_pos.trans_le h)) (fun _ => batonScale_bb ..)

lemma doubleBoundaryWide_frame (h : 1 ≤ b) (i v) :
    (doubleBoundaryWide h).frame i v = b • Boundary.signedFrame true v := by
  rw [show (doubleBoundaryWide h).frame i = scaledAxis true (one_pos.trans_le h)
    from Boundary.make_frame ..]; rfl

lemma doubleBoundaryWide_line (h : 1 ≤ b) : DoubleBoundaryLine b (doubleBoundaryWide h) where
  lanes x := by
    rw [Boundary.line_iff]
    refine exists_congr fun i => ?_
    change x.1.2 = strandY i / b ∧ _ ↔ _
    have n := (one_pos.trans_le h).ne'
    simp [eq_div_iff n, radial, offset, ← map_smul, zip2.injective.eq_iff, n,
      mul_comm b, and_comm]
  frame := by
    rintro ⟨⟨x, y⟩, z⟩ k v
    obtain ⟨i, rfl, rfl⟩ := ((doubleBoundaryWide h).line_iff _).mp k
    rw [Boundary.line_at, doubleBoundaryWide_frame, radial_baton]

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

lemma d_radial_scaled (a : ℝ) (x v) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) (fun y => a • radial y) x v =
      a • radial v := by
  have e := (smoothAt_const (B := R) a).d_smul (smoothAt_radial x)
  rw [d_const] at e
  simp at e
  erw [e, smul_apply, d_radial]

variable {c : Chart o} {μ : Boundary} {p : Solid}

lemma RegularRadius.line_here (w : RegularRadius m g K r) (f : DoubleBoundaryLine b μ)
    (s : SmoothAt ambientSpace M c.f p) (k : c.f p ∈ K)
    (e : g ∘ c.f =ᶠ[𝓝 p] (fun x => (r * b) • radial x)) :
    c.read (parallelFrame m g K r) p = μ.line p := by
  have iff : p ∈ TangleCategory.support μ.line ↔ ∃ i, g (c.f p) = r • offset i := by
    rw [f.lanes, show g (c.f p) = _ from e.eq_of_nhds, mul_smul]
    simp only [(smul_right_injective _ w.pos.ne').eq_iff]
  change (parallelFrame m g K r (c.f p)).comp _ = _
  rw [w.inside_ref k]
  by_cases h : p ∈ TangleCategory.support μ.line
  · rw [doubleStrand_here w.pos k (iff.mp h)]
    refine DFunLike.ext _ _ fun v => ?_
    have jet :
        derivAt M (TangleCategory.Euclidean 2) g _ (derivAt ambientSpace M c.f p v) =
          (r*b) • radial v :=
      (DFunLike.congr_fun (((w.smoothAt _ k).d_comp s).symm.trans (d_congr e)) v).trans
        (d_radial_scaled _ p v)
    erw [ContinuousLinearMap.comp_apply, smul_apply, jet, mul_smul,
      inv_smul_smul₀ w.pos.ne', f.frame p h]

  rw [zero_of_off h, zero_of_off (show c.f p ∉ TangleCategory.support (doubleStrand g K r)
    from fun j => h (iff.mpr (of_mem_doubleStrand j).2))]
  rfl

lemma AlignedChart.line_scale (h : AlignedChart g K (r*b) c) (w : RegularRadius m g K r)
    (f : DoubleBoundaryLine b μ) :
    c.read (parallelFrame m g K r) =ᶠ[𝓝ˢ barrel] μ.line := by
  refine mem_nhdsSet_iff_forall.mpr fun p i => ?_
  have s := LocalDiffeoAt.smoothAt (c.pos p i).regular
  filter_upwards [s.near,
    s.continuous (mem_interior_iff_mem_nhds.mp (h.inside ⟨p, i, rfl⟩)),
    eventually_eventually_nhds.mpr (h.align.filter_mono (nhds_le_nhdsSet i))]
    with x sx k e
  exact w.line_here f sx k e

lemma AlignedChart.line (h : AlignedChart g K r c) (w : RegularRadius m g K r) :
    c.read (parallelFrame m g K r) =ᶠ[𝓝ˢ barrel] doubleBoundary.line :=
  AlignedChart.line_scale (by rwa [mul_one]) w doubleBoundary_line

lemma AlignedChart.hem (h : AlignedChart g K r c) (w : RegularRadius m g K r) :
    c.boundaryGerm doubleEnds (parallelFrame m g K r) :=
  ((h.line w).filter_mono (nhdsSet_mono sdiff_subset)).trans doubleBoundary.line_direct.boundaryGerm

lemma bore_zero : (0 : Solid) ∈ bore := by simp [bore, axisCoord, normalCoords, zip2_zero]

lemma AlignedChart.center (h : AlignedChart g K r c) (w : TubularNeighborhood m g K) :
    midpoint c ∈ TangleCategory.support m.red :=
  w.zero _ (interior_subset (h.inside ⟨0, bore_subset bore_zero, rfl⟩))
    (((h.align.filter_mono (nhds_le_nhdsSet (bore_subset bore_zero))).self_of_nhds).trans
      (by rw [radial_zero,smul_zero]))

variable {I : Type} {cs : I → Chart o} {w : Frame M}

lemma SeparatedCharts.center (h : SeparatedCharts m g K r cs) (i) :
    centers cs i ∈ TangleCategory.support m.red :=
  (h.alignedChart i).center h.toTubularNeighborhood

lemma SeparatedCharts.injective (h : SeparatedCharts m g K r cs) : Injective (centers cs) := by
  have a (i) : centers cs i ∈ (cs i).area := ⟨0, bore_subset bore_zero, rfl⟩
  intro i j e
  by_contra n
  exact Set.disjoint_left.mp (h.apart n) (a i) (e.symm ▸ a j)

lemma SeparatedCharts.realizesFrame (h : SeparatedCharts m g K r cs) :
    DisjointSlots (fun _ => doubleEnds) cs (parallelFrame m g K r) :=
  ⟨h.apart, fun i => (h.alignedChart i).hem h.toRegularRadius⟩

lemma CompletePresentation.realizesFrame (h : CompletePresentation m cs w) :
    DisjointSlots (fun _ => doubleEnds) cs w := by
  obtain ⟨_, _, _, _, s, rfl⟩ := h; exact s.realizesFrame

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.CouponChart
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve Barrel

section
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set B} {a : A} {P : A → B → Prop}

lemma expand (c : IsCompact s)
    (h : ∀ b ∈ s, ∀ᶠ z in 𝓝 (a, b), P z.1 z.2) :
    ∃ U ∈ 𝓝ˢ s, ∀ᶠ x in 𝓝 a, ∀ y ∈ U, P x y := by
  have e : {z | P z.1 z.2} ∈ 𝓝ˢ ({a} ×ˢ s) := by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨u, v⟩ ⟨rfl, k⟩
    exact h _ k
  rw [isCompact_singleton.nhdsSet_prod_eq c, nhdsSet_singleton] at e
  obtain ⟨T, t, U, u, j⟩ := mem_prod_iff.mp e
  exact ⟨U, u, mem_of_superset t (fun x i y k => j (show (x, y) ∈ _ from ⟨i, k⟩))⟩

lemma eventually_uniform_on (c : IsCompact s)
    (h : ∀ b ∈ s, ∀ᶠ z in 𝓝 (a, b), P z.1 z.2) :
    ∀ᶠ x in 𝓝 a, ∀ y ∈ s, P x y :=
  let ⟨_, u, e⟩ := expand c h
  e.mono fun _ i y j => i y (subset_of_mem_nhdsSet u j)

end

variable {M : OpenManifold 3} {o : Orientation.Field M} {m : ColoredLink M}
  {g : M.X → Skein.Euclidean 2} {K : Set M.X} {r : ℝ}

variable {k : ℕ} {P : OpenManifold k} {s : Set P.X}
    {f : P.X → M.X → Skein.Euclidean 2}

lemma exists_tubularNeighborhood [T2Space M.X] (c : IsCompact s)
    (q : ∀ p ∈ s, DefiningMap M m.red (f p))
    (sf : ∀ p ∈ s, ∀ x ∈ TangleCategory.support m.red, SmoothAt (P.prod M) (TangleCategory.Euclidean 2) (uncurry f)
        (p, x))
    {U} (u : U ∈ 𝓝ˢ (TangleCategory.support m.red)) :
    ∃ K ⊆ U, ∀ p ∈ s, TubularNeighborhood m (f p) K ∧
      ∀ x ∈ K, SmoothAt (P.prod M) (TangleCategory.Euclidean 2) (uncurry f) (p, x) := by
  let : LocallyCompactSpace M.X := locallyCompact M
  let good := {x | ∀ p ∈ s, SmoothAt (P.prod M) (TangleCategory.Euclidean 2) (uncurry f) (p,x) ∧
    (f p x = 0 → x ∈ TangleCategory.support m.red) ∧ Surjective (derivAt M (TangleCategory.Euclidean 2) (f p) x)}
  have e : U ∩ (TangleCategory.support m.blue)ᶜ ∩ good ∈ 𝓝ˢ (TangleCategory.support m.red) := by
    refine inter_mem (inter_mem u (mem_nhdsSet_iff_forall.mpr fun x n =>
      (m.compactFramingBlue.frameRegularity x).off (Set.disjoint_right.mp m.disjointSupports n)))
      (mem_nhdsSet_iff_forall.mpr fun x n => ?_)
    unfold good
    suffices ∀ᶠ y in 𝓝 x, ∀ p ∈ s, p ∈ s → SmoothAt (P.prod M) (TangleCategory.Euclidean 2)
        (uncurry f) (p, y) ∧
        (f p y = 0 → y ∈ TangleCategory.support m.red) ∧ Surjective (derivAt M (TangleCategory.Euclidean 2) (f p) y) from
      this.mono fun _ h p i => h p i i
    refine eventually_uniform_on c (fun p i => ?_)

    have cuts := cuts_of_definingMap m.compactFramingRed p i n (sf p i x n) q
    have d := cuts.1.smoothGermWithin.surjective_near i (by
      change Surjective (derivAt M (TangleCategory.Euclidean 2) (f p) x)
      rw [(q _ i _ n).jet]; exact (m.compactFramingRed.frameRegularity x).surjective n)
    have ct : Tendsto Prod.swap (𝓝 (x, p)) (𝓝 (p, x)) :=
      continuous_swap.continuousAt
    filter_upwards [ct.eventually cuts.1.near, ct.eventually cuts.2,
      ct.eventually (eventually_nhdsWithin_iff.mp d)]
      with z h t j l using ⟨h, (t l).1.mp, j l⟩
  obtain ⟨K, a, b, d⟩ := exists_compact_between m.compactFramingRed.compact isOpen_interior
    (subset_interior_iff_mem_nhdsSet.mpr e)
  replace d := d.trans interior_subset
  refine ⟨K, fun _ i => (d i).1.1, fun p j =>
    ⟨⟨q _ j, a, b, Set.disjoint_left.mpr (fun _ i => (d i).1.2),
      fun _ i => ((d i).2 p j).2.1, ?_, fun _ i => ((d i).2 p j).2.2⟩,
      fun _ i => ((d i).2 p j).1⟩⟩
  exact fun x i => ((smoothAt_const (B := P) p).pair smoothAt_id).comp_smoothMap ((d i).2 p j).1

lemma tubularNeighborhood [T2Space M.X] (q : DefiningMap M m.red g) {U}
    (u : U ∈ 𝓝ˢ (TangleCategory.support m.red)) :
    ∃ K ⊆ U, TubularNeighborhood m g K := by
  obtain ⟨K, d, j⟩ :=
    exists_tubularNeighborhood (P := R) (isCompact_singleton (x := (0 : ℝ))) (fun _ _ => q)
    (fun _ _ x n => smoothAt_snd.comp_smoothMap (q x n).smoothAt) u

  exact ⟨K, d, (j _ rfl).1⟩

lemma regularRadius_shrink (w : RegularRadius m g K r) {b} (p : 0 < b) (l : b ≤ r) :
    RegularRadius m g K b :=
  ⟨w.toTubularNeighborhood, p, fun x i t => w.clear x i (t.trans l)⟩

lemma small_fiber_mem (c : IsCompact s)
    (w : ∀ p ∈ s, TubularNeighborhood m (f p) K)
    (cf : ∀ p ∈ s, ∀ x ∈ K, ContinuousAt (uncurry f) (p, x))
    {U} (u : U ∈ 𝓝ˢ (TangleCategory.support m.red)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ s, ∀ x ∈ K, ‖f p x‖ ≤ r → x ∈ U := by
  rcases s.eq_empty_or_nonempty with rfl|⟨p₀,i₀⟩
  · simp
  have e : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ s ×ˢ K, ‖f z.1 z.2‖ ≤ r → z.2 ∈ U := by
    refine eventually_uniform_on (c.prod (w _ i₀).compact) ?_
    rintro ⟨p, x⟩ ⟨i, j⟩
    by_cases h : f p x = 0
    · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt
        (nhds_le_nhdsSet ((w _ i).zero x j h) u)]
        with z k _ using k
    filter_upwards [ContinuousAt.eventually_lt continuousAt_fst
      (ContinuousAt.comp (f := Prod.snd) (cf p i x j) (continuousAt_snd (p := ((0 : ℝ), (p, x))))).norm
      (show 0 < ‖f p x‖ from norm_pos_iff.mpr h)] with z k n
    exact (k.not_ge n).elim
  exact e.mono fun _ h p i x j => h (p, x) ⟨i, j⟩

lemma eventually_regularRadius (c : IsCompact s)
    (w : ∀ p ∈ s, TubularNeighborhood m (f p) K)
    (cf : ∀ p ∈ s, ∀ x ∈ K, ContinuousAt (uncurry f) (p, x)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ s, RegularRadius m (f p) K r := by
  rcases s.eq_empty_or_nonempty with rfl|⟨p₀,i₀⟩
  · simp
  have u : interior K ∈ 𝓝ˢ (TangleCategory.support m.red) :=
    mem_nhdsSet_iff_forall.mpr fun _ i => isOpen_interior.mem_nhds ((w _ i₀).inside i)
  filter_upwards [(small_fiber_mem c w cf u).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r h rp p i using ⟨w _ i, rp, h p i⟩

namespace TubularNeighborhood

lemma regularRadius (w : TubularNeighborhood m g K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), RegularRadius m g K r :=
  (eventually_regularRadius (P := R) (isCompact_singleton (x := (0 : ℝ))) (fun _ _ => w)
    (fun t _ x i => ((smoothAt_snd (A := R) (B := M) (z := (t, x))).comp_smoothMap (w.smoothAt x i)).continuous)).mono fun _ h => h _ rfl

lemma small_fiber_mem (w : TubularNeighborhood m g K) {U} (u : U ∈ 𝓝ˢ (TangleCategory.support m.red)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖g x‖ ≤ r → x ∈ U :=
  (CouponChart.small_fiber_mem (P := R) (isCompact_singleton (x := (0 : ℝ))) (fun _ _ => w)
    (fun t _ x i => ((smoothAt_snd (A := R) (B := M) (z := (t, x))).comp_smoothMap (w.smoothAt x i)).continuous) u).mono fun _ h => h _ rfl

lemma doubleStrand_subset (w : TubularNeighborhood m g K) {U} (u : U ∈ 𝓝ˢ (TangleCategory.support m.red)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), TangleCategory.support (doubleStrand g K r) ⊆ U := by
  filter_upwards [(w.small_fiber_mem u).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r h b x i
  obtain ⟨k, l, e⟩ := of_mem_doubleStrand i
  exact h x k (e ▸ offset_short b l)

variable {n : ColoredLink M} {h : M.X → Skein.Euclidean 2} {L S : Set M.X} [T2Space M.X]

lemma doubleStrand_agree (w : TubularNeighborhood m g K) (v : TubularNeighborhood n h L)
    (c : IsClosed S)
    (e : ∀ x ∈ S, x ∈ TangleCategory.support m.red ↔ x ∈ TangleCategory.support n.red)
    (d : ∀ x ∈ S, x ∈ TangleCategory.support m.red → g =ᶠ[𝓝 x] h) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), doubleStrand g K r =ᶠ[𝓝ˢ S] doubleStrand h L r := by
  let Q := interior K ∩ (interior L ∩ {x | g =ᶠ[𝓝 x] h})
  have wm : Sᶜ ∪ Q ∈ 𝓝ˢ (TangleCategory.support m.red) := by
    refine mem_nhdsSet_iff_forall.mpr fun x i => ?_
    by_cases j : x ∈ S
    · exact mem_of_superset (inter_mem (isOpen_interior.mem_nhds (w.inside i))
        (inter_mem (isOpen_interior.mem_nhds (v.inside ((e x j).mp i)))
          (eventually_eventually_nhds.mpr (d x j i)))) subset_union_right
    exact mem_of_superset (c.isOpen_compl.mem_nhds j) subset_union_left

  have vn : Sᶜ ∪ Q ∈ 𝓝ˢ (TangleCategory.support n.red) := by
    refine mem_nhdsSet_iff_forall.mpr fun x j => ?_
    by_cases i : x ∈ S
    · exact nhds_le_nhdsSet ((e x i).mpr j) wm
    exact mem_of_superset (c.isOpen_compl.mem_nhds i) subset_union_left
  filter_upwards [w.doubleStrand_subset wm, v.doubleStrand_subset vn, w.regularRadius,
      v.regularRadius] with r g₁ h₁ g₂ h₂
  refine mem_nhdsSet_iff_forall.mpr fun x i => ?_
  by_cases j : x ∈ Q
  · have d : g =ᶠ[𝓝 x] h := j.2.2
    filter_upwards [mem_interior_iff_mem_nhds.mp j.1, mem_interior_iff_mem_nhds.mp j.2.1,
      eventually_eventually_nhds.mpr d] with y k l (dy : g =ᶠ[𝓝 y] h)
    simp only [doubleStrand, Pi.add_apply, strand, level, k, l, dy.eq_of_nhds,
      d_congr (A := M) (B := TangleCategory.Euclidean 2) dy]
  have ni : x ∉ Sᶜ ∪ Q := fun s => s.elim (fun a => a i) j
  filter_upwards [(g₂.tidy_doubleStrand.frameRegularity x).off (fun k => ni (g₁ k)),
      (h₂.tidy_doubleStrand.frameRegularity x).off (fun k => ni (h₁ k))]
    with y k l using (zero_of_off k).trans (zero_of_off l).symm

lemma ref_agree (w : TubularNeighborhood m g K) (v : TubularNeighborhood n h L)
    (c : IsClosed S) (b : m.blue =ᶠ[𝓝ˢ S] n.blue)
    (e : ∀ x ∈ S, x ∈ TangleCategory.support m.red ↔ x ∈ TangleCategory.support n.red)
    (d : ∀ x ∈ S, x ∈ TangleCategory.support m.red → g =ᶠ[𝓝 x] h) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), parallelFrame m g K r =ᶠ[𝓝ˢ S] parallelFrame n h L r :=
  (w.doubleStrand_agree v c e d).mono fun _ t => b.add t

lemma ref_eq (w : TubularNeighborhood m g K) (v : TubularNeighborhood m g L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), parallelFrame m g K r = parallelFrame m g L r := by
  filter_upwards [w.ref_agree v isClosed_univ .rfl (fun _ _ => .rfl) (fun _ _ _ => .rfl)]
    with r e using funext fun x => (e.filter_mono (nhds_le_nhdsSet (mem_univ x))).eq_of_nhds

end TubularNeighborhood

end Disk.CouponChart

end

end OAI.Geometry.ExoticSphere
