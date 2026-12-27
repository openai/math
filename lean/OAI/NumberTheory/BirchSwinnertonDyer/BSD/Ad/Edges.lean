module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RecordPrice
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Cold and thermal GHZ endpoint prices: trapezoids and triangles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open Long
namespace Fan

variable (F G : Fan) {lam : ℝ}

def point (x lam t : ℝ) := coord x (lam * t)

def edge (x lam : ℝ) := F.taps.image (point x lam)

theorem edge_lo (x lam) : point x lam F.lo ∈ F.edge x lam :=
  Finset.mem_image_of_mem _ F.lo_mem

theorem edge_hi (x lam) : point x lam F.hi ∈ F.edge x lam :=
  Finset.mem_image_of_mem _ F.hi_mem

theorem edge_nonempty (x lam) : (F.edge x lam).Nonempty :=
  ⟨_,F.edge_lo x lam⟩

def wire (t : ℝ) := pair t t

@[simp] theorem wire_lo (t) : (wire t).lo = t := by simp [wire]
@[simp] theorem wire_hi (t) : (wire t).hi = t := by simp [wire]
@[simp] theorem wire_taps (t) : (wire t).taps = {t} := by simp [wire]
@[simp] theorem wire_edge (t x lam) :
    (wire t).edge x lam = {point x lam t} := by simp [edge]

theorem length (x) (hp : 0 < lam) :
    dist (point x lam F.lo) (point x lam F.hi) = lam * (F.hi-F.lo) := by
  rw [dist_comm,point,point,coord_distY,← mul_sub,
    abs_of_nonneg (mul_nonneg hp.le (sub_nonneg.mpr F.le))]

-- Squared displacement in the limiting slot metric.
def sep (r : ℝ) := r / 2 * ((F.lo-G.lo)^2 + (F.hi-G.hi)^2)

theorem sep_nonneg {r} (hr : 0 ≤ r) : 0 ≤ F.sep G r := by
  unfold sep; positivity

@[simp] theorem sep_self (r) : F.sep F r = 0 := by simp [sep]

theorem sep_comm (r) : F.sep G r = G.sep F r := by unfold sep; ring

-- Centering cash.
def center (lam d : ℝ) := -(lam * (F.hi-F.lo) / 2 * Real.log d)

@[simp] theorem wire_center (t lam d) : (wire t).center lam d = 0 := by simp [center]

def slack (s lam t u : ℝ) := dist (point 0 lam t) (point s lam u) - s

/-- Normalized probe cost. -/
def quote (s lam d : ℝ) :=
  (slack s lam F.lo G.lo + slack s lam F.hi G.hi) / 2 * Real.log d

theorem quote_self {s} (hs : 0 ≤ s) (lam d) : F.quote F s lam d = 0 := by
  simp [quote, slack, point,coord_distX,abs_of_nonneg hs]

theorem quote_long (lam d) : Tendsto (fun s => F.quote G s lam d) atTop (𝓝 0) := by
  have e (t u) : Tendsto (fun s => slack s lam t u) atTop (𝓝 0) := by
    simp only [slack,dist_comm (point 0 lam t)]
    simpa [hub,point] using hub_buse true 0 (lam*t) (lam*u)
  simpa [quote] using (((e F.lo G.lo).add (e F.hi G.hi)).div_const 2).mul_const (Real.log d)

section

variable {p : Place} {A : Slot} {s : ℝ}

theorem slack_limit (ha : p.Rated A) (hs : 0 < s) (t u) :
    Tendsto (fun i => slack s (p.lam i) t u * Real.log (A.dim i)) p.u
      (𝓝 ((t-u)^2 * p.rate A / (2*s))) := by
  let D i := dist (point 0 (p.lam i) t) (point s (p.lam i) u)
  have ds i : D i ^ 2 = s^2 + (p.lam i * (t-u))^2 := by
    simp [D,point,coord_sq,mul_sub]
  have lim : Tendsto D p.u (𝓝 s) := by
    have h := (((p.tendsto.mul_const (t-u)).pow 2).const_add (s^2)).sqrt
    simpa [← ds, Real.sqrt_sq hs.le,fun i => Real.sqrt_sq (show 0 ≤ D i from dist_nonneg) ] using h
  rw [two_mul]
  apply ((ha.tendsto.const_mul ((t-u)^2)).div (lim.add_const s) (by linarith)).congr'
  filter_upwards with i
  rw [Pi.div_apply,div_eq_iff (by unfold D; positivity)]
  change _ = (D i - s) * _ * _
  rw [mul_right_comm (D i-s),mul_comm (D i - s), ← sq_sub_sq,ds]
  unfold Place.rateSeq; ring

theorem quote_limit (ha : p.Rated A) (hs : 0 < s) :
    Tendsto (fun i => F.quote G s (p.lam i) (A.dim i)) p.u
      (𝓝 (F.sep G (p.rate A) / (2*s))) := by
  unfold quote sep
  convert ((slack_limit ha hs F.lo G.lo).add (slack_limit ha hs F.hi G.hi)).div_const 2 using 2
  · ring
  · ring

end

theorem edge_convex {C : Set Base} (hc : Convex ℝ C) {x}
    (hl : point x lam F.lo ∈ C) (hu : point x lam F.hi ∈ C) :
    ↑(F.edge x lam) ⊆ C := by
  have : Convex ℝ (point x lam ⁻¹' C) := by
    intro s hs t ht a b ha hb h
    change point x lam _ ∈ C
    convert hc (show point x lam s ∈ C from hs) ht ha hb h using 1
    ext
    simp only [point,coord,PiLp.add_apply, PiLp.single_apply, smul_eq_mul, PiLp.smul_apply]
    split_ifs <;> first | ring1 | linear_combination -x * h
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  exact this.ordConnected.out (x:=F.lo) hl (y:=F.hi) hu (F.within _ ht)

theorem warm_quote {P : Price Base lam} (hp : P.Sharp) (s t d) :
    F.center lam d + P.width (insert (point s lam t) (F.edge 0 lam)) * Real.log d =
      tariff lam s * Real.log d + F.quote (wire t) s lam d := by
  rw [hp _ _ _ _ (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (F.edge_lo ..))
    (Finset.mem_insert_of_mem (F.edge_hi ..))]
  · rw [dist_comm, F.length 0 P.pos]
    simp only [center,tariff,quote,slack,wire_hi,wire_lo]
    ring
  · rw [Finset.coe_insert,Set.insert_subset_iff]
    refine ⟨subset_convexHull ℝ _ (by simp), F.edge_convex (convex_convexHull ..)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))⟩

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

private theorem top (x lam) (q) :
    (F.edge x lam).sup' (F.edge_nonempty ..) (fun y => ⟪y,q⟫) =
      max ⟪point x lam F.lo,q⟫ ⟪point x lam F.hi,q⟫ := by
  refine le_antisymm (Finset.sup'_le _ _ ?_)
    (max_le (Finset.le_sup' (fun y => ⟪y,q⟫) (F.edge_lo ..))
      (Finset.le_sup' (fun y => ⟪y,q⟫) (F.edge_hi ..)))
  have h : IsLinearMap ℝ (fun y => ⟪y,q⟫) :=
    ⟨fun _ _ => inner_add_left ..,fun _ _ => real_inner_smul_left ..⟩
  intro y hy
  refine F.edge_convex (convex_halfSpace_le h _) ?_ ?_ hy <;> simp

private theorem cross (x z lam) (q : Base) :
    ⟪point x lam F.hi,q⟫ ≤ ⟪point x lam F.lo,q⟫ ∨
    ⟪point z lam G.lo,q⟫ ≤ ⟪point z lam G.hi,q⟫ := by
  simp only [point,coord,inner_add_left,EuclideanSpace.inner_single_left, conj_trivial]
  rcases le_total 0 (lam * q 1) with h|h
  · right; linarith [mul_le_mul_of_nonneg_left G.le h]
  · left; linarith [mul_le_mul_of_nonpos_left F.le h]

private theorem split_edge (x z lam) :
    let a := point x lam F.lo
    let b := point x lam F.hi
    let c := point z lam G.lo
    let d := point z lam G.hi
    gwidth (F.edge x lam ∪ G.edge z lam) =
      gwidth {a,b,d} + gwidth {a,c,d} - gwidth {a,d} := by
  have i (y : Base) : Integrable (fun q => ⟪y,q⟫) (stdGaussian Base) :=
    (innerSL ℝ y).integrable_comp IsGaussian.integrable_id
  intro a b c d
  simp [gwidth_eq,edge_nonempty]
  erw [← mul_add,← mul_sub,
    ← integral_add ((i a).sup ((i b).sup (i d))) ((i a).sup ((i c).sup (i d))),
    ← integral_sub (((i a).sup ((i b).sup (i d))).add ((i a).sup ((i c).sup (i d))))
      ((i a).sup (i d))]
  congr 2
  funext q
  rw [Finset.sup'_union (F.edge_nonempty ..) (G.edge_nonempty ..), top,top]
  have h : ⟪b,q⟫ ≤ ⟪a,q⟫ ∨ ⟪c,q⟫ ≤ ⟪d,q⟫ := cross ..
  have key {a b c d : ℝ} (h : b ≤ a ∨ c ≤ d) :
      max (max a b) (max c d) = max a (max b d) + max a (max c d) - max a d := by
    rcases h with h|h
    · rw [← max_assoc a b, max_eq_left h]; ring
    · rw [max_eq_right h,max_assoc]; ring
  exact key h

theorem cold_quote (hp : 0 < lam) (s d) :
    F.center lam d + G.center lam d +
      gwidth (F.edge 0 lam ∪ G.edge s lam) * Real.log d =
      s * Real.log d + F.quote G s lam d := by
  rw [split_edge,gwidth_three,gwidth_three,gwidth_pair,F.length _ hp,G.length _ hp]
  unfold center quote slack
  ring

end Fan

open scoped _root_.Matrix

variable {I K : Type}

namespace Rack

structure Broadcast (R : Rack I) (s : Finset Base) : Prop where
  ne : s.Nonempty
  on : R.On s
  sep (p) : p ∈ s → ∀ i j, R.same p i j → i = j

theorem broadcast_leg (p) (I : Type) [Finite I] : (leg p I).Broadcast {p} :=
  ⟨by simp,leg_on _ (by simp), by simp⟩

variable {R S : Rack I} {s t : Finset Base}

theorem Broadcast.same (h : R.Broadcast s) (p i j) :
    R.same p i j ↔ (p ∈ s → i = j) := by
  by_cases hp : p ∈ s
  · simp only [hp,true_implies]
    exact ⟨h.sep p hp _ _,by rintro rfl; simp⟩
  · simp [hp,h.on.same hp]

theorem Broadcast.stack [Zero K] [One K] [DecidableEq I] (h : R.Broadcast s)
    (g : S.Broadcast t) :
    Ten.IsStack (s ∪ t) (fun _ : I => 1) (R.scene S (1 : Matrix I I K)) := by
  refine Ten.isStack_points _ (fun _ => (1 : K)) (h.ne.mono Finset.subset_union_left)
    ((h.on.mono Finset.subset_union_left).prod (g.on.mono Finset.subset_union_right))
    (fun i => (R.prod S).code (i,i)) ?_ ?_ ?_
  · intro p hp i j e
    exact (Finset.mem_union.mp hp).elim (fun hp => h.sep _ hp _ _ e.1)
      (fun hp => g.sep _ hp _ _ e.2)
  · simp only [scene, plot_val, pack_code,Matrix.one_apply_eq,implies_true]
  · intro a ha
    by_contra ne
    simp only [scene,plot_val] at ne
    obtain ⟨⟨i,j⟩,rfl,he⟩ := pack_nonzero _ _ ne
    by_cases hij : i = j
    · subst j
      exact ha ⟨i,rfl⟩
    · simp [hij] at he

theorem Broadcast.cold [Field K] (H : TF Base K) [Finite I] [DecidableEq I] [Nonempty I]
    (h : R.Broadcast s) (g : S.Broadcast t) :
    H (R.scene S 1) = ↑(H.width (s ∪ t) * Real.log (Nat.card I)) := by
  have hh := h.stack (K:=K) g
  exact (H.stack_eq hh (Ten.isStack_diag K hh.ne I)).trans (H.diag ..)

theorem Broadcast.warm {lam} (P : Price Base lam) [Finite I] [DecidableEq I] [Nonempty I]
    (h : R.Broadcast s) (p) :
    P (R.tensor (1 : Matrix I I ℂ) p) = ↑(P.width (insert p s) * Real.log (Nat.card I)) := by
  rw [tensor_scene, P.stack_one ((broadcast_leg p I).stack h), Finset.singleton_union]

@[simp] theorem scene_smul [MulZeroClass K] {J : Type} (R : Rack I) (S : Rack J)
    (X : Matrix I J K) (z : K) :
    R.scene S (z • X) = z • R.scene S X :=
  (R.prod S).plot_smul _ _

@[simp] theorem tensor_smul [MulZeroClass K] {A : Type} [Finite A]
    (R : Rack I) (X : Matrix A I K) (z : K) (p) :
    R.tensor (z • X) p = z • R.tensor X p := by
  rw [tensor_scene,tensor_scene,scene_smul]

end Rack

namespace Fan

theorem broadcast (F : Fan) (I : Type) [Finite I] (lam) :
    (F.rack I lam).Broadcast (F.edge 0 lam) := by
  refine ⟨F.edge_nonempty .., Format.legs_on (fun t => Finset.mem_image_of_mem _ t.prop),?_⟩
  intro p hp i j e
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
  exact e ⟨t,ht⟩ rfl

@[simp] theorem same_rack (F : Fan) [Finite I] (lam) (p) (i j : I) :
    (F.rack I lam).same p i j ↔ (p ∈ F.edge 0 lam → i = j) :=
  (F.broadcast I lam).same ..

theorem thin_edge (p : Place) (F : Fan) {ρ : ℝ} (hr : 0 < ρ) :
    ∀ᶠ i in p.u, Long.Thin ρ (F.edge 0 (p.lam i)) := by
  have h : ∀ᶠ i in p.u, ∀ t : F.taps, |p.lam i * t| ≤ ρ := by
    apply eventually_all.mpr
    intro t
    exact (p.tendsto.mul_const (t:ℝ)).abs.eventually
      (ge_mem_nhds (by simpa using hr))
  filter_upwards [h] with i hi x hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_, hi ⟨t,ht⟩, rfl⟩

end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
