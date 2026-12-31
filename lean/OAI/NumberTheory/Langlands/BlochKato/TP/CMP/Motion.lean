module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Transfer
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Low
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral

/-!
# Translations of windows and spying on vertex values

A cross edge with an arm at a large positive shift detects any section
on the arm-side vertex. Indeed a small reversed mask fits into the given
one; reflection and increase in height make it supercritical.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function Finset

variable {R : Type} [Ring R]

namespace Win
open MeasureTheory

def slide (w : Win) (d : ℝ) : Win where
  f t := w (t-d)
  nonneg _ := w.nonneg _
  smooth := w.smooth.comp (by fun_prop)
  compact := w.compact.comp_homeomorph (Homeomorph.subRight d)

theorem slide_apply (w : Win) (d t) : w.slide d t = w (t-d) := rfl

theorem mass_slide (w : Win) (d) : (w.slide d).mass = w.mass :=
  integral_sub_right_eq_self w.f d

theorem slide_le_slide {w u : Win} (le : w ≤ u) (d) : w.slide d ≤ u.slide d :=
  fun _ ↦ le _

theorem Short.slide {w : Win} {h} (s : w.Short h) (d) : (w.slide d).Short h := by
  obtain ⟨a,b,lt,t⟩ := s
  exact ⟨a+d,b+d, by linarith, fun _ p ↦ by
    obtain ⟨_,_⟩ := t _ p
    constructor <;> linarith⟩

def castBack (w : Win) (p : ℝ) : Win where
  f t := Real.exp p * w (-t)
  nonneg _ := mul_nonneg (Real.exp_pos _).le (w.nonneg _)
  smooth := contDiff_const.mul (w.smooth.comp (by fun_prop))
  compact := (w.compact.comp_homeomorph (Homeomorph.neg ℝ)).mul_left

theorem mass_castBack (w : Win) (p) :
    (w.castBack p).mass = Real.exp p * w.mass := by
  calc
    _ = Real.exp p * (∫ t, w (-t)) := integral_const_mul _ _
    _ = _ := congrArg _ (integral_neg_eq_self w.f volume)

theorem pos_castBack {w : Win} {p t} (h : 0 < w.castBack p t) :
    0 < w (-t) := pos_of_mul_pos_right h (Real.exp_pos _).le

theorem Short.castBack {w : Win} {h} (s : w.Short h) (p) :
    (w.castBack p).Short h := by
  obtain ⟨a,b,lt,t⟩ := s
  exact ⟨-b,-a,by linarith, fun _ g ↦ by
    obtain ⟨_,_⟩ := t _ (pos_castBack g)
    constructor <;> linarith⟩

/-- Sufficient width to detect from the reverse direction. -/
def Echo (w : Win) (h a : ℝ) : Prop :=
  ∃ p : ℝ, w.Short h ∧ (∀ t, 0 < w t → p ≤ t) ∧ a < Real.exp p * w.mass

open Filter in
theorem echo_slide {w : Win} {h} (s : w.Short h) (m : 0 < w.mass) (a : ℝ) :
    ∀ᶠ d in atTop, (w.slide d).Echo h a := by
  have s' := s
  obtain ⟨l,r,_,t⟩ := s
  obtain ⟨p,hp⟩ := (Real.tendsto_exp_atTop.eventually
    (eventually_gt_atTop (a / w.mass))).exists
  filter_upwards [eventually_ge_atTop (p - l)] with d hd
  exact ⟨p,s'.slide d,fun x hx ↦ by
    linarith [(t (x-d) hx).1], by rw [mass_slide]; exact (div_lt_iff₀ m).mp hp⟩

end Win

namespace Join

variable {X : Sys R Area} {h : ℝ} {b : ℕ → ℝ} {i j : ℕ}

theorem injective_sharp {C : Cube Area {j}} (v : X.Sharp C) :
    Injective (X.res (C.anti (empty_subset _) Subset.rfl (empty_subset _))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  let y : X.co C.scene := fun s h ↦ X.res
    (C.anti (empty_subset _) h.down (empty_subset s)) x
  let z := (X.co C.scene).p 0 y
  have p : (X.co C.scene).p 0 z = z := (X.co C.scene).pp_self _ _
  have start : z ∅ ⟨empty_subset _⟩ = x := by
    unfold z; rw [Sys.cell_p, ite_eq_left (by simp)]
    exact X.res_self _
  have d : (X.co C.scene).d z = 0 := by
    refine X.ext_one C.scene _ _
      ((X.co C.scene).homog_d (i := 0) (j := 1) rfl p) (map_zero _) ?_
    intro i h
    obtain rfl : i = j := mem_singleton.mp (h.down (mem_singleton_self i))
    rw [X.d_vertex C.scene z (empty_subset _), start]
    exact e
  have zero : z = 0 :=
    X.cls_low C.scene (fun _ _ ↦ by omega) z p d
      ((v 0 (by simp)).allEq _ _)
  rw [← start,zero]
  rfl

theorem vertex_full (D : Fan) (e : D.face = {i}) :
    D.area = Area.full {i} := by
  have root : D.root = i := mem_singleton.mp (e ▸ D.rooted)
  apply le_antisymm (Fan.area_le_full.mpr e.ge)
  rw [← Fan.vertex_area]
  have shrink : (Fan.vertex i).Shrink D := by
    refine ⟨e.symm, root.symm, ?_⟩
    simp [Fan.leaves,Fan.vertex]
  exact Fan.area_mono shrink.le

private theorem reverse (r : Rack {j}) (ne : i ≠ j)
    (p : ℝ) (range : ∀ t, 0 < r.win i t → p ≤ t) :
    (Rack.fan (σ := {i}) ⟨i,by simp, fun _ ↦ (r.win i).castBack p⟩ {j}) ≤
      r.fan {i} := by
  have root : r.root = j := mem_singleton.mp r.rooted
  refine ⟨(union_comm _ _).le, fun x hx k hk ↦ ?_⟩
  have : k = i := by
    simp [Rack.fan,Fan.leaves,root] at hk
    exact hk.2
  subst k
  have g : x.a j + Real.exp (-(x.lag j i)) * x.a i <
      ((r.win i).castBack p) (x.lag j i) :=
    hx j (mem_erase.mpr ⟨ne.symm, mem_union_right _ (mem_singleton_self _)⟩)
  simp only [Rack.fan,root]
  change _ < Real.exp p * r.win i (-(x.lag j i)) at g
  rw [show -(x.lag j i) = x.lag i j by unfold Box.lag; ring] at g
  have pos := pos_of_mul_pos_right
    ((add_pos (x.pos _) (mul_pos (Real.exp_pos _) (x.pos _))).trans g)
    (Real.exp_pos _).le
  apply lt_of_mul_lt_mul_left _ (Real.exp_pos (x.lag i j)).le
  rw [mul_add, ← mul_assoc _ _ (x.a j), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul, add_comm]
  exact g.trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (range _ pos)) pos.le)

theorem injective_echo (p : X.Palm b h) (r : Rack {j}) (ne : i ≠ j)
    (echo : (r.win i).Echo h (b j))
    {A B : Area} (le : (r.fan {i}).area ≤ A) (full : B = Area.full {i})
    (sub : A ≤ B) :
    Injective (X.res sub) := by
  obtain ⟨q,s,t,m⟩ := echo
  let w := (r.win i).castBack q
  let f : Rack {i} := ⟨i, by simp, fun _ ↦ w⟩
  have area : (f.fan ∅).area = B := by
    rw [full]; exact vertex_full _ (union_empty _)
  have low : (f.fan {j}).area ≤ A :=
    (Fan.area_mono (reverse r ne q t)).trans le
  have v : X.Sharp (f.cube {j}) := by
    apply p.rack _ (by simpa)
    intro k hk
    obtain rfl := mem_singleton.mp hk
    exact ⟨w,le_rfl,s.castBack q, by simpa only [w, Win.mass_castBack]⟩
  intro x y h
  apply (X.bijective_res area.le area.ge).1
  apply injective_sharp v
  exact (X.res_res _ _ _).trans <| (X.res_res low sub x).symm.trans <|
    (congrArg _ h).trans <| (X.res_res low sub y).trans (X.res_res _ _ _).symm

variable {I σ s : Finset ℕ}

def Under (pad : ℕ → Win) (x : Box) (s : Finset ℕ) (d : ℝ) : Prop :=
  ∀ i ∈ s, x.a i < pad i (x.t i - d)

/-- Firm plan admitting a pad of short windows, containing probes
fitting under the pad up to a common translation. -/
structure Firm (P : Plan I) (b : ℕ → ℝ) (h : ℝ) (pad : ℕ → Win) : Prop where
  small (k : ℕ) (hk : k ∈ I) : (pad k).Short h
  mass (k : ℕ) (hk : k ∈ I) : b k < (pad k).mass
  one (k : ℕ) (p : Play I {k}) : P.area {k} p = Area.full {k}
  fits (t : Finset ℕ) (p : Play I t) (D : Fan) (sub : t ⊆ D.face)
    (g : ∀ x ∈ D.mask, ∃ d, Under pad x t d) :
    D.area ≤ P.area t p

theorem firm_plan (F : FanPlan I) {pad}
    (sm : ∀ k ∈ I, (pad k).Short h)
    (m : ∀ k ∈ I, b k < (pad k).mass)
    (fits : ∀ t p x d, Under pad x t d → x ∈ (F.fan t p).mask) :
    Firm F.plan b h pad where
  small := sm
  mass := m
  one _ p := vertex_full _ (F.face p)
  fits t p D sub g := Fan.area_mono ⟨(F.face p).le.trans sub, fun x hx ↦ by
    obtain ⟨d,hd⟩ := g x hx
    exact fits t p x d hd⟩

structure Bed (σ : Finset ℕ) where
  base : Fan
  face : base.face = σ

def bed {K : Set ℕ} (F : FanPlan K) (l : Live K σ) : Bed σ :=
  ⟨F.fan σ l,F.face l⟩

namespace Bed

variable (B : Bed σ)

theorem root : B.base.root ∈ σ := B.face.le B.base.rooted

/-- Extend a fan by adding shifted arms outside. -/
def add (w : ℕ → Win) (d : ℝ) : Rack σ where
  root := B.base.root
  rooted := B.root
  win k := if k ∈ σ then B.base.win k else (w k).slide d

variable (w : ℕ → Win) (d : ℝ)

theorem inside (hi : i ∈ σ) :
    (B.add w d).win i = B.base.win i := ite_eq_left hi

theorem outside (hi : i ∉ σ) :
    (B.add w d).win i = (w i).slide d := ite_eq_right hi

theorem mask (disj : Disjoint σ s) (x : Box) :
    x ∈ ((B.add w d).fan s).mask ↔ x ∈ B.base.mask ∧ ∀ i ∈ s,
      x.a i + Real.exp (-(x.lag i B.base.root)) * x.a B.base.root <
        w i (x.lag i B.base.root - d) := by
  simp only [Fan.mask,Rack.fan,Fan.leaves,B.face, Set.mem_ofPred_eq,
    add, mem_erase,mem_union]
  constructor
  · intro g
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rintro i ⟨n,k⟩
      simpa [k] using g i ⟨n,Or.inl k⟩
    have p : i ∉ σ := disjoint_right.mp disj hi
    simpa [p,Win.slide_apply] using g i ⟨ne_of_mem_of_not_mem B.root p |>.symm,Or.inr hi⟩
  · rintro ⟨g,k⟩ i ⟨n,m|m⟩
    · simpa [m] using g i ⟨n,m⟩
    · simpa [disjoint_right.mp disj m, Win.slide_apply] using k i m

theorem corner : ((B.add w d).fan ∅).area = B.base.area := by
  have e (x : Box) : x ∈ ((B.add w d).fan ∅).mask ↔ x ∈ B.base.mask := by
    rw [B.mask w d (by simp)]; simp
  exact le_antisymm (Fan.area_mono
    ⟨B.face.le.trans subset_union_left,fun x ↦ (e x).1⟩)
    (Fan.area_mono ⟨(union_empty _).le.trans B.face.ge,fun x ↦ (e x).2⟩)

theorem land {P : Plan I} {pad} (f : Firm P b h pad)
    (disj : Disjoint σ I) (le : ∀ i ∈ I, w i ≤ pad i)
    (p : Play I s) :
    ((B.add w d).fan s).area ≤ P.area s p := by
  apply f.fits _ p _ subset_union_right
  intro x hx
  rw [B.mask w d (disj.mono_right p.sub)] at hx
  refine ⟨x.t B.base.root + d,fun i hi ↦ ?_⟩
  rw [← sub_sub]
  exact (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (x.pos _))).trans
    ((hx.2 i hi).trans_le (le i (p.sub hi) _))

end Bed

/-- `u` sits inside `v` with horizontal and vertical margin `δ`. -/
def Inside (u v : Win) (δ : ℝ) : Prop :=
  ∀ x y, 0 < u x → |x-y| ≤ δ → u x + δ ≤ v y

namespace Inside

variable {u v : Win} {δ : ℝ}

theorem smaller (s : Inside u v δ) {ε} (le : ε ≤ δ) : Inside u v ε :=
  fun _ _ p h ↦ (add_le_add le_rfl le).trans (s _ _ p (h.trans le))

theorem slide (s : Inside u v δ) {d e : ℝ} (h : |d-e| ≤ δ) :
    u.slide d ≤ v.slide e := by
  intro t
  rw [Win.slide_apply,Win.slide_apply]
  rcases le_or_gt (u (t-d)) 0 with k|k
  · exact k.trans (v.nonneg _)
  exact (le_add_of_nonneg_right ((abs_nonneg _).trans h)).trans
    (s _ _ k (by rw [abs_sub_comm]; convert h using 2; ring))

theorem le (s : Inside u v δ) (hp : 0 ≤ δ) : u ≤ v :=
  fun t ↦ by
    simpa only [Win.slide_apply,sub_zero] using
      s.slide (d := 0) (e := 0) (by simpa) t

theorem of_le (s : Inside u v δ) {w : Win} (le : w ≤ u) : Inside w v δ :=
  fun _ _ p h ↦ (add_le_add (le _) le_rfl).trans (s _ _ (p.trans_le (le _)) h)

end Inside


/-- Old-root depth fits inside the margin whenever new arm range
is bounded by U, old/new root lag bounded by M. -/
def Fee (U δ M H d : ℝ) : Prop :=
  Real.exp (-(d-U-M)) * H ≤ δ

open Filter in
theorem fee (U : ℝ) {δ : ℝ} (pos : 0 < δ) (M H : ℝ) :
    ∀ᶠ d in atTop, Fee U δ M H d := by
  have T : Tendsto (fun d ↦ -(d-U-M)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right _ (-M) (tendsto_atTop_add_const_right _ (-U) tendsto_id))
  exact ((Real.tendsto_exp_atBot.comp T).mul_const H).eventually
    (ge_mem_nhds (show 0 * H < δ by simpa))

theorem reroot {τ} (B : Bed σ) (C : Bed τ)
    {u v : ℕ → Win} {d e U δ M H : ℝ} (x : Box)
    (disj : Disjoint τ s) (sub : σ ⊆ τ)
    (inside : ∀ i ∈ s, Inside (u i) (v i) δ)
    (bounded : ∀ i ∈ s, ∀ t, 0 < u i t → |t| ≤ U)
    (fee : Fee U δ M H d)
    (lag : |x.lag C.base.root B.base.root| ≤ M)
    (high : x.a B.base.root ≤ H)
    (jit : |d + x.lag C.base.root B.base.root - e| ≤ δ)
    (base : x ∈ B.base.mask)
    (hx : x ∈ ((C.add u d).fan s).mask) :
    x ∈ ((B.add v e).fan s).mask := by
  rw [C.mask _ _ disj] at hx
  rw [B.mask _ _ (disj.mono_left sub)]
  refine ⟨base,fun i hi ↦ ?_⟩
  have wi : x.a i < u i (x.lag i C.base.root - d) :=
    (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (x.pos _))).trans (hx.2 i hi)
  have pos := (x.pos _).trans wi
  have low : d-U-M ≤ x.lag i B.base.root := by
    have T := (abs_le.mp (bounded i hi _ pos)).1
    have L := (abs_le.mp lag).1
    unfold Box.lag at T L ⊢
    linarith only [T,L]
  have small : Real.exp (-(x.lag i B.base.root)) * x.a B.base.root ≤ δ :=
    (mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg low)) high
      (x.pos _).le (Real.exp_pos _).le).trans fee
  apply (add_lt_add_of_lt_of_le wi small).trans_le
  apply inside i hi _ _ pos
  rw [abs_sub_comm]
  unfold Box.lag at *
  convert jit using 2
  ring

end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
