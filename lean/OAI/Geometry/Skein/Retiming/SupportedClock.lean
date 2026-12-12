import OAI.Geometry.Manifold.SupportedIsotopy
import OAI.Geometry.Skein.SeparatingCut.Phase
import OAI.Geometry.Skein.SeparatingCut.RelativeFilling

/-!
A clock supported in the collar induces an ambient motion. Such clocks can interpolate finitely many
ordered pairs of heights.
-/

namespace OAI.Geometry.Skein.Retiming

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function BigOperators Classical
open Function Set Filter Manifold.PartialDiffeomorph

open Skein SeparatingCut
open Manifold.SupportedIsotopy.RealLine (IncreasingDiffeomorph)

def SupportIn (f : IncreasingDiffeomorph) (I : Set ℝ) : Prop :=
  ∃ L U : ℝ, Icc L U ⊆ I ∧ ∀ x ∉ Icc L U, f x = x

-- Can always use L>U for the identity.
structure SupportedClock where
  clock : IncreasingDiffeomorph
  inside : SupportIn clock collarInterval

namespace SupportIn

lemma mono {f : IncreasingDiffeomorph} {I J} (h : SupportIn f I) (g : I ⊆ J) : SupportIn f J := by
  obtain ⟨L, U, r, v⟩ := h
  exact ⟨L, U, r.trans g, v⟩

lemma inter {f : IncreasingDiffeomorph} {I J} (h : SupportIn f I) (g : SupportIn f J) :
    SupportIn f (I∩J) := by
  classical
  obtain ⟨L, U, r, v⟩ := h
  obtain ⟨l, u, s, w⟩ := g
  let K := Icc (max L l) (min U u)
  have e (x : ℝ) : x ∈ K ↔ x ∈ Icc L U ∧ x ∈ Icc l u := by simp [K]; tauto
  refine ⟨_, _, fun x (t : x ∈ K) => ⟨r ((e _).1 t).1, s ((e _).1 t).2⟩, fun x t => ?_⟩
  by_cases p : x ∈ Icc L U
  · exact w x (fun a => t ((e _).2 ⟨p, a⟩))
  exact v x p

lemma off {f : IncreasingDiffeomorph} {I} (h : SupportIn f I) {x : ℝ} (i : x ∉ I) : f x = x := by
  obtain ⟨_, _, r, v⟩ := h; exact v x (fun t => i (r t))

lemma neutral (I : Set ℝ) : SupportIn IncreasingDiffeomorph.identity I :=
  ⟨1, 0, by rw [Icc_eq_empty_of_lt (by norm_num : (0 : ℝ) < 1)]; exact empty_subset _, fun _ _ => rfl⟩

lemma inv {f : IncreasingDiffeomorph} {I} (h : SupportIn f I) : SupportIn f.inv I := by
  obtain ⟨L, U, r, v⟩ := h
  exact ⟨L, U, r, fun x k => by nth_rw 1 [← v x k]; exact f.inv_apply _⟩

lemma comp {f g : IncreasingDiffeomorph} {a b : ℝ} (h : SupportIn f (Ioo a b))
    (k : SupportIn g (Ioo a b)) :
    SupportIn (f.comp g) (Ioo a b) := by
  obtain ⟨L, U, r, v⟩ := h
  obtain ⟨l, u, s, w⟩ := k
  rcases le_or_gt L U with p|p
  · rcases le_or_gt l u with q|q
    · refine ⟨min l L, max u U, ?_, fun x t => ?_⟩
      · rintro x ⟨hx, h⟩
        exact ⟨lt_of_lt_of_le (lt_min (s (left_mem_Icc.mpr q)).1 (r (left_mem_Icc.mpr p)).1) hx,
          lt_of_le_of_lt h (max_lt (s (right_mem_Icc.mpr q)).2 (r (right_mem_Icc.mpr p)).2)⟩
      simp only [IncreasingDiffeomorph.comp_apply]; rw [w x (mt (fun p => (Icc_subset_Icc (min_le_left ..) (le_max_left ..)) p) t),
        v x (mt (fun p => (Icc_subset_Icc (min_le_right ..) (le_max_right ..)) p) t)]
    exact ⟨L, U, r, fun x t => by rw [IncreasingDiffeomorph.comp_apply, w x (by rw [Icc_eq_empty_of_lt q]; exact notMem_empty _), v x t]⟩
  exact ⟨l, u, s, fun x t => by rw [IncreasingDiffeomorph.comp_apply, w x t, v x (by rw [Icc_eq_empty_of_lt p]; exact notMem_empty _)]⟩

end SupportIn

namespace SupportedClock
variable (p : SupportedClock)
attribute [local simp] collarInterval

lemma clock_mem_iff (x) : p.clock x ∈ collarInterval ↔ x ∈ collarInterval := by
  have a : p.clock (-2)=-2 := p.inside.off (by simp)
  have b : p.clock 2 = 2 := p.inside.off (by simp)
  simp only [collarInterval, Set.mem_Ioo]
  have hlo : p.clock (-2) < p.clock x ↔ -2 < x := p.clock.mono.lt_iff_lt
  have hhi : p.clock x < p.clock 2 ↔ x < 2 := p.clock.mono.lt_iff_lt
  rw [a] at hlo; rw [b] at hhi; exact and_congr hlo hhi

protected def neutral : SupportedClock := ⟨IncreasingDiffeomorph.identity, .neutral _⟩

protected def comp (q : SupportedClock) : SupportedClock :=
  ⟨p.clock.comp q.clock, p.inside.comp q.inside⟩

protected def inv : SupportedClock := ⟨p.clock.inv, p.inside.inv⟩

@[simp] lemma left_inv (x) : p.inv.clock (p.clock x) = x := p.clock.inv_apply x

@[simp] lemma right_inv (x) : p.clock (p.inv.clock x) = x := p.clock.apply_inv x

@[simp] lemma neutral_clock (x) : SupportedClock.neutral.clock x = x := rfl

@[simp] lemma comp_clock (x) (q : SupportedClock) : (p.comp q).clock x = p.clock (q.clock x) := rfl

@[simp] lemma fixes_lower : p.clock (-3)=-3 := p.inside.off (by norm_num)

@[simp] lemma fixes_upper : p.clock 3 = 3 := p.inside.off (by norm_num)

variable (S : Ambient)

def ambientMap (x : S.X) : S.X := if S.height x ∈ collarInterval then
    S.collar (p.clock (S.height x), (S.collar.symm x).2) else x

lemma ambientMap_collar (y : ℝ × S.Y) (h : y ∈ S.collar.source) :
    p.ambientMap S (S.collar y) = S.collar (p.clock y.1, y.2) := by
  rw [ambientMap, S.collar_height y h, ite_eq_left, S.collar.symm_apply_apply h]
  rw [S.collar_source] at h; exact h

lemma moves_height (x : S.X) : S.height (p.ambientMap S x) = p.clock (S.height x) := by
  unfold ambientMap
  split
  next r =>
    rw [S.collar_height]; rw [S.collar_source]; exact (p.clock_mem_iff _).2 r
  next r => exact (p.inside.off r).symm

lemma moveF_core (x : S.X) :
    Phases.coreY S.collar (p.ambientMap S x) = Phases.coreY S.collar x := by
  unfold ambientMap Phases.coreY; split
  next r =>
    simp only [Function.comp_apply]; rw [S.collar.symm_apply_apply (show _ ∈ S.collar.source from ?_)]
    rw [S.collar_source]; exact (p.clock_mem_iff _).2 r
  rfl

lemma ambientMap_id (x : S.X) : SupportedClock.neutral.ambientMap S x = x := by
  unfold ambientMap; split
  next r =>
    have h : x ∈ S.collar.target := by rw [S.collar_target]; exact r
    rw [neutral_clock, ← S.height_symm h]; exact S.collar.apply_symm_apply h
  rfl

lemma ambientMap_comp (q : SupportedClock) (x) :
    (p.comp q).ambientMap S x = p.ambientMap S (q.ambientMap S x) := by
  by_cases e : S.height x ∈ collarInterval
  · have h : x ∈ S.collar.target := by rw [S.collar_target]; exact e
    obtain ⟨y, hy, rfl⟩ := S.collar.toPartialEquiv.surjOn h
    rw [(p.comp q).ambientMap_collar S y hy, q.ambientMap_collar S y hy, p.ambientMap_collar]
    · rfl
    rw [S.collar_source]; exact (q.clock_mem_iff _).2 (by rw [S.collar_source] at hy; exact hy)
  simp only [ambientMap, ite_eq_right e]

/- Supply compactly supported ambient isotopies for these point functions. -/
lemma exists_move (K : Set ℝ) (h : SupportIn p.clock K) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn (S.height ⁻¹' K) ∧ (m.f : S.X → S.X) =
      p.ambientMap S := by
  classical
  obtain ⟨L, U, i, r⟩ := SupportIn.inter p.inside h
  obtain ⟨g, H⟩ := IncreasingDiffeomorph.exists_supported_isotopy p.clock L U r
  let T := Icc L U ×ˢ (univ : Set S.Y)
  have c : IsCompact T := isCompact_Icc.prod isCompact_univ
  have ht : T ⊆ S.collar.source := by rw [S.collar_source]; exact fun _ t => (i t.1).1
  let d := (g.prodId (F := Euclidean 3) (Y := S.Y)).extend c S.collar ht
  have cd := c.image_of_continuousOn ((continuousOn S.collar).mono ht)
  refine ⟨⟨d.step 1, d.preserves_orientation S.orientation 1⟩, ⟨d.realizes, ?_⟩, ?_⟩
  · rintro x h
    have m : x ∉ S.collar '' T := by
      rintro ⟨y, hy, rfl⟩; apply h; change S.height (S.collar y) ∈ K; rw [S.collar_height y (ht hy)]; exact (i hy.1).2
    filter_upwards [cd.isClosed.isOpen_compl.mem_nhds m] with y z
    intro t; exact d.off t z
  funext x
  by_cases e : S.height x ∈ collarInterval
  · have h : x ∈ S.collar.target := by rw [S.collar_target]; exact e
    obtain ⟨y, hy, rfl⟩ := S.collar.toPartialEquiv.surjOn h
    refine ((g.prodId (F := Euclidean 3) (Y := S.Y)).extend_on c S.collar ht 1 hy).trans
      ((congrArg (S.collar : ℝ × S.Y → S.X) ?_).trans (p.ambientMap_collar _ _ hy).symm)
    change (g.step 1 y.1, y.2) = (p.clock y.1, y.2);
    rw [H]
  refine (d.off 1 ?_).trans (ite_eq_right e).symm
  rintro ⟨y, hy, rfl⟩; rw [S.collar_height _ (ht hy)] at e; exact e (i hy.1).1

def move : PositiveDiffeomorph S := (p.exists_move S _ p.inside).choose

lemma move_coe : (p.move S).f.toFun = p.ambientMap S := (p.exists_move S _ p.inside).choose_spec.2

lemma move_apply (x) : (p.move S).f x = p.ambientMap S x := congrFun (p.move_coe S) x

lemma move_isotopicIn {K} (e : SupportIn p.clock K) : (p.move S).IsotopicIn (S.height ⁻¹' K) := by
  obtain ⟨t, g, j⟩ := p.exists_move S _ e
  have m : (p.move S).f = t.f :=
    Diffeomorph.ext (fun x => (p.move_apply S x).trans ((congrFun j x).symm))
  rwa [PositiveDiffeomorph.ext m]

@[simp] lemma height (x) : S.height ((p.move S).f x) = p.clock (S.height x) := by
  rw [p.move_apply, p.moves_height]

@[simp] lemma preserves_collarCoordinate (x) :
    Phases.coreY S.collar ((p.move S).f x) = Phases.coreY S.collar x := by
  rw [p.move_apply, p.moveF_core]

@[simp] lemma onChart (y) (r : y ∈ S.collar.source) :
    (p.move S).f (S.collar y) = S.collar (p.clock y.1, y.2) := by
  rw [p.move_apply, p.ambientMap_collar S y r]

@[simp] lemma trans_move (q : SupportedClock) :
    (p.comp q).move S = (q.move S).trans (p.move S) := by
  apply PositiveDiffeomorph.ext; apply Diffeomorph.ext; intro x
  rw [PositiveDiffeomorph.trans_apply, move_apply, move_apply, move_apply, (p.ambientMap_comp S q)]

@[simp] lemma neutral_move : SupportedClock.neutral.move S = PositiveDiffeomorph.refl S :=
  PositiveDiffeomorph.ext <| Diffeomorph.ext fun x => (SupportedClock.neutral.move_apply S x).trans (ambientMap_id S x)
-- Ext for point functions.
lemma move_same (q : SupportedClock) (e : ∀ x, p.clock x = q.clock x) : p.move S = q.move S := by
  apply PositiveDiffeomorph.ext; apply Diffeomorph.ext; intro x
  rw [move_apply, move_apply]; simp only [ambientMap, e]

@[simp] lemma rev_move : p.inv.move S = (p.move S).symm := by
  have h : (p.inv.move S).trans (p.move S) = PositiveDiffeomorph.refl S :=
    (p.trans_move S p.inv).symm.trans ((move_same _ _ _ (fun x => p.right_inv x)).trans
        (neutral_move S))
  apply PositiveDiffeomorph.ext; apply Diffeomorph.ext; intro x
  apply (p.move S).f.injective
  change (p.move S).f _ = (p.move S).f _
  rw [← PositiveDiffeomorph.trans_apply, h, PositiveDiffeomorph.symm_f, Diffeomorph.apply_symm_apply]; rfl

end SupportedClock

end

end OAI.Geometry.Skein.Retiming

/-! ## Reindexing finitely many seams -/

namespace OAI.Geometry.Skein.Retiming

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function Classical
open Function Set Filter Manifold.PartialDiffeomorph

open Manifold.SupportedIsotopy.RealLine
open SeparatingCut hiding Link
attribute [local instance] Ambient.chartedCollar
namespace SupportIn

lemma bounds {f : IncreasingDiffeomorph} {a b : ℝ} (h : SupportIn f (Ioo a b)) (p : a < b) :
    ∃ L U, a < L ∧ U < b ∧ ∀ x, x < L ∨ U < x → f x = x := by
  obtain ⟨L, U, k, v⟩ := h
  rcases le_or_gt L U with j|j
  · exact ⟨L, U, (k (left_mem_Icc.mpr j)).1, (k (right_mem_Icc.mpr j)).2, fun x w => v x (by grind)⟩
  exact ⟨b, a, p, p, fun x _ => v x (by simp [Icc_eq_empty_of_lt j])⟩

lemma ofBounds {f : IncreasingDiffeomorph} {L U a b : ℝ} (h : a < L) (g : U < b)
    (w : ∀ x, x < L ∨ U < x → f x = x) :
    SupportIn f (Ioo a b) := ⟨L, U, Icc_subset_Ioo h g, fun x t => w x (by grind)⟩

lemma interior_iff {f : IncreasingDiffeomorph} {a b : ℝ} (h : SupportIn f (Ioo a b)) {x : ℝ} :
    f x ∈ Ioo a b ↔ x ∈ Ioo a b := by
  have e : f a < f x ↔ a < x := f.mono.lt_iff_lt
  have g : f x < f b ↔ x < b := f.mono.lt_iff_lt
  rw [h.off left_notMem_Ioo] at e; rw [h.off right_notMem_Ioo] at g
  exact and_congr e g

end SupportIn

namespace SupportedClock

private def translation (u : ℝ) : IncreasingDiffeomorph where
  map := ProductCharts.translate ℝ u
  positive_deriv x := by
    change 0 < deriv (fun y : ℝ => id y + u) x
    rw [((hasDerivAt_id x).add_const u).deriv]; norm_num

lemma interpolate_one {K : Set ℝ} {x y : ℝ} {a b : ℝ} (g : K ⊆ collarInterval)
    (i : Ioo a b ⊆ K) (h : x ∈ Ioo a b) (d : y ∈ Ioo a b) :
    ∃ f : SupportedClock, SupportIn f.clock (Ioo a b) ∧ f.clock x = y := by
  let t := translation (y-x)
  have k : t x=y := by change x+(y-x)=y; abel
  obtain ⟨l, p, q⟩ := exists_between (lt_min h.1 d.1)
  obtain ⟨u, c, r⟩ := exists_between (max_lt h.2 d.2)
  obtain ⟨v, l', r'⟩ :=
    IncreasingDiffeomorph.splice (f := IncreasingDiffeomorph.identity) (g := t) (lt_min_iff.mp q).1
    (by rw [IncreasingDiffeomorph.identity_apply, k]; exact (lt_min_iff.mp q).2)
  obtain ⟨V, L, R⟩ :=
    IncreasingDiffeomorph.splice (f := v) (g := IncreasingDiffeomorph.identity) (max_lt_iff.mp c).1
    (by rw [IncreasingDiffeomorph.identity_apply, r' x le_rfl, k]; exact (max_lt_iff.mp c).2)
  have bnd : SupportIn V (Ioo a b) := SupportIn.ofBounds p r (fun z w => w.elim
    (fun e => (L z (le_trans e.le (lt_min_iff.mp q).1.le)).trans (l' z e.le)) (fun e => R _ e.le))
  exact ⟨⟨V, bnd.mono (i.trans g)⟩, bnd, (L x le_rfl).trans ((r' x le_rfl).trans k)⟩

/-- Reindex within a band, respecting any number of levels. Order preservation in the whole list
at once is sufficient. -/
lemma interpolate_list (l : List (ℝ×ℝ)) {a b : ℝ} (h : Ioo a b ⊆ collarInterval)
    (d : ∀ p ∈ l, p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b)
    (s : l.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2) :
    ∃ f : SupportedClock, SupportIn f.clock (Ioo a b) ∧ ∀ p ∈ l, f.clock p.1 = p.2 := by
  induction l with
  | nil => exact ⟨.neutral,.neutral _,fun _ i => (List.not_mem_nil i).elim⟩
  | cons p l ih =>
    obtain ⟨e, s⟩ := List.pairwise_cons.mp s
    have hp := d p List.mem_cons_self
    let r := Ioo a b
    obtain ⟨f, H, v⟩ := ih (fun q i => d q (List.mem_cons_of_mem _ i)) s
    have m := H.interior_iff.mpr hp.1
    suffices ∃ u : ℝ, p.2 < u ∧ f.clock p.1 < u ∧ u ≤ b ∧ ∀ q ∈ l, u ≤ q.2 by
      obtain ⟨u, g, k, j, y⟩ := this
      have sub : Ioo a u ⊆ Ioo a b := Ioo_subset_Ioo_right j
      obtain ⟨t, hT, l'⟩ :=
        interpolate_one h sub (show f.clock p.1 ∈ _ from ⟨m.1, k⟩) (show p.2 ∈ _ from ⟨hp.2.1, g⟩)
      refine ⟨t.comp f, (hT.mono sub).comp H, fun q w => ?_⟩
      rcases List.mem_cons.mp w with rfl | x
      · exact l'
      rw [comp_clock, v _ x]; exact hT.off (fun d => (y _ x).not_gt d.2)
    cases l with
    | nil => exact ⟨b,hp.2.2,m.2,le_rfl,fun _ i => (List.not_mem_nil i).elim⟩
    | cons t l =>
      have i := List.mem_cons_self (a := t) (l := l)
      have k : f.clock p.1 < t.2 := v t i ▸ f.clock.mono (e t i).1
      exact ⟨t.2, (e t i).2, k, (d t (List.mem_cons_of_mem p i)).2.2.le, fun j g => by
        rcases List.mem_cons.mp g with rfl|y; exact le_rfl; exact (((List.pairwise_cons.mp s).1 j y).2.le)⟩

lemma shift_one {x y : ℝ} (hx : x ∈ levels) (hy : y ∈ levels) :
    ∃ f : SupportedClock, f.clock x = y :=
  let ⟨f, _, g⟩ :=
    interpolate_one levels_subset_collarInterval (show Ioo (-1 : ℝ) 1 ⊆ levels from Subset.rfl) hx
      hy
  ⟨f, g⟩

lemma shift_two {x y u v : ℝ} (hx : x ∈ levels) (hy : y ∈ levels) (hu : u ∈ levels)
    (hv : v ∈ levels)
    (e : x < u) (g : y < v) : ∃ f : SupportedClock, f.clock x = y ∧ f.clock u = v := by
  obtain ⟨f, _, w⟩ :=
    interpolate_list [(x, y), (u, v)] levels_subset_collarInterval
      (by simp [← show levels = Ioo (-1 : ℝ) 1 from rfl, hx, hy, hu, hv]) (by simp [e, g])
  exact ⟨f, w (x, y) (by simp), w (u, v) (by simp)⟩

lemma shift_three {x y u v m n : ℝ} (hx : x ∈ levels) (hy : y ∈ levels) (hu : u ∈ levels)
    (hv : v ∈ levels) (hm : m ∈ levels) (hn : n ∈ levels)
    (e : x < m) (g : y < n) (p : m < u) (q : n < v) : ∃ f : SupportedClock, f.clock x = y ∧
      f.clock m = n ∧ f.clock u = v := by
  obtain ⟨f, _, w⟩ :=
    interpolate_list [(x, y), (m, n), (u, v)] levels_subset_collarInterval
      (by simp [← show levels = Ioo (-1 : ℝ) 1 from rfl, hx, hy, hu, hv, hm, hn])
      (by simp [e, p, q, g, e.trans p, g.trans q])
  exact ⟨f, w (x, y) (by simp), w (m, n) (by simp), w (u, v) (by simp)⟩

variable (f : SupportedClock)

lemma trim_low {x l : ℝ} (h : f.clock x = x) (e : x < l) :
    ∃ p : SupportedClock, SupportIn p.clock (Ioi x) ∧ EqOn p.clock f.clock (Ici l) := by
  rcases le_or_gt 2 x with a|a
  · exact ⟨.neutral, .neutral _, fun y hy => (f.inside.off
          (fun q => (le_trans (le_trans a e.le) hy).not_gt q.2)).symm⟩
  rcases le_or_gt x (-2) with u|u
  · exact ⟨f, f.inside.mono (fun _ k => lt_of_le_of_lt u k.1), fun _ _ => rfl⟩
  obtain ⟨l', k, b⟩ := exists_between (lt_min a e)
  have i : x < f.clock l' := by nth_rw 1 [← h]; exact f.clock.mono k
  obtain ⟨r, hr, ht⟩ := exists_between (lt_min k i)
  obtain ⟨V, L, R⟩ :=
    IncreasingDiffeomorph.splice (f := IncreasingDiffeomorph.identity) (g := f.clock)
      (lt_min_iff.mp ht).1 (lt_min_iff.mp ht).2
  obtain ⟨A, B, hA, hB, q⟩ := f.inside.bounds (show (-2 : ℝ) < 2 by norm_num)
  have v : SupportIn V (Ioo x 2) :=
    SupportIn.ofBounds hr (max_lt hB (lt_min_iff.mp b).1) (fun t s =>
    s.elim (fun w => L t w.le) (fun w => (R t (max_lt_iff.mp w).2.le).trans (q t (Or.inr (max_lt_iff.mp w).1))))
  exact ⟨⟨V, v.mono (Ioo_subset_Ioo u.le le_rfl)⟩, v.mono (fun _ k => k.1),
      fun t h => R _ ((lt_min_iff.mp b).2.le.trans h)⟩

lemma trim_high {x l : ℝ} (h : f.clock x = x) (e : l < x) :
    ∃ p : SupportedClock, SupportIn p.clock (Iio x) ∧ EqOn p.clock f.clock (Iic l) := by
  rcases le_or_gt x (-2) with a|a
  · exact ⟨.neutral, .neutral _, fun y hy => (f.inside.off (fun q => q.1.not_ge
            (le_trans hy (e.le.trans a)))).symm⟩
  rcases le_or_gt 2 x with u|u
  · exact ⟨f, f.inside.mono (fun _ k => lt_of_lt_of_le k.2 u), fun _ _ => rfl⟩
  obtain ⟨l', k, b⟩ := exists_between (max_lt a e)
  have i : f.clock l' < x := by
    calc
      _ < f.clock x := f.clock.mono b
      _ = x := h
  obtain ⟨r, hr, ht⟩ := exists_between (max_lt b i)
  obtain ⟨V, L, R⟩ :=
    IncreasingDiffeomorph.splice (f := f.clock) (g := IncreasingDiffeomorph.identity)
      (max_lt_iff.mp hr).1 (max_lt_iff.mp hr).2
  obtain ⟨A, B, hA, hB, q⟩ := f.inside.bounds (show (-2 : ℝ) < 2 by norm_num)
  have v : SupportIn V (Ioo (-2) x) :=
    SupportIn.ofBounds (lt_min hA (max_lt_iff.mp k).1) ht (fun t s =>
    s.elim (fun w => (L t (lt_min_iff.mp w).2.le).trans (q t (Or.inl (lt_min_iff.mp w).1))) (fun w => R t w.le))
  exact ⟨⟨V, v.mono (Ioo_subset_Ioo le_rfl u.le)⟩, v.mono (fun _ k => k.2),
      fun t h => L _ (le_trans h (max_lt_iff.mp k).2.le)⟩

lemma supported_above {x : ℝ}
    (h : ∃ l : ℝ, x < l ∧ ∀ t < l, f.clock t = t) : SupportIn f.clock (Ioi x) := by
  obtain ⟨l, h, r⟩ := h
  obtain ⟨L, U, s, w⟩ := f.inside
  exact ⟨l, U, fun _ k => h.trans_le k.1, fun y m => if d : y < l then r _ d
    else w y (fun p => m ⟨le_of_not_gt d, p.2⟩)⟩

lemma restrict_support {x y l r : ℝ} (e : x < l) (v : r < y) (u : l ≤ r) (a : f.clock x = x)
    (b : f.clock y = y) :
    ∃ p : SupportedClock, SupportIn p.clock (Ioo x y) ∧ EqOn p.clock f.clock (Icc l r) := by
  classical
  obtain ⟨p, i, h⟩ := f.trim_low a e
  have s : p.clock y = y := (h (u.trans v.le : l ≤ y)).trans b
  obtain ⟨q, g, t⟩ := p.trim_high s v
  have j : ∃ T : ℝ, x < T ∧ ∀ z < T, p.clock z = z := by
    obtain ⟨L, U, w, c⟩ := i
    rcases le_or_gt L U with d|d
    · exact ⟨L, w (left_mem_Icc.mpr d), fun z h => c z (fun w => h.not_ge w.1)⟩
    exact ⟨x+1, by linarith, fun z _ => c z (by rw [Icc_eq_empty_of_lt d]; exact notMem_empty _)⟩
  obtain ⟨T, j, z⟩ := j
  have y0 : ∀ u' < min T r, q.clock u' = u' := fun u w =>
    (t (lt_min_iff.mp w).2.le).trans (z u (lt_min_iff.mp w).1)
  have h' := lt_min j (e.trans_le u)
  exact ⟨q, (q.supported_above ⟨_, h', y0⟩).inter g, fun x w => (t w.2).trans (h w.1)⟩

variable (p : SupportedClock) (S : Ambient) {x : S.X} {I : Set ℝ}

lemma move_agree (e : EqOn p.clock f.clock I) (w : S.height x ∈ I) :
    (p.move S).f x = (f.move S).f x := by
  classical
  rw [move_apply, move_apply]; unfold ambientMap; split
  · rw [e w]
  rfl

lemma move_germ (e : EqOn p.clock f.clock I) (t : IsOpen I) (w : S.height x ∈ I) :
    ((p.move S).f : S.X → S.X) =ᶠ[𝓝 x] (f.move S).f := by
  filter_upwards [S.height_cont.continuousAt.eventually (t.mem_nhds w)] with y h using move_agree _
    _ S e h

end SupportedClock

end

end OAI.Geometry.Skein.Retiming
