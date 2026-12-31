module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Secant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BoxAlg
public import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Prism.Shelf
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Block
import OAI.Probability.Langlands.Call

@[expose] public section

noncomputable section

open OAI.Probability.Langlands

/-!
# P1.D curvature: rank perturbation tail for box calls
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

open MeasureTheory.Langlands

section
variable {C : Ac.{0}} [Tensor C] [QLinear C]

variable {X Y Z : Type}

variable (C) in
def draw (x : Box.Model X) (y : Box.Model Y) :
    Matrix Y X ℚ →ₗ[ℚ] Mor (x.box.obj C) (y.box.obj C) :=
  AddMonoidHom.toRatLinearMap {
    toFun := x.mat C y
    map_add' := fun _ _ => Box.mat_add ..
    map_zero' := map_zero (Box.matHom (C := C) x.box y.box)
  }

variable (C) in
lemma draw_mul [Fintype Y] (x : Box.Model X) (y : Box.Model Y) (z : Box.Model Z)
    (F : Matrix Z Y ℚ) (G : Matrix Y X ℚ) :
    draw C x z (F * G) = draw C x y G ≫ₐ draw C y z F := by
  change Box.mat .. = Box.mat .. ≫ₐ Box.mat ..
  rw [← Box.mat_mul]
  congr 1
  ext i j
  exact (Equiv.sum_comp y.index (fun a => F (z.index i) a * G a (x.index j))).symm

private lemma factor {X : Type} [Fintype X] (f : Matrix X X ℚ) :
    ∃ F : Matrix X (Fin f.rank) ℚ, ∃ G : Matrix (Fin f.rank) X ℚ, F * G = f := by
  classical
  let L := f.mulVecLin
  let e : L.range ≃ₗ[ℚ] Fin f.rank → ℚ := (Module.finBasis ℚ L.range).equivFun
  let F := L.range.subtype ∘ₗ e.symm.toLinearMap
  let G := e.toLinearMap ∘ₗ L.rangeRestrict
  refine ⟨F.toMatrix', G.toMatrix', ?_⟩
  have h : F ∘ₗ G = Matrix.toLin' f := by
    refine LinearMap.ext fun i => ?_
    change (e.symm (e _)).val = _
    rw [e.symm_apply_apply]; rfl
  rw [← LinearMap.toMatrix'_comp, h]
  exact LinearMap.toMatrix'.apply_symm_apply _

lemma through [Fintype X] (x : Box.Model X) (k : Kit C) (f : Matrix X X ℚ) :
    Through k (draw C x x f) f.rank := by
  obtain ⟨F,G,h⟩ := factor f
  let y := Box.model (Fin f.rank)
  have he := through_middle k (draw C x y G) (draw C y x F)
  rwa [← draw_mul,h,k.rank_box, Nat.card_congr y.index, Nat.card_fin] at he

end

open _root_.MeasureTheory ProbabilityTheory
open scoped NNReal

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H] {w : World I C H}

lemma tail {A : Rack I C H} {f z} (hf : w.Safe A A f) (hz : w.Safe A A z)
    {v : ℝ≥0} (he : w.b.call A A f = callPayoff (gaussianReal 0 v))
    {x u : ℝ} (hz' : w.b.call A A z x = 0)
    (rank : ∀ᶠ i in w.t.fl, Through w.k (f i + -z i) (exp (A.energy i) * u)) :
    (gaussianReal 0 v).real (Set.Ioi x) ≤ u := by
  have hr : Tendsto (fun i => exp (A.energy i) * u * exp (-A.energy i)) w.t.fl (𝓝 u) := by
    refine tendsto_const_nhds.congr (fun i => ?_)
    rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hs := hf.add hz.neg
  apply le_of_tendsto (tendsto_real_Ioi_right _ x)
  filter_upwards [self_mem_nhdsWithin] with y h
  change x < y at h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  apply le_trans _ (w.secant_rank hs rank hr h.le)
  have hb : CallSecants (gaussianReal 0 v) (w.b.call A A f) := by
    rw [he]
    exact callSecants_callPayoff ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)
  have h₁ := w.law.add hs hz x
  rw [neg_add_cancel_right,hz',add_zero] at h₁
  have h₂ := w.law.add hf hz.neg y
  rw [w.law.neg hz] at h₂
  linarith only [h₁,h₂,(hb h).2,w.law.anti hz h.le,hz']

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Battery energy and extraction rates; tape calls.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Prism

variable {I H : Type}

section

lemma box_log (a : Letter) (m : ℕ) (x : Box.Model (Fin m → a.sym)) :
    exp (m * a.size) = Nat.card x.box.Ix := by
  rw [Nat.card_congr x.index, Nat.card_fun, Nat.card_fin, Nat.cast_pow, a.size_eq,
    exp_nat_mul, exp_log (by exact_mod_cast Nat.card_pos)]

variable (t : Timer I) (a : Letter) (b : ℕ)

abbrev span (i : I) := t.n i ^ 2 - b * t.n i

abbrev idle (i : I) := Fin (span t b i) → a.sym

abbrev buffer (i : I) := Box.model (idle t a b i)

abbrev main : Block I :=
  ⟨fun i => (battery t a i).box, spend t a⟩

abbrev middle : Block I :=
  ⟨fun i => (buffer t a b i).box, fun i => span t b i * a.size⟩

lemma main_valid : (main t a).Valid t := by
  refine ⟨(size_exp t _).congr (.of_forall fun i => box_log a _ (battery t a i)),
    a.size, .of_forall fun i => ?_⟩
  change ((t.n i ^ 2 : ℕ) : ℝ) * a.size ≤ _
  rw [Nat.cast_pow,mul_comm]

lemma middle_valid : (middle t a b).Valid t := by
  refine ⟨(size_exp t _).congr (.of_forall fun i => box_log a _ (buffer t a b i)),
    |a.size|, .of_forall fun i => ?_⟩
  change (span t b i : ℝ) * a.size ≤ _
  rw [mul_comm]
  apply mul_le_mul (le_abs_self _) _ (Nat.cast_nonneg _) (abs_nonneg _)
  simp only [span, Timer.N]
  exact_mod_cast Nat.sub_le _ _

lemma step :
    Rate t ((main t a).energy - (middle t a b).energy) (b * a.size) := by
  apply (rate_linear ..).congr
  filter_upwards [t.top.eventually (eventually_ge_atTop b)] with i hi
  have h : b * t.n i ≤ t.n i ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hi
  change _ = spend t a i - (span t b i : ℝ) * a.size
  simp only [spend,span,Nat.cast_sub h,Nat.cast_mul, Timer.N]
  ring

lemma spend_duration : t.duration (spend t a) = a.size := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun i => ?_)
  rw [spend, Nat.cast_pow,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ (t.N_pos i).ne')]

lemma main_mass {C : Ac.{0}} [Tensor C] (k : Kit C) (x : H) :
    ((main t a).rack x).mass t k = 1 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun i => ?_)
  change 1 = k.rank ((battery t a i).box.obj C) * exp (-spend t a i)
  rw [k.rank_box, ← box_log, ← exp_add, spend, add_neg_cancel, exp_zero]

end

section
variable {C : Ac.{0}} [Tensor C] (t : Timer I) (k : Kit C)
variable (s : Shape) (d : s.pos → Letter) (x : s.pos → H)

lemma shelf_valid : (shelf t s d x).Valid t k := by
  induction s with
  | one => trivial
  | leaf => exact main_valid t (d ())
  | pair _ _ l r =>
    exact ⟨l _ _,r _ _⟩

lemma shelf_rank (i) :
    exp ((shelf (V := C) t s d x).energy i) = k.rank ((shelf t s d x).obj i) := by
  induction s with
  | one =>
    change exp 0 = k.rank (tUnit C)
    rw [exp_zero,k.rank_unit]
  | leaf =>
    change _ = k.rank ((battery t (d ()) i).box.obj C)
    rw [k.rank_box, ← box_log]
  | pair p q l r =>
    let A : Rack I C H := shelf t p (d ∘ Sum.inl) (x ∘ Sum.inl)
    let B : Rack I C H := shelf t q (d ∘ Sum.inr) (x ∘ Sum.inr)
    change exp (A.energy i + B.energy i) = k.rank (A.obj i ⊗ₒ B.obj i)
    rw [exp_add,k.rank_tensor]
    exact congrArg₂ _ (l _ _) (r _ _)

end

section
variable (C : Ac.{0}) [Tensor C] [QLinear C]
variable {A B : C} (e : A = B)

def scatter : Mor A A →ₗ[ℚ] Mor B B where
  toFun := relocate C e
  map_add' := by cases e; intros; rfl
  map_smul' := by cases e; intros; rfl

variable (k : Kit C) {f : Mor A A}

lemma scatter_free (h : k.Free f) : k.Free (scatter C e f) := by cases e; exact h

lemma scatter_through {u} (h : Through k f u) : Through k (scatter C e f) u := by cases e; exact h

end

variable {ι : Type} {s : Shape}

section
variable (C : Ac.{0}) [Tensor C] [QLinear C] (t : Timer I)
variable (e : s.pos ≃ ι) (d : ι → Letter) (x : ι → H)

abbrev stage {V : Type} : Rack I V H := shelf t s (d ∘ e) (x ∘ e)

abbrev theater (i) := (roll t s (d ∘ e) i).reindex (post t e d i)

abbrev film (d : ι → Letter) (i) := Matrix (tape t d i) (tape t d i) ℚ

def play (i) :
    film t d i →ₗ[ℚ] Mor ((stage (V := C) t e d x).obj i) ((stage t e d x).obj i) where
  toFun := fun f => scatter C (roll_obj ..) (draw C (theater t e d i) (theater t e d i) f)
  map_add' := by intros; rw [map_add,map_add]
  map_smul' := by intros; rw [map_smul,map_smul]; rfl

lemma play_eq (i) (f : film t d i) :
    play C t e d x i f = showOn t e d x C i f := rfl
end

open ProbabilityTheory
open scoped NNReal

variable {C : Ac.{0}} [Tensor C] [QLinear C] [Zero H]
variable (w : World I C H) (e : s.pos ≃ ι) (d : ι → Letter) (x : ι → H)

abbrev showAll (z : ∀ i, film w.t d i) :=
  fun i => play C w.t e d x i (z i)

abbrev signal (z : ∀ i, film w.t d i) :=
  w.b.call (stage w.t e d x) (stage w.t e d x) (showAll w e d x z)

abbrev small (z : ∀ i, film w.t d i) (c : ℝ) :=
  signal w e d x z c = 0

lemma showSafe (z) :
    w.Safe (stage w.t e d x) (stage w.t e d x) (showAll w e d x z) := by
  refine ⟨shelf_valid ..,shelf_valid .., rfl,.of_free (.of_forall fun i => ?_)⟩
  exact scatter_free C (roll_obj ..) w.k (w.k.free_mat ..)

variable {w e d x}

lemma small_mono {z c a} (h : small w e d x z c) (le : c ≤ a) :
    small w e d x z a :=
  le_antisymm ((w.law.anti (showSafe ..) le).trans h.le) (w.law.nonneg (showSafe ..) _)

lemma small_add {z y c} (h : small w e d x z c) (g : small w e d x y c) :
    small w e d x (z+y) c := by
  refine le_antisymm ?_ (w.law.nonneg (showSafe ..) _)
  unfold signal
  rw [show showAll w e d x (z+y) = showAll w e d x z + showAll w e d x y from
    funext fun _ => map_add _ _ _]
  exact (w.law.add (showSafe ..) (showSafe ..) c).trans (add_nonpos h.le g.le)

lemma small_zero (c : ℝ) : small w e d x 0 c := by
  have h := showSafe w e d x 0
  unfold small signal
  rw [show showAll w e d x 0 = 0 from funext fun _ => map_zero _] at *
  exact w.law.zero h c

lemma tail_small {y} {v : ℝ≥0} (he : signal w e d x y = callPayoff (gaussianReal 0 v))
    [Finite ι] {z c u} (h : small w e d x z c)
    (rank : ∀ᶠ i in w.t.fl, letI := Fintype.ofFinite (tape w.t d i)
                            ((y i - z i).rank : ℝ) ≤ Fintype.card (tape w.t d i) * u) :
    (gaussianReal 0 v).real (Set.Ioi c) ≤ u := by
  refine tail (showSafe ..) (showSafe ..) he h ?_
  filter_upwards [rank] with i hi
  let := Fintype.ofFinite (tape w.t d i)
  rw [show showAll w e d x y i + -showAll w e d x z i =
    play C w.t e d x i (y i - z i) from by rw [map_sub, sub_eq_add_neg]]
  refine (scatter_through C (roll_obj ..) _ (through (theater w.t e d i) w.k _)).mono ?_
  have ho : (theater w.t e d i).box.obj C = (stage w.t e d x).obj i := roll_obj ..
  have hr : exp ((stage (V := C) w.t e d x).energy i) = w.k.rank ((stage w.t e d x).obj i) :=
    shelf_rank ..
  rwa [hr, ← ho, w.k.rank_box, Nat.card_congr (theater w.t e d i).index, Nat.card_eq_fintype_card]

end Prism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
