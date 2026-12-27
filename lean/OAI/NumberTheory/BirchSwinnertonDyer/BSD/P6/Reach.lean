module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixStatic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SliceCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Interpolate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol BSD.SharedCat
namespace BSD.P6

variable {I : Type*} {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
variable {W : C}

namespace PMatrix

variable {x y z : I → RList}

/-- Multiply on the **left** by the scalar exponential `exp(-tz)`. -/
def translate (F : PMatrix (End (Formal.of W)) y x) (t : ℝ) :
    PMatrix (End (Formal.of W)) y x :=
  .of fun i r c => Formal.time W t * F i r c

variable (F : PMatrix (End (Formal.of W)) y x) (G : PMatrix (End (Formal.of W)) z y)

lemma translate_apply (t : ℝ) (i r c) :
    F.translate t i r c = Formal.time W t * F i r c := rfl

lemma translate_apply_right (t : ℝ) (i r c) :
    F.translate t i r c = F i r c * Formal.time W t :=
  Formal.time_commute ..

@[simp] lemma translate_zero : F.translate 0 = F :=
  ext fun _ _ _ => by rw [translate_apply, Formal.time_zero, one_mul]

lemma translate_translate (s t : ℝ) :
    (F.translate s).translate t = F.translate (s+t) :=
  ext fun _ _ _ => by
    rw [translate_apply, translate_apply, translate_apply, add_comm, Formal.time_add, mul_assoc]

lemma translate_reindex {J : Type*} (r : J → I) (t : ℝ) :
    (F.translate t).reindex r = (F.reindex r).translate t := rfl

variable [CostCat C]

private lemma time_tsum (t : ℝ) (f : I → End (Formal.of W)) :
    Formal.time W t * (∑' i, f i) = ∑' i, Formal.time W t * f i := by
  by_cases h : Summable f
  · exact (h.hasSum.mul_left _).tsum_eq.symm
  rw [tsum_eq_zero_of_not_summable h, show Formal.time W t * 0 = 0 by simp]
  refine (tsum_eq_zero_of_not_summable (fun h' => h ?_)).symm
  refine (h'.mul_left (Formal.time W (-t))).congr (fun _ => ?_)
  rw [← mul_assoc, ← Formal.time_add, neg_add_cancel, Formal.time_zero, one_mul]

lemma translate_mul (t : ℝ) :
    (G.translate t) * F = (G * F).translate t := by
  refine ext fun i r c => ?_
  simp only [translate_apply, mul_apply, time_tsum, mul_assoc]

lemma mul_translate (t : ℝ) :
    G * (F.translate t) = (G * F).translate t := by
  refine ext fun i r c => ?_
  simp only [translate_apply, mul_apply, time_tsum]
  exact tsum_congr fun _ => ((Formal.time_commute ..).left_comm _).symm

variable {F} {b : PBase W I}

lemma Supported.translate (h : F.Supported b) (t : ℝ) : (F.translate t).Supported b :=
  fun _ _ _ => (Formal.support _).mul_mem (Formal.time_mem_support _) (h _ _ _)

variable [CostLinear ℝ C]

lemma Decay.translate {d : PCoord y x → ℝ} {a : ℝ}
    (h : F.Decay b a d) (t : ℝ) (hd : ∀ e, 0 ≤ d e) :
    (F.translate t).Decay b (a+t) d := by
  obtain ⟨K,hK,ha,h⟩ := h
  refine ⟨|t|+K,by linarith [abs_nonneg t],by linarith [le_abs_self t],?_⟩
  have pm := PMWeight.mul (PMWeight.time (fun _ => t)) h.pm
  refine (pm.relax (fun _ => (add_comm ..).le) ?_).of_le ?_
  · intro e
    rw [add_mul]
    gcongr
    exact (le_abs_self t).trans (le_mul_of_one_le_right (abs_nonneg t) (b.one_le_roof _))
  · intro e
    have := b.rate_pos e.i
    have := hd e
    rw [zero_add, neg_div, neg_div]
    gcongr
    linarith [abs_nonneg t]

lemma Delay.translate {a : ℝ} (h : F.Delay b a) (t : ℝ) :
    (F.translate t).Delay b (min a (a+t)) :=
  (h.decay.translate t (drop_nonneg a)).weaken (min_le_right ..)
    (drop_mono (min_le_left ..))

lemma Good.translate (h : F.Good b) (t : ℝ) : (F.translate t).Good b :=
  ⟨h.source, h.target, h.supported.translate t, let ⟨_,d⟩ := h.bounded; ⟨_, d.translate t⟩⟩

end PMatrix

namespace PCat

variable [CostCat C] [CostLinear ℝ C] {b : PBase W I}

/-- Scalar phase, corresponding to `exp(-tz)`. -/
def time (X : PCat b) (t : ℝ) : X ⟶ X where
  mat := X.e.const.translate t
  supported := X.supported_const.translate t
  bounded := ⟨_, X.delay_const.translate t⟩
  mat_e := by rw [PMatrix.translate_mul, X.idem_const]
  e_mat := by rw [PMatrix.mul_translate, X.idem_const]

lemma mat_time (X : PCat b) (t : ℝ) : (X.time t).mat = X.e.const.translate t := rfl

variable {X Y : PCat b}

lemma mat_time_comp (t : ℝ) (f : X ⟶ Y) :
    (X.time t ≫ f).mat = f.mat.translate t := by
  rw [mat_comp, mat_time, PMatrix.mul_translate, f.mat_e]

lemma mat_comp_time (f : X ⟶ Y) (t : ℝ) :
    (f ≫ Y.time t).mat = f.mat.translate t := by
  rw [mat_comp, mat_time, PMatrix.translate_mul, f.e_mat]

@[reassoc]
lemma time_natural (t : ℝ) (f : X ⟶ Y) :
    X.time t ≫ f = f ≫ Y.time t := by
  apply Hom.ext
  rw [mat_time_comp, mat_comp_time]

@[simp] lemma time_zero (X : PCat b) : X.time 0 = 𝟙 X :=
  Hom.ext (PMatrix.translate_zero _)

@[reassoc]
lemma time_comp_time (X : PCat b) (s t : ℝ) : X.time s ≫ X.time t = X.time (s+t) := by
  apply Hom.ext
  rw [mat_comp_time, mat_time, mat_time, PMatrix.translate_translate]

instance (X : PCat b) (t : ℝ) : IsIso (X.time t) :=
  ⟨X.time (-t), by rw [time_comp_time, add_neg_cancel, time_zero],
    by rw [time_comp_time, neg_add_cancel, time_zero]⟩

lemma inv_time (X : PCat b) (t : ℝ) : inv (X.time t) = X.time (-t) := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [time_comp_time, add_neg_cancel, time_zero]

@[simp] lemma floor_time (X : PCat b) (t : ℝ) : (X.time t).floor = X.e := by
  refine PMatrix.ext fun i r c => ?_
  change (Formal.const (X.e i r c) ≫ Formal.time W t) 0 = _
  rw [Formal.const_comp_time, Formal.atom_apply]
  simp

lemma decay_time (X : PCat b) (t : ℝ) :
    (X.time t).mat.Decay b t PMatrix.dropF := by
  simpa only [zero_add, mat_time] using X.decay_const.translate t PMatrix.dropF_nonneg

lemma forward_time (X : PCat b) {t : ℝ} (ht : 0 ≤ t) : Forward (X.time t) :=
  (X.decay_time t).weaken ht (fun _ => le_rfl)

lemma del_time (X : PCat b) (t : ℝ) : Del (min 0 t) (X.time t) := by
  simpa only [del_def, zero_add, mat_time] using X.delay_const.translate t

/-- Meet a positive (or negative) delay via decay of the depth operation
and a scalar phase. -/
lemma del_comp_time {f : X ⟶ Y} {t : ℝ} (h : f.mat.Decay b 0 (PMatrix.drop t)) :
    Del t (f ≫ Y.time t) := by
  change (f ≫ Y.time t).mat.Decay b t _
  rw [mat_comp_time]
  simpa only [zero_add] using h.translate t (PMatrix.drop_nonneg _)

@[simp] lemma reindex_time {J : Type*} {c : PBase W J} {r : J → I}
    (hr : b.CanReindex c r) (X : PCat b) (t : ℝ) :
    (reindex hr).map (X.time t) = ((reindex hr).obj X).time t := rfl

end PCat

namespace Mirror

open P4 Slice Depth

variable [CostCat C] [CostLinear ℝ C]
variable {b : PBase W Unit} {X : PCat b}

/-- Pack the family of matrices. -/
abbrev crew (Q : ℕ → (X ⟶ X)) :
    PMatrix (End (Formal.of W)) (fun _ : ℕ => X.l ()) (fun _ => X.l ()) :=
  fun j => (Q j).mat ()

/-- The family is jointly tame with parameter `log(1+j)`, in some budget
(e.g., rate `1+j`). -/
def Cheap (Q : ℕ → (X ⟶ X)) : Prop :=
  ∃ c : PBase W ℕ, Poly (fun j : ℕ => ell j) c.u ∧ (crew Q).Good c

lemma cheap_of_reindex {c : PBase W ℕ} (hc : Poly (fun j : ℕ => ell j) c.u)
    (h : b.CanReindex c (fun _ => ()))
    {Q : ℕ → (X ⟶ X)}
    (m : (PCat.reindex h).obj X ⟶ (PCat.reindex h).obj X)
    (he : crew Q = m.mat) : Cheap Q :=
  ⟨c,hc, by rw [he]; exact m.good⟩

open P3.Stars
variable {ι : Type} {p : Aster ι Unit → Prop}

/-- Origin for the unit clock face for a leaf. -/
def start (a : Test p) (i : ι) : ℝ :=
  sInf {x | 0 < a.wind i x}

/-- Criterion for a phase operator on a short star, using shrink restrictions
to read off a sawtooth doubling rule.

Here `i` is a leaf of `a`, with positive times in an interval of
length <1. The rule implies a formal equation `Q j ^2 = Q (j+1) * scalar`
with sector-dependent scalar, once we realize in an open-port system
and apply clip detection. On a shrink where the j-th binary digit is constant,
the scalar duration is that digit (0 or 1). `stripe_detect` lets us check
the doubling identity on such shrinks. -/
def Tracks (Y : Test p → PCat b) (a : Test p) (i : ι)
    (res : ∀ z : Test p, a.Shrink z → (Y a ⟶ Y z))
    (phase : Y a ⟶ Y a) : Prop :=
  ∃ Q : ℕ → (Y a ⟶ Y a),
    Cheap Q ∧
    phase = Q 0 ≫ (Y a).time (start a i) ∧
    (∀ j, (Q j).floor = (Y a).e) ∧
    ∀ j (z : Test p) (h : a.Shrink z) (β : Bool),
      (∀ x ∈ tsupport (z.wind i), (ClockFace.unit (start a i)).digit j x = β) →
      Q j ≫ Q j ≫ res z h = Q (j+1) ≫ (Y a).time β.toNat ≫ res z h

end Mirror
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
