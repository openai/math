module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check.Check
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scale

/-!
# Preparation for matrix localization

`Setpiece`: a system of matrix probes. Bounds at rate 2 to accommodate
rate ≤1 in MS conventions (subexponential factor). Later, derive from
scalar probes with a beam.
`Ready`, `Available`: propagation and bounds needed at the finite scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check

open Masks Interp Interp.Propagation BSD.Common Filter
open CategoryTheory
open scoped BSD.Common.Analytic

/-! ## Toolbox -/

/-- Scale cost at rate t -/
def e (k : ℕ) (t : ℝ) := Real.exp (k*t)

section
variable {k : ℕ} {s t : ℝ}

lemma e_pos : 0 < e k s := Real.exp_pos _
lemma e_mono (h : s ≤ t) : e k s ≤ e k t :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))
lemma e_mul : e k s * e k t = e k (s+t) := by simp [e, mul_add, Real.exp_add]
lemma e_zero : e k 0 = 1 := by simp [e]
lemma e_one (hk : 1 ≤ k) : 2 ≤ e k 1 :=
  (Real.add_one_le_exp _).trans' (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
lemma e_neg : e k (-s) * e k s = 1 := by rw [e_mul, neg_add_cancel, e_zero]
lemma e_add (hk : 1 ≤ k) (s : ℝ) : e k s + e k s ≤ e k (s+1) := by
  rw [← e_mul, ← mul_two]
  exact mul_le_mul_of_nonneg_left (e_one hk) e_pos.le

lemma e_pi {A : Type} [Fintype A] {x : A → ℂ} (h : ∀ i, ‖x i‖ ≤ e k s) :
    ‖x‖ ≤ e k s := (pi_norm_le_iff_of_nonneg e_pos.le).mpr h

end

section
variable {I A : Type}

/-- Column j of a tensor. -/
def col (j : A) : (I × A → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun x i := x (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cols (A : Type) (V : Submodule ℂ (I → ℂ)) : Submodule ℂ (I × A → ℂ) :=
  ⨅ j : A, V.comap (col j)

lemma col_mem {V : Submodule ℂ (I → ℂ)} {x} (h : x ∈ cols A V) (j : A) : col j x ∈ V :=
  (Submodule.mem_iInf _).mp h j

variable [Fintype I] [Fintype A]

lemma norm_col (j : A) (x : I × A → ℂ) : ‖col j x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (i, j)

lemma cols_dim {V : Submodule ℂ (I → ℂ)} {q : ℝ} (h : DimGE V q) :
    DimGE (cols A V) q := by
  rw [dimGE_loss] at h ⊢
  refine (loss_iInf _).trans ((Finset.sum_le_sum (fun _ _ => (loss_comap ..).trans h)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (by ring)

lemma dim_meet {V W : Submodule ℂ (I → ℂ)} {q q' r : ℝ} (h : DimGE V q) (h' : DimGE W q')
    (le : r ≤ q+q'-1) : DimGE (V ⊓ W) r := by
  rw [dimGE_loss] at h h' ⊢
  refine (loss_inf V W).trans ((add_le_add h h').trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [le]) (by positivity)

end

/-- Vector of readings at a point. -/
def views {T : Tower} {S V : DivTable T} {n : ℕ+} {w : ℚ} {k : ℕ} {A : Type}
    (R : Reading S V) (a : V.Index n) (z : ℂ) :
    (S.Col n w k × A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  LinearMap.pi fun j => (LinearMap.proj z).comp ((R.view a).comp (col j))

section
variable {T : Tower} {V : DivTable T} {C : Scene T} (N : C.Mark V)
lemma disk_sub : N.disk ⊆ Metric.ball 0 N.r :=
  Metric.closedBall_subset_ball (half_lt_self N.pos)
lemma in_explore {z : ℂ} {r : ℝ} (hz : z ∈ N.disk) (a : V.I) (hr : 0 ≤ r) :
    N.d a z ∈ C.explore r :=
  C.core_mem (N.core a (disk_sub N hz)) hr
end

namespace Param.Valid
variable {p : Param} {K : ℝ}

lemma cost₁ (h : p.Valid K) (hK : 1 ≤ K) :
    K*p.r^2*p.w ≤ 1 := by
  refine h.cost.trans' ?_
  have hw : (0:ℝ) < p.w := by exact_mod_cast h.w
  have hk := one_pos.trans_le hK
  gcongr
  exact le_mul_of_one_le_left hk.le (by linarith only [h.q])

lemma cost₀ (h : p.Valid K) (hK : 1 ≤ K) : K*p.w ≤ 1 :=
  (h.cost₁ hK).trans' (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ h.r)) (by exact_mod_cast h.w.le))

end Param.Valid

/-! ## Matrix probes -/

variable {T : Tower} {S : DivTable T} {ι : Type} {U : ι → DivTable T} {Y : Sch ℚ}
  {u : T.O ⟶ Y.bc (algebraMap ℚ (AlgebraicClosure ℚ))}
  (p : Param) (P : Package S U u) (σ : Emb) {n : ℕ+}
  (keep : Set (S.Index n)) (k : ℕ)

local notation "Scol" => S.Col n p.w k
local notation "C" => Backdrop.scene (P.back σ)
local notation "S₀" => Backdrop.source (P.back σ)
local notation "R₀" => P.src σ
local notation "L₀" => P.K * p.J^2

lemma radius_nonneg : 0 ≤ P.K * p.J^2 := by
  have := one_pos.trans_le P.ge
  positivity

/-- Which matrices are admissible on which probes, with overlap. -/
structure Setpiece (A B : Type) [Fintype A] [Fintype B] where
  allowed : ((C).D → (T.X n).pt σ) → ((C).D → (A → ℂ) →ₗ[ℂ] (B → ℂ)) → Prop
  lift {g M} : allowed g M → (P.access σ).Lift g
  hol {g M} : allowed g M → ∀ v j {d s}, IsPlot (C).π d s →
    ∀ z ∈ s, d z ∈ (C).explore L₀ → AnalyticAt ℂ (fun w => M (d w) v j) z
  upper {g M} : allowed g M → ∀ x ∈ (C).explore L₀, ∀ v, ‖M x v‖ ≤ e k 2 * ‖v‖
  lower {g M} : allowed g M → ∀ x ∈ (C).explore L₀, ∀ v, ‖v‖ ≤ e k 2 * ‖M x v‖
  sources (a : S.Index n) : ∃ g M, allowed g M ∧ (S₀).Touches g a
  align {g g' M M'} : allowed g M → allowed g' M' →
    ∀ (l : (C).Word), l.length ≤ L₀ → ∀ a, (S₀).Touches (g ∘ (C).act l) a → (S₀).Touches g' a →
      a ∈ keep → Set.EqOn (M ∘ (C).act l) M' ((C).explore L₀)

/-! ## Supplies at a scale -/

variable (n)

def Fits {V : DivTable T} (N : (C).Mark V) (R : Reading S V) : Prop :=
  ∀ {z y : Scol → ℂ} {g : (C).D → (T.X n).pt σ} {f D},
    (FitDisk S₀ R₀ z y g f D ∧ ∀ i, FitDisk ((P.back σ).dest i) (P.dst σ i) z y g f D) →
    FitDisk N R z y g f D

/-- Resources at a desired target table. -/
structure Available {V : DivTable T} (N : (C).Mark V) (R : Reading S V) : Prop where
  an (a : V.Index n) (x : Scol → ℂ) : AnalyticOnNhd ℂ (R.view a x) N.disk
  bound (a : V.Index n) (x : Scol → ℂ) :
    ∀ z ∈ N.disk, ‖R.view a x z‖ ≤ e k 1 * ‖x‖
  shown : Fits p P σ n k N R

/-- Resources at the scale, including peak spaces with their gluing. -/
structure Ready where
  valid : p.Valid P.K
  hk : 1 ≤ k
  source : Available p P σ n k S₀ R₀
  recover (x : Scol → ℂ) {H : ℝ} : 0 ≤ H →
    (∀ a, ∀ z ∈ (S₀).disk, ‖(R₀).view a x z‖ ≤ H) → ‖x‖ ≤ e k 1 * H
  peaks : Set (S.Index n) → Submodule ℂ (Scol → ℂ)
  dim_peaks {keep : Set (S.Index n)} : 1-p.η ≤ mass keep → DimGE (peaks keep) (1-2*p.η)
  twist {keep : Set (S.Index n)} (c : S.Index n → (C).D → ℂ) : (∀ a ∈ keep, (C).Bobbin L₀ (k*2) (c a)) →
    ∃ Y : (Scol → ℂ) →ₗ[ℂ] (Scol → ℂ),
      ∀ x ∈ peaks keep, ‖x‖ ≤ 1 → ∀ g, (P.access σ).Lift g → ∀ f,
        (C).Bobbin L₀ (k*2) f → Align S₀ L₀ keep c g f →
        ∀ {V : DivTable T} {N : (C).Mark V} {R}, Available p P σ n k N R →
          FitDisk N R x (Y x) g f (k*(-60*p.L))

private lemma available_aux (hp : p.Valid P.K)
    {V : DivTable T} {N : (C).Mark V} {R : Reading S V}
    (price : Price N R P.K)
    (avail : ∀ k, Fits p P σ n k N R) :
    ∀ᶠ m : ℕ in atTop, Available p P σ n m.factorial N R := by
  filter_upwards [price.bound n hp.w] with m b
  refine ⟨price.an, fun a x z hz => (b a x z hz).trans ?_, avail _⟩
  exact mul_le_mul_of_nonneg_right (e_mono (hp.cost₀ P.ge)) (norm_nonneg _)

lemma available_dst (hp : p.Valid P.K) (i : ι) :
    ∀ᶠ m : ℕ in atTop, Available p P σ n m.factorial ((P.back σ).dest i) (P.dst σ i) :=
  available_aux p P σ n hp (P.price σ i) (by intro _ _ _ _ _ _ h; exact h.2 i)

/-- Can spend less than full depth slack on peaks, provided gain suffices. -/
def Margin (p : Param) (ξ : ℝ) : Prop :=
  0 < ξ ∧ ξ ≤ p.η ∧ 100*p.L ≤ p.J*ξ*p.w

lemma ready (hp : p.Valid P.K) {ξ} (h : Margin p ξ) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Ready p P σ n m.factorial) := by
  obtain ⟨pos, le, gain⟩ := h
  filter_upwards [available_aux p P σ n hp (P.price_src σ) (by intro _ _ _ _ _ _ h; exact h.1),
    P.recovers σ n hp.w, P.spins σ n hp.w hp.probe pos (le.trans hp.η1)] with m av recov thread
  obtain ⟨B, bed⟩ := thread
  refine ⟨⟨hp, Nat.factorial_pos _, av, fun x _ hH h => (recov x hH h).trans
    (mul_le_mul_of_nonneg_right (e_mono (hp.cost₀ P.ge)) hH),
    fun keep => ⨆ a ∈ keep, B a, fun {keep} h =>
      (bed keep).1.trans' (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_⟩⟩
  intro keep c hc
  obtain ⟨Y, -, out⟩ := (bed keep).2 (by positivity) c hc
  refine ⟨Y, fun x hx hn g hg f hf ha V N R t a touch z hz =>
    (t.shown (out x hx hn g hg f hf ha) a touch z hz).trans ?_⟩
  rw [← mul_add]
  exact e_mono (by linarith only [hp.cost₀ P.ge, gain, hp.L])

variable {p P σ n keep k}
  {A B : Type} [Fintype A] [Fintype B]

namespace Ready
variable (r : Ready p P σ n k)

include r in
lemma recover_views (x : Scol × A → ℂ) {t : ℝ}
    (h : ∀ a, ∀ z ∈ (S₀).disk, ‖views R₀ a z x‖ ≤ e k t) :
    ‖x‖ ≤ e k (1+t) := by
  apply e_pi
  rintro ⟨j, i⟩
  rw [← e_mul]
  exact (norm_le_pi_norm (col i x) j).trans (r.recover _ e_pos.le fun a z hz =>
    (norm_le_pi_norm _ i).trans (h a z hz))

end Ready

lemma Available.views_le {V : DivTable T} {N : (C).Mark V} {R : Reading S V}
    (h : Available p P σ n k N R)
    {x : Scol × A → ℂ} {t : ℝ} (hx : ‖x‖ ≤ e k t) (a : V.Index n) (z : ℂ) (hz : z ∈ N.disk) :
    ‖views R a z x‖ ≤ e k (1+t) :=
  e_pi fun i => (h.bound a (col i x) z hz).trans
    ((mul_le_mul_of_nonneg_left ((norm_col i x).trans hx) e_pos.le).trans e_mul.le)

/-! ## Desired conclusion -/

/-- The MS holomorphic matrix estimate in probe format. -/
def Setpiece.Localized (s : Setpiece p P σ keep k A B) : Prop :=
  ∃ W : Submodule ℂ (Scol × B → ℂ),
    DimGE W ((Fintype.card A : ℝ)/Fintype.card B - 2*p.η) ∧
    ∀ y ∈ W, ‖y‖ ≤ 1 →
      ∀ {V : DivTable T} {N : (C).Mark V} {R : Reading S V},
        Available p P σ n k N R →
      ∀ a : V.Index n, ∀ g M, s.allowed g M → N.Touches g a →
        ∃ h : ℂ → A → ℂ,
          (∀ i, AnalyticOnNhd ℂ (fun z => h z i) N.disk) ∧
          (∀ z ∈ N.disk, ‖h z‖ ≤ e k 7) ∧
          ∀ z ∈ N.disk, ‖views R a z y - M (N.d a.base z) (h z)‖ ≤ e k (-40*p.L)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Slide.Check
