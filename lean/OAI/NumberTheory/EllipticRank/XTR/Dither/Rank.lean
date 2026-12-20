module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Corner

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

section
variable {I J : NSA.Obj.{0}}
-- See also the seed's OAI.NumberTheory.RankCircuits/MW/Average.
scoped instance [h : Nonempty J] : Nonempty (I ⟶ᵢ J) := by standardize with h; infer_instance
scoped instance [h : Nonempty I] [g : Nonempty J] : Nonempty (I ×ᵢ J) := by
  standardize with h g; infer_instance

@[internal] def fresh (x : I ⟶ᵢ J) (i : I) (y : J) : I ⟶ᵢ J :=
  ★(fun j => if j = i then y else x j)

theorem fresh_hit (x : I ⟶ᵢ J) (i : I) (y : J) : fresh x i y i = y := by standardize; simp

variable [HFinite I] [HFinite J] [Testable J] [Nonempty J] [Testable (I ⟶ᵢ J)]

theorem ravg_fresh (i : I) (f : (I ⟶ᵢ J) → G.R) (l : Legal f) :
    ravg f = ravg fun x => ravg fun y => f (fresh x i y) := by
  let swap (z : (I ⟶ᵢ J) ×ᵢ J) := ipair (fresh (ifst z) i (isnd z)) ((ifst z) i)
  have e : Function.Involutive swap := by
    intro z
    unfold swap
    standardize
    ext j <;> simp
    split_ifs with h <;> simp_all
  have r := ravg_reindex swap (by unfold swap; legal) e.bijective
    (f := fun z => f (ifst z)) (by legal)
  unfold swap at r
  rw [ravg_prod (I := I ⟶ᵢ J) (J := J) (by legal),ravg_prod (I := I ⟶ᵢ J) (J := J) (by legal)] at r
  simpa using r.symm

theorem ravg_coord (i : I) (f : J → G.R) (l : Legal f) :
    ravg (fun x : I ⟶ᵢ J => f (x i)) = ravg f := by
  rw [ravg_fresh i _ (by legal)]
  simp [fresh_hit]

end

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]

/-- Approximate half-density semistability, with mass condition. -/
structure Stable (T : Ω → V.Sub) (ε : G.R) : Prop where
  leg : Legal T
  mass : V.dim / 2 - ε ≤ ravg (fun x => (T x).dim)
  test (Z : V.Sub) : ravg (fun x => (T x ⊓ Z).dim) ≤ Z.dim / 2 + ε

namespace Stable
variable {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε)
include s

omit [Testable Ω] in
theorem upper : ravg (fun x => (T x).dim) ≤ V.dim / 2 + ε := by simpa using s.test ⊤

omit [Testable Ω] in
theorem nonneg : 0 ≤ ε := by trop only [s.mass, s.upper]

theorem sup (Z : V.Sub) :
    V.dim / 2 - 2*ε + Z.dim/2 ≤ ravg (fun x => (T x ⊔ Z).dim) := by
  have lT : Legal T := s.leg
  have e :
      ravg (fun x => (T x ⊓ Z).dim) + ravg (fun x => (T x ⊔ Z).dim) =
      ravg (fun x => (T x).dim) + Z.dim := by
    focus_sum
    exact fun x => Sub.dim_inf_add_sup ..
  trop only [e,s.mass,s.test Z]

end Stable

abbrev Tilt.Hand (t : Tilt G) (Ω : NSA.Obj.{0}) := t.Col ⟶ᵢ Ω

/-- Expected image rank for the first i rows and j columns. -/
def probe (T : Ω → V.Sub) (A : t.Mat) (i j : ℕˢ) :=
  ravg (fun x : t.Hand Ω => through (fan A (fun k => T (x k)) j) i)

variable [Testable (t.Hand Ω)]
omit [Testable Ω] in
@[legal] theorem legal_probe : Legal (probe (V := V) (Ω := Ω) (t := t)) := by unfold probe; legal

namespace Stable
variable {T : Ω → V.Sub} {ε : G.R} (s : Stable T ε)
include s

/-- Average the corner inequality, using semistability
to estimate dimension after adjoining the new column cut
to the old row kernel. -/
theorem shift (A : t.Mat) (i : t.Row) (j : t.Col) :
    V.dim/2 - 2*ε + (probe T A (hval i+1) (hval j) - probe T A (hval i) (hval j))/2 ≤
      (probe T A (hval i+1) (hval j+1) - probe T A (hval i) (hval j+1)) +
      (probe T (toggle i j A) (hval i+1) (hval j+1) - probe T A (hval i+1) (hval j)) := by
  have lT : Legal T := s.leg
  let Z (x : t.Hand Ω) := line (fan A (fun k => T (x k)) (hval j)) i
  have lZ : Legal Z := by unfold Z; legal
  unfold probe
  refine le_trans (b := ravg (fun x : t.Hand Ω => (T (x j) ⊔ Z x).dim)) ?_ ?_
  · have z (x y) : Z (fresh x j y) = Z x := by
      unfold Z
      congr 1
      apply fan_early
      intro k hk
      congr 1
      have h : k ≠ j := by rintro rfl; exact lt_irrefl _ hk
      standardize with h; simp [h]
    conv_rhs => rw [ravg_fresh j _ (by legal)]
    simp_rw [z,fresh_hit]
    focus_sum
    intro x
    rw [jump]
    exact s.sup (Z x)
  · focus_sum
    intro x
    exact corner A (T := fun k => T (x k)) (by legal) i j

end Stable

theorem exists_hval {n i : ℕˢ} (h : i < n) : ∃ j : HFin n, hval j = i := by
  standardize with h; exact ⟨⟨i,h⟩,rfl⟩

variable [Testable t.Mat]

theorem Stable.rank {T : Ω → V.Sub} {ε} (s : Stable T ε) :
    t.M * (V.dim - 2*(2*ε)) - 4*t.B*V.dim ≤ ravg (fun A : t.Mat =>
      ravg (fun x : t.Hand Ω => ((fold V A).image (Sub.pi fun k => T (x k))).dim)) := by
  have lT : Legal T := s.leg
  refine le_trans (cone t (fun i j => ravg (fun A : t.Mat => probe T A i j))
    (by legal) _ _ (by trop only [s.nonneg]) ?_ ?_ ?_ ?_) ?_
  · intro i j
    unfold probe
    focus_sum; intro A; focus_sum; intro
    exact Sub.leak_nonneg ..
  · intro j
    unfold probe
    focus_sum; intro A; focus_sum; intro x
    exact Sub.leak_mono_left (fan_cap A (T := fun k => T (x k)) (by legal) j) _
  · intro i hi j
    obtain ⟨i,rfl⟩ := exists_hval hi
    unfold probe
    constructor
    · focus_sum; intro A; focus_sum; intro x
      rw [jump]
      exact Sub.dim_nonneg _
    · focus_sum; intro A; focus_sum; intro x
      rw [jump]
      exact Sub.dim_le _
  · intro i hi j hj
    obtain ⟨i,rfl⟩ := exists_hval hi
    obtain ⟨j,rfl⟩ := exists_hval hj
    conv_rhs =>
      rhs; lhs
      rw [← ravg_reindex (toggle i j) (by legal) (toggle_bij i j) (by legal)]
    focus_sum
    intro A
    exact s.shift A i j
  · unfold probe
    focus_sum; intro A; focus_sum; intro x
    rw [final_rank, fan_last A (by legal)]

theorem Tilt.dim_goal (t : Tilt G) (V : C.Obj) : (t.Goal V).dim = t.M * V.dim := by
  rw [Tilt.Goal, HX.Obj.dim_pi (fun _ : t.Row => V), Scale.sum_const,hcard_hFin]; rfl

theorem Tilt.count (t : Tilt G) : G.res (hcard t.Col) = 2*t.M := by
  unfold Tilt.Col Tilt.M
  rw [hcard_hFin]
  xrtrop +cash only [t.mod_m]

variable {W : C.Obj}

/-- Kernel + cokernel loss on input U. -/
def cost (f : V ⟶ₕ W) (U : V.Sub) :=
  (U.dim - (f.image U).dim) + (W.dim - (f.image U).dim)

@[legal] theorem legal_cost : Legal (@cost G κ C) := by unfold cost; legal
theorem cost_nonneg (f : V ⟶ₕ W) (U : V.Sub) : 0 ≤ cost f U :=
  add_nonneg (sub_nonneg.mpr (f.dim_image_le U)) (sub_nonneg.mpr (Sub.dim_le _))

omit [Testable t.Mat] in
theorem input_dim (T : Ω → V.Sub) (lT : Legal T) :
    ravg (fun x : t.Hand Ω => (Sub.pi fun k => T (x k)).dim)
      = 2*t.M * ravg (fun x => (T x).dim) := by
  simp_rw [fun x : t.Hand Ω => Sub.dim_pi (fun k => T (x k))]
  rw [← t.count, ← Scale.sum_const]
  focus_sum +swap [Scale.sum (I := t.Col)]
  intro i
  exact ravg_coord i (fun x => (T x).dim) (by legal)

theorem Stable.cost_bound {T : Ω → V.Sub} {ε} (s : Stable T ε) :
    ravg (fun A : t.Mat => ravg (fun x : t.Hand Ω =>
      cost (fold V A) (Sub.pi fun k => T (x k)))) ≤ 8*t.B*V.dim + 10*t.M*ε := by
  have lT : Legal T := s.leg
  unfold cost
  simp (disch := licit) only [ravg_add,ravg_sub,ravg_const,Tilt.dim_goal]
  rw [input_dim T lT]
  linarith only [s.rank (t := t),mul_le_mul_of_nonneg_left s.upper t.M_pos.le]

end OAI.NumberTheory.RankCircuits.XTR.Dither
