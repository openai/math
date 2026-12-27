module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Aim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Actions
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Decays.Decays
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Secondary diagonal rescaling
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open Real

/-- Sublinear cost of undoing fourth-root damping. -/
structure Dust (L : RList) where
  fee : L → ℝ
  nonneg (j) : 0 ≤ fee j
  upper (j) : fee j ≤ 2 * sqrt (L.r j) + 2

namespace Dust

variable {X Y : RList} (D : Dust Y)

/-- Enough damping to gain fourth-root decay. -/
def Thick : Prop := ∀ j, sqrt (Y.r j) ≤ D.fee j

def rise (X : RList) : Dust (Y * X) where
  fee j := D.fee j.1
  nonneg j := D.nonneg j.1
  upper j := (D.upper j.1).trans (by rw [RList.r_mul]; gcongr; exact le_max_left ..)


lemma feeScale {g g' : Y → X → ℝ} (v : Y → X → ℝ) {f : RMat W X Y} {a : ℝ}
    (hf : f.Decay a g) (hg : ∀ i j, 0 ≤ g' i j)
    (h : ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧
      ∃ M, ∀ i j, v i j + -c * g i j ≤ -d * g' i j + M) :
    RMat.Decay a g' (fun i j ↦ exp (v i j) • f i j : RMat W X Y) := by
  obtain ⟨b,c,_,cp,hc⟩ := Decays.pm hf
  obtain ⟨d,dp,M,hM⟩ := h c cp
  refine Decays.of_pm (b := b) (fun _ => hg _ _) dp ?_
  exact (hc.smul (v := fun ij => v ij.1 ij.2)
    (by simp)).of_le_add (Poly.const _ M) fun _ => hM _ _

def weight : RM W Y Y where
  mat i j := exp (-D.fee i) • (1 : RM W Y Y) i j
  regular := feeScale (fun i _ => -D.fee i) ((1 : RM W Y Y).regular) RMat.band_nonneg fun c cp =>
    ⟨c, cp, 0, fun i _ => by linarith [D.nonneg i]⟩

lemma apply (i j : Y) [Decidable (i = j)] :
    D.weight (W := W) i j = if i = j then exp (-D.fee i) • 1 else 0 := by
  simp [weight, RM.one_apply, smul_ite]

lemma post (f : RM W X Y) (i j) :
    (D.weight (W := W) * f) i j = exp (-D.fee i) • f i j := by
  classical
  simp [RM.mul_apply, apply, ite_mul]

lemma pre (f : RM W Y X) (i j) :
    (f * D.weight (W := W)) i j = exp (-D.fee j) • f i j := by
  classical
  simp [RM.mul_apply, apply, mul_ite]

lemma rise_weight (X : RList) :
    (D.rise X).weight (W := W) = D.weight.L X := by
  classical
  refine RM.ext ?_
  rintro ⟨a,b⟩ ⟨x,y⟩
  have eq : ((a,b) : (Y*X : RList)) = (x,y) ↔ a = x ∧ b = y := Prod.mk.injEq .. |>.to_iff
  simp only [RM.L_apply, apply, rise, eq]
  split_ifs <;> simp_all


private lemma fourth_le (i : Y) (j : X) :
    RM.fourth X Y i j ≤ 2 * sqrt (Y.r i) + RMat.band X Y i j := by
  unfold RM.fourth RMat.band
  rcases le_or_gt (X.r j) (Y.r i) with h|h
  · have h' : sqrt (X.r j) ≤ sqrt (Y.r i) := by gcongr
    linarith [abs_nonneg ((Y.r i : ℝ) - X.r j)]
  · have hx : (Y.r i:ℝ) + 1 ≤ X.r j := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    have hx' : 1 ≤ sqrt (X.r j) := one_le_sqrt.mpr (by linarith)
    have hy : sqrt (Y.r i) ≤ sqrt (X.r j) := by gcongr
    nlinarith [sq_sqrt (show 0 ≤ (Y.r i:ℝ) by positivity),
      sq_sqrt (show 0 ≤ (X.r j:ℝ) by positivity), sqrt_nonneg (Y.r i)]

lemma fourth_decay (thick : D.Thick) {f : RM W X Y} {a : ℝ}
    (hf : f.mat.Decay a (RMat.band X Y)) :
    (D.weight (W := W) * f).mat.Decay a (RM.fourth X Y) := by
  suffices RMat.Decay a (RM.fourth X Y)
      (fun i j => exp (-D.fee i) • f i j : RMat W X Y) from
    Decays.congr this fun _ => (D.post ..).symm
  refine feeScale _ hf (fun i j => by unfold RM.fourth; positivity) fun c hc =>
    ⟨min c (1/2), by positivity, 0, fun i j => ?_⟩
  nlinarith [thick i, RMat.band_nonneg i j, fourth_le i j,
    min_le_left c (1/2), min_le_right c (1/2), sqrt_nonneg (Y.r i),
    show 0 ≤ min c (1/2) by positivity]

lemma singing (thick : D.Thick) {f : RM W X Y} (hf : f.Hued) :
    (D.weight (W := W) * f).Singing := by
  obtain ⟨a,b,ha,⟨t,ht,hb⟩,rfl⟩ := hf
  refine ⟨_,_,?_,D.fourth_decay thick a.regular,⟨t,ht,D.fourth_decay thick hb⟩,
    (RM.mul_add ..).symm⟩
  intro i j n
  rw [post]
  change exp (-D.fee i) • Formal.coeff (a i j) (n+1) = 0
  rw [ha, smul_zero]

lemma fee_bound {c : ℝ} (hc : 0 < c) (j : Y) :
    D.fee j ≤ (2 + 2/c) + c/2 * Y.r j := by
  refine (D.upper j).trans ?_
  rw [← sq_sqrt (show 0 ≤ (Y.r j:ℝ) by positivity), sqrt_sq (sqrt_nonneg _)]
  field_simp
  nlinarith [sq_nonneg (c * sqrt (Y.r j) - 2)]

variable {f : RM W Y X}

lemma exists_lift (hf : f.Flat) :
    ∃ g : RM W Y X, g.Flat ∧ g * D.weight (W := W) = f := by
  obtain ⟨a,ha,hf⟩ := hf
  let g : RMat W Y X := fun i j => exp (D.fee j) • f i j
  have hg : g.Decay a (RMat.gain Y X) := by
    refine feeScale (fun _ j => D.fee j) hf RMat.gain_nonneg fun c hc =>
      ⟨c/2, by positivity, 2 + 2/c, fun i j => ?_⟩
    unfold RMat.gain
    nlinarith [D.fee_bound hc j, show 0 ≤ (X.r i:ℝ) by positivity]
  refine ⟨⟨g,(hg.of_le RMat.band_le).relax ha.le⟩,⟨a,ha,hg⟩,RM.ext fun i j => ?_⟩
  simp [D.pre, g, smul_smul, ← exp_add]

def lift (hf : f.Flat) : RM W Y X := (D.exists_lift hf).choose

lemma lift_flat (hf : f.Flat) : (D.lift hf).Flat := (D.exists_lift hf).choose_spec.1

lemma lift_eq (hf : f.Flat) : D.lift hf * D.weight (W := W) = f :=
  (D.exists_lift hf).choose_spec.2

lemma lift_apply (hf : f.Flat) (i j) :
    D.lift hf i j = exp (D.fee j) • f i j :=
  calc
    _ = exp (D.fee j) • (D.lift hf * D.weight (W := W)) i j := by
      rw [pre, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
    _ = _ := by rw [lift_eq]

variable {p : End W} {A : Subalgebra ℝ (End W)}

lemma post_support {g : RM W X Y} (hg : g.Supported A) :
    (D.weight (W := W) * g).Supported A := by
  intro i j n
  rw [post]
  exact A.smul_mem (hg i j n) _

lemma lift_support (hf : f.Flat) (hs : f.Supported A) :
    (D.lift hf).Supported A := by
  intro i j n
  rw [lift_apply]
  exact A.smul_mem (hs i j n) _

omit [CostCat C] [CostLinear ℝ C] in
private lemma corner_smul {a : End W} (r : ℝ) (ha : a*p = a ∧ p*a = a) :
    (r • a)*p = r • a ∧ p*(r • a) = r • a := by simp [ha]

lemma post_corner {g : RM W X Y} (hg : g.InCorner p) :
    (D.weight (W := W) * g).InCorner p := by
  intro i j n
  rw [post]
  exact corner_smul _ (hg i j n)

lemma lift_corner (hf : f.Flat) (hs : f.InCorner p) :
    (D.lift hf).InCorner p := by
  intro i j n
  rw [lift_apply]
  exact corner_smul _ (hs i j n)

end Dust

structure Unscaled (q : Detector W) : Prop where
  flat_h : q.h.Flat
  flat_α : q.α.Flat
  hued_Δ : q.Δ.Hued
  corner_T : q.T.InCorner q.p
  corner_U : q.U.InCorner q.p
  corner_h : q.h.InCorner q.p
  corner_α : q.α.InCorner q.p
  corner_Δ : q.Δ.InCorner q.p

variable {A : Subalgebra ℝ (End W)}

@[instance_reducible] def tune (q : Detector W) (D : Dust q.R) : Detector W :=
  { q with
    U := D.lift (q.flat_U.mul_left (D.weight (W := W)))
    α := D.weight (W := W) * q.α
    Δ := D.weight (W := W) * q.Δ
    flat_U := D.lift_flat _
    comm := by
      rw [← RM.mul_assoc (D.lift ..), D.lift_eq, RM.mul_assoc, q.comm, RM.mul_assoc]
    delta_h := by
      rw [RM.sub_mul, RM.one_mul, ← RM.mul_assoc (D.lift ..), D.lift_eq,
        RM.mul_assoc, q.delta_h, RM.sub_mul, RM.one_mul, RM.mul_sub, RM.mul_assoc] }

variable {q : Detector W} (D : Dust q.R)

lemma fine_tune (hu : Unscaled q) (thick : D.Thick) : (tune q D).Fine where
  flat_h := hu.flat_h
  flat_α := hu.flat_α.mul_left _
  singing_Δ := D.singing thick hu.hued_Δ
  corner_T := hu.corner_T
  corner_U := D.lift_corner (q.flat_U.mul_left _) (D.post_corner hu.corner_U)
  corner_h := hu.corner_h
  corner_α := D.post_corner hu.corner_α
  corner_Δ := D.post_corner hu.corner_Δ

lemma support_tune (hs : q.Supported A) : (tune q D).Supported A where
  T := hs.T
  U := D.lift_support (q.flat_U.mul_left _) (D.post_support hs.U)
  h := hs.h
  α := D.post_support hs.α
  Δ := D.post_support hs.Δ
  p := hs.p

variable {k : ℤ} {X : Aim W k}

def tuneRecovery (c : Recovery q X) : Recovery (tune q D) X :=
  { c with
    r := fun i => (D.rise _).lift (c.flat_r i)
    flat_r := fun _ => (D.rise _).lift_flat _
    corner_r := fun i => (D.rise _).lift_corner _ (c.corner_r i)
    alpha := by
      intro i hi
      dsimp only [tune]
      rw [RM.mul_LUnit, ← RM.mul_assoc, ← D.rise_weight, Dust.lift_eq]
      exact c.alpha i hi
    delta := by
      intro i hi
      dsimp only [tune]
      rw [RM.mul_L, ← RM.mul_assoc, ← D.rise_weight, Dust.lift_eq]
      exact c.delta i hi }

lemma support_tuneRecovery {c : Recovery q X} (hs : c.Supported A) :
    (tuneRecovery D c).Supported A where
  r i := (D.rise _).lift_support (c.flat_r i) (hs.r i)
  H := hs.H
  L := hs.L


namespace Dust

variable {L : RList}

def ofGrid (G : Grid L) : Dust L where
  fee j := sqrt (sqrt (G.a j + G.b j : ℝ))
  nonneg _ := sqrt_nonneg _
  upper j := by
    have ha : (G.a j:ℝ) ≤ ↑(L.d j) := by exact_mod_cast G.a_le j
    have hb : (G.b j:ℝ) ≤ ↑(L.d j) := by exact_mod_cast G.b_le j
    have hd : (L.d j:ℝ) < ((L.r j:ℝ) + 1)^2 := by exact_mod_cast L.lt_sq_r j
    have h : sqrt (G.a j + G.b j : ℝ) ≤ 2*((L.r j:ℝ)+1) :=
      (sqrt_le_iff ..).mpr ⟨by positivity, by nlinarith⟩
    exact (sqrt_le_iff ..).mpr ⟨by positivity,
      by nlinarith [sq_sqrt (show 0 ≤ (L.r j:ℝ) by positivity), sqrt_nonneg (L.r j)]⟩

lemma thick_ofGrid (G : Grid L) : (ofGrid G).Thick := by
  intro j
  apply sqrt_le_sqrt
  have h : L.r j ^ 2 ≤ G.a j + G.b j := by
    refine (Nat.sqrt_le' (L.d j)).trans ?_
    have := G.max_eq j
    omega
  exact (le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast h)

end Dust
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
