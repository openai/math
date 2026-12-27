module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Defect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Settling


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad




open CAT Info _root_.Filter Filter Topology Set
namespace World.Sky

variable {S : World} {Q K X : Type}
  [Finite Q] [Nonempty Q] [Finite K] [Nonempty K] [Finite X] [Nonempty X]

local notation "Pk" => WithLp 2 (S.Sky Q × S.Sky K)
-- Avoid local notation in variable commands (!).

private theorem region : Region (range (fun a : Pk => a.fst ⊗ₛ a.snd)) :=
  ⟨isTensor.isometry.isClosedEmbedding.isClosed_range,isTensor.isometry.catRange,range_nonempty _⟩


theorem phaseGrade_of (x : S.Sky (Q × K)) (t : ℝ) (q : S.Sky Q) (k : S.Sky K)
    (h : ∀ (a : S.Sky Q) (b : S.Sky K),
      dist ((S.lamp Prod.fst).flow x t) (q ⊗ₛ k) ≤
      dist ((S.lamp Prod.fst).flow x t) (a ⊗ₛ b)) :
    x.phaseGrade t = WithLp.toLp 2 (q.shift (-t),k) := by
  let z := (S.lamp Prod.fst).flow x t
  let p (a : Pk) := ∀ (y : S.Sky Q) (v : S.Sky K),
    dist z (a.fst ⊗ₛ a.snd) ≤ dist z (y ⊗ₛ v)
  let m := WithLp.toLp 2 (q,k)
  have pm : p m := h
  have pe := Classical.epsilon_spec (p:=p) ⟨m,pm⟩
  have near (a : Pk) (pa : p a) :
      Nearest (range (fun b : Pk => b.fst ⊗ₛ b.snd)) z (a.fst ⊗ₛ a.snd) :=
    region.nearest_of_le ⟨a,rfl⟩ (by rintro _ ⟨b,rfl⟩; exact pa _ _)
  have e : Classical.epsilon p = m :=
    isTensor.isometry.injective ((near _ pe).unique (near _ pm))
  change WithLp.toLp 2 ((Classical.epsilon p).fst.shift (-t), (Classical.epsilon p).snd) = _
  rw [e]

  rfl

private theorem settles : Settling (fun a : Pk => a.fst ⊗ₛ a.snd) (S.lamp Prod.fst) phaseGrade where
  dist_eq := by
    intro t ht a b
    rw [flow_fst _ _ ht,flow_fst _ _ ht]
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_ten,dist_shift_shift, prod_dist_sq]
  mem := by
    intro t ht a
    rw [flow_fst _ _ ht]
    exact ⟨WithLp.toLp 2 (_, _),rfl⟩
  nearest := by
    intro t ht x
    have h := (region (Q:=Q) (K:=K)).nearest_project ((S.lamp Prod.fst).flow x t)
    obtain ⟨a,e⟩ := h.mem
    rw [← e] at h
    rw [phaseGrade_of x t a.fst a.snd,flow_fst _ _ ht]
    · simpa using h
    · exact fun q k => h.dist_le ⟨WithLp.toLp 2 (q,k),rfl⟩

theorem tendsto_phaseGrade (x : S.Sky (Q × K)) :
    Tendsto x.phaseGrade atTop (𝓝 x.gradePair) := by
  rw [gradePair_eq]
  exact settles.tendsto x

theorem gradePair_ten (q : S.Sky Q) (k : S.Sky K) :
    (q ⊗ₛ k).gradePair = WithLp.toLp 2 (q,k) := by
  rw [gradePair_eq]
  exact settles.projection_in (WithLp.toLp 2 (q,k))

theorem dist_gradePair (x y : S.Sky (Q × K)) :
    dist x.gradePair y.gradePair ≤ dist x y := by
  rw [gradePair_eq,gradePair_eq]
  exact settles.projection_short x y

variable (x y : S.Sky X) (e : X ≃ Q × K)

/-- Recombine grades in their original position. -/
def refold : S.Sky X := e.symm ◂ₛ (x.head e ⊗ₛ x.tail e)

theorem perm_refold : e ◂ₛ x.refold e = x.head e ⊗ₛ x.tail e :=
  perm_perm_symm ..

theorem dist_refold : dist (x.refold e) (y.refold e) ≤ dist x y := by
  rw [refold,refold,dist_perm,← dist_perm e x]
  have d := dist_gradePair (e ◂ₛ x) (e ◂ₛ y)
  rw [← isTensor.isometry.dist_eq] at d
  exact d

theorem dist_grade :
    dist (x.head e) (y.head e)^2 + dist (x.tail e) (y.tail e)^2 ≤ dist x y ^ 2 := by
  rw [← dist_sq_ten, ← perm_refold, ← perm_refold,dist_perm]
  exact pow_le_pow_left₀ dist_nonneg (dist_refold ..) _

theorem dist_head : dist (x.head e) (y.head e) ≤ dist x y :=
  le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (x.dist_grade y e)) dist_nonneg

theorem dist_tail : dist (x.tail e) (y.tail e) ≤ dist x y :=
  le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) (x.dist_grade y e)) dist_nonneg

theorem grade_eq_iff (q : S.Sky Q) (k : S.Sky K) :
    x.head e = q ∧ x.tail e = k ↔ e ◂ₛ x.refold e = q ⊗ₛ k := by
  rw [perm_refold, ten_eq_ten]

theorem grade_of {q : S.Sky Q} {k : S.Sky K} (h : e ◂ₛ x = q ⊗ₛ k) :
    x.head e = q ∧ x.tail e = k := by
  rw [head,tail,h,gradePair_ten]
  exact ⟨rfl,rfl⟩

theorem refold_of {q : S.Sky Q} {k : S.Sky K} (h : e ◂ₛ x = q ⊗ₛ k) :
    x.refold e = x := by
  rw [← perm_inj e,h,← grade_eq_iff]
  exact grade_of _ _ h

theorem grade_beacon (t : ℝ) :
    (S.beacon X t).head e = S.beacon Q t ∧ (S.beacon X t).tail e = S.beacon K t :=
  grade_of _ _ (by rw [perm_beacon,ten_beacon])

theorem refold_beacon (t : ℝ) : (S.beacon X t).refold e = S.beacon X t := by
  rw [refold,(grade_beacon e t).1,(grade_beacon e t).2,ten_beacon,perm_beacon]

@[simp] theorem head_beacon (t : ℝ) :
    (S.beacon X t).head e = S.beacon Q t :=
  (grade_beacon ..).1

@[simp] theorem tail_beacon (t : ℝ) :
    (S.beacon X t).tail e = S.beacon K t :=
  (grade_beacon ..).2

private theorem sends : (S.beacon X).Sends (S.beacon X) (fun a => a.refold e) :=
  ⟨fun _ _ => dist_refold ..,refold_beacon e,rfl⟩


theorem len_refold : (x.refold e).len = x.len := by
  rw [len_pos_bus,len_pos_bus,(sends e).pos_eq (S.beacon_par _ _)]

theorem len_grade : (x.head e).len + (x.tail e).len = x.len := by
  rw [← len_ten, ← perm_refold, len_perm,len_refold]

theorem refold_shift (t : ℝ) : (x.shift t).refold e = (x.refold e).shift t := by
  rw [shift_eq,shift_eq]
  exact (sends e).shift (S.beacon_par _ _) _

theorem grade_shift (t : ℝ) :
    (x.shift t).head e = (x.head e).shift t ∧ (x.shift t).tail e = (x.tail e).shift t := by
  rw [grade_eq_iff, refold_shift,perm_shift,perm_refold,shift_ten]

theorem head_shift (t : ℝ) :
    (x.shift t).head e = (x.head e).shift t := (grade_shift ..).1

theorem tail_shift (t : ℝ) :
    (x.shift t).tail e = (x.tail e).shift t := (grade_shift ..).2

theorem h_refold :
    (x.refold e).h (fun a => (e a).1) = x.h (fun a => (e a).1) := by
  rw [← h_perm (x.refold e) e Prod.fst, ← h_perm x e Prod.fst,perm_refold,h_def,h_def]
  have h := settles.bus_projection
    (WithLp.toLp 2 (S.beacon Q 0,S.beacon K 0)) (e ◂ₛ x)
  rw [← gradePair_eq] at h
  rw [← ten_beacon]
  exact h

theorem len_head : (x.head e).len = -x.h (fun a => (e a).1) := by
  rw [← h_refold x e,← h_perm (x.refold e) e Prod.fst,perm_refold,h_fst,neg_neg]

theorem len_tail : (x.tail e).len = x.len + x.h (fun a => (e a).1) := by
  linarith only [x.len_head e,x.len_grade e]

theorem refold_flow (t : ℝ) :
    ((S.lamp (fun a => (e a).1)).flow x t).refold e =
      (S.lamp (fun a => (e a).1)).flow (x.refold e) t := by
  refine Direction.map_flow_of_short _ _ (sends e).short rfl (S.beacon X 0) ?_ ?_ _
  · intro s hs
    rw [refold_beacon]
    refine refold_of _ _ (q:=(S.beacon Q 0).shift s) (k:=S.beacon K 0) ?_
    rw [perm_flow_pre _ Prod.fst e,perm_beacon,← ten_beacon,flow_fst _ _ hs]
  · rw [refold_beacon,← h_def,← h_def,h_refold]

theorem grade_flow {t : ℝ} (ht : 0 ≤ t) :
    let a := (S.lamp (fun a => (e a).1)).flow x t
    a.head e = (x.head e).shift t ∧ a.tail e = x.tail e := by
  dsimp only
  rw [grade_eq_iff, refold_flow,perm_flow_pre _ Prod.fst e,perm_refold,flow_fst _ _ ht]

theorem h_grade_le {A B : Type} (f : Q → A) (g : K → B) :
    (x.head e).h f + (x.tail e).h g ≤ x.h (fun a => Prod.map f g (e a)) := by
  let D := S.lamp (fun a => Prod.map f g (e a))
  have r := D.bus_le_of_short D (sends e).short rfl (S.beacon X 0)
  rw [refold_beacon] at r
  rw [← h_prod,← perm_refold,h_perm,h_def,h_def]
  refine r ?_ x
  intro t _
  apply refold_of _ _
    (q:=(S.lamp f).flow (S.beacon Q 0) t)
    (k:=(S.lamp g).flow (S.beacon K 0) t)
  unfold D
  rw [perm_flow_pre,perm_beacon,← ten_beacon,flow_prod]

theorem h_head_le {A : Type} (f : Q → A) :
    (x.head e).h f ≤ x.h (fun a => f (e a).1) := by
  have h := h_grade_le x e f (fun _ => ())
  rw [h_const,add_zero] at h
  exact h.trans_eq (h_congr _ (by simp [Prod.ext_iff]))

theorem h_tail_le {A : Type} (g : K → A) :
    (x.tail e).h g ≤ x.h (fun a => g (e a).2) := by
  have h := h_grade_le x e (fun _ => ()) g
  rw [h_const,zero_add] at h
  exact h.trans_eq (h_congr _ (by simp [Prod.ext_iff]))

theorem h_tail_le_flow {A : Type} (g : K → A) {t : ℝ} (ht : 0 ≤ t) :
    (x.tail e).h g ≤
      ((S.lamp (fun a => (e a).1)).flow x t).h (fun a => g (e a).2) := by
  rw [← (x.grade_flow e ht).2]
  exact h_tail_le ..

theorem head_perm {Y : Type} [Finite Y] [Nonempty Y] (d : X ≃ Y) (e : Y ≃ Q × K) :
    (d ◂ₛ x).head e = x.head (d.trans e) := by
  simp only [head,perm_trans]

theorem tail_perm {Y : Type} [Finite Y] [Nonempty Y] (d : X ≃ Y) (e : Y ≃ Q × K) :
    (d ◂ₛ x).tail e = x.tail (d.trans e) := by
  simp only [tail,perm_trans]

theorem head_all :
    x.head (Equiv.prodPUnit X).symm = x :=
  (x.grade_of _ (q:=x) (k:=S.skyUnit) (by
    rw [perm_eq_iff]
    exact (ten_unique_right x S.skyUnit).symm)).1

theorem tail_all :
    x.tail (Equiv.punitProd X).symm = x :=
  (x.grade_of _ (q:=S.skyUnit) (k:=x) (by
    rw [perm_eq_iff]
    exact (ten_unique_left S.skyUnit x).symm)).2

theorem lipschitz_head : LipschitzWith 1 (fun x : S.Sky X => x.head e) :=
  .of_dist_le_mul fun x y => by simpa using x.dist_head y e

theorem lipschitz_tail : LipschitzWith 1 (fun x : S.Sky X => x.tail e) :=
  .of_dist_le_mul fun x y => by simpa using x.dist_tail y e

@[fun_prop] theorem continuous_head : Continuous (fun x : S.Sky X => x.head e) :=
  (lipschitz_head e).continuous

@[fun_prop] theorem continuous_tail : Continuous (fun x : S.Sky X => x.tail e) :=
  (lipschitz_tail e).continuous

theorem tendsto_phase_head :
    Tendsto (fun t => ((e ◂ₛ x).phaseGrade t).fst) atTop (𝓝 (x.head e)) := by
  exact (show Continuous (fun a : Pk => a.fst) by fun_prop).continuousAt.tendsto.comp
    (tendsto_phaseGrade _)

theorem tendsto_phase_tail :
    Tendsto (fun t => ((e ◂ₛ x).phaseGrade t).snd) atTop (𝓝 (x.tail e)) := by
  exact (show Continuous (fun a : Pk => a.snd) by fun_prop).continuousAt.tendsto.comp
    (tendsto_phaseGrade _)

end BSD.Ad.World.Sky

/-! ## Uncapped shift inequality, via grading -/

namespace BSD.Ad





open CAT Info
namespace World.Sky

variable {S : World} {X Y : Type} [Finite X] [Finite Y]


section
variable [Nonempty X] [AddCommGroup Y] (x x' : S.Sky X) (f : X → Y) (y y' : S.Sky Y)

theorem tail_shear_len :
    ((x ⊗ₛ y).tail ((shear f).trans (Equiv.prodComm ..))).len =
      x.len + x.defect f y := by
  rw [len_tail,len_ten,defect]
  rw [add_assoc,add_comm y.len]
  rfl

/-- Compare graded outputs, testing one after translation back. No caps. -/
theorem defect_shift_sq (t : ℝ) :
    2*t*((x.shift t).defect f y - x'.defect f y') ≤
      dist x x' ^ 2 + dist y y' ^ 2 := by
  let e := (shear f).trans (Equiv.prodComm ..)
  let a := (x.shift t ⊗ₛ y).tail e
  let b := (x' ⊗ₛ y').tail e
  have p : dist a b ^ 2 ≤ dist (x.shift t) x' ^ 2 + dist y y' ^ 2 := by
    rw [← dist_sq_ten]
    exact pow_le_pow_left₀ dist_nonneg (dist_tail ..) _
  have q := sq_nonneg (dist (a.shift (-t)) (b.shift 0))
  rw [dist_shift_shift_sq] at q
  have r : a.len = x.len + t*bits X + (x.shift t).defect f y :=
    (tail_shear_len ..).trans (by rw [len_shift])
  have s : b.len = x'.len + x'.defect f y' := tail_shear_len ..
  rw [r,s] at q
  nth_rw 1 [← shift_zero x'] at p
  rw [dist_shift_shift_sq] at p
  linear_combination p + q


theorem defect_shift_anti {t : ℝ} (ht : 0 ≤ t) :
    (x.shift t).defect f y ≤ x.defect f y := by
  rcases ht.eq_or_lt with rfl|ht
  · rw [shift_zero]
  rw [← sub_nonpos]
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2*t by positivity)
  simpa using defect_shift_sq x x f y y t

theorem defect_shift_le {t : ℝ} (ht : 0 ≤ t) :
    x.defect f y ≤ x.defect f (y.shift t) := by
  simpa using defect_shift_anti x f (y.shift t) ht

end

section
variable [AddCommGroup X] (x x' y y' : S.Sky X)

theorem gap_shift_sq (t : ℝ) :
    2*t*(x.gap (y.shift t) - x'.gap y') ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [add_comm]
  exact defect_shift_sq ..

theorem gap_shift_anti {t : ℝ} (ht : 0 ≤ t) :
    x.gap (y.shift t) ≤ x.gap y :=
  defect_shift_anti _ _ _ ht

theorem gap_shift_le {t : ℝ} (ht : 0 ≤ t) :
    x.gap y ≤ (x.shift t).gap y :=
  defect_shift_le _ _ _ ht

theorem len_low :
    (x.low y).len = x.len - x.gap y := by
  rw [low,len_head,← neg_sub,← h_diff_eq]
  rfl

theorem len_high :
    (x.high y).len = y.len + x.gap y := by
  have h := len_grade (x ⊗ₛ y) (Flag.diff X).e
  rw [len_ten] at h
  change (x.low y).len + (x.high y).len = _ at h
  linarith only [h,len_low x y]


theorem dist_compare :
    dist (x.low y) (x'.low y')^2 + dist (x.high y) (x'.high y')^2 ≤
      dist x x'^2 + dist y y'^2 := by
  rw [← dist_sq_ten x]
  exact dist_grade _ _ (Flag.diff X).e

theorem low_shift (t : ℝ) :
    (x.shift t).low (y.shift t) = (x.low y).shift t := by
  rw [low,← shift_ten,head_shift]; rfl

theorem high_shift (t : ℝ) :
    (x.shift t).high (y.shift t) = (x.high y).shift t := by
  rw [high,← shift_ten,tail_shift]; rfl

end

/-- Adding independent noise to a uniform statistic. -/
theorem h_le_add [Nonempty X] [Nonempty Y] (x : S.Sky X) (y : S.Sky Y)
    {A R : Type} [AddCommGroup A] [Finite A] [Finite R] [Nonempty R]
    (e : X ≃ A × R) (t : Y → A) :
    x.h (fun a => (e a).1) ≤ (x ⊗ₛ y).h (fun z => (e z.1).1 + t z.2) := by
  let d := (((e.prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc ..)).trans
    ((Equiv.refl A).prodCongr (Equiv.prodComm ..))).trans (Equiv.prodAssoc ..).symm
  have p := h_disjoint (x ⊗ₛ y) (fun z => (e z.1).1 + t z.2) Prod.snd (fun z => (e z.1).2)
    (d.trans ((shearL t).symm.prodCongr (Equiv.refl R))).bijective
  rw [h_congr (g:=Prod.map (fun a => (e a).1) id),h_prod,h_id,h_snd] at p
  · exact le_of_add_le_add_right p
  · intro a b
    simp only [Prod.ext_iff,Prod.map_fst,Prod.map_snd,id_eq]
    exact and_congr_left (by intro h; simp [h])

end BSD.Ad.World.Sky

end OAI.NumberTheory.BirchSwinnertonDyer
