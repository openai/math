module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.FlagGrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad





open CAT Set _root_.Filter Filter Topology
namespace World.Sky

variable {S : World} {X Y P Q : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup P] [AddCommGroup Q] [Finite X] [Finite Y] [Finite P] [Finite Q]

/-! ## Split grading and controls (no a priori caps) -/

theorem disp_grade_prod (x : S.Sky (X × P)) (y : S.Sky (Y × Q)) (f : X → Y) (g : P → Q) :
    (x.head (.refl _)).disp f (y.head (.refl _)) ^ 2 +
    (x.tail (.refl _)).disp g (y.tail (.refl _)) ^ 2 ≤ x.disp (Prod.map f g) y ^ 2 := by
  let F := Flag.pair X P
  let G := Flag.pair Y Q
  let e := (F.prod G).e
  let a := x ⊗ₛ y
  let b := shear (Prod.map f g) ◂ₛ a
  have p : e ◂ₛ b = (shear f).prodCongr (shear g) ◂ₛ e ◂ₛ a := by
    unfold b
    dance
    intros; rfl
  have h := dist_grade a b e
  rw [(grade_congr p).1,(grade_congr p).2,head_flag_prod x y F G,tail_flag_prod x y F G] at h
  exact h


theorem push_grade_prod {x : S.Sky (X × P)} {y : S.Sky (Y × Q)} (f : X → Y) (g : P → Q)
    (h : x.Push (Prod.map f g) y) :
    (x.head (.refl _)).Push f (y.head (.refl _)) ∧
    (x.tail (.refl _)).Push g (y.tail (.refl _)) := by
  have d := disp_grade_prod x y f g
  rw [h.disp] at d
  rw [← disp_zero_iff,← disp_zero_iff]
  constructor
  · rw [← sq_eq_zero_iff]
    exact le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans (by simpa using d)) (sq_nonneg _)
  · rw [← sq_eq_zero_iff]
    exact le_antisymm ((le_add_of_nonneg_left (sq_nonneg _)).trans (by simpa using d)) (sq_nonneg _)

section
variable {l u : ℝ}

theorem Upper.grade_prod {x : S.Sky (X × Y)} (h : x.Upper u) :
    (x.head (.refl _)).Upper u ∧ (x.tail (.refl _)).Upper u := by
  rw [upper_iff_push,upper_iff_push]
  simpa using push_grade_prod id id (upper_iff_push.mp h)

theorem Lower.grade_prod {x : S.Sky (X × Y)} (h : x.Lower l) :
    (x.head (.refl _)).Lower l ∧ (x.tail (.refl _)).Lower l := by
  rw [lower_iff_push,lower_iff_push]
  simpa using push_grade_prod id id (lower_iff_push.mp h)


end
variable (x : S.Sky X) (u : ℝ)

theorem nearest_reynolds : Nearest {y | y.Upper u} x (x.reynolds u) :=
  (region_upper _).nearest_project _

theorem upper_reynolds : (x.reynolds u).Upper u :=
  (nearest_reynolds ..).mem

theorem Upper.reynolds {x : S.Sky X} {u : ℝ} (h : x.Upper u) : x.reynolds u = x :=
  project_eq_self h

theorem dist_reynolds (y : S.Sky X) :
    dist (x.reynolds u) (y.reynolds u) ≤ dist x y :=
  (nearest_reynolds ..).short (nearest_reynolds ..)

theorem reynolds_ten (y : S.Sky Y) :
    (x ⊗ₛ y).reynolds u = x.reynolds u ⊗ₛ y.reynolds u := by
  let z := (x ⊗ₛ y).reynolds u
  have hz : z.Upper u := upper_reynolds ..
  apply (nearest_reynolds ..).eq_of_le
  · exact upper_ten.mpr ⟨upper_reynolds .., upper_reynolds ..⟩
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_ten]
  obtain ⟨hx,hy⟩ := grade_of (x ⊗ₛ y) (Equiv.refl _) (perm_refl _)
  have d := dist_grade (x ⊗ₛ y) z (.refl _)
  rw [hx,hy] at d
  refine le_trans ?_ d
  gcongr
  · exact (nearest_reynolds ..).dist_le hz.grade_prod.1
  · exact (nearest_reynolds ..).dist_le hz.grade_prod.2


theorem reynolds_shift (t : ℝ) :
    (x.shift t).reynolds (u+t) = (x.reynolds u).shift t := by
  let z := (x.shift t).reynolds (u+t)
  apply (nearest_reynolds ..).eq_of_le
  · exact (upper_shift _).mpr (upper_reynolds ..)
  rw [dist_shift_shift]
  have h : (z.shift (-t)).Upper u := by
    simpa using (upper_shift (-t)).mpr (upper_reynolds .. : z.Upper (u+t))
  refine ((nearest_reynolds ..).dist_le h).trans_eq ?_
  rw [← dist_shift_shift x _ t, ← shift_add,add_neg_cancel,shift_zero]

theorem reynolds_perm (e : X ≃+ Y) :
    ((e : X ≃ Y) ◂ₛ x).reynolds u = e ◂ₛ x.reynolds u := by
  apply (nearest_reynolds ..).eq_of_le
  · exact (upper_perm e).mpr (upper_reynolds ..)
  rw [dist_perm]
  refine ((nearest_reynolds ..).dist_le
    ((upper_perm e.symm).mpr (upper_reynolds ((e : X ≃ Y) ◂ₛ x) u))).trans_eq ?_
  rw [← dist_perm (e : X ≃ Y) x,
    show (e.symm : Y ≃ X) = (e : X ≃ Y).symm from rfl, perm_perm_symm]

theorem len_reynolds_le : (x.reynolds u).len ≤ x.len := by
  have p (y : S.Sky X) : (y.reynolds 0).len ≤ y.len := by
    have h := (S.beacon X).neg.bus_le_of_short (S.beacon X).neg
      (fun a b => a.dist_reynolds 0 b) rfl (S.beacon X 0)
    rw [(upper_beacon le_rfl).reynolds] at h
    rw [len_neg_bus,len_neg_bus]
    refine h ?_ y
    intro t ht
    rw [Axis.neg_flow _ ht,(upper_beacon (neg_nonpos.mpr ht)).reynolds]
  have h := p (x.shift (-u))
  rw [show 0 = u + -u by simp,reynolds_shift,len_shift,len_shift] at h
  linarith


private def lock (f : P → X) (v : S.Sky (X × P)) := shearL f ◂ₛ v


private theorem lock_flocks : Flocks (lock (P:=P) (X:=X) (S:=S)) :=
  ⟨fun _ => isometry_perm _, S.beacon _ 0, fun _ => perm_beacon ..⟩

variable (P)

private def clamp : S.Sky (X × P) :=
  perch lock (x ⊗ₛ S.beacon P u)

private theorem clamp_near :
    Nearest (fixedSet lock) (x ⊗ₛ S.beacon P u) (clamp P x u) :=
  lock_flocks.nearest _

private theorem clamp_hull :
    clamp P x u ∈ mixHull (range (fun f : P → X => lock f (x ⊗ₛ S.beacon P u))) := by
  apply (clamp_near ..).fixed_mem_hull lock_flocks.iso
  · rintro f _ ⟨g,rfl⟩
    refine ⟨(fun a => g a + f a), ?_⟩
    unfold lock
    dance
    simp [sub_add_eq_sub_sub]
  · refine ⟨fun _ => 0, ?_⟩
    unfold lock
    dance
    simp

private def price := dist (x ⊗ₛ S.beacon P u) (clamp P x u)^2

private theorem price_approx :
    price P x u + dist (clamp P x u) (x.reynolds u ⊗ₛ S.beacon P u)^2 ≤
      dist x (x.reynolds u)^2 := by
  rw [← dist_ten_right x (S.beacon P u)]
  apply (clamp_near ..).pyth
  intro f
  exact (quiet_controlL ..).mpr (x.upper_reynolds u f)

private theorem price_step :
    price P x u +
      dist (Equiv.prodAssoc .. ◂ₛ (clamp P x u ⊗ₛ S.beacon Q u))
        (clamp (P × Q) x u)^2 ≤ price (P × Q) x u := by
  let k (v : S.Sky (X × P)) := Equiv.prodAssoc .. ◂ₛ (v ⊗ₛ S.beacon Q u)
  have ki : Isometry k := Isometry.of_dist_eq fun v w => by
    unfold k
    rw [dist_perm,dist_ten_right]
  have n := (clamp_near P x u).fixed_map
    (g:=fun f => lock (fun a : P × Q => f a.1)) (fun _ => isometry_perm _) ki
    (by intro f a; unfold k lock; dance; intros; rfl)
  have h := n.pyth (y:=clamp (P × Q) x u) (fun _ => (clamp_near ..).mem _)
  have kx : k (x ⊗ₛ S.beacon P u) = x ⊗ₛ S.beacon (P × Q) u := by
    rw [← ten_beacon]
    unfold k
    dance
    intros; rfl
  rw [ki.dist_eq,kx] at h
  exact h


private theorem head_test {δ : ℝ} (hδ : 0 ≤ δ)
    (h : price (P × (X × P)) x u ≤ price P x u + δ^2) :
    (S.beacon X u).disp id ((clamp P x u).head (.refl _)) ≤ 2*δ := by
  let a := clamp P x u ⊗ₛ S.beacon (X × P) u
  let k := Equiv.prodAssoc X P (X × P)
  let v := clamp (P × (X × P)) x u
  have d : dist (k ◂ₛ a) v ≤ δ :=
    le_of_sq_le_sq (le_of_add_le_add_left ((price_step ..).trans h)) hδ
  let f : X × P → X × P := Prod.map id (fun _ => 0)
  let g : P × (X × P) → X := fun a => a.2.1
  have cost : (S.beacon (X × P) u).disp f (clamp P x u) ≤ 2*δ := by
    have p : v.Quiet (shearL g) := (clamp_near ..).mem _
    have q : a.wobble (shearL f) = (k ◂ₛ a).wobble (shearL g) :=
      wobble_rewire k rfl (by intro z; ext <;> simp [f,g,k])
    rw [← wobble_shearL,q]
    exact (wobble_le _ _ v).trans (by rw [p.zero,zero_add]; gcongr)
  refine le_trans ?_ cost
  have m := disp_grade_prod (S.beacon (X × P) u) (clamp P x u) id (fun _ => (0 : P))
  rw [head_beacon] at m
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans m) (disp_nonneg ..)


private def prices : Set ℝ :=
  {r | ∃ (P : Type) (_ : Finite P) (_ : AddCommGroup P), r = price P x u}

private theorem prices_ne : (prices x u).Nonempty :=
  ⟨_,Unit,inferInstance,inferInstance,rfl⟩

private theorem price_bound : price P x u ≤ sSup (prices x u) := by
  apply le_csSup _ (show price P x u ∈ prices x u from ⟨_,_,_,rfl⟩)
  refine ⟨dist x (x.reynolds u)^2, ?_⟩
  rintro _ ⟨P,_,_,rfl⟩
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (price_approx ..)

private theorem price_high {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Type) (_ : Finite P) (_ : AddCommGroup P), sSup (prices x u) ≤ price P x u + ε := by
  obtain ⟨_,⟨P,_,_,rfl⟩,h⟩ := exists_lt_of_lt_csSup (prices_ne x u) (sub_lt_self _ hε)
  exact ⟨P,_,_,(sub_lt_iff_lt_add.mp h).le⟩


theorem wobble_mix {V : Type} [Finite V] [Nonempty V] (x y : S.Sky V)
    (i : Equiv.Perm V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (mix t x y).wobble i ≤ (1-t) * x.wobble i + t * y.wobble i := by
  unfold wobble
  rw [perm_mix]
  exact dist_mix_mix_le ht ..

theorem disp_mix {V : Type} [Finite V] [Nonempty V] (x x' : S.Sky V) (y y' : S.Sky Y)
    (f : V → Y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (mix t x x').disp f (mix t y y') ≤ (1-t) * x.disp f y + t * x'.disp f y' := by
  rw [disp_eq,← mix_ten]
  exact wobble_mix _ _ _ ht


private theorem price_ge :
    dist x (x.reynolds u)^2 ≤ sSup (prices x u) := by
  let r := Real.sqrt (sSup (prices x u))
  let B := Metric.closedBall x r
  let test := (S.beacon X u).disp id
  let V (ε : {t : ℝ // 0 < t}) := B ∩ {y | test y ≤ ε.val}
  have ne (ε) : (V ε).Nonempty := by
    have e := ε.property
    obtain ⟨P,_,_,h⟩ := price_high x u (show 0 < (ε.val/2)^2 by positivity)
    refine ⟨(clamp P x u).head (.refl _), ?_, ?_⟩
    · have d := dist_head (x ⊗ₛ S.beacon P u) (clamp P x u) (.refl _)
      rw [(grade_of _ _ (perm_refl _)).1] at d
      exact Metric.mem_closedBall'.mpr (d.trans (Real.le_sqrt_of_sq_le (price_bound P x u)))
    · exact (head_test P x u (by positivity) ((price_bound ..).trans h)).trans (by linarith)
  have reg (ε) : Region (V ε) := by
    refine ⟨Metric.isClosed_closedBall.inter (isClosed_le (by unfold test; fun_prop) continuous_const),
      (MixClosed.closedBall ..).inter ⟨?_⟩, ne ε⟩
    simp only [test,_root_.Set.mem_ofPred_eq]
    intro t ht y z hy hz
    have h := disp_mix (S.beacon X u) (S.beacon X u) y z id ht
    rw [mix_self] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hz ht.1)).trans (by linarith))
  have dir : Directed (· ⊇ ·) V := fun ε δ =>
    ⟨⟨min ε.val δ.val,lt_min ε.property δ.property⟩,
      fun y h => ⟨h.1,le_trans (show test y ≤ min ε.val δ.val from h.2) (min_le_left ..)⟩,
      fun y h => ⟨h.1,le_trans (show test y ≤ min ε.val δ.val from h.2) (min_le_right ..)⟩⟩
  obtain ⟨y,hy⟩ := (Region.iInter dir reg
    ⟨⟨1,one_pos⟩, Metric.isBounded_closedBall.subset inter_subset_left⟩).nonempty
  rw [mem_iInter] at hy
  have yu : y.Upper u :=
    upper_iff_push.mpr (push_of_nonpos (le_of_forall_pos_le_add fun ε hε => by
      rw [zero_add]; exact (hy ⟨ε,hε⟩).2))
  have d : dist x (x.reynolds u) ≤ r :=
    ((nearest_reynolds ..).dist_le yu).trans
      (Metric.mem_closedBall'.mp (hy ⟨1,one_pos⟩).1)
  exact (Real.le_sqrt dist_nonneg ((sq_nonneg _).trans (price_bound Unit x u))).mp d

/-- Approximation via Reynolds averaging with a finite hot spectator pool. -/
theorem reynolds_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Type) (_ : Finite P) (_ : AddCommGroup P) (z : S.Sky (X × P)),
      z ∈ mixHull (range (fun f : P → X => shearL f ◂ₛ (x ⊗ₛ S.beacon P u))) ∧
      dist (x.reynolds u ⊗ₛ S.beacon P u) z ≤ ε := by
  obtain ⟨P,_,_,h⟩ := price_high x u (show 0 < ε^2 by positivity)
  refine ⟨P,inferInstance,inferInstance,clamp P x u,clamp_hull P x u,?_⟩
  rw [dist_comm]
  exact le_of_sq_le_sq (le_of_add_le_add_left
    ((price_approx ..).trans ((price_ge ..).trans h))) hε.le

theorem Lower.reynolds {x : S.Sky X} {l u : ℝ} (h : x.Lower l) (hl : l ≤ u) :
    (x.reynolds u).Lower l := by
  change x.reynolds u ∈ {y : S.Sky X | y.Lower l}
  rw [← (isClosed_lower l).closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨P,_,_,z,hz,d⟩ := x.reynolds_approx u (half_pos hε)
  have zl : z.Lower l := by
    refine mixHull_min (isClosed_lower l)
      ⟨fun _ _ _ _ h k => Lower.mix h k _⟩ ?_ hz
    rintro _ ⟨f,rfl⟩
    exact (lower_perm _).mpr (lower_ten.mpr ⟨h,lower_beacon hl⟩)
  refine ⟨_,zl.grade_prod.1,?_⟩
  have e := (dist_head (x.reynolds u ⊗ₛ S.beacon P u) z (.refl _)).trans d
  rw [(grade_of _ _ (perm_refl _)).1] at e
  exact e.trans_lt (half_lt_self hε)

theorem Lower.caps_reynolds {x : S.Sky X} {l u : ℝ} (h : x.Lower l) (hl : l ≤ u) :
    (x.reynolds u).Caps l u :=
  ⟨hl,h.reynolds hl,upper_reynolds ..⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
