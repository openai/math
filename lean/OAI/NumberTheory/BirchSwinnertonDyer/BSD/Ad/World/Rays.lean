module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer




open CAT Info _root_.Filter Filter Topology Set
namespace World
variable (S : World) {X Y A B : Type}
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

variable {l u s t : ℝ}

theorem ray_read (f : X → A) (l : ℝ) :
    Ray (fun t => S.read f l (l+t)) (√(shannon f)) := by
  intro s t hs ht
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [S.dist_read f (by simpa) (by simpa),mul_pow,sq_abs,Real.sq_sqrt (shannon_nonneg _)]
  ring

theorem ray_read_zero (f : X → A) : Ray (S.read f 0) (√(shannon f)) := by
  simpa only [zero_add] using S.ray_read f 0

theorem flow_lamp_zero (f : X → A) :
    ∀ t, 0 ≤ t → (S.lamp f).flow (S.beacon X 0) t = S.read f 0 t :=
  Classical.epsilon_spec (p:=fun d : Direction (S.Sky X) =>
    ∀ t, 0 ≤ t → d.flow (S.beacon X 0) t = S.read f 0 t)
    ⟨(S.ray_read_zero f).dir, fun t ht => by
      rw [← S.read_same f 0]
      exact (S.ray_read_zero f).dir_flow ht⟩

theorem speed_lamp (f : X → A) : (S.lamp f).speed = √(shannon f) := by
  rw [← (S.lamp f).dist_flow_one (S.beacon X 0),flow_lamp_zero _ _ _ zero_le_one,
    ← S.read_same f 0]
  exact (S.ray_read_zero f).dist_one

theorem speed_lamp_sq (f : X → A) : (S.lamp f).speed ^ 2 = shannon f := by
  rw [speed_lamp, Real.sq_sqrt (shannon_nonneg _)]

theorem flow_lamp (f : X → A) (l : ℝ) (ht : 0 ≤ t) :
    (S.lamp f).flow (S.beacon X l) t = S.read f l (l+t) := by
  refine ((S.lamp f).ray _).unique (S.ray_read f l) (by simp [read_same])
    (C:=dist (S.beacon X l) (S.beacon X 0) + |l| * √(bits X)) ?_ ht
  filter_upwards [eventually_ge_atTop 0] with s hs
  refine (dist_triangle _ ((S.lamp f).flow (S.beacon X 0) s) _).trans
    (add_le_add ((S.lamp f).short ..) ?_)
  rw [S.flow_lamp_zero f _ hs]
  apply le_of_eq
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [S.dist_read f hs (by simpa),mul_pow,sq_abs, Real.sq_sqrt (bits_nonneg _)]
  ring

theorem read_eq_flow (f : X → A) (h : l ≤ u) :
    S.read f l u = (S.lamp f).flow (S.beacon X l) (u-l) := by
  rw [S.flow_lamp _ _ (sub_nonneg.mpr h), add_sub_cancel]

theorem shift_read (f : X → A) (h : l ≤ u) (t : ℝ) :
    (S.read f l u).shift t = S.read f (l+t) (u+t) := by
  rw [S.read_eq_flow _ h, S.read_eq_flow _ (by simpa),
    add_sub_add_right_eq_sub]
  unfold Sky.shift
  rw [Splitter.shift_flow, ← Sky.shift, shift_beacon, add_comm t]

section
variable {f : X → A} {g : X → B}

theorem dist_lamp_determines (d : Determines f g) :
    dist (S.lamp f) (S.lamp g) ^ 2 = shannon f - shannon g := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (((S.lamp f).dist_lim _ (S.beacon X 0) (S.beacon X 0)).pow 2)
    tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [S.flow_lamp_zero _ _ ht.le, div_pow,S.dist_read_determines ht.le d,sub_zero]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]

theorem lamp_congr (h : ∀ x y, f x = f y ↔ g x = g y) : S.lamp f = S.lamp g := by
  have d : Determines f g := fun x y => (h x y).mp
  rw [← dist_eq_zero,← sq_eq_zero_iff, dist_lamp_determines _ d,
    d.eq (fun x y => (h x y).mpr),sub_self]

theorem read_congr (h : ∀ x y, f x = f y ↔ g x = g y) (k : l ≤ u) :
    S.read f l u = S.read g l u := by
  rw [S.read_eq_flow _ k, S.read_eq_flow _ k, S.lamp_congr h]

end

theorem dist_lamp_le (f : X → A) (g : X → B) :
    dist (S.lamp f) (S.lamp g) ≤ √(given g f) + √(given f g) := by
  refine (dist_triangle _ (S.lamp (both f g)) _).trans (add_le_add ?_ ?_)
  · apply (Real.le_sqrt dist_nonneg (given_nonneg ..)).mpr
    have d : Determines (both f g) f := fun _ _ h => congrArg Prod.fst h
    rw [dist_comm, S.dist_lamp_determines d, shannon_swap, chain, add_sub_cancel_right]
  · apply (Real.le_sqrt dist_nonneg (given_nonneg ..)).mpr
    have d : Determines (both f g) g := fun _ _ h => congrArg Prod.snd h
    rw [S.dist_lamp_determines d, chain, add_sub_cancel_right]

theorem dist_read_le (f : X → A) (g : X → B) (h : l ≤ u) :
    dist (S.read f l u) (S.read g l u) ≤
      (u-l) * (√(given g f) + √(given f g)) := by
  rw [S.read_eq_flow _ h, S.read_eq_flow _ h]
  exact ((S.lamp f).dist_flow_le _ _ (sub_nonneg.mpr h)).trans
    (mul_le_mul_of_nonneg_left (S.dist_lamp_le f g) (sub_nonneg.mpr h))


theorem lamp_id : S.lamp (@id X) = (S.central X).dir := by
  refine Direction.ext _ _ (S.beacon X 0) fun t ht => ?_
  rw [flow_lamp_zero _ _ _ ht, S.read_id ht, central_dir, (S.beacon X).pos_flow ht]

@[simp] theorem lamp_const (a : A) : S.lamp (fun _ : X => a) = 0 := by
  rw [← Direction.speed_eq_zero,speed_lamp,shannon_const,Real.sqrt_zero]

theorem dot_lamp (f : X → A) : (S.central X).dot (S.lamp f) = shannon f := by
  have d : Determines id f := fun _ _ h => congrArg f h
  rw [Splitter.dot, speed_central_sq, speed_lamp_sq,
      ← lamp_id,S.dist_lamp_determines d, shannon_id]
  ring

namespace Sky
variable {S} (x : S.Sky X)

theorem lamp_id_flow (ht : 0 ≤ t) :
    (S.lamp id).flow x t = x.shift t := by
  rw [lamp_id,(S.central X).dir_flow x ht, shift]

theorem len_flow (f : X → A) (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).len = x.len + t * shannon f := by
  rw [len, (S.central X).coord_flow _ _ _ ht, dot_lamp]
  rfl

theorem h_congr {f : X → A} {g : X → B}
    (p : ∀ x y, f x = f y ↔ g x = g y) : x.h f = x.h g := by
  rw [h_def,h_def,S.lamp_congr p]

@[simp] theorem h_id : x.h id = -x.len := by
  rw [h_def,lamp_id,central_dir,x.len_pos_bus, neg_neg]


@[simp] theorem h_const (a : A) : x.h (fun _ => a) = 0 := by simp [h_def]

variable (x' : S.Sky X) (f : X → A)

@[simp] theorem h_shift (t : ℝ) : (x.shift t).h f = x.h f - t * shannon f := by
  rw [h_def,h_def, shift, Splitter.bus_shift, dot_lamp]

theorem h_sub : x.h f - x'.h f = (S.lamp f).bus x' x := by
  simp only [h_def]
  exact Direction.bus_sub ..

theorem h_flow (ht : 0 ≤ t) :
    ((S.lamp f).flow x t).h f = x.h f - t * shannon f := by
  rw [h_def,h_def,(S.lamp f).bus_flow _ _ ht,speed_lamp_sq]

theorem prox_h (ht : 0 ≤ t) :
    dist x ((S.lamp f).flow x' t) ^ 2 ≤
    dist x x' ^ 2 + 2*t*(x.h f - x'.h f) + t^2 * shannon f := by
  rw [h_sub,← S.speed_lamp_sq f]
  exact Direction.prox _ _ _ ht


theorem h_mix (ht : t ∈ Icc (0 : ℝ) 1) :
    (mix t x x').h f ≤ (1-t) * x.h f + t * x'.h f := by
  simp only [h_def]
  exact Direction.bus_mix _ _ _ _ ht

theorem abs_h_sub :
    |x.h f - x'.h f| ≤ √(shannon f) * dist x x' := by
  rw [h_sub, ← speed_lamp S f, dist_comm]
  exact Direction.bus_abs ..

theorem lipschitz_h :
    LipschitzWith ⟨√(shannon f), by positivity⟩ (fun x : S.Sky X => x.h f) :=
  .of_dist_le_mul fun a b => a.abs_h_sub b f

@[fun_prop] theorem continuous_h :
    Continuous (fun x : S.Sky X => x.h f) :=
  (lipschitz_h f).continuous

theorem h_diff (g : X → B) :
    |(x.h f - x'.h f) - (x.h g - x'.h g)| ≤ dist (S.lamp f) (S.lamp g) * dist x x' := by
  rw [h_sub,h_sub,dist_comm x]
  exact Direction.bus_diff ..

end Sky

@[simp] theorem h_beacon (f : X → A) (l : ℝ) :
    (S.beacon X l).h f = -(l * shannon f) := by
  have e : (S.beacon X 0).h f = 0 := by simp [Sky.h_def]
  simpa [e] using (S.beacon X 0).h_shift f l

theorem h_read (f : X → A) (h : l ≤ u) :
    (S.read f l u).h f = -(u * shannon f) := by
  rw [S.read_eq_flow _ h,Sky.h_flow _ _ (sub_nonneg.mpr h),h_beacon]
  ring

theorem len_read (f : X → A) (h : l ≤ u) :
    (S.read f l u).len = l * bits X + (u-l)*shannon f := by
  rw [S.read_eq_flow _ h,Sky.len_flow _ _ (sub_nonneg.mpr h),len_beacon]

theorem perm_read_pre (f : Y → A) (e : X ≃ Y) (h : l ≤ u) :
    e ◂ₛ S.read (fun x => f (e x)) l u = S.read f l u := by
  rw [S.read_pre _ _ h,Sky.perm_perm_symm]

theorem perm_read (f : X → A) (e : X ≃ Y) (h : l ≤ u) :
    e ◂ₛ S.read f l u = S.read (fun y => f (e.symm y)) l u := by
  rw [S.read_pre _ _ h,Equiv.symm_symm]

namespace Sky
variable {S}

theorem perm_flow_pre (x : S.Sky X) (f : Y → A) (e : X ≃ Y) (t : ℝ) :
    e ◂ₛ (S.lamp (fun a => f (e a))).flow x t =
      (S.lamp f).flow (e ◂ₛ x) t := by
  refine Direction.map_flow _ _ _ (isometry_perm e).continuous (isometry_perm e).catMix
    (S.beacon X 0) ?_ _ _
  intro s hs
  rw [perm_beacon,flow_lamp_zero _ _ _ hs,flow_lamp_zero _ _ _ hs,perm_read_pre _ _ _ hs]

theorem perm_flow (x : S.Sky X) (f : X → A) (e : X ≃ Y) (t : ℝ) :
    e ◂ₛ (S.lamp f).flow x t = (S.lamp (fun b => f (e.symm b))).flow (e ◂ₛ x) t := by
  rw [← perm_flow_pre]
  simp

theorem h_perm (x : S.Sky X) (e : X ≃ Y) (f : Y → A) :
    (e ◂ₛ x).h f = x.h (fun a => f (e a)) := by
  simp only [h_def]
  rw [← S.perm_beacon e]
  exact Direction.bus_map _ _ (isometry_perm e) (fun x => x.perm_flow_pre f e) _ _

variable (x : S.Sky X) (y : S.Sky Y)

theorem flow_prod (f : X → A) (g : Y → B) (t : ℝ) :
    (S.lamp (Prod.map f g)).flow (x ⊗ₛ y) t =
      (S.lamp f).flow x t ⊗ₛ (S.lamp g).flow y t := by
  refine (((S.lamp f).prod (S.lamp g)).map_flow (S.lamp (Prod.map f g))
    _ isTensor.isometry.continuous isTensor.isometry.catMix
    (WithLp.toLp _ (S.beacon X 0,S.beacon Y 0)) ?_
    (WithLp.toLp _ (x,y)) t).symm
  intro s hs
  simp [Direction.prod_flow,ten_beacon,S.flow_lamp_zero _ _ hs,S.read_prod _ _ hs]

theorem h_prod (f : X → A) (g : Y → B) :
    (x ⊗ₛ y).h (Prod.map f g) = x.h f + y.h g := by
  have k := ((S.lamp f).prod (S.lamp g)).bus_map (S.lamp (Prod.map f g))
    isTensor.isometry (fun p _ => (flow_prod p.fst p.snd f g _).symm)
    (WithLp.toLp _ (S.beacon X 0,S.beacon Y 0)) (WithLp.toLp _ (x,y))
  simpa [h_def,ten_beacon] using k

end Sky

variable (X Y)

theorem lamp_left (f : X → A) :
    S.lamp (fun z : X × Y => f z.1) = S.lamp (Prod.map f (fun _ => ())) :=
  S.lamp_congr (by simp)

theorem read_left (f : X → A) (h : l ≤ u) :
    S.read (fun z : X × Y => f z.1) l u = S.read f l u ⊗ₛ S.beacon Y l := by
  rw [S.read_congr (g:=Prod.map f (fun _ => ())) (by simp) h, S.read_prod _ _ h,
      S.read_const _ h]

theorem read_fst (h : l ≤ u) :
    S.read Prod.fst l u = S.beacon X u ⊗ₛ S.beacon Y l :=
  (S.read_left X Y id h).trans (by rw [S.read_id h])

theorem shannon_proj_fst : shannon (@Prod.fst X Y) = bits X :=
  (Info.shannon_fst (Y:=Y) (@id X)).trans shannon_id

theorem speed_lamp_fst_sq : (S.lamp (@Prod.fst X Y)).speed ^ 2 = bits X := by
  rw [speed_lamp_sq,shannon_proj_fst]

variable {X Y}
namespace Sky
variable {S} (x : S.Sky X) (y : S.Sky Y)

theorem flow_left (f : X → A) (t : ℝ) :
    (S.lamp (fun z => f z.1)).flow (x ⊗ₛ y) t = (S.lamp f).flow x t ⊗ₛ y := by
  rw [lamp_left,flow_prod,lamp_const,Direction.zero_flow]

theorem flow_fst (ht : 0 ≤ t) :
    (S.lamp Prod.fst).flow (x ⊗ₛ y) t = x.shift t ⊗ₛ y :=
  (x.flow_left y id t).trans (by rw [x.lamp_id_flow ht])

theorem h_left (f : X → A) :
    (x ⊗ₛ y).h (fun z => f z.1) = x.h f := by
  rw [(x ⊗ₛ y).h_congr (g:=Prod.map f (fun _ => ())) (by simp),h_prod,h_const,add_zero]

@[simp] theorem h_fst : (x ⊗ₛ y).h Prod.fst = -x.len :=
  (x.h_left y id).trans (h_id _)

end Sky

variable (X Y)

theorem lamp_right (f : Y → A) :
    S.lamp (fun z : X × Y => f z.2) = S.lamp (Prod.map (fun _ => ()) f) :=
  S.lamp_congr (by simp)

theorem read_right (f : Y → A) (h : l ≤ u) :
    S.read (fun z : X × Y => f z.2) l u = S.beacon X l ⊗ₛ S.read f l u := by
  rw [S.read_congr (g:=Prod.map (fun _ => ()) f) (by simp) h, S.read_prod _ _ h,
      S.read_const _ h]

theorem read_snd (h : l ≤ u) :
    S.read Prod.snd l u = S.beacon X l ⊗ₛ S.beacon Y u :=
  (S.read_right X Y id h).trans (by rw [S.read_id h])

theorem shannon_proj_snd : shannon (@Prod.snd X Y) = bits Y :=
  (Info.shannon_snd (X:=X) (@id Y)).trans shannon_id

theorem speed_lamp_snd_sq : (S.lamp (@Prod.snd X Y)).speed ^ 2 = bits Y := by
  rw [speed_lamp_sq,shannon_proj_snd]

variable {X Y}
namespace Sky
variable {S} (x : S.Sky X) (y : S.Sky Y)

theorem flow_right (f : Y → A) (t : ℝ) :
    (S.lamp (fun z => f z.2)).flow (x ⊗ₛ y) t = x ⊗ₛ (S.lamp f).flow y t := by
  rw [lamp_right,flow_prod,lamp_const,Direction.zero_flow]

theorem flow_snd (ht : 0 ≤ t) :
    (S.lamp Prod.snd).flow (x ⊗ₛ y) t = x ⊗ₛ y.shift t :=
  (x.flow_right y id t).trans (by rw [y.lamp_id_flow ht])

theorem h_right (f : Y → A) :
    (x ⊗ₛ y).h (fun z => f z.2) = y.h f := by
  rw [(x ⊗ₛ y).h_congr (g:=Prod.map (fun _ => ()) f) (by simp),h_prod,h_const,zero_add]

@[simp] theorem h_snd : (x ⊗ₛ y).h Prod.snd = -y.len :=
  (x.h_right y id).trans (h_id _)

end Sky


namespace Sky
variable {Z C : Type} [Finite Z] [Nonempty Z] {S}
variable {z : S.Sky Z} {x : S.Sky X} {y : S.Sky Y} {k : Z → C}

theorem h_rewire (e : Z ≃ X) (d : e ◂ₛ z = x) {f : X → A}
    (p : ∀ a b, k a = k b ↔ f (e a) = f (e b)) :
    z.h k = x.h f := by
  rw [← d,h_perm]
  exact z.h_congr p

theorem h_rewire_prod (e : Z ≃ X × Y) (d : e ◂ₛ z = x ⊗ₛ y)
    {f : X → A} {g : Y → B}
    (p : ∀ a b, k a = k b ↔ f (e a).1 = f (e b).1 ∧ g (e a).2 = g (e b).2) :
    z.h k = x.h f + y.h g := by
  rw [← h_prod]
  exact h_rewire e d (fun a b => by rw [Prod.ext_iff]; exact p a b)

theorem h_strip (e : Z ≃ X × Y) (y : S.Sky Y) (d : e ◂ₛ z = x ⊗ₛ y) {f : X → A}
    (p : ∀ a b, k a = k b ↔ f (e a).1 = f (e b).1) :
    z.h k = x.h f := by
  rw [← h_left x y]
  exact h_rewire e d p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
