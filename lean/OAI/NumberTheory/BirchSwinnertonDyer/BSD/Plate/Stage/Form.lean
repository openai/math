module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Blade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageOps

/-!
# Unrestricted differential forms on smooth manifolds

The pointwise families; no smoothness assumption. A form assigns a blade
to each tangent space. We can therefore pull it back along a smooth
map and check regularity locally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage

open Filter Set Function TopologicalSpace Module
open scoped Topology ContDiff ComplexConjugate

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {M : Stage X} {N : Stage Y} {P : Stage Z}
variable {x : X} {y : Y} {f : X → Y} {g : Y → X}

variable (M) in
/-- A complex-valued differential form, no smoothness assumed. -/
abbrev Form := ∀ x, Blade (M.Tx x)

variable {i j : ℤ} {a b : M.Form}

section
variable (M)

/-- Total grading. -/
def total : Tint M.Form := Tint.pi (fun _ => Blade.total) (by
  obtain ⟨n,h⟩ := M.finrank_bound
  exact ⟨_,fun x => Blade.total_bound (Int.ofNat_le.mpr (h x))⟩)

abbrev part (i : ℤ) : M.Form →ₗ[ℂ] M.Form := M.total.part i

abbrev Deg (i : ℤ) (a : M.Form) : Prop := M.total.Deg i a

lemma part_apply (i a x) : M.part i a x = Blade.part i (a x) := rfl

lemma deg_iff {a} : M.Deg i a ↔ M.part i a = a := .rfl
lemma deg_iff_forall {a} : M.Deg i a ↔ ∀ x, Blade.Deg i (a x) := funext_iff

lemma deg_zero (i) : M.Deg i 0 := M.total.deg_zero _
lemma deg_one : M.Deg 0 1 := M.total.deg_one
lemma deg_part (i a) : M.Deg i (M.part i a) := M.total.deg_part _ _

lemma total_bound {n : ℤ} (h : ∀ x, (M.dim x : ℤ) ≤ n) :
    M.total.Bound (Finset.Icc 0 n) := by
  intro i hi a
  exact funext fun x => Blade.total_bound (h x) i hi _

lemma part_ext {a b} (h : ∀ i, M.part i a = M.part i b) : a = b := M.total.part_ext h

lemma part_eq_zero_of_lt (h : ∀ x, (M.dim x : ℤ) < i) (a) : M.part i a = 0 :=
  funext fun x => Blade.part_eq_zero_of_lt (h x) _

lemma sum_part {n : ℤ} (h : ∀ x, (M.dim x : ℤ) ≤ n) (a) :
    ∑ i ∈ Finset.Icc 0 n, M.part i a = a :=
  M.total.sum_part fun i hi => M.total_bound h i hi a

lemma mix_apply (f a x) : M.total.mix f a x = Blade.total.mix f (a x) := Tint.pi_mix ..
lemma tail_apply (p a x) : M.total.tail p a x = Blade.total.tail p (a x) := Tint.pi_tail ..

/-- Parity. -/
def odd : M.Form →ₐ[ℂ] M.Form := AlgHom.pi fun x => Blade.odd.comp (Pi.evalAlgHom ℂ _ x)

/-- Conjugation. -/
def bar : M.Form →ₐ[ℝ] M.Form := AlgHom.pi fun x => Blade.bar.comp (Pi.evalAlgHom ℝ _ x)

lemma odd_apply (a x) : M.odd a x = Blade.odd (a x) := rfl
lemma bar_apply (a x) : M.bar a x = Blade.bar (a x) := rfl

lemma odd_odd (a) : M.odd (M.odd a) = a := funext fun _ => Blade.odd_odd _
lemma bar_bar (a) : M.bar (M.bar a) = a := funext fun _ => Blade.bar_bar _
lemma bar_odd (a) : M.bar (M.odd a) = M.odd (M.bar a) := funext fun _ => Blade.bar_odd _

lemma bar_smul (z : ℂ) (a) : M.bar (z • a) = conj z • M.bar a :=
  funext fun _ => Blade.bar_smul ..

lemma odd_part (i a) : M.odd (M.part i a) = M.part i (M.odd a) :=
  funext fun _ => Blade.odd_part ..

lemma bar_part (i a) : M.bar (M.part i a) = M.part i (M.bar a) :=
  funext fun _ => Blade.bar_part ..

end

lemma Deg.apply (ha : M.Deg i a) (x) : Blade.Deg i (a x) :=
  M.deg_iff_forall.mp ha x

lemma Deg.bar (ha : M.Deg i a) : M.Deg i (M.bar a) := by
  rw [deg_iff,← bar_part,ha.eq]

lemma Deg.odd (ha : M.Deg i a) : M.Deg i (M.odd a) := by
  rw [deg_iff,← odd_part,ha.eq]

variable (M) in
lemma odd_of_deg {a} (ha : M.Deg i a) : M.odd a = (-1:ℂ)^i • a :=
  funext fun x => Blade.odd_of_deg (ha.apply x)

variable (M) in
lemma mul_comm_of_deg {a b} (ha : M.Deg i a) (hb : M.Deg j b) :
    a * b = (-1:ℂ)^(i*j) • (b*a) :=
  funext fun x => Blade.mul_comm_of_deg (ha.apply x) (hb.apply x)

variable (M) in
lemma odd_eq_mix (a) : M.odd a = M.total.mix (fun i => (-1:ℂ)^i) a := by
  induction a using M.total.induction with
  | deg => rw [Tint.mix_deg _ _ ‹_›,odd_of_deg _ ‹_›]
  | add => simp [*]

section
variable (M)

/-- Inclusion of functions as 0-forms. -/
def fn : (X → ℂ) →ₐ[ℂ] M.Form := IsScalarTower.toAlgHom ℂ (X → ℂ) M.Form

/-- Projection to functions. -/
def scalar : M.Form →ₐ[ℂ] (X → ℂ) := AlgHom.pi fun x =>
  Blade.scalar.comp (Pi.evalAlgHom ℂ _ x)

lemma fn_apply (u x) : M.fn u x = u x • 1 := (Algebra.smul_def _ _).trans (mul_one _) |>.symm

lemma scalar_apply (a x) : M.scalar a x = Blade.scalar (a x) := rfl

lemma scalar_fn (u) : M.scalar (M.fn u) = u := by
  funext x; simp [scalar_apply,fn_apply]

lemma fn_injective : Injective M.fn := LeftInverse.injective M.scalar_fn

lemma fn_apply_inj (u v x) : M.fn u x = M.fn v x ↔ u x = v x := by
  simp [fn_apply, smul_left_inj]

lemma part_zero (a) : M.part 0 a = M.fn (M.scalar a) := by
  funext x; rw [part_apply,Blade.part_zero,fn_apply,scalar_apply]

lemma deg_fn (u) : M.Deg 0 (M.fn u) := by rw [deg_iff,part_zero,scalar_fn]

lemma scalar_bar (a x) : M.scalar (M.bar a) x = conj (M.scalar a x) := Blade.scalar_bar _
lemma scalar_odd (a) : M.scalar (M.odd a) = M.scalar a := funext fun _ => Blade.scalar_odd _

lemma bar_fn (u) : M.bar (M.fn u) = M.fn (fun x => conj (u x)) := by
  funext x; simp [bar_apply,fn_apply,Blade.bar_smul]

lemma odd_fn (u) : M.odd (M.fn u) = M.fn u := by
  rw [odd_of_deg M (M.deg_fn u)]; simp

lemma fn_const (c) : M.fn (fun _ => c) = c • 1 := funext fun _ => M.fn_apply ..

lemma fn_mul (u) (a) : M.fn u * a = u • a := (Algebra.smul_def u a).symm
lemma mul_fn (a) (u) : a * M.fn u = u • a := (Algebra.commutes u a).symm.trans (M.fn_mul u a)
lemma fn_comm (u a) : M.fn u * a = a * M.fn u := Algebra.commutes ..

lemma part_smul_fn (i) (u : X → ℂ) (a) : M.part i (u • a) = u • M.part i a :=
  funext fun x => map_smul (Blade.part i) (u x) (a x)

lemma odd_smul_fn (u : X → ℂ) (a) : M.odd (u • a) = u • M.odd a :=
  funext fun x => map_smul Blade.odd (u x) (a x)

lemma scalar_smul_fn (u : X → ℂ) (a) : M.scalar (u • a) = u * M.scalar a := by
  rw [← M.fn_mul, map_mul, scalar_fn]

lemma bar_smul_fn (u : X → ℂ) (a) : M.bar (u • a) = (fun x => conj (u x)) • M.bar a :=
  funext fun _ => Blade.bar_smul ..

end

lemma Deg.smul_fn (ha : M.Deg i a) (u : X → ℂ) : M.Deg i (u • a) := by
  rw [deg_iff,part_smul_fn,ha.eq]

variable (M) in
lemma of_mul {a} (ha : M.Deg 1 a) (b) : a * b = M.odd b * a := by
  funext x
  rw [Pi.mul_apply,Pi.mul_apply,odd_apply,← (ha.apply x).eq,Blade.part_one_read,Blade.of_mul]

variable (M) in
lemma mul_of (a) {b} (hb : M.Deg 1 b) : a * b = b * M.odd a := by
  rw [M.of_mul hb,odd_odd]

variable (M) in
lemma sq_of {a} (ha : M.Deg 1 a) : a * a = 0 := by
  funext x; rw [Pi.mul_apply,← (ha.apply x).eq,Blade.part_one_read,Blade.of_sq]; rfl

/-! ## Pullback -/

section
variable (M N)

/-- Pointwise pullback along a map. Functorial for smooth maps. -/
def pull (f : X → Y) : N.Form →ₐ[ℂ] M.Form :=
  AlgHom.pi fun x => (Blade.pull (M.D N f x)).comp (Pi.evalAlgHom ℂ _ (f x))

lemma pull_apply (f a x) : M.pull N f a x = Blade.pull (M.D N f x) (a (f x)) := rfl

/-- Alternate pullback formula if `f x` not syntactically as desired. -/
lemma pull_DTo (he : f x = y) (a) :
    M.pull N f a x = Blade.pull (M.DTo N f x y) (a y) := by
  cases he; rfl

lemma pull_fn (f u) : M.pull N f (N.fn u) = M.fn (fun x => u (f x)) := by
  funext x; rw [pull_apply,fn_apply,map_smul,map_one,fn_apply]

lemma scalar_pull (f a) : M.scalar (M.pull N f a) = fun x => N.scalar a (f x) :=
  funext fun _ => Blade.scalar_pull ..

lemma pull_smul_fn (f) (u : Y → ℂ) (a) :
    M.pull N f (u • a) = (fun x => u (f x)) • M.pull N f a := by
  rw [← N.fn_mul,map_mul,pull_fn,fn_mul]

lemma pull_part (f i a) : M.pull N f (N.part i a) = M.part i (M.pull N f a) :=
  funext fun _ => Blade.pull_part ..

lemma pull_odd (f a) : M.pull N f (N.odd a) = M.odd (M.pull N f a) :=
  funext fun _ => Blade.pull_odd ..

lemma pull_bar (f a) : M.pull N f (N.bar a) = M.bar (M.pull N f a) :=
  funext fun _ => Blade.pull_bar ..

lemma pull_id (a) : M.pull M (fun x => x) a = a := by
  funext x; rw [pull_apply,D_id,Blade.pull_id]

lemma pull_const (c a) : M.pull N (fun _ => c) a = N.scalar a c • 1 := by
  funext x; rw [pull_apply,D_const,scalar_apply,Pi.smul_apply,Pi.one_apply]
  induction a c using Blade.induction with
  | scalar => simp
  | add => simp [*,add_smul]
  | mul => simp [Blade.pull_of,Blade.scalar_of]

lemma pull_eq {a b} (he : a (f x) = b (f x)) : M.pull N f a x = M.pull N f b x := by
  rw [pull_apply,pull_apply,he]

lemma pull_congr {f' : X → Y} (he : f =ᶠ[𝓝 x] f') (a) :
    M.pull N f a x = M.pull N f' a x := by
  rw [M.pull_DTo N he.self_of_nhds,M.DTo_congr N he]
  rfl
end

variable (M) in
lemma Deg.pull {c} (hc : N.Deg i c) (f : X → Y) : M.Deg i (M.pull N f c) := by
  rw [deg_iff,← pull_part,hc.eq]

variable {p : Y → Z}

lemma SmoothAt.pull_pull (hf : M.SmoothAt N f x) (hp : N.SmoothAt P p (f x)) (c) :
    M.pull N f (N.pull P p c) x = M.pull P (fun x => p (f x)) c x := by
  rw [pull_apply,pull_apply,pull_apply,Blade.pull_pull,hf.D_trans hp]

lemma Smooth.pull_pull (hf : M.Smooth N f) (hp : N.Smooth P p) (c) :
    M.pull N f (N.pull P p c) = M.pull P (fun x => p (f x)) c :=
  funext fun x => (hf x).pull_pull (hp _) _

lemma LocalIso.pull_left (h : M.LocalIso N f g x) (a) :
    M.pull N f (N.pull M g a) x = a x := by
  rw [h.smooth.pull_pull h.smooth_inv,M.pull_congr M (f := fun x => g (f x)) (f' := fun x => x) h.left,M.pull_id]

lemma LocalIso.pull_right (h : M.LocalIso N f g x) (a) :
    N.pull M g (M.pull N f a) (f x) = a (f x) :=
  h.symm.pull_left a

variable (M N) in
lemma pull_eq_iff (hs : Surjective (M.D N f x)) {c e} :
    M.pull N f c x = M.pull N f e x ↔ c (f x) = e (f x) := by
  rw [pull_apply,pull_apply]
  refine ⟨fun he => Blade.alt_ext fun n v => ?_,congrArg _⟩
  choose w hw using fun i => hs (v i)
  rw [← show _ ∘ w = v from funext hw,← Blade.alt_pull,← Blade.alt_pull,he]

lemma LocalIso.pull_eq_iff (h : M.LocalIso N f g x) {c e} :
    M.pull N f c x = M.pull N f e x ↔ c (f x) = e (f x) :=
  M.pull_eq_iff N h.bijective.surjective

variable (N) in
lemma pull_lift [T2Space X] [SecondCountableTopology X] (hf : IsLocalHomeomorph f) (a) :
    (N.lift hf).pull N f a = fun x => a (f x) := by
  funext x; rw [pull_apply,D_lift]; exact Blade.pull_id _

variable (M) in
lemma pull_cut (U : Opens X) (a) :
    (M.cut U).pull M Subtype.val a = fun x : U => a x := by
  funext x; rw [pull_apply,D_cut]; exact Blade.pull_id _

variable (M N) in
lemma pull_fromCut (U : Opens X) (f : X → Y) (a) :
    (M.cut U).pull N (fun x => f x) a = fun x : U => M.pull N f a x := by
  funext x; rw [pull_apply,D_fromCut]; rfl

variable (M N) in
lemma pull_toCut (U : Opens Y) (f : X → U) (a : N.Form) :
    M.pull (N.cut U) f (fun y => a y) = M.pull N (fun x => f x) a := rfl

variable (M N) in
lemma pull_fst (a) (p : X × Y) :
    (M.prod N).pull M Prod.fst a p = Blade.pull (LinearMap.fst ..) (a p.1) := by
  rw [pull_apply,D_fst]

variable (M N) in
lemma pull_snd (a) (p : X × Y) :
    (M.prod N).pull N Prod.snd a p = Blade.pull (LinearMap.snd ..) (a p.2) := by
  rw [pull_apply,D_snd]

/-! ## Equality of germs -/

variable (M) in
/-- Forms agree near a point; an abbreviation for `∀ᶠ`. -/
abbrev Agree (x : X) (a b : M.Form) : Prop := ∀ᶠ y in 𝓝 x, a y = b y

namespace Agree
variable {c e : M.Form}

lemma eq (h : M.Agree x a b) : a x = b x := h.self_of_nhds

lemma eventually (h : M.Agree x a b) : ∀ᶠ y in 𝓝 x, M.Agree y a b :=
  eventually_eventually_nhds.mpr h

lemma refl (a : M.Form) : M.Agree x a a := Eventually.of_forall fun _ => rfl

lemma symm (h : M.Agree x a b) : M.Agree x b a :=
  h.mono fun _ => Eq.symm

lemma trans (h : M.Agree x a b) (k : M.Agree x b c) : M.Agree x a c :=
  h.mp (k.mono fun _ h' e => e.trans h')

lemma add (h : M.Agree x a b) (k : M.Agree x c e) : M.Agree x (a+c) (b+e) :=
  (h.and k).mono fun _ u => congrArg₂ _ u.1 u.2

lemma neg (h : M.Agree x a b) : M.Agree x (-a) (-b) :=
  h.mono fun _ => congrArg Neg.neg

lemma sub (h : M.Agree x a b) (k : M.Agree x c e) : M.Agree x (a-c) (b-e) :=
  (h.and k).mono fun _ u => congrArg₂ _ u.1 u.2

lemma sub_zero_iff : M.Agree x (a-b) 0 ↔ M.Agree x a b := by simp [Agree,sub_eq_zero]

lemma mul (h : M.Agree x a b) (k : M.Agree x c e) : M.Agree x (a*c) (b*e) :=
  (h.and k).mono fun _ u => congrArg₂ _ u.1 u.2

lemma smul (h : M.Agree x a b) (z : ℂ) : M.Agree x (z • a) (z • b) :=
  h.mono fun _ => congrArg (z • ·)

lemma smul_fn (h : M.Agree x a b) {u v : X → ℂ} (hu : u =ᶠ[𝓝 x] v) :
    M.Agree x (u • a) (v • b) :=
  (hu.and h).mono fun _ s => congrArg₂ _ s.1 s.2

lemma part (h : M.Agree x a b) (i) : M.Agree x (M.part i a) (M.part i b) :=
  h.mono fun _ => congrArg (Blade.part i)

lemma odd (h : M.Agree x a b) : M.Agree x (M.odd a) (M.odd b) :=
  h.mono fun _ => congrArg Blade.odd

lemma bar (h : M.Agree x a b) : M.Agree x (M.bar a) (M.bar b) :=
  h.mono fun _ => congrArg Blade.bar

lemma scalar (h : M.Agree x a b) : M.scalar a =ᶠ[𝓝 x] M.scalar b :=
  h.mono fun _ => congrArg Blade.scalar

lemma pull {u v} (h : N.Agree (f x) u v) (hf : M.SmoothAt N f x) :
    M.Agree x (M.pull N f u) (M.pull N f v) :=
  (hf.continuousAt.eventually h).mono fun _ => M.pull_eq N
end Agree

variable (M) in
lemma agree_fn {u v} : M.Agree x (M.fn u) (M.fn v) ↔ u =ᶠ[𝓝 x] v := by
  simp [Agree,fn_apply_inj, Filter.EventuallyEq]

variable (M N) in
lemma agree_pull_congr {f' : X → Y} (h : f =ᶠ[𝓝 x] f') (a) :
    M.Agree x (M.pull N f a) (M.pull N f' a) :=
  (eventually_eventually_nhds.mpr h).mono fun _ he => M.pull_congr N he _

lemma SmoothAt.agree_pull_pull (hf : M.SmoothAt N f x) (hp : N.SmoothAt P p (f x)) (a) :
    M.Agree x (M.pull N f (N.pull P p a)) (M.pull P (fun x => p (f x)) a) := by
  filter_upwards [hf.eventually, hf.continuousAt.eventually hp.eventually]
    with _ h k using h.pull_pull k _

lemma LocalIso.agree_left (h : M.LocalIso N f g x) (a) :
    M.Agree x (M.pull N f (N.pull M g a)) a :=
  h.eventually.mono fun _ k => k.pull_left _

lemma LocalIso.agree_right (h : M.LocalIso N f g x) (a) :
    N.Agree (f x) (N.pull M g (M.pull N f a)) a :=
  h.symm.agree_left a

lemma LocalIso.agree_iff (h : M.LocalIso N f g x) {u v} :
    N.Agree (f x) u v ↔ M.Agree x (M.pull N f u) (M.pull N f v) := by
  refine ⟨(·.pull h.smooth),fun k => ?_⟩
  have k' := Agree.pull (by rwa [h.eq]) h.smooth_inv (u := M.pull N f u) (v := M.pull N f v)
  exact (h.agree_right u).symm.trans (k'.trans (h.agree_right v))

variable (M) in
lemma agree_part_iff {a b} :
    (∀ i, M.Agree x (M.part i a) (M.part i b)) ↔ M.Agree x a b := by
  refine ⟨fun h => ?_,fun k => k.part⟩
  obtain ⟨n,hn⟩ := M.dim_bound
  have h' (z) := Int.ofNat_le.mpr (hn z)
  rw [← M.sum_part h' a,← M.sum_part h' b]
  filter_upwards [(eventually_all_finset (Finset.Icc 0 (n:ℤ))).mpr (fun i _ => h i)] with z hz
  rw [Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
