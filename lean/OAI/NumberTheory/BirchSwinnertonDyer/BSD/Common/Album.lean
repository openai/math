module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineGen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BddArrays
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- A family of slots for simultaneous estimates (e.g., adelic).
Each slot has a label (e.g., a place) and target valued field.
Bounds may depend on the label, with finite support in the labels. -/
structure Album (K : Type) [Field K] where
  V : Type
  I : Type
  v : I → V
  F : I → Type
  [normed : ∀ i, NormedField (F i)]
  embed : ∀ i, K →+* F i
  add_bound : ∃ c : V →₀ ℝ, ∀ i (x y : F i),
    ‖x+y‖ ≤ Real.exp (c (v i)) * max ‖x‖ ‖y‖
  const_bound (a : K) : ∃ c : V →₀ ℝ, ∀ i, ‖embed i a‖ ≤ Real.exp (c (v i))

namespace Album

attribute [instance] normed

variable {K : Type} [Field K] (D : Album K)

/-- Bounded errors. -/
def Tame (z : D.I → ℝ) : Prop :=
  ∃ c : D.V →₀ ℝ, ∀ i, |z i| ≤ c (D.v i)

lemma tame_zero : D.Tame (fun _ => 0) :=
  ⟨0, fun _ => by simp⟩

namespace Tame

variable {D} {x y : D.I → ℝ}

lemma mono (h : D.Tame x) (e : ∀ i, |y i| ≤ |x i|) : D.Tame y :=
  h.imp fun _ a i => (e i).trans (a i)

lemma congr (h : D.Tame x) (e : ∀ i, x i = y i) : D.Tame y :=
  funext e ▸ h

lemma neg (h : D.Tame x) : D.Tame (fun i => -x i) :=
  h.mono fun _ => (abs_neg _).le

lemma add (h : D.Tame x) (g : D.Tame y) : D.Tame (fun i => x i + y i) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,g⟩ := g
  exact ⟨c+d, fun i => (abs_add_le ..).trans (add_le_add (h i) (g i))⟩

lemma sub (h : D.Tame x) (g : D.Tame y) : D.Tame (fun i => x i - y i) :=
  h.add g.neg

lemma mul (h : D.Tame x) (t : ℝ) : D.Tame (fun i => t * x i) := by
  obtain ⟨c,h⟩ := h
  exact ⟨|t| • c, fun i => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))⟩

end Tame

/-- Arrays, bounded in every label and integral in almost all labels. -/
structure R where
  val : ∀ i, D.F i
  bound : ∃ c : D.V →₀ ℝ, ∀ i, ‖val i‖ ≤ Real.exp (c (D.v i))

def subring : Subring (∀ i, D.F i) where
  carrier := {x | ∃ c : D.V →₀ ℝ, ∀ i, ‖x i‖ ≤ Real.exp (c (D.v i))}
  zero_mem' := ⟨0, fun _ => by simp⟩
  one_mem' := ⟨0, fun _ => by simp⟩
  mul_mem' := by
    rintro x y ⟨c,h⟩ ⟨d,g⟩
    refine ⟨c+d, fun i => ?_⟩
    rw [Finsupp.add_apply, Real.exp_add, Pi.mul_apply, norm_mul]
    exact mul_le_mul (h i) (g i) (norm_nonneg _) (Real.exp_pos _).le
  neg_mem' := by rintro x ⟨c,h⟩; exact ⟨c, fun i => (norm_neg _).trans_le (h i)⟩
  add_mem' := by
    rintro x y ⟨c,h⟩ ⟨d,g⟩
    obtain ⟨a,ha⟩ := D.add_bound
    refine ⟨a + (c ⊔ d), fun i => (ha i _ _).trans ?_⟩
    rw [Finsupp.add_apply, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (max_le ((h i).trans (Real.exp_le_exp.mpr le_sup_left))
      ((g i).trans (Real.exp_le_exp.mpr le_sup_right))) (Real.exp_pos _).le

def equiv : D.R ≃ D.subring where
  toFun x := ⟨x.val,x.bound⟩
  invFun x := ⟨x.val,x.property⟩

instance : CommRing D.R := D.equiv.commRing

def ev (i : D.I) : D.R →+* D.F i where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ext {x y : D.R} (h : ∀ i, D.ev i x = D.ev i y) : x = y :=
  D.equiv.injective (Subtype.ext (funext h))

def base : K →+* D.R where
  toFun x := ⟨_, D.const_bound x⟩
  map_one' := D.ext fun i => map_one (D.embed i)
  map_mul' _ _ := D.ext fun i => map_mul (D.embed i) _ _
  map_zero' := D.ext fun i => map_zero (D.embed i)
  map_add' _ _ := D.ext fun i => map_add (D.embed i) _ _

lemma comm (i) : (D.ev i).comp D.base = D.embed i := rfl

lemma bound (x : D.R) : ∃ c : D.V →₀ ℝ, ∀ i, ‖D.ev i x‖ ≤ Real.exp (c (D.v i)) :=
  x.bound

lemma tame_unit {x : D.R} (hx : IsUnit x) : D.Tame (fun i => Real.log ‖D.ev i x‖) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨c,h⟩ := D.bound u
  obtain ⟨d,g⟩ := D.bound ↑(u⁻¹)
  refine ⟨d ⊔ c, fun i => ?_⟩
  have log (z : D.Rˣ) {t : ℝ} :=
    Real.log_le_iff_le_exp (y := t) (norm_pos_iff.mpr ((z.isUnit.map (D.ev i)).ne_zero))
  rw [abs_le', Finsupp.sup_apply]
  have := (log u⁻¹).mpr (g i)
  rw [show D.ev i ↑(u⁻¹) = (D.ev i u)⁻¹ from
      Units.val_inv_eq_inv_val (Units.map (D.ev i).toMonoidHom u), norm_inv, Real.log_inv] at this
  exact ⟨le_sup_of_le_right ((log u).mpr (h i)), le_sup_of_le_left this⟩

lemma lift_unit (u : ∀ i, (D.F i)ˣ) (h : D.Tame (fun i => Real.log ‖(u i : D.F i)‖)) :
    ∃ a : D.Rˣ, ∀ i, Units.map (D.ev i).toMonoidHom a = u i := by
  obtain ⟨c,h⟩ := h
  refine ⟨⟨⟨fun i => u i,c,?_⟩, ⟨fun i => ↑((u i)⁻¹), c, ?_⟩,
    D.ext (fun i => (u i).mul_inv), D.ext (fun i => (u i).inv_mul)⟩, fun _ => Units.ext rfl⟩
  · intro i
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (u i).ne_zero)).mp (abs_le.mp (h i)).2
  · intro i
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((u i)⁻¹).ne_zero)).mp
    rw [Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]
    exact (abs_le'.mp (h i)).2

lemma lift_disk (x : ∀ i, D.F i) (h : ∀ i, ‖x i‖ ≤ 1) :
    ∃ a : D.R, ∀ i, D.ev i a = x i :=
  ⟨⟨x,0,fun i => (h i).trans (by simp)⟩, fun _ => rfl⟩

lemma dvd {a b : D.R} (h : ∀ i, ‖D.ev i b‖ ≤ ‖D.ev i a‖) : a ∣ b := by
  obtain ⟨c,e⟩ := D.lift_disk (fun i => D.ev i b / D.ev i a)
    (fun i => (norm_div ..).trans_le (div_le_one_of_le₀ (h i) (norm_nonneg _)))
  refine ⟨c, D.ext fun i => ?_⟩
  rw [map_mul, e]
  by_cases ha : D.ev i a = 0
  · rw [ha, zero_mul]
    simpa [ha] using h i
  · rw [mul_div_cancel₀ _ ha]

lemma pair_max (M : LineMod D.R) (d e : (M⁻¹).carrier) (x y : M) :
    ∃ f z, M.pair f z ∣ M.pair d x ∧ M.pair f z ∣ M.pair e y := by
  classical
  let p (i) := ‖D.ev i (M.pair e y)‖ ≤ ‖D.ev i (M.pair d x)‖
  obtain ⟨a,ha⟩ := D.lift_disk (fun i => if p i then 1 else 0) (by intro; split <;> simp)
  refine ⟨a • d + (1-a) • e, a • x + (1-a) • y, D.dvd fun i => ?_, D.dvd fun i => ?_⟩
  all_goals by_cases h : p i <;> simp [ha,h]
  · exact le_of_not_ge h
  · exact h

lemma frame (M : LineMod D.R) : Nonempty M.Frame := by
  obtain ⟨d,x,a,h⟩ : ∃ d x, M.pair d x ∣ 1 := by
    apply M.pair_ind 1 (P := fun t => ∃ d x, M.pair d x ∣ t)
    · exact fun d x => ⟨_, _, dvd_refl _⟩
    · exact ⟨0, 0, dvd_zero _⟩
    rintro _ _ ⟨d,x,h⟩ ⟨e,y,k⟩
    obtain ⟨f,z,b,c⟩ := D.pair_max M d e x y
    exact ⟨f,z,dvd_add (b.trans h) (c.trans k)⟩
  have : M.pair d (a • x) = 1 := by rw [map_smul, smul_eq_mul, mul_comm, ← h]
  exact (LineMod.Frame.of_pair this).nonempty

variable {F : Type} [NormedField F] {J : Type} [Fintype J]

lemma norm_mx [Nonempty J] (x : J → F) : ∃ j, ‖x j‖ = ‖x‖ := by
  obtain ⟨j,h⟩ := Finite.exists_max (fun j => ‖x j‖)
  exact ⟨j, le_antisymm (norm_le_pi_norm _ _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr h)⟩

lemma norm_mx' (x : J → F) (h : x ≠ 0) : ∃ j, ‖x j‖ = ‖x‖ := by
  cases isEmpty_or_nonempty J
  · exact (h (Subsingleton.elim ..)).elim
  · exact norm_mx x

lemma select (x : J → D.R) : ∃ a ∈ Ideal.span (Set.range x),
    ∀ i, ‖D.ev i a‖ = ‖fun j => D.ev i (x j)‖ := by
  classical
  cases isEmpty_or_nonempty J
  · exact ⟨0, zero_mem _, fun i => by
      rw [show (fun j => D.ev i (x j)) = 0 from Subsingleton.elim ..]; simp⟩
  choose j hj using fun i => norm_mx (fun k => D.ev i (x k))
  choose c hc using fun k => D.lift_disk (fun i => if j i = k then 1 else 0)
    (by intro; split <;> simp)
  refine ⟨∑ k, c k * x k, Ideal.sum_mem _ (fun k _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))), fun i => ?_⟩
  simpa [hc] using hj i

lemma tame_tuple (x : J → D.R) (h : Ideal.span (Set.range x) = ⊤) :
    D.Tame (fun i => Real.log ‖fun j => D.ev i (x j)‖) := by
  obtain ⟨a,_,ha⟩ := D.select x
  have hu : IsUnit a := by
    rw [← Ideal.span_singleton_eq_top]
    apply top_unique
    rw [← h, Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact Ideal.mem_span_singleton.mpr (D.dvd fun i =>
      (norm_le_pi_norm (fun j => D.ev i (x j)) j).trans_eq (ha i).symm)
  simpa only [ha] using D.tame_unit hu

lemma span_of_one (x : J → D.R) (h : ∀ i, ‖fun j => D.ev i (x j)‖ = 1) :
    Ideal.span (Set.range x) = ⊤ := by
  obtain ⟨a,ha,e⟩ := D.select x
  rw [Ideal.eq_top_iff_one]
  obtain ⟨b,hb⟩ : a ∣ 1 := D.dvd fun i => by rw [map_one,norm_one,e,h]
  rw [hb]
  exact Ideal.mul_mem_right _ _ ha

/-- Change the index. -/
@[instance_reducible]
def reindex {I : Type} (p : I → D.I) : Album K where
  V := D.V
  I := I
  v i := D.v (p i)
  F i := D.F (p i)
  embed i := D.embed (p i)
  add_bound := D.add_bound.imp fun _ h i => h (p i)
  const_bound a := (D.const_bound a).imp fun _ h i => h (p i)

@[instance_reducible]
def restrict {k : Type} [Field k] (f : k →+* K) : Album k where
  V := D.V
  I := D.I
  v := D.v
  F := D.F
  embed i := (D.embed i).comp f
  add_bound := D.add_bound
  const_bound a := D.const_bound (f a)

lemma norm_add_log_two (x y : F) :
    ‖x+y‖ ≤ Real.exp (Real.log 2) * max ‖x‖ ‖y‖ := by
  rw [Real.exp_log (by norm_num), two_mul]
  exact (norm_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

variable {I : Type}

lemma envelope (t : ℝ) : ∃ c : Unit →₀ ℝ, t ≤ Real.exp (c ()) := by
  refine ⟨Finsupp.single () t, ?_⟩
  rw [Finsupp.single_eq_same]
  linarith [Real.add_one_le_exp t]

@[instance_reducible]
def single (f : K →+* F) (I : Type) : Album K where
  V := Unit
  I := I
  v _ := ()
  F _ := F
  embed _ := f
  add_bound := ⟨Finsupp.single () (Real.log 2), fun _ x y => by simpa using norm_add_log_two x y⟩
  const_bound a := (envelope ‖f a‖).imp fun _ h _ => h

def ofBdd (f : K →+* F) (I : Type) : bddArrays I F →+* (single f I).R where
  toFun x := ⟨x.val, by
    obtain ⟨t,h⟩ := x.property
    exact (envelope t).imp fun _ ht i => (h i).trans ht⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def toBdd (f : K →+* F) (I : Type) : (single f I).R →+* bddArrays I F where
  toFun x := ⟨x.val, by obtain ⟨c,h⟩ := x.bound; exact ⟨Real.exp (c ()), h⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma tame_single (f : K →+* F) (x : I → ℝ) :
    (single f I).Tame x ↔ ∃ t, ∀ i, |x i| ≤ t := by
  constructor
  · rintro ⟨c,h⟩; exact ⟨c (),h⟩
  · rintro ⟨t,h⟩
    exact ⟨Finsupp.single () t, fun i => (h i).trans_eq (Finsupp.single_eq_same ..).symm⟩

end Album

namespace LineBundle

variable {K S T : Type} [Field K] [CommRing S] [CommRing T]
  {X : Sch K} {L : LineBundle X} {J : Type} {s : J → L.Section}
  {p : K →+* S} {q : K →+* T} {F : Type} [NormedField F] {f : K →+* F}

def Total.vals (u : L.Total p) (s : J → L.Section) (j : J) : S :=
  u.coord (s j)

lemma Total.vals_map (u : L.Total p) (s : J → L.Section) (a : S →+* T) (h : a.comp p = q) :
    (L.mapTotal a h u).vals s = fun j => a (u.vals s j) :=
  funext fun _ => mapTotal_coord ..

lemma Total.vals_smul (u : L.Total p) (s : J → L.Section) (a : Sˣ) :
    (a • u).vals s = (↑(a⁻¹) : S) • u.vals s :=
  funext fun _ => smul_coord ..

lemma Generated.vals_ne (h : Generated s) [Nontrivial S] (u : L.Total p) : u.vals s ≠ 0 := by
  intro eq
  have le : Ideal.span (Set.range (u.vals s)) ≤ ⊥ := by
    rw [eq,Ideal.span_le]
    rintro _ ⟨_,rfl⟩; exact zero_mem _
  exact bot_lt_top.not_ge ((h.coords u).symm.trans_le le)

lemma Presents.descend {E} (h : Presents s E)
    {I : Type} {N : I → Type} [∀ i, CommRing (N i)] {g : ∀ i, K →+* N i}
    (ev : ∀ i, S →+* N i) (comm : ∀ i, (ev i).comp p = g i)
    (sep : ∀ a b, (∀ i, ev i a = ev i b) → a = b)
    (x : ∀ i, L.Total (g i)) (t : J → S)
    (ht : Ideal.span (Set.range t) = ⊤)
    (he : ∀ i, (fun j => ev i (t j)) = (x i).vals s) :
    ∃ u : L.Total p, ∀ i, L.mapTotal (ev i) (comm i) u = x i := by
  have van (m) (hm : m ∈ E) : MvPolynomial.eval₂ p t m = 0 := by
    refine sep _ _ (fun i => ?_)
    rw [map_zero, MvPolynomial.hom_eval₂, comm, he]
    exact h.vanishes _ _ hm
  obtain ⟨u,hu⟩ := (h.lift t ht van).exists
  change u.vals s = t at hu
  refine ⟨u,fun i => ?_⟩
  apply (h.lift _ (Generated.coords h.generated (x i)) (h.vanishes (x i))).unique _ rfl
  change (L.mapTotal (ev i) (comm i) u).vals s = (x i).vals s
  rw [Total.vals_map,hu,he]

variable [Fintype J]

lemma Generated.norm_one (h : Generated s) (x : X.pt f) :
    ∃ u : L.Total f, u.point = x ∧ ‖u.vals s‖ = 1 := by
  let u : L.Total f := ⟨x, Classical.ofNonempty⟩
  obtain ⟨j,e⟩ := Album.norm_mx' _ (h.vals_ne u)
  have ne := norm_ne_zero_iff.mpr (h.vals_ne u)
  let a := Units.mk0 _ (norm_ne_zero_iff.mp (e.trans_ne ne))
  refine ⟨a • u,rfl,?_⟩
  rw [Total.vals_smul, norm_smul, Units.val_inv_eq_inv_val, norm_inv,
      show ‖(a : F)‖ = ‖u.vals s‖ from e, inv_mul_cancel₀ ne]

/-- Log norm induced by generating sections. -/
def Total.fs (u : L.Total f) (s : J → L.Section) : ℝ :=
  -Real.log ‖u.vals s‖

lemma Generated.fs_smul (h : Generated s) (u : L.Total f) (a : Fˣ) :
    (a • u).fs s = Real.log ‖(a : F)‖ + u.fs s := by
  rw [Total.fs, Total.vals_smul, norm_smul, Real.log_mul
    (norm_ne_zero_iff.mpr (a⁻¹).ne_zero) (norm_ne_zero_iff.mpr (h.vals_ne u)),
    Units.val_inv_eq_inv_val, norm_inv, Real.log_inv,Total.fs]
  ring

lemma Generated.tame_fs (h : Generated s) (D : Album K) (u : L.Total D.base) :
    D.Tame (fun i => (L.mapTotal (D.ev i) (D.comm i) u).fs s) := by
  simp only [Total.fs, Total.vals_map]
  exact (D.tame_tuple (u.vals s) (h.coords u)).neg

/-- Array form of projective compactness.
Lift arbitrary families of points to a point over the array ring. -/
lemma IsVeryAmpleClosed.lift_album (h : L.IsVeryAmpleClosed) (D : Album K)
    (x : ∀ i, X.pt (D.embed i)) :
    ∃ y, ∀ i, X.map (D.ev i) (D.comm i) y = x i := by
  obtain ⟨n,t,E,h⟩ := h
  choose u hu e using fun i => Generated.norm_one h.generated (x i)
  choose a ha using fun j => D.lift_disk (fun i => (u i).vals t j)
    (fun i => (norm_le_pi_norm ..).trans_eq (e i))
  have v (i) : (fun j => D.ev i (a j)) = (u i).vals t := funext (fun j => ha j i)
  obtain ⟨z,hz⟩ := h.descend _ D.comm (fun _ _ => D.ext) u a
    (D.span_of_one a (fun i => by rw [v,e])) v
  exact ⟨z.point, fun i => (congrArg TotalRaw.point (hz i)).trans (hu i)⟩

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
