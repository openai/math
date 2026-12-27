module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Factor

/-!
# Zoom: parameters of the low-temperature limit

`Reel`s are context/observation factors formally varying at every index, with fixed labels.
The temperature is an (inverse!) temperature.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

structure Zoom (ι : Type) where
  u : Ultrafilter ι
  t : ι → Temp
  grow : Tendsto (fun i ↦ (t i : ℝ)) u atTop

variable {ι κ K L M N D : Type}

abbrev Zoom.ul (z : Zoom ι) : Filter ι := z.u

def uZoom : Zoom Temp := ⟨uTemp, id, uTemp_real⟩

abbrev Reel (ι K L : Type) [Zero K] := ι → Factor Point K L

/-- Centers used with Holds and records. -/
def locs (c : ι → Base) : ι → Point := fun i ↦ (c i).place

@[simp] lemma locs_apply (c : ι → Base) (i : ι) :
    locs c i = (c i).place := rfl

@[simp] lemma locs_zero : locs (0 : ι → Base) = 0 := rfl

namespace Reel

variable [CommMonoidWithZero K]

def cash (a : ι → ℝ) : Reel ι K L := fun i ↦ Factor.cash (a i)
def record (c : ι → Point) (s : L → D) : Reel ι K L := fun i ↦ Factor.record (c i) s

def pull (f : M → L) : Reel ι K L →* Reel ι K M where
  toFun F := fun i ↦ Factor.pull f (F i)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

def map (g : ι → Point → Point) : Reel ι K L →* Reel ι K L where
  toFun F := fun i ↦ Factor.map (g i) (F i)
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

def reindex (r : κ → ι) : Reel ι K L →* Reel κ K L where
  toFun F := fun i ↦ F (r i)
  map_one' := rfl
  map_mul' _ _ := rfl

def shift (d : ι → Base) : Reel ι K L →* Reel ι K L :=
  map fun i ↦ Space.map (· + d i)

variable (F : Reel ι K L) (f : M → L) (g : ι → Point → Point) (d : ι → Base)
  (a : ι → ℝ) (x : ι → Point) (s : L → D) (r : κ → ι) (i : ι)

@[simp] lemma cash_apply :
    (cash a : Reel ι K L) i = Factor.cash (a i) := rfl
@[simp] lemma record_apply :
    (record x s : Reel ι K L) i = Factor.record (x i) s := rfl
@[simp] lemma pull_apply : pull f F i = Factor.pull f (F i) := rfl
@[simp] lemma map_apply : map g F i = Factor.map (g i) (F i) := rfl
@[simp] lemma shift_apply :
    shift d F i = Factor.map (Space.map (· + d i)) (F i) := rfl
@[simp] lemma reindex_apply (j) : reindex r F j = F (r j) := rfl

@[simp] lemma cash_zero : (cash 0 : Reel ι K L) = 1 := by ext; simp

lemma cash_add (b) : (cash (a+b) : Reel ι K L) = cash a * cash b := by
  ext; simp [Factor.cash_add]

@[simp] lemma record_const (v : D) :
    (record x (fun _ ↦ v) : Reel ι K L) = 1 := by ext; simp

lemma record_congr {D' : Type} {s : L → D} {t : L → D'}
    (h : ∀ l m, s l = s m ↔ t l = t m) :
    (record x s : Reel ι K L) = record x t :=
  funext fun _ ↦ Factor.record_congr _ h

@[simp] lemma pull_cash : pull f (cash a : Reel ι K L) = cash a := by ext; simp

@[simp] lemma pull_record :
    pull f (record x s : Reel ι K L) = record x (fun m ↦ s (f m)) := by ext; simp

@[simp] lemma map_cash : map g (cash a : Reel ι K L) = cash a := by ext; simp

@[simp] lemma map_record :
    map g (record x s : Reel ι K L) = record (fun i ↦ g i (x i)) s := by ext; simp

@[simp] lemma shift_cash : shift d (cash a : Reel ι K L) = cash a := by ext; simp

@[simp] lemma shift_record_locs (c) :
    shift d (record (locs c) s : Reel ι K L) = record (locs (c+d)) s := by ext; simp

@[simp] lemma shift_record_zero :
    shift d (record 0 s : Reel ι K L) = record (locs d) s := by
  simpa using shift_record_locs (K := K) d s 0

@[simp] lemma pull_id : pull id F = F := by ext; simp
@[simp] lemma map_id : map (fun _ ↦ id) F = F := by ext; simp

@[simp] lemma shift_zero : shift 0 F = F := by
  ext; simp only [shift_apply, Pi.zero_apply, add_zero]
  exact Factor.map_id _

@[simp] lemma pull_pull (f' : N → M) :
    pull f' (pull f F) = pull (fun n ↦ f (f' n)) F := by ext; simp

@[simp] lemma map_map (g' : ι → Point → Point) :
    map g' (map g F) = map (fun i x ↦ g' i (g i x)) F := by ext; simp

lemma pull_map : pull f (map g F) = map g (pull f F) := by
  ext; simp [Factor.pull_map]

lemma pull_shift : pull f (shift d F) = shift d (pull f F) := pull_map ..

@[simp] lemma shift_shift (e) : shift e (shift d F) = shift (d+e) F := by
  ext
  simp
  congr 2
  ext <;> simp [add_assoc]

@[simp] lemma reindex_cash :
    reindex r (cash a : Reel ι K L) = cash (fun j ↦ a (r j)) := rfl
@[simp] lemma reindex_record :
    reindex r (record x s : Reel ι K L) = record (fun j ↦ x (r j)) s := rfl
@[simp] lemma reindex_pull :
    reindex r (pull f F) = pull f (reindex r F) := rfl
@[simp] lemma reindex_map :
    reindex r (map g F) = map (fun j ↦ g (r j)) (reindex r F) := rfl
@[simp] lemma reindex_shift :
    reindex r (shift d F) = shift (fun j ↦ d (r j)) (reindex r F) := rfl

/-- Center and attach an observation to a symbol. -/
def attach (c : ι → Base) (s : M → L) : Reel ι K L →* Reel ι K M :=
  (shift c).comp (pull s)

lemma attach_def : attach d f F = shift d (pull f F) := rfl

@[simp] lemma attach_apply :
    attach d f F i = Factor.map (Space.map (· + d i)) (Factor.pull f (F i)) := rfl

@[simp] lemma attach_zero : attach 0 f F = pull f F := by simp [attach_def]

@[simp] lemma attach_id : attach d id F = shift d F := by simp [attach_def]

@[simp] lemma shift_attach (c) :
    shift d (attach c f F) = attach (c+d) f F := by simp [attach_def]

@[simp] lemma pull_attach (f' : N → M) :
    pull f' (attach d f F) = attach d (fun n ↦ f (f' n)) F := by
  simp [attach_def, pull_shift]

@[simp] lemma attach_attach (c) (f' : N → M) :
    attach d f' (attach c f F) = attach (c+d) (fun n ↦ f (f' n)) F := by
  simp [attach_def, pull_shift]

@[simp] lemma attach_record_locs (c) :
    attach d f (record (locs c) s : Reel ι K L) =
    record (locs (c+d)) (fun m ↦ s (f m)) := by simp [attach_def]

@[simp] lemma attach_record_zero :
    attach d f (record 0 s : Reel ι K L) =
    record (locs d) (fun m ↦ s (f m)) := by simp [attach_def]

@[simp] lemma reindex_attach :
    reindex r (attach d f F) = attach (fun j ↦ d (r j)) f (reindex r F) := rfl

end Reel

namespace Zoom

variable [CommMonoidWithZero K]

/-- Available context at one location. -/
def Holds (z : Zoom ι) (F : Reel ι K L) (x : ι → Point) {D : Sort*} (s : L → D) : Prop :=
  ∀ᶠ i in z.ul, (F i).Holds (x i) s

variable {z : Zoom ι} {F G : Reel ι K L} {x : ι → Point}
  {A B : Sort*} {s : L → A} {c : ι → Base}

lemma Holds.of (h : z.Holds F x s) {t : L → B}
    (ht : ∀ l m, s l = s m → t l = t m) : z.Holds F x t :=
  h.mono fun _ H _ _ r ↦ ht _ _ (H r)

lemma Holds.comp (h : z.Holds F x s) (f : A → B) :
    z.Holds F x (fun l ↦ f (s l)) :=
  h.of fun _ _ ↦ congrArg f

lemma holds_const (z : Zoom ι) (F : Reel ι K L) (x) (a : A) :
    z.Holds F x (fun _ ↦ a) :=
  .of_forall fun _ _ _ _ ↦ rfl

lemma Holds.of_dvd (h : z.Holds F x s)
    (dvd : ∀ᶠ i in z.ul, F i ∣ G i) : z.Holds G x s :=
  (h.and dvd).mono fun _ p ↦ p.1.dvd p.2

lemma Holds.mul (h : z.Holds F x s) (G : Reel ι K L) : z.Holds (F*G) x s :=
  h.of_dvd (.of_forall fun _ ↦ dvd_mul_right _ _)

lemma Holds.mul_left (h : z.Holds F x s) (G : Reel ι K L) : z.Holds (G*F) x s := by
  rw [mul_comm]; exact h.mul G

lemma Holds.dvd (h : z.Holds F x s) (dvd : F ∣ G) : z.Holds G x s := by
  rcases dvd with ⟨_,rfl⟩; exact h.mul _

lemma Holds.congr (h : z.Holds F x s) {y} (e : F =ᶠ[z.ul] G) (e' : x =ᶠ[z.ul] y) :
    z.Holds G y s := by
  filter_upwards [h, e, e'] with i H e e'
  rwa [← e, ← e']

lemma Holds.pull (h : z.Holds F x s) (f : M → L) :
    z.Holds (Reel.pull f F) x (fun m ↦ s (f m)) :=
  h.mono fun _ H ↦ H.pull _

lemma Holds.map (h : z.Holds F x s) (g : ι → Point → Point) :
    z.Holds (Reel.map g F) (fun i ↦ g i (x i)) s :=
  h.mono fun _ H ↦ H.map _

lemma Holds.shift (h : z.Holds F (locs c) s) (d) :
    z.Holds (Reel.shift d F) (locs (c+d)) s :=
  h.map _

lemma Holds.attach (h : z.Holds F (locs c) s) (d) (f : M → L) :
    z.Holds (Reel.attach d f F) (locs (c+d)) (fun m ↦ s (f m)) :=
  (h.pull f).shift _

lemma Holds.reindex (h : z.Holds F x s) {w : Zoom κ} {r : κ → ι}
    (hr : Tendsto r w.ul z.ul) :
    w.Holds (Reel.reindex r F) (fun j ↦ x (r j)) s :=
  hr.eventually h

lemma holds_record (z : Zoom ι) (x) (s : L → D) :
    z.Holds (Reel.record x s : Reel ι K L) x s :=
  .of_forall fun _ ↦ Factor.holds_record ..

lemma Holds.mul_record {s : L → D} (h : z.Holds F x s) :
    F * Reel.record x s =ᶠ[z.ul] F :=
  h.mono fun _ H ↦ H.mul_record

def On (z : Zoom ι) (F : Reel ι K L) (S : Set Point) : Prop :=
  ∀ᶠ i in z.ul, (F i).On S

def Interp (z : Zoom ι) (t : ℝ) (F G H : Reel ι K L) : Prop :=
  ∀ᶠ i in z.ul, Factor.Interp t (F i) (G i) (H i)

variable {t : ℝ} {H : Reel ι K L}

lemma Interp.refl (z : Zoom ι) (t : ℝ) (F : Reel ι K L) : z.Interp t F F F :=
  .of_forall fun _ ↦ .refl ..

lemma Interp.mul (h : z.Interp t F G H) {F' G' H'} (h' : z.Interp t F' G' H') :
    z.Interp t (F*F') (G*G') (H*H') :=
  (h.and h').mono fun _ p ↦ p.1.mul p.2

lemma Interp.product {A : Type*} (s : Finset A) {F G H : A → Reel ι K L}
    (h : ∀ a ∈ s, z.Interp t (F a) (G a) (H a)) :
    z.Interp t (∏ a ∈ s, F a) (∏ a ∈ s, G a) (∏ a ∈ s, H a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .refl ..
  | insert _ _ ha ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact h.1.mul (ih h.2)

lemma Interp.pull (h : z.Interp t F G H) (f : M → L) :
    z.Interp t (Reel.pull f F) (Reel.pull f G) (Reel.pull f H) :=
  h.mono fun _ H ↦ H.pull f

lemma Interp.map (F : Reel ι K L) {x y w}
    (h : ∀ᶠ i in z.ul, ∀ p, Step t (x i p) (y i p) (w i p)) :
    z.Interp t (Reel.map x F) (Reel.map y F) (Reel.map w F) :=
  h.mono fun _ H ↦ .map _ H

lemma Interp.cash {a b c} (h : ∀ᶠ i in z.ul, c i = (1-t) * a i + t * b i) :
    z.Interp t (Reel.cash a : Reel ι K L) (Reel.cash b) (Reel.cash c) :=
  h.mono fun _ H ↦ .cash H

lemma Interp.record {x y w} (h : ∀ᶠ i in z.ul, Step t (x i) (y i) (w i)) (s : L → D) :
    z.Interp t (Reel.record x s : Reel ι K L) (Reel.record y s) (Reel.record w s) :=
  h.mono fun _ H ↦ .record H s

end Zoom

end BSD.H

/-! ## Translating interpolants -/

namespace BSD.H

variable {P Q K I L : Type} {t : ℝ}

namespace Step

lemma isometry [PseudoMetricSpace P] [PseudoMetricSpace Q] {x y z : P}
    (h : Step t x y z) {f : P → Q} (hf : Isometry f) :
    Step t (f x) (f y) (f z) := by
  simpa only [Step, hf.dist_eq] using h

lemma affine [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {x y z : P} (hz : z = (1-t) • x + t • y) :
    Step t x y z := by
  have a : x - z = t • (x-y) := by rw [hz]; module
  have b : y - z = (1-t) • (y-x) := by rw [hz]; module
  simp only [Step, dist_eq_norm, a, b, norm_smul, norm_sub_rev y x,
    Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2), and_self]

def defect [PseudoMetricSpace P] (t : ℝ) (x y z : P) : ℝ :=
  (1-t)*dist x z ^ 2 + t*dist y z ^ 2 - t*(1-t)*dist x y ^ 2

lemma defect_zero [PseudoMetricSpace P] {x y z : P} (h : Step t x y z) :
    defect t x y z = 0 := by
  unfold defect; rw [h.1,h.2]; ring

section
variable [PseudoMetricSpace P]

lemma defect_ge (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y z : P) :
    (dist x z - t * dist x y)^2 * (1-t) +
      (dist y z - (1-t) * dist x y)^2 * t ≤ defect t x y z := by
  unfold defect
  have h : 0 ≤ dist x z + dist y z - dist x y :=
    sub_nonneg.mpr (dist_triangle_right x y z)
  have a := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (mul_nonneg h (dist_nonneg (x := x) (y := y)))
  linarith

lemma defect_nonneg (ht : t ∈ Set.Icc (0 : ℝ) 1) (x y z : P) :
    0 ≤ defect t x y z :=
  (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2))
    (mul_nonneg (sq_nonneg _) ht.1)).trans (defect_ge ht x y z)

end

section
variable [NormedAddCommGroup P] [InnerProductSpace ℝ P]

lemma defect_eq (t : ℝ) (x y z : P) :
    defect t x y z = dist ((1-t) • x + t • y) z ^ 2 := by
  simp only [defect, dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm y x,
    real_inner_comm z x, real_inner_comm z y]
  ring

lemma eq {x y z : P} (h : Step t x y z) :
    z = (1-t) • x + t • y :=
  (dist_eq_zero.mp (sq_eq_zero_iff.mp ((defect_eq ..).symm.trans h.defect_zero))).symm

end

lemma dist_sq [PseudoMetricSpace P] [PseudoMetricSpace Q] (x y : WithLp 2 (P × Q)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num [←Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

lemma of_defect [MetricSpace P] (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x y z : P} (e : defect t x y z = 0) : Step t x y z := by
  rcases ht.1.eq_or_lt with rfl | t₀
  · simp [defect] at e
    simp [Step, e, dist_comm y z]
  rcases ht.2.eq_or_lt with rfl | t₁
  · simp [defect] at e
    simp [Step, e]
  have o := sub_pos.mpr t₁
  have d := defect_ge ht x y z
  rw [e] at d
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg (sq_nonneg _) o.le) (by positivity)).mp
    (d.antisymm (add_nonneg (mul_nonneg (sq_nonneg _) o.le) (by positivity)))
  simpa [Step, mul_eq_zero, o.ne', t₀.ne', sub_eq_zero] using And.intro a b

lemma prod [MetricSpace P] [MetricSpace Q] (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x y z : WithLp 2 (P × Q)} :
    Step t x y z ↔ Step t x.fst y.fst z.fst ∧ Step t x.snd y.snd z.snd := by
  have add : defect t x y z = defect t x.fst y.fst z.fst + defect t x.snd y.snd z.snd := by
    simp only [defect,dist_sq]
    ring
  constructor
  · intro h
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg
      (defect_nonneg ht ..) (defect_nonneg ht ..)).mp (add.symm.trans h.defect_zero)
    exact ⟨of_defect ht a, of_defect ht b⟩
  · rintro ⟨a,b⟩
    apply of_defect ht
    rw [add,a.defect_zero,b.defect_zero,add_zero]

lemma shift {x y z : Point} (h : Step t x y z) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {a b c : Base} (e : c = (1-t) • a + t • b) :
    Step t (Space.map (· + a) x) (Space.map (· + b) y) (Space.map (· + c) z) := by
  obtain ⟨f,s⟩ := (prod ht).mp h
  refine (prod ht).mpr ⟨affine ht ?_,s⟩
  simp [f.eq,e,smul_add]
  abel

end Step

variable [PseudoMetricSpace P] [PseudoMetricSpace Q]

lemma Layout.Interp.relocate {X Y Z : Layout P I} (h : Interp t X Y Z)
    {f g k : P → Q} (e : ∀ x y z, Step t x y z → Step t (f x) (g y) (k z)) :
    Interp t (X.map f) (Y.map g) (Z.map k) := by
  obtain ⟨⟨H,a,b,c,x,y,z⟩,eq⟩ := h
  let r : Ride P t → Ride Q t :=
    fun p ↦ ⟨_,_,_,e _ _ _ p.step⟩
  refine ⟨⟨H.map r, ?_, ?_, ?_, x.map r,y.map r,z.map r⟩,eq⟩
  all_goals simp only [map_fmt,a,b,c,Format.map_map,r]

variable [CommMonoidWithZero K]

namespace Factor

lemma Interp.relocate {X Y Z : Factor P K L} (h : Interp t X Y Z)
    {f g k : P → Q} (e : ∀ x y z, Step t x y z → Step t (f x) (g y) (k z)) :
    Interp t (Factor.map f X) (Factor.map g Y) (Factor.map k Z) := by
  obtain ⟨_,_,_,_,_,h,rfl,rfl,rfl⟩ := h
  exact .of (h.relocate e) _

lemma Interp.isometry {X Y Z : Factor P K L} (h : Interp t X Y Z)
    {f : P → Q} (e : Isometry f) :
    Interp t (Factor.map f X) (Factor.map f Y) (Factor.map f Z) :=
  h.relocate fun _ _ _ s ↦ s.isometry e

lemma Interp.shift {X Y Z : Factor Point K L} (h : Interp t X Y Z)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b c : Base} (e : c = (1-t) • a + t • b) :
    Interp t (Factor.map (Space.map (· + a)) X)
      (Factor.map (Space.map (· + b)) Y) (Factor.map (Space.map (· + c)) Z) :=
  h.relocate fun _ _ _ s ↦ s.shift ht e

end Factor

namespace Zoom.Interp

variable {ι M : Type} {z : Zoom ι} {F G H : Reel ι K L}

lemma isometry (h : z.Interp t F G H) {g : ι → Point → Point}
    (e : ∀ᶠ i in z.ul, Isometry (g i)) :
    z.Interp t (Reel.map g F) (Reel.map g G) (Reel.map g H) :=
  (h.and e).mono fun _ p ↦ p.1.isometry p.2

lemma shift (h : z.Interp t F G H) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {a b c : ι → Base} (e : ∀ᶠ i in z.ul, c i = (1-t) • a i + t • b i) :
    z.Interp t (Reel.shift a F) (Reel.shift b G) (Reel.shift c H) :=
  (h.and e).mono fun _ p ↦ p.1.shift ht p.2

lemma attach (h : z.Interp t F G H) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {a b c : ι → Base} (e : ∀ᶠ i in z.ul, c i = (1-t) • a i + t • b i)
    (s : M → L) :
    z.Interp t (Reel.attach a s F) (Reel.attach b s G) (Reel.attach c s H) :=
  (h.pull s).shift ht e

lemma attach_same (h : z.Interp t F G H) (c) (s : M → L) :
    z.Interp t (Reel.attach c s F) (Reel.attach c s G) (Reel.attach c s H) :=
  (h.pull s).isometry (.of_forall fun _ ↦ Space.isometry_map (isometry_add_right _))

end Zoom.Interp

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
