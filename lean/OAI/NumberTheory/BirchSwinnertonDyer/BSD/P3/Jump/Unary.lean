module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Chart.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Pads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Forms


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}
/-- Track valuation multiplier at slope r. -/
def Track.unit (t : Track) (p : Nat.Primes) (n : ℕ) (r : ℝ) : ℝ :=
  r / t.scale p n

/-- Valuation multiplier at tropical scale. -/
def Track.σ (t : Track) (p : Nat.Primes) (n : ℕ) : ℝ :=
  t.unit p n (heat p n)

lemma Track.σ_pos (t : Track) (p : Nat.Primes) (n) : 0 < t.σ p n :=
  div_pos (heat_pos ..) (t.scale_pos ..)

@[simp] lemma aux_σ (u n) : (aux u).σ p n = cool p n := by
  rw [Track.σ,Track.unit,aux_scale]
  rw [div_eq_iff (by exact_mod_cast (N_pos p n).ne'),mul_comm,N_cool]

@[simp] lemma orig_σ (u n) : (orig u).σ p n = heat p n := by
  simp [Track.σ,Track.unit]

lemma Scale.wgt {ι : Type} [Fintype ι] (s : Scale p ι) (n r w i) :
    (s.meter n).wgt r w i = w i * (s.a i).unit p n r := by
  simp [Meter.wgt,Scale.meter, Track.unit]; ring


namespace Rod

variable (R : Rod p) (t : Track)

def scale : Scale p Unit := ⟨fun _ => t, R.tri⟩

lemma sep : (R.scale t).a.Sep := fun _ _ _ => rfl

lemma fits : (R.scale t).Fits univ := by
  refine Eventually.of_forall fun n => Meter.fits_of_valid _ (fun i => .inl ?_)
  apply R.valid
  intro j
  cases i; cases j
  simp only [Pi.zero_apply, Scale.wgt,Pi.single_eq_same,one_mul]
  exact div_nonneg zero_le_one (t.scale_pos p n).le

lemma mem_region (r w n x) :
    x ∈ (R.scale t).region r w n ↔
    Bound (w () * t.unit p n r * R.d n) (R.apply n (x ())) := by
  rw [Scale.region]
  refine (R.region n _ x).trans ?_
  rw [Scale.wgt]
  rfl

lemma mem_zone (w n x) :
    x ∈ (R.scale t).zone w n ↔
    Bound (w () * t.σ p n * R.d n) (R.apply n (x ())) := R.mem_region t ..

lemma dot_unit (w x : Unit → ℝ) : w ⬝ᵥ x = w () * x () := by
  simp [dotProduct]

end Rod


namespace Window
open FM

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (W : Window p C) (t : Track) (R : Rod p)

def unary : Chart W Unit where
  s := R.scale t
  sep := R.sep t
  e := ⟨1,0⟩
  ew := one_ne_zero
  fits := (R.fits t).mono (subset_univ _)
  frame := ⊤
  scene := (R.scale t).ray_full W (R.sep t) (R.fits t) (by
    intro x hx
    simp [Clip.holds]
    exact hx.1 ())

/-- Rod order, in frequency units. -/
def order (d : ℝ) := (R.scale t).ray W ⟨1,d⟩

lemma order_face (d) : (W.unary t R).Face (W.order t R d) (fun x => d ≤ x ()) :=
  ((W.unary t R).face_ray ⟨1,d⟩).congr (by simp [Clip.holds])

lemma order_anti : Antitone (W.order t R) :=
  fun _ _ h => W.cloud_mono (R.sep t) (Eventually.of_forall fun _ => subset_rfl) h

lemma order_ray {v} (hv : 0 < v) (d) :
    W.order t R d = (R.scale t).ray W ⟨fun _ => v,v*d⟩ := by
  have e := (W.order_face t R d).equal
    (((W.unary t R).face_ray ⟨fun _ => v,v*d⟩).congr
      (by simp [Clip.holds,hv]))
  simpa [unary,Chart.ray] using e


lemma order_cloud {v} (hv : 0 < v) (d) :
    W.order t R d = W.cloud (ι := Unit) (fun _ => t)
      (fun n => {x | Bound (v * t.σ p n * R.d n) (R.apply n (x ()))}) (v*d) := by
  rw [W.order_ray t R hv d]
  exact W.cloud_congr _ (Eventually.of_forall fun _ => Set.ext (R.mem_zone _ _ _)) _

lemma order_top {d} (hd : d ≤ 0) : W.order t R d = ⊤ :=
  (R.scale t).ray_full W (R.sep t) (R.fits t) (by
    intro x hx; simp [Clip.holds]; exact hd.trans (hx.1 ()))

private def smallDeg (d : ℝ) := W.cloud (ι := Unit) (fun _ => t)
  (fun n => {x | Bound (- t.σ p n) (x ())}) (-d)

private lemma small_face (d) :
    (W.unary t R).Face (W.smallDeg t d) (fun x => x () ≤ d) := by
  refine ((W.unary t R).face_cloud _ (-d) (-1) ?_).congr (by simp)
  refine Eventually.of_forall fun n => Set.ext fun x =>
    ((R.mem_zone t _ _ _).trans ?_).symm
  simpa using R.big n (neg_nonpos_of_nonneg (t.σ_pos p n).le) _

private lemma σ_mul (n) : t.σ p n * t.scale p n = heat p n :=
  div_mul_cancel₀ _ (t.scale_pos p n).ne'


private lemma deg_small (d) : (W.pad t).deg d ≤ W.smallDeg t d := by
  rw [W.pad_deg]
  refine amp.cut_le (Eventually.of_forall fun n => ?_)
  let a (_ : Unit) := t.atN p n
  have ha : Independent a := fun _ _ _ => rfl
  rw [← Console.flip_van_zero]
  refine (W.tube_upper ha () _).ge.trans (W.tube_anti ha ?_)
  refine singleton_subset_iff.mpr ⟨t.σ p n,t.σ_pos p n,?_⟩
  refine Prod.ext (Set.ext ?_) ?_
  · intro x; exact and_iff_right (by simp)
  · dsimp; rw [neg_mul, ← mul_assoc,σ_mul,mul_neg]

private lemma van_order (c : Center p) (d) :
    (W.pad t).van c.val d ≤ W.order t (.root c) d := by
  rw [W.pad_van]
  refine amp.cut_le (Eventually.of_forall fun n => ?_)
  let a (_ : Unit) := t.atN p n
  have ha : Independent a := fun _ _ _ => rfl
  refine (W.tube_lower ha () _ (c.norm n) _).ge.trans (W.tube_anti ha ?_)
  refine singleton_subset_iff.mpr ⟨t.σ p n,t.σ_pos p n,?_⟩
  refine Prod.ext (Set.ext ?_) ?_
  · intro x
    refine Iff.trans ?_ (((Rod.root c).mem_zone t _ _ _)).symm
    simp only [_root_.Set.mem_ofPred, Pi.one_apply,one_mul,Rod.root_d,Nat.cast_one,mul_one,Rod.root_apply]
    refine and_iff_right_of_imp fun h _ => Bound.norm.mp ?_
    exact ((c.bound n).sub_iff).mp (Bound.mono h (t.σ_pos p n).le)
  · dsimp; rw [← mul_assoc,σ_mul]


private lemma root_eq (c : Center p) (d) :
    (W.pad t).deg d = W.smallDeg t d ∧
    (W.pad t).van c.val d = W.order t (.root c) d := by
  have b := Chart.Face.blade_axis () d (W.small_face t _ d) (W.order_face t (.root c) d)
  constructor
  · refine le_antisymm (W.deg_small t d) (FM.le_iff.mpr fun {x} hx => ?_)
    rw [b.unique (mem_top _) (mem_top _) hx
      (mem_of_le (W.deg_small t d) ((W.pad t).apply_tay c.val d x))
      (mem_of_le (W.van_order t c d) ((W.pad t).sub_tay ..))]
    exact (W.pad t).apply_tay ..
  · refine le_antisymm (W.van_order t c d) (FM.le_iff.mpr fun {x} hx => ?_)
    rw [Console.mem_van]
    refine b.zero (mem_top _) (mem_of_le (W.deg_small t d) ((W.pad t).apply_tay ..)) ?_
    have h := mem_of_le (W.van_order t c d) ((W.pad t).sub_tay c.val d x)
    simpa using Subobject.sub_mem _ hx h

lemma order_root (c : Center p) (d) :
    W.order t (.root c) d = (W.pad t).van c.val d :=
  (W.root_eq t c d).2.symm

lemma deg_cloud (d) :
    (W.pad t).deg d = W.cloud (ι := Unit) (fun _ => t)
      (fun n => {x | Bound (- t.σ p n) (x ())}) (-d) := (W.root_eq t 0 d).1


lemma deg_face (d) :
    (W.unary t R).Face ((W.pad t).deg d) (fun x => x () ≤ d) := by
  rw [(W.root_eq t 0 d).1]; exact W.small_face t R d

lemma order_blade (d) :
    (W.unary t R).Blade ((W.pad t).deg d) (W.order t R d) :=
  Chart.Face.blade_axis () d (W.deg_face ..) (W.order_face ..)

lemma order_stable {s : Track} (h : s.key ≠ t.key) (d) : (W.pad s).Stable (W.order t R d) :=
  W.cloud_stable (R.sep t) (fun _ => h) _ _

/-- Compare orders using a region inclusion at finite slope. One loses
window duration on passing from the new tube test to its halfspace. -/
lemma order_compare (S : Rod p) {u v} (hu : 0 ≤ u) (hv : 0 < v)
    {a b} (hb : v * b ≤ u * a - W.D)
    (h : ∀ᶠ n in atTop, ∀ x, Bound (t.unit p n v * S.d n) (S.apply n x) →
      Bound (t.unit p n u * R.d n) (R.apply n x)) :
    W.order t R a ≤ W.order t S b := by
  refine ((R.scale t).ray_le_soft W (R.sep t) (R.fits t) hu _).trans ?_
  let g : Clip Unit := ⟨1,b + W.D / v⟩
  have hg : Clip.slack (W.D / v) g = ⟨1,b⟩ := by simp [Clip.slack,g]
  rw [order, ← hg]
  refine le_trans ((R.scale t).soft_mono W (R.sep t) (s' := S.scale t) rfl ?_ ?_)
    ((S.scale t).soft_le_ray W (S.sep t) (S.fits t) hv g)
  · filter_upwards [h] with n hn
    intro x hx
    revert hx
    simpa [S.mem_region,R.mem_region,g] using hn (x ())
  · dsimp [g]
    rw [mul_add,mul_div_cancel₀ _ hv.ne']
    linarith


lemma van_cloud (a : Center p) (d) :
    (W.pad t).van a.val d = W.cloud (ι := Unit) (fun _ => t)
      (fun n => {x | Bound (t.σ p n) (x () - a.val n)}) d := by
  rw [← W.order_root,W.order_cloud _ _ zero_lt_one]
  simp

lemma van_close {a b : Center p}
    (h : ∀ᶠ n in atTop, Bound (t.σ p n) (a.val n - b.val n)) (d) :
    (W.pad t).van a.val d = (W.pad t).van b.val d := by
  rw [W.van_cloud,W.van_cloud]
  refine W.cloud_congr _ ?_ d
  filter_upwards [h] with n hn
  ext x
  simpa using hn.sub_iff (x := x () - b.val n)

lemma tay_close {a b : Center p}
    (h : ∀ᶠ n in atTop, Bound (t.σ p n) (a.val n - b.val n)) (d) :
    (W.pad t).tay a.val d = (W.pad t).tay b.val d := by
  apply act_ext
  intro x
  refine sub_eq_zero.mp ((W.pad t).detect
    (Subobject.sub_mem _ ((W.pad t).apply_tay ..) ((W.pad t).apply_tay ..))
    (c := a.val) ?_)
  have ha := (W.pad t).sub_tay a.val d x
  have hb := (W.pad t).sub_tay b.val d x
  rw [← W.van_close t h d] at hb
  simpa using Subobject.sub_mem _ hb ha

end Window

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
