module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Interior
public import OAI.NumberTheory.BirchSwinnertonDyer.Loose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near

/-!
# Positive shifts and summation of scalar tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Set Metric
variable {e : Env} {A B : Slot} [Live A] [Live B]
variable {X : Type} [MetricSpace X] [Surface X]


lemma glow {K : Set X} {p : (ℕ → K) → Cloud e A} (hp : Positive (plot K) p)
    (h : (ℕ → K) → ℝ) (f : ℕ → X → ℂ) (hf : ∀ i, HolOn (f i) K)
    (hne : ∀ i, ∀ z ∈ K, f i z ≠ 0)
    (ht : ∀ x : ℕ → K,
      Tendsto (fun i => e.lam i * Real.log ‖f i (x i)‖) (e.u : Filter ℕ) (𝓝 (h x))) :
    Positive (plot K) (fun x => shift (h x) (p x)) := by
  let r (x : ℕ → K) i := f i (x i)
  have nz (x i) : r x i ≠ 0 := hne _ _ (x i).property
  have rn x : r x * (r x)⁻¹ = 1 := by
    funext i
    exact mul_inv_cancel₀ (nz x i)
  let g (x : ℕ → K) : BasisChange A A :=
    { mat := r x • 1
      inv := (r x)⁻¹ • 1
      mi := by rw [smul_mm,one_mm,smul_smul,rn,one_smul]
      im := by rw [smul_mm,one_mm,smul_smul,mul_comm,rn,one_smul] }
  have pay {R : ℕ → ℂ} (nz : ∀ i, R i ≠ 0) {s : ℝ}
      (ht : Tendsto (fun i => e.lam i * Real.log ‖R i‖) (e.u : Filter ℕ) (𝓝 s)) :
      e.Pays (fun i => ‖R i‖) s := by
    intro t ht'
    filter_upwards [ht.eventually (ge_mem_nhds ht')] with i hi

    rw [Place.budget, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr (nz i)),
      le_div_iff₀ (e.pos i),mul_comm]
    exact hi
  have m x : Matches (p x) (g x) (shift (h x) (p x)) := by
    have b : e.Pays (fun i => ‖(r x)⁻¹ i‖) (-h x) := by
      refine pay (R:=(r x)⁻¹) (fun i => inv_ne_zero (nz x i)) ?_
      simpa [Real.log_inv,r] using (ht x).neg
    refine ⟨Carry.scalar (pay (nz x) (ht x)) _,?_⟩
    simpa [g] using Carry.scalar (r:=(r x)⁻¹) b (shift (h x) (p x))
  have op : OpHol (plot K) (fun x => (g x).mat) := by
    intro i a b
    let F z := f i z * (1 : Op A A) i a b
    have hol : HolOn F K := fun _ hz => (hf i _ hz).fun_mul holAt_const
    exact ⟨_,plot_hol hol.continuousOn (hol.mono interior_subset),fun x => rfl⟩
  simpa only [show ∀ x, act (g x) (p x) = _ from fun x => (m x).act_eq]
    using hp.act op (fun x => (m x).ready)

lemma glow_real {p : (ℕ → W.disk) → Cloud e A} (hp : Positive (plot W.disk) p)
    {f : ℂ → ℂ} (hf : HolOn f W.disk) :
    Positive (plot W.disk) (fun x => shift (f (st e x)).re (p x)) := by
  apply glow hp _ (fun i z => Complex.exp (f z / e.lam i))
  · intro i z hz
    have := holAt_complex.mp (hf z hz)
    exact holAt_complex.mpr (by fun_prop)
  · exact fun _ _ _ => Complex.exp_ne_zero _
  intro x
  apply (venue_disk.tendsto_comp e x
    (Complex.continuous_re.comp_continuousOn hf.continuousOn)).congr'
  filter_upwards with i
  simp [Complex.norm_exp]
  field_simp [(e.pos i).ne']

/-- Continuous, harmonic inside. -/
structure Glint (K : Set X) (h : X → ℝ) : Prop where
  cont : ContinuousOn h K
  harm : HarmOn h (interior K)

variable {K : Set X}

namespace Glint

variable {f g : X → ℝ}

lemma const (r : ℝ) : Glint K (fun _ => r) :=
  ⟨continuousOn_const,harmOn_const⟩

lemma add (hf : Glint K f) (hg : Glint K g) : Glint K (fun z => f z + g z) :=
  ⟨hf.cont.add hg.cont,hf.harm.add hg.harm⟩

lemma neg (hf : Glint K f) : Glint K (fun z => -f z) :=
  ⟨hf.cont.neg,hf.harm.neg⟩

lemma sub (hf : Glint K f) (hg : Glint K g) : Glint K (fun z => f z - g z) :=
  ⟨hf.cont.sub hg.cont,hf.harm.sub hg.harm⟩

lemma mul (hf : Glint K f) (s : ℝ) : Glint K (fun z => s * f z) :=
  ⟨continuousOn_const.mul hf.cont,hf.harm.mul _⟩

lemma sum {ι : Type} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Glint K (f i)) :
    Glint K (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (K:=K) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (by simp [hj])))

lemma congr (hf : Glint K f) (h : EqOn g f K) : Glint K g := by
  refine ⟨hf.cont.congr h,fun z hz => (hf.harm z hz).congr ?_⟩
  filter_upwards [isOpen_interior.mem_nhds hz] with z hz
  exact (h (interior_subset hz)).symm

lemma real {f : X → ℂ} (hf : HolOn f K) : Glint K (fun z => (f z).re) :=
  ⟨Complex.continuous_re.comp_continuousOn hf.continuousOn,
    fun _ hz => (hf _ (interior_subset hz)).re⟩

lemma maximum [PreconnectedSpace X] (hf : Glint K f) (hg : Glint K g) (Kc : Venue K)
    (h : ∀ z ∈ frontier K, f z ≤ g z) : ∀ z ∈ K, f z ≤ g z := by
  intro z hz
  exact sub_nonpos.mp ((hf.sub hg).harm.subOn.le_of_frontier (hf.sub hg).cont
    Kc.compact Kc.proper (fun _ hw => sub_nonpos.mpr (h _ hw)) z hz)

lemma approx {h : ℂ → ℝ} (hh : Glint W.disk h) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, HolOn f W.disk ∧ ∀ z ∈ W.disk, |h z - (f z).re| ≤ ε := by
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (venue_disk.compact.uniformContinuousOn_of_continuous hh.cont) ε hε
  obtain ⟨r,hr,hr'⟩ := exists_between (show max (1-δ) 0 < 1 by simp [hδ])
  rw [max_lt_iff] at hr
  let q (z : ℂ) := (r:ℂ) * z

  have m : MapsTo q W.disk W.inner := by
    intro z hz
    rw [W.inner, mem_ball_zero_iff]
    simp only [q,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.2.le]
    exact (mul_le_of_le_one_right hr.2.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr'
  have h := hh.cont.mono sphere_subset_closedBall
  have ha := hh.harm
  rw [interior_disk] at ha
  refine ⟨Poisson.extend 0 1 _ ∘ q,fun z hz => holAt_complex.mpr
    ((Poisson.analytic h _ (m hz)).comp (by unfold q; fun_prop)), ?_⟩
  intro z hz
  have hz' := ball_subset_closedBall (m hz)
  rw [Function.comp_apply,← ha.eq_poisson hh.cont h (fun _ _ => rfl) hz', ← Real.dist_eq]
  apply (u _ hz _ hz' ?_).le
  rw [dist_eq_norm, show z - q z = ((1-r:ℝ):ℂ)*z by push_cast; unfold q; ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_right (by linarith) (mem_closedBall_zero_iff.mp hz)).trans_lt
    (by linarith)

lemma shift_pos {p : (ℕ → W.disk) → Cloud e A} {h : ℂ → ℝ} (hh : Glint W.disk h)
    (hp : Positive (plot W.disk) p) :
    Positive (plot W.disk) (fun x => shift (h (st e x)) (p x)) := by
  apply Positive.approx_dist
  intro ε hε
  obtain ⟨f,hf,ha⟩ := hh.approx hε
  refine ⟨_,glow_real hp hf,fun x => ?_⟩
  rw [dist_shift_line]
  simpa using ha _ (venue_disk.st_mem e x)

end Glint

/-- A positive family with harmonic volume. -/
structure Sheen (K : Set X) (p : (ℕ → K) → Cloud e A) : Prop where
  pos : Positive (plot K) p
  glint : ∃ h, Glint K h ∧ ∀ x, vol (p x) = h (st e x)

lemma Sheen.const (a : Cloud e A) : Sheen K (fun _ => a) :=
  ⟨.const _,_,.const _,fun _ => rfl⟩

lemma Sheen.shift_const {p : (ℕ → K) → Cloud e A} (hp : Sheen K p) (s : ℝ) :
    Sheen K (fun x => shift s (p x)) := by
  obtain ⟨h,hh,he⟩ := hp.glint
  refine ⟨hp.pos.shift s,_,hh.add (.const s),fun x => ?_⟩
  simp [he]

lemma Sheen.shift {p : (ℕ → W.disk) → Cloud e A} (hp : Sheen W.disk p)
    {f : ℂ → ℝ} (hf : Glint W.disk f) :
    Sheen W.disk (fun x => shift (f (st e x)) (p x)) := by
  obtain ⟨h,hh,he⟩ := hp.glint
  refine ⟨hf.shift_pos hp.pos,_,hh.add hf,fun x => ?_⟩
  simp [he]

/-- Positive volume plus harmonic value. -/
def Heard (e : Env) (K : Set X) (f : (ℕ → K) → ℝ) :=
  ∃ (A : Slot) (_ : Live A) (p : (ℕ → K) → Cloud e A) (h : X → ℝ),
    Positive (plot K) p ∧ Glint K h ∧ ∀ x, f x = vol (p x) + h (st e x)

namespace Heard

variable {f g : (ℕ → K) → ℝ}

lemma zero : Heard e K (fun _ => 0) := by
  refine ⟨1, inferInstance,_,_,.const 0,.const 0,?_⟩
  simp

lemma add (hf : Heard e K f) (hg : Heard e K g) :
    Heard e K (fun x => f x + g x) := by
  obtain ⟨A,hA,p,h,hp,hh,he⟩ := hf
  obtain ⟨B,hB,q,k,hq,hk,he'⟩ := hg
  refine ⟨_,_,_,_,hp.ten hq,hh.add hk,fun x => ?_⟩
  simp only [he,he',vol_ten]
  ring

lemma sum {ι : Type} (s : Finset ι) {f : ι → (ℕ → K) → ℝ}
    (hf : ∀ i ∈ s, Heard e K (f i)) :
    Heard e K (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero (e:=e) (K:=K)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (by simp [hj])))

lemma gap {p q : (ℕ → K) → Cloud e A} (hp : Positive (plot K) p) (hq : Sheen K q) :
    Heard e K (fun x => gap (p x) (q x)) := by
  obtain ⟨h,hh,he⟩ := hq.glint
  refine ⟨_,_,_,_,hp.sup hq.pos,hh.neg,fun x => ?_⟩
  simp [H2.gap,he,sub_eq_add_neg]

lemma maximum [PreconnectedSpace X] (hf : Heard e K f) (Kc : Venue K)
    {g : X → ℝ} (hg : Glint K g)
    (h : ∀ y : ℕ → K, (∀ i, (y i : X) ∈ frontier K) → f y ≤ g (st e y))
    (x : ℕ → K) : f x ≤ g (st e x) := by
  obtain ⟨A,hA,p,k,hp,hk,he⟩ := hf
  rw [he,← le_sub_iff_add_le]
  exact Kc.maximum hp (hg.sub hk).cont (hg.sub hk).harm
    (fun y hy => le_sub_iff_add_le.mpr (by rw [← he]; exact h y hy)) x

end Heard

lemma Sheen.compare [PreconnectedSpace X] {p q : (ℕ → K) → Cloud e A}
    (hq : Sheen K q) (hp : Positive (plot K) p) (Kc : Venue K)
    (h : ∀ y : ℕ → K, (∀ i, (y i : X) ∈ frontier K) → p y ≤ q y)
    (x : ℕ → K) : p x ≤ q x := by
  refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  exact (Heard.gap hp hq).maximum Kc (.const 0)
    (fun y hy => (gap_of_le (h y hy)).le) x

lemma Sheen.ten {p : (ℕ → K) → Cloud e A} {q : (ℕ → K) → Cloud e B}
    (hp : Sheen K p) (hq : Sheen K q) :
    Sheen K (fun x => (p x).ten (q x)) := by
  obtain ⟨h,hh,he⟩ := hp.glint
  obtain ⟨k,hk,he'⟩ := hq.glint
  exact ⟨hp.pos.ten hq.pos,_,hh.add hk,by simp [he,he']⟩

/-- Free map on K: continuous and positive with harmonic volume. -/
structure Silk (K : Set X) (u : X → Cloud e A) : Prop where
  cont : ContinuousOn u K
  pos : Positive (plot K) (fun x => u (st e x))
  glint : Glint K (fun x => vol (u x))

namespace Silk

variable {u v : X → Cloud e A}

lemma sheen (hu : Silk K u) : Sheen K (fun x => u (st e x)) :=
  ⟨hu.pos,_,hu.glint,fun _ => rfl⟩

lemma congr (hu : Silk K u) (Kc : Venue K) (h : EqOn v u K) : Silk K v := by
  refine ⟨hu.cont.congr h,?_,hu.glint.congr (fun _ hx => congrArg vol (h hx))⟩
  rw [show (fun x => v (st e x)) = (fun x : ℕ → K => u (st e x)) from
    funext fun x => h (Kc.st_mem e x)]
  exact hu.pos

lemma const (a : Cloud e A) : Silk K (fun _ => a) :=
  ⟨continuousOn_const,.const _,.const _⟩

lemma ten (hu : Silk K u) {v : X → Cloud e B} (hv : Silk K v) :
    Silk K (fun x => (u x).ten (v x)) := by
  refine ⟨fun _ hx => tendsto_ten (hu.cont _ hx) (hv.cont _ hx),hu.pos.ten hv.pos,?_⟩
  simpa using hu.glint.add hv.glint

lemma act_const (hu : Silk K u) {g : BasisChange B A} (hr : e.Ready g) :
    Silk K (fun x => act g (u x)) := by
  refine ⟨(isometry_act hr).continuous.comp_continuousOn hu.cont,hu.pos.act_const hr,?_⟩
  simpa [vol_act hr] using hu.glint.add (.const (e.drift g))

lemma pull (hu : Silk K u) {Y : Type} [MetricSpace Y] [Surface Y]
    {L : Set Y} (Lc : Venue L)
    {f : Y → X} (hc : ContinuousOn f L) (hh : HolOn f (interior L))
    (hm : MapsTo f L K) (hi : MapsTo f (interior L) (interior K)) :
    Silk L (fun y => u (f y)) :=
  ⟨hu.cont.comp hc hm,pull_pos Lc hu.pos hc hh hm hi,
    hu.glint.cont.comp hc hm,hu.glint.harm.comp hh hi⟩

lemma disk (hu : Silk K u) {f : ℂ → X} (hh : HolOn f W.disk)
    (hi : MapsTo f W.disk (interior K)) :
    Silk W.disk (fun z => u (f z)) :=
  hu.pull venue_disk hh.continuousOn (hh.mono interior_subset)
    (hi.mono_right interior_subset) (hi.mono_left interior_subset)

end Silk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
