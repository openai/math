module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Subobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core.Grades
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

section

open Set Filter Topology MeasureTheory

namespace BSD.P2.Profile

variable {b r : Profile} {F : Level}

private theorem envelope {U : Set F.Time} {z : TimeAxis}
    (hr : r.Basic) (hF : r.AtLevel F) (hU : IsOpen U) (hz : F.resTime z ∈ U) :
    ∃ f : Profile, f.Basic ∧
      ∀ y, IsGLB ((fun x ↦ r.down F (F.resTime y * x⁻¹)) '' U) (f y) := by
  let S (y : TimeAxis) := (fun x ↦ r.down F (F.resTime y * x⁻¹)) '' U
  have lo (y) : 0 ∈ lowerBounds (S y) := by rintro _ ⟨x,-,rfl⟩; exact hr.nonneg _
  have mem (y) : r.right z y ∈ S y := by
    refine ⟨F.resTime z,hz,?_⟩
    simp only [right_apply, ← map_inv, ← map_mul,hF.down_resTime]
  let g y := sInf (S y)
  have inf (y) : IsGLB (S y) (g y) := isGLB_csInf ⟨_,mem y⟩ ⟨_,lo y⟩
  have nn (y) : 0 ≤ g y := (inf y).2 (lo y)
  have le (y) : g y ≤ r.right z y := (inf y).1 (mem y)
  have usc : UpperSemicontinuous g := by
    intro y t h
    obtain ⟨_,⟨x,hx,rfl⟩,-,ht⟩ := (inf y).exists_between h
    have c : Tendsto (fun y' ↦ (x * (F.resTime y)⁻¹) * F.resTime y') (𝓝 y) (𝓝 x) := by
      simpa using (F.continuous_resTime.tendsto y).const_mul (x * (F.resTime y)⁻¹)
    filter_upwards [c.eventually (hU.mem_nhds hx)] with y' hy
    refine lt_of_le_of_lt ((inf y').1 ⟨_,hy,?_⟩) ht
    simp
  let f : Profile := {
    toFun := g
    level' := ⟨F, fun y y' h ↦ by dsimp [g,S]; rw [h]⟩
    meas _ := usc.measurable.comp (TimeType.continuous_mk continuous_id
      continuous_const).measurable
    tail := (r.right z).tail.mono fun y ↦ by
      rw [abs_of_nonneg (nn y)]
      exact (le y).trans (le_abs_self _)
  }
  obtain ⟨L,hL⟩ := (hr.right z).compact
  exact ⟨f, ⟨nn, L, fun y hy ↦ hL y (((nn y).lt_of_ne hy.symm).trans_le (le y)).ne'⟩, inf⟩

private theorem local_envelope (hr : r.Lsc) (hF : r.AtLevel F) {ε : ℝ} (hε : 0 < ε)
    (z : TimeAxis) :
    ∃ (U : Set F.Time) (f : Profile), IsOpen U ∧ F.resTime z ∈ U ∧
      f.Basic ∧ r.mu - ε < f.mu ∧
      ∀ x y : TimeAxis, F.resTime x ∈ U → f y ≤ r (y * x⁻¹) := by
  obtain ⟨U,hU,c⟩ := (nhds_basis_opens (F.resTime z)).exists_antitone_subbasis
  choose f hf inf using fun n ↦ envelope hr.toBasic hF (hU n).2 (hU n).1
  have low (n) (x y : TimeAxis) (hx : F.resTime x ∈ U n) :
      f n y ≤ r (y * x⁻¹) :=
    (inf n y).1 ⟨_,hx,by simp only [← map_inv, ← map_mul,hF.down_resTime]⟩
  have td (y : TimeAxis) : Tendsto (fun n ↦ f n y) atTop (𝓝 (r.right z y)) := by
    refine tendsto_order.2 ⟨?_, fun _ h ↦ Eventually.of_forall fun n ↦
      lt_of_le_of_lt (low n z y (hU n).1) h⟩
    intro t ht
    obtain ⟨s,hs,h⟩ := exists_between ht
    have lsc : LowerSemicontinuous (fun x ↦ r.down F (F.resTime y * x⁻¹)) :=
      (hr.down F).comp (continuous_const.mul continuous_inv)
    rw [right_apply, ← hF.down_resTime,map_mul,map_inv] at h
    have := lsc _ _ h
    obtain ⟨m,hm⟩ := c.mem_iff.mp this
    filter_upwards [eventually_ge_atTop m] with n hn
    refine hs.trans_le ((inf n y).2 ?_)
    rintro _ ⟨x,hx,rfl⟩
    exact le_of_lt (hm (c.antitone hn hx))
  have tm : Tendsto (fun n ↦ (f n).mu) atTop (𝓝 r.mu) := by
    rw [← r.mu_right z]
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (f n).integrable.1)
      (r.right z).integrable (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall td)
    rw [Real.norm_of_nonneg ((hf n).nonneg y)]
    exact low n z y (hU n).1
  obtain ⟨n,hn⟩ := (tm.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  exact ⟨_,_,(hU n).2,(hU n).1,hf n,hn,low n⟩

open scoped Classical in
private theorem indicator_cut {U : Set F.Time} (hU : MeasurableSet U)
    (hb : b.Basic) (hF : b.AtLevel F) :
    ∃ c : Profile, c.Basic ∧ c.AtLevel F ∧ c ≤ b ∧
      ∀ x, c x = if F.resTime x ∈ U then b x else 0 := by
  let g x := if F.resTime x ∈ U then b x else 0
  have le (x) : g x ≤ b x := by unfold g; split; exact le_rfl; exact hb.nonneg x
  have nn (x) : 0 ≤ g x := by unfold g; split; exact hb.nonneg x; exact le_rfl
  have atF : Function.FactorsThrough g F.resTime := by
    intro x y e; simp only [g,e,hF e]
  have hm : Measurable g :=
    Measurable.ite (F.continuous_resTime.measurable hU) b.measurable measurable_const
  let c : Profile := {
    toFun := g
    level' := ⟨_,atF⟩
    meas _ := hm.comp (TimeType.continuous_mk continuous_id continuous_const).measurable
    tail := b.tail.mono fun x ↦ by rw [abs_of_nonneg (nn x)]; exact (le x).trans (le_abs_self _)
  }
  exact ⟨c, ⟨nn, hb.compact.mono fun x e ↦ le_antisymm ((le x).trans e.le) (nn x)⟩,
    atF, le, fun _ ↦ rfl⟩

theorem envelope_induction (hb : b.Basic) (hr : r.Lsc) {ε : ℝ} (hε : 0 < ε)
    (P : Profile → Prop) (zero : P 0)
    (single : ∀ a, a.Basic → a ≤ b → a ≠ 0 → ∀ f : Profile,
      f.Basic → r.mu - ε < f.mu →
      (∀ x y, 0 < a x → f y ≤ r (y * x⁻¹)) →
      P a)
    (add : ∀ a c : Profile, a.Basic → c.Basic → a ⊓ c = 0 →
      P a → P c → P (a+c)) : P b := by
  classical
  obtain ⟨F,hbF,hrF⟩ := b.common_level r
  choose U f op mem hf mass le using local_envelope hr hrF hε
  obtain ⟨t, ht⟩ := hb.compact.hasCompactSupport.elim_finite_subcover
    (fun z ↦ F.resTime ⁻¹' U z)
    (fun z ↦ (op z).preimage F.continuous_resTime)
    (fun x _ ↦ mem_iUnion.mpr ⟨x,mem x⟩)
  suffices aux : ∀ s : Finset TimeAxis, ∀ a : Profile, a.Basic → a.AtLevel F → a ≤ b →
      (∀ x, a x ≠ 0 → ∃ z ∈ s, F.resTime x ∈ U z) → P a from
    aux t b hb hbF le_rfl (fun x hx ↦ let ⟨_,h,k⟩ := mem_iUnion₂.mp (ht (subset_tsupport _ hx)); ⟨_,h,k⟩)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a _ _ _ ha
    have : a = 0 := ext fun x ↦ by
      by_contra h
      simpa using ha x h
    exact this.symm ▸ zero
  | @insert z s _ ih =>
    intro a ha hF h hc
    obtain ⟨a₁,h₁,-,l₁,e₁⟩ := indicator_cut (op z).measurableSet ha hF
    obtain ⟨a₂,h₂,hF₂,l₂,e₂⟩ := indicator_cut (op z).measurableSet.compl ha hF
    have eq : a = a₁+a₂ := ext fun x ↦ by
      rw [add_apply,e₁,e₂]
      by_cases h : F.resTime x ∈ U z <;> simp [h]
    rw [eq]
    refine add a₁ a₂ h₁ h₂ ?_ ?_ (ih a₂ h₂ hF₂ (l₂.trans h) ?_)
    · ext x
      rw [inf_apply,e₁,e₂]
      have : 0 ≤ a x := ha.nonneg x
      by_cases h : F.resTime x ∈ U z <;> simp [h,this]
    · by_cases hz : a₁ = 0
      · exact hz.symm ▸ zero
      refine single _ h₁ (l₁.trans h) hz (f z) (hf z) (mass z) fun x y hx ↦ le z x y ?_
      by_contra hh
      simp [e₁,hh] at hx
    · intro x hx
      rw [e₂] at hx
      split at hx
      · rename_i hnot
        obtain ⟨y,hy,hy'⟩ := hc x hx
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact (hnot hy').elim
        · exact ⟨_,h,hy'⟩
      · contradiction

/-- Envelope induction, recording the rectangle tests needed in a cell.
Here `g` is headroom between the envelope `f` and `β`. -/
theorem comparison_induction {β : Profile} (hb : b.Basic) (hr : r.Lsc) (hβ : β.Basic)
    (cover : ∀ x y : TimeAxis, 0 < b x → 0 < r (y * x⁻¹) →
      x.R * b x + y.R * r (y * x⁻¹) ≤ y.R * β y)
    {ε : ℝ} (hε : 0 < ε)
    (P : Profile → Prop) (zero : P 0)
    (single : ∀ a f g : Profile, a.Basic → f.Basic → g.Basic → f + g = β →
      r.mu - ε < f.mu →
      (∀ u : ℝ, 0 < u → r.TestPair (u • a) ((f - u • g)⁺)) →
      P a)
    (add : ∀ a c : Profile, a.Basic → c.Basic → a ⊓ c = 0 →
      P a → P c → P (a+c)) : P b := by
  refine envelope_induction hb hr hε P zero ?_ add
  intro a ha ab a₀ f hf mass low
  have h (x y : TimeAxis) (ax : 0 < a x) (fy : 0 < f y) :
      x.R * a x + y.R * f y ≤ y.R * β y :=
    (add_le_add (mul_le_mul_of_nonneg_left (ab x) x.R_pos.le)
      (mul_le_mul_of_nonneg_left (low x y ax) y.R_pos.le)).trans
      (cover x y (ax.trans_le (ab x)) (fy.trans_le (low x y ax)))
  have le (y) : f y ≤ β y := by
    by_cases fy : 0 < f y
    · obtain ⟨x,ax⟩ : ∃ x, 0 < a x := by
        by_contra! k
        exact a₀ (le_antisymm k ha.nonneg)
      exact (mul_le_mul_iff_right₀ y.R_pos).mp <|
        (le_add_of_nonneg_left (mul_pos x.R_pos ax).le).trans (h x y ax fy)
    · exact (not_lt.mp fy).trans (hβ.nonneg y)
  refine single a f (β-f) ha hf ⟨sub_nonneg.mpr le, hβ.compact.sub hf.compact⟩
    (add_sub_cancel ..) mass ?_
  intro u hu x y ax fy
  simp only [smul_apply, posPart_apply, sub_apply] at ax fy ⊢
  replace ax := pos_of_mul_pos_right ax hu.le
  have k := (lt_sup_iff.mp fy).resolve_right (lt_irrefl _)
  rw [posPart_eq_self.mpr k.le]
  have p : 0 < f y := (mul_nonneg hu.le (sub_nonneg.mpr (le y))).trans_lt (sub_pos.mp k)
  linarith only [mul_le_mul_of_nonneg_left (h x y ax p) hu.le,
    mul_le_mul_of_nonneg_left (low x y ax) y.R_pos.le]

end BSD.P2.Profile

end


noncomputable section

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology Set

namespace BSD.P2.Tape.Compare
open H SharedCat

/-- Limsup inequality as width goes to infinity. -/
private def Bound (f : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ s, r < s → ∀ᶠ w in atTop, f w ≤ s

namespace Bound
variable {f g : ℝ → ℝ} {a b : ℝ}
private theorem mono (h : Bound f a) (e : ∀ w, g w ≤ f w) (k : a ≤ b) : Bound g b :=
  fun s hs ↦ (h s (k.trans_lt hs)).mono fun w hw ↦ (e w).trans hw

private theorem lim (h : Tendsto f atTop (𝓝 a)) : Bound f a :=
  fun _ hs ↦ h.eventually (ge_mem_nhds hs)

private theorem add (h : Bound f a) (k : Bound g b) :
    Bound (fun w ↦ f w + g w) (a+b) := by
  intro s hs
  filter_upwards [h (a+(s-a-b)/2) (by linarith), k (b+(s-a-b)/2) (by linarith)]
  intro w hw hw'
  linarith

private theorem ticks {x : ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s t, 0 ≤ s → s < t → t ≤ 1 → t-s ≤ δ →
      Bound (fun w ↦ x s w - x t w) ((t-s)*a)) :
    Bound (fun w ↦ x 0 w - x 1 w) a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1/δ)
  suffices aux : ∀ i : ℕ, ∀ t, 0 < t → t ≤ 1 → t ≤ i*δ →
      Bound (fun w ↦ x 0 w - x t w) (t*a) by
    simpa using aux n 1 zero_lt_one le_rfl ((div_lt_iff₀ hδ).mp hn).le
  intro i
  induction i with
  | zero =>
    intro t ht _ h
    simp at h
    exact (not_le.mpr ht h).elim
  | succ i ih =>
    intro t ht ht' ht''
    rcases le_or_gt t δ with k | k
    · simpa using h 0 t le_rfl ht ht' (by simpa)
    push_cast at ht''
    specialize ih (t-δ) (sub_pos.mpr k) (by linarith) (by linarith)
    specialize h (t-δ) t (by linarith) (by linarith) ht' (by linarith)
    exact (ih.add h).mono (fun w ↦ by linarith) (by linarith)

end Bound

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] {F : Level}
    {p q r : Profile}

/-- For two first-axis priors, common second-axis prior. -/
theorem size_delta (v : ℝ) {n : Profile}
    (hr : r.Regular F) (hp : p.Basic) (hq : q.Basic) (hn : n.Basic) :
    Tendsto (fun w ↦ size (T.diag w v r ⊓ T.kernel w p ⊗ₖ T.kernel v n) -
      size (T.diag w v r ⊓ T.kernel w q ⊗ₖ T.kernel v n)) atTop
      (𝓝 ((q.mu - p.mu)*(v - n.mu - r.mu)⁺)) := by
  simp only [T.size_diag_inf_tensor_kernel _ _ hr.lsc hp hn,
    T.size_diag_inf_tensor_kernel _ _ hr.lsc hq hn]
  rcases le_or_gt (v-n.mu) r.mu with hv | hv
  · have eq (z : ℝ) : size (T.diag z (v-n.mu) r) = 0 := by
      refine le_antisymm ?_ (size_nonneg _)
      exact (T.size_diag_upper hr.nonneg hr.compact hr.bv).trans (by
        rw [posPart_eq_zero.mpr (sub_nonpos.mpr hv),mul_zero])
    simp only [eq,sub_self,posPart_eq_zero.mpr (sub_nonpos.mpr hv),mul_zero]
    exact tendsto_const_nhds
  rw [posPart_eq_self.mpr (sub_nonneg.mpr hv.le)]
  have k (z : ℝ) := (T.limit_size_diag hr.nonneg hr.compact hr.bv hv).comp
    (tendsto_atTop_add_const_right atTop (-z) tendsto_id)
  have d := ((k q.mu).sub (k p.mu)).add_const ((q.mu-p.mu)*(v-n.mu-r.mu))
  rw [sub_self,zero_add] at d
  refine d.congr (fun w ↦ ?_)
  simp only [Function.comp_apply,id_eq, ← sub_eq_add_neg]
  ring

/-- Single-axis version. -/
theorem cyl_delta (v : ℝ)
    (hr : r.Regular F) (hp : p.Basic) (hq : q.Basic) :
    Tendsto (fun w ↦ size (T.diag w v r ⊓ T.kernel w p ⊗ₖ ⊤) -
      size (T.diag w v r ⊓ T.kernel w q ⊗ₖ ⊤)) atTop
      (𝓝 ((q.mu - p.mu) * size (T.kernel v r))) := by
  rw [T.size_kernel v hr.nonneg]
  simpa using size_delta T v hr hp hq .zero


section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

private theorem join_leak (U D A : L) :
    dirDist U (D ⊔ A) =
      size (U ⊔ D) - size D + size (D ⊓ A) - size ((U ⊔ D) ⊓ A) := by
  rw [dirDist_eq_size_sup_sub, ← sup_assoc]
  linarith only [size_inf_add_size_sup D A,size_inf_add_size_sup (U ⊔ D) A]

private theorem merge_leak (U D A B P : L) (hp : A ⊔ B ≤ P) (hu : U ≤ P) :
    dirDist U (D ⊔ (A ⊓ B)) ≤ dirDist U (D ⊔ A) + dirDist U (D ⊔ B) +
      ((size (D ⊓ P) - size (D ⊓ A)) - (size (D ⊓ B) - size (D ⊓ (A ⊓ B)))) := by
  rw [join_leak,join_leak,join_leak]
  have e := join_leak U D P
  rw [dirDist_eq_zero.mpr (hu.trans le_sup_right)] at e
  let X := U ⊔ D
  have le : X ⊓ A ⊔ X ⊓ B ≤ X ⊓ P := le_inf (sup_le inf_le_left inf_le_left)
    ((sup_le_sup inf_le_right inf_le_right).trans hp)
  have z := size_mono le
  have h := size_inf_add_size_sup (X ⊓ A) (X ⊓ B)
  rw [inf_inf_inf_comm,inf_idem] at h
  dsimp [X] at z h
  linarith only [e,z,h]

private theorem step_leak {Y D S T B R : L} (ys : Y ≤ S) (yt : Y ≤ T ⊔ B) (ts : T ≤ S)
    (ry : R ≤ Y) (rd : R ≤ D) :
    dirDist Y D - dirDist (Y ⊓ T) D ≤
      (size (S ⊓ B) - size (T ⊓ B)) - (size R - size (R ⊓ T)) := by
  have a : dirDist Y T ≤ dirDist (S ⊓ B) T := by
    rw [dirDist_eq_size_sup_sub,dirDist_eq_size_sup_sub]
    refine sub_le_sub_right (size_mono (sup_le ?_ le_sup_right)) _
    rw [inf_sup_assoc_of_le _ ts,sup_comm]
    exact le_inf ys yt
  have b : dirDist R T ≤ dirDist (Y ⊓ D) T := dirDist_mono (le_inf ry rd) le_rfl
  unfold dirDist at *
  rw [inf_right_comm, inf_eq_right.mpr ts] at a
  rw [inf_right_comm Y T D]
  linarith only [a,b]

end Lattice


private def leak (p r β : Profile) (v : ℝ) (a : Profile) (w : ℝ) :=
  dirDist (T.kernel w p ⊗ₖ T.kernel v β)
    (T.diag w v r ⊔ T.kernel w (p+a) ⊗ₖ ⊤)

variable {a b β : Profile} (v : ℝ)

private theorem merge
    (hr : r.Regular F) (hp : p.Basic)
    (ha : a.Basic) (hb : b.Basic) (hab : a ⊓ b = 0)
    {c : ℝ} (h : Bound (leak T p r β v a) (c*a.mu))
    (k : Bound (leak T p r β v b) (c*b.mu)) :
    Bound (leak T p r β v (a+b)) (c*(a+b).mu) := by
  refine ((h.add k).add (Bound.lim ((cyl_delta T v hr hp (hp.add ha)).sub
    (cyl_delta T v hr (hp.add hb) (hp.add (ha.add hb)))))).mono ?_ ?_
  · intro w
    have e : p+(a+b) = (p+a) ⊔ (p+b) := by
      rw [← add_sup, ← inf_add_sup a b,hab,zero_add]
    unfold leak
    rw [e,T.kernel_sup w (hp.add ha).nonneg (hp.add hb).nonneg,inf_tensorCut]
    exact merge_leak _ _ _ _ _
      (sup_le
        (tensorCut_mono (T.kernel_antitone w hp.nonneg (le_add_of_nonneg_right ha.nonneg)) le_rfl)
        (tensorCut_mono (T.kernel_antitone w hp.nonneg (le_add_of_nonneg_right hb.nonneg)) le_rfl))
      (tensorCut_mono le_rfl le_top)
  · simp only [Profile.mu_add]; exact le_of_eq (by ring)

private theorem positive {a b c : ℝ} (hc : 0 ≤ c) (h : a-b ≤ c) :
    a⁺ - b⁺ ≤ c := by
  rw [sub_le_iff_le_add]
  exact sup_le (by linarith [le_posPart b]) (add_nonneg hc (posPart_nonneg b))

/-- If the grade of Y satisfies a rectangle test with right profile f,
and contains through deeper vanishing the sections with right prior n,
its leakage on one increment is limited by the two mass estimates. -/
private theorem step
    (hr : r.Regular F) (hp : p.Basic) (hq : q.Basic) (pq : p ≤ q)
    {f n : Profile} (hf : f.Basic) (hn : n.Basic)
    (Y D : (w : ℝ) → Cut (T.obj w ⊗ T.obj v))
    (ys : ∀ w, Y w ≤ T.kernel w p ⊗ₖ ⊤)
    (yt : ∀ w, Y w ≤ T.rect w v q f)
    (ry : ∀ w, T.diag w v r ⊓ T.kernel w p ⊗ₖ T.kernel v n ≤ Y w)
    (big : ∀ w, T.diag w v r ≤ D w) :
    Bound (fun w ↦ dirDist (Y w) (D w) - dirDist (Y w ⊓ T.kernel w q ⊗ₖ ⊤) (D w))
      ((q.mu-p.mu)*(v-f.mu)⁺ - (q.mu-p.mu)*(v-n.mu-r.mu)⁺) := by
  refine Bound.mono (Bound.lim ((tendsto_const_nhds (x := (q.mu-p.mu)*(v-f.mu)⁺)).sub
    (size_delta T v hr hp hq hn))) (fun w ↦ ?_) le_rfl
  have qp := T.kernel_antitone w hp.nonneg pq
  refine (step_leak (B := ⊤ ⊗ₖ T.kernel v f) (ys w) (yt w) (tensorCut_mono qp le_rfl)
    (ry w) (inf_le_left.trans (big w))).trans ?_
  rw [cylL, ← tensorCut_eq_inf, ← tensorCut_eq_inf, inf_assoc, ← tensorCut_inf_inf,
    inf_eq_right.mpr qp,inf_top_eq,size_tensorCut,size_tensorCut, ← sub_mul,
    T.size_kernel w hp.nonneg,T.size_kernel w hq.nonneg,T.size_kernel v hf.nonneg]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right
    (positive (sub_nonneg.mpr (Profile.mu_mono pq)) (le_of_eq (by ring))) (posPart_nonneg _)) _

private theorem test {f g : Profile} (w : ℝ) (hr : r.Lsc) (hp : p.Basic)
    (ha : a.Basic) (hf : f.Basic) (hg : g.Basic)
    (h : ∀ u : ℝ, 0 < u → r.TestPair (u • a) ((f - u • g)⁺))
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    T.diag w v r ⊓ T.kernel w (p+s • a) ⊗ₖ T.kernel v ((1-s) • g) ≤
      T.rect w v (p+t • a) (f+(1-t) • g) := by
  rcases le_or_gt t s with e | e
  · exact inf_le_right.trans ((tensorCut_mono
      (T.kernel_antitone w (hp.add (ha.smul ht.1)).nonneg
        (add_le_add le_rfl (smul_le_smul_of_nonneg_right e ha.nonneg))) le_top).trans le_sup_left)
  have bg : ((f - (t-s) • g)⁺).Basic :=
    ⟨posPart_nonneg _,(hf.compact.sub (hg.compact.smul _)).posPart⟩
  refine (T.diag_prior_le_rect w v hr (hp.add (ha.smul hs.1))
    (hg.smul (sub_nonneg.mpr hs.2)) (ha.smul (sub_nonneg.mpr e.le)) bg
    (h _ (sub_pos.mpr e))).trans ?_
  rw [add_assoc, ← add_smul, add_sub_cancel]
  apply sup_le_sup le_rfl
  apply tensorCut_mono le_rfl
  refine T.kernel_antitone v (hf.add (hg.smul (sub_nonneg.mpr ht.2))).nonneg ?_
  convert add_le_add (le_refl ((1-s) • g)) (le_posPart (f-(t-s) • g)) using 1
  ext
  simp only [Profile.add_apply,Profile.smul_apply,Profile.sub_apply]
  ring

private theorem cell {f g : Profile}
    (hr : r.Regular F) (hp : p.Basic) (ha : a.Basic) (hf : f.Basic) (hg : g.Basic)
    {ε : ℝ} (hε : 0 < ε)
    (mass : r.mu - ε < f.mu)
    (h : ∀ u : ℝ, 0 < u → r.TestPair (u • a) ((f - u • g)⁺)) :
    Bound (leak T p r (f+g) v a) (ε*a.mu) := by
  let δ := (f.mu - (r.mu-ε))/(g.mu+1)
  have pos : 0 < g.mu+1 := by linarith [Profile.mu_nonneg hg.nonneg]
  have hd : 0 < δ := div_pos (sub_pos.mpr mass) pos
  let Z (w : ℝ) := ⨅ t, ⨅ (_ : t ∈ Icc (0:ℝ) 1),
    T.rect w v (p+t • a) (f+(1-t) • g)
  let Y (s : ℝ) w := Z w ⊓ T.kernel w (p+s • a) ⊗ₖ ⊤
  let D w := T.diag w v r ⊔ T.kernel w (p+a) ⊗ₖ ⊤
  refine Bound.mono (Bound.ticks (x := fun s w ↦ dirDist (Y s w) (D w)) hd ?_) ?_ le_rfl
  · intro s t hs st ht short
    have hs1 : s ∈ Icc (0:ℝ) 1 := ⟨hs,st.le.trans ht⟩
    have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans st.le,ht⟩
    have pq : p+s • a ≤ p+t • a :=
      add_le_add le_rfl (smul_le_smul_of_nonneg_right st.le ha.nonneg)
    have ps := hp.add (ha.smul hs)
    have pt := hp.add (ha.smul ht1.1)
    refine (step T v hr ps pt pq (hf.add (hg.smul (sub_nonneg.mpr ht)))
      (hg.smul (sub_nonneg.mpr hs1.2)) (Y s) D (fun _ ↦ inf_le_right)
      (fun _ ↦ inf_le_left.trans (iInf_le_of_le t (iInf_le _ ht1)))
      (fun w ↦ le_inf (le_iInf₂ fun _ hu ↦ test T v w hr.lsc hp ha hf hg h hs1 hu)
        (inf_le_right.trans (tensorCut_mono le_rfl le_top)))
      (fun _ ↦ le_sup_left)).mono ?_ ?_
    · intro w; dsimp only [Y]
      rw [inf_assoc,inf_eq_right.mpr
        (tensorCut_mono (T.kernel_antitone w ps.nonneg pq) le_rfl)]
    · rw [← mul_sub]
      calc
        _ ≤ ((p+t • a).mu - (p+s • a).mu) * ε := by
          apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (Profile.mu_mono pq))
          apply positive hε.le
          simp only [Profile.mu_add,Profile.mu_smul]
          linarith only [(le_div_iff₀ pos).mp short, st]
        _ = _ := by simp only [Profile.mu_add,Profile.mu_smul]; ring
  · intro w
    have endpt : Y 1 w ≤ D w := by
      dsimp only [Y,D]; rw [one_smul]; exact inf_le_right.trans le_sup_right
    rw [dirDist_eq_zero.mpr endpt,sub_zero]
    dsimp only [Y]
    rw [zero_smul,add_zero]
    refine dirDist_mono (le_inf (le_iInf₂ fun t ht ↦ ?_) (tensorCut_mono le_rfl le_top)) le_rfl
    refine le_trans (tensorCut_mono le_top ?_) le_sup_right
    exact T.kernel_antitone v (hf.add (hg.smul (sub_nonneg.mpr ht.2))).nonneg
      (add_le_add le_rfl (smul_le_of_le_one_left hg.nonneg (sub_le_self _ ht.1)))

/-- The rank of the image modulo the section sweep tends to zero. -/
theorem lower
    (hp : p.Basic) (hb : b.Basic) (hr : r.Regular F) (hβ : β.Basic)
    (cover : ∀ x y : TimeAxis, 0 < b x → 0 < r (y * x⁻¹) →
      x.R * b x + y.R * r (y * x⁻¹) ≤ y.R * β y) :
    Tendsto (fun w ↦ dirDist (T.kernel w p ⊗ₖ T.kernel v β)
      (T.diag w v r ⊔ T.kernel w (p+b) ⊗ₖ ⊤)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h ↦ Eventually.of_forall fun _ ↦
    h.trans_le (dirDist_nonneg ..), fun d hd ↦ ?_⟩
  have pos : 0 < b.mu+1 := by linarith [Profile.mu_nonneg hb.nonneg]
  let ε := d/(b.mu+1)
  have he : 0 < ε := div_pos hd pos
  have lt : ε*b.mu < d := by
    linarith only [show ε*(b.mu+1)=d from div_mul_cancel₀ _ pos.ne',he]
  obtain ⟨c,hc,cd⟩ := exists_between lt
  suffices Bound (leak T p r β v b) (ε*b.mu) from
    (this c hc).mono fun w hw ↦ hw.trans_lt cd
  refine Profile.comparison_induction hb hr.lsc hβ cover he
    (fun a ↦ Bound (leak T p r β v a) (ε*a.mu)) ?_ ?_ (fun _ _ ha hb' hab ↦
      merge T v hr hp ha hb' hab)
  · intro s hs
    rw [Profile.mu_zero,mul_zero] at hs
    refine Eventually.of_forall fun w ↦ LE.le.trans (le_of_eq ?_) hs.le
    rw [leak,add_zero]
    exact dirDist_eq_zero.mpr ((tensorCut_mono le_rfl le_top).trans le_sup_right)
  · rintro a f g ha hf hg rfl
    exact cell T v hr hp ha hf hg he

end BSD.P2.Tape.Compare

end

/-!
# Contact comparison

Use the large-width prefix estimates to sandwich induced cuts.
Apply grade exactness for saturated representatives.
Also prove the low-codimension estimate used in the pressure argument,
with inclusion at the integral level.
-/

noncomputable section

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.Compare
open H SharedCat

local infixr:70 " ⊗ₛ " => Subobject.tensor

variable {A : Arith} [Shifts A] [H.Good A] (T : Tape A) [T.Good] {F : Level}

variable {p q a b r α β : Profile}

private theorem rat (w : ℝ) (hp : p.Regular F) : Rational (T.kernel w p) :=
  T.rational_kernel hp.nonneg hp.compact hp.bv

section Lattice
variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
  {P Q D Z U : L} (pq : Q ≤ P) (lo : Q ≤ Z) (sec : D ⊓ P ≤ Z)
include pq lo sec

private theorem lower_err (up : U ≤ P) :
    dirDist U Z ≤ dirDist U (D ⊔ Q) := by
  have h : (D ⊔ Q) ⊓ P ≤ Z := by
    rw [sup_comm,sup_inf_assoc_of_le _ pq]
    exact sup_le lo sec
  unfold dirDist
  refine sub_le_sub_left (size_mono (le_inf inf_le_left (le_trans ?_ h))) _
  exact le_inf inf_le_right (inf_le_left.trans up)

private theorem upper_err {c : ℝ} (rank : size Z = size Q + c)
    (qu : Q ≤ U) (du : D ⊓ P ≤ U) :
    dirDist Z U ≤ c - (size (D ⊓ P) - size (D ⊓ Q)) := by
  have h := size_inf_add_size_sup (D ⊓ P) Q
  rw [inf_assoc,inf_eq_right.mpr pq] at h
  unfold dirDist
  linarith only [rank,h,size_mono (le_inf (sup_le sec lo) (sup_le du qu))]

end Lattice


private theorem pull_rect {w u : ℝ} (v : ℝ)
    (hp : p.Regular F) (hα : α.Regular F) (i : Nat.Primes) (e : w ≤ u) :
    pullCut (T.radix i w u ▷ T.obj v) (T.rect u v p α) = T.rect w v p α := by
  let f := (sat (T.kernel u p)).proj
  let g := (sat (T.kernel v α)).proj
  have f0 : pullCut f ⊥ = T.kernel u p := by unfold f; rw [pullCut_proj_bot,(rat T _ hp).liftCut_sat]
  have g0 : pullCut g ⊥ = T.kernel v α := by unfold g; rw [pullCut_proj_bot,(rat T _ hα).liftCut_sat]
  have eq : T.rect u v p α = pullCut (f ⊗ₘ g) ⊥ := by
    rw [pullCut_tensor_bot,f0,g0]; rfl
  rw [eq, ← pullCut_comp, ← tensorHom_id,tensorHom_comp_tensorHom,Category.id_comp,
    pullCut_tensor_bot,pullCut_comp,f0,g0,T.pull_radix_kernel _ e hp.nonneg]
  rfl

private theorem ok {w : ℝ} (v : ℝ)
    (hp : p.Regular F) (hq : q.Regular F) (hr : r.Regular F)
    (pq : p ≤ q) (hw : q.mu < w) :
    T.InducedOK F w p q (T.kernel v r) :=
  (T.core_kernel v hr.nonneg hr.atLevel).inducedOK (rat T _ hr) hp hq pq hw

private theorem induced_lower {w : ℝ} (v : ℝ)
    (hp : p.Regular F) (hb : b.Regular F) (hr : r.Regular F) (hβ : β.Regular F)
    (hw : (p+b).mu < w)
    (hl : ∀ x y : TimeAxis, 0 < b x → 0 < r (y * x⁻¹) →
      x.R * b x + y.R * r (y * x⁻¹) ≤ y.R * β y) :
    T.kernel w p ⊗ₖ T.kernel v β ≤ T.induced w p (p+b) (T.kernel v r) := by
  refine dirDist_eq_zero.mp (le_antisymm (ge_of_tendsto
    (lower T v hp.basic hb.basic hr hβ.basic hl) ?_) (dirDist_nonneg ..))
  have pq : p ≤ p+b := le_add_of_nonneg_right hb.nonneg
  filter_upwards [eventually_ge_atTop w] with u hu
  let i : Nat.Primes := ⟨2,Nat.prime_two⟩
  have := T.mono_radix i hu
  have k := ok T v hp (hp.add hb) hr pq (hw.trans_le hu)
  rw [← (ok T v hp (hp.add hb) hr pq hw).pull_radix i hu,
    ← T.pull_radix_kernel i hu hp.nonneg, ← pullCut_whiskerRight_mono]
  exact (dirDist_pullCut_le ..).trans (lower_err
    (tensorCut_mono (T.kernel_antitone u hp.nonneg pq) le_rfl)
    k.lo k.sections (tensorCut_mono le_rfl le_top))

private theorem induced_upper {w : ℝ} (v : ℝ)
    (hp : p.Regular F) (ha : a.Regular F) (hq : q.Regular F)
    (hr : r.Regular F) (hα : α.Regular F)
    (aq : p+a ≤ q) (hw : q.mu < w) (hu : r.TestPair a α) :
    T.induced w p q (T.kernel v r) ≤ T.rect w v (p+a) α := by
  have pq : p ≤ q := (le_add_of_nonneg_right ha.nonneg).trans aq
  have lim := (cyl_delta T v hr hp.basic hq.basic).const_sub ((q.mu-p.mu)*size (T.kernel v r))
  rw [sub_self] at lim
  refine dirDist_eq_zero.mp (le_antisymm (ge_of_tendsto lim ?_) (dirDist_nonneg ..))
  filter_upwards [eventually_ge_atTop w] with u e
  let i : Nat.Primes := ⟨2,Nat.prime_two⟩
  have k := ok T v hp hq hr pq (hw.trans_le e)
  rw [← (ok T v hp hq hr pq hw).pull_radix i e,
    ← pull_rect T v (hp.add ha) hα i e]
  refine (dirDist_pullCut_le ..).trans (upper_err
    (tensorCut_mono (T.kernel_antitone u hp.nonneg pq) le_rfl)
    k.lo k.sections k.rank
    ((tensorCut_mono (T.kernel_antitone u (hp.add ha).nonneg aq) le_rfl).trans le_sup_left)
    ?_)
  simpa only [T.kernel_zero,zero_add] using! T.diag_prior_le_rect u v hr.lsc hp.basic
    .zero ha.basic hα.basic hu

private theorem sat_upper {w v : ℝ} (hp : p.Regular F) (hq : q.Regular F)
    {z : Cut (T.obj w ⊗ T.obj v)} (hz : Rational z) (e : z ≤ T.rect w v p q) :
    sat z ≤ sat (T.kernel w p) ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ sat (T.kernel v q) := by
  rw [← (rat T w hp).sat_sup_tensor (rat T v hq)]
  exact hz.sat_mono (((rat T w hp).tensor (rational_top _)).sup
    ((rational_top _).tensor (rat T v hq))) e

public theorem wild_comparison {w : ℝ} (v : ℝ)
    (hp : p.Regular F) (ha : a.Regular F) (hb : b.Regular F) (hr : r.Regular F)
    (hα : α.Regular F) (hβ : β.Regular F)
    (hw : (p+a+b).mu < w) (hu : r.TestPair a α)
    (hl : ∀ x y : TimeAxis, 0 < b x → 0 < r (y * x⁻¹) →
      x.R * b x + y.R * r (y * x⁻¹) ≤ y.R * β y) :
    sat (T.kernel w p) ⊗ₛ sat (T.kernel v β) ≤
      sat (T.kernel w (p+a)) ⊗ₛ ⊤ ⊔ sat (T.kernel w (p+b)) ⊗ₛ ⊤ ⊔
      sat (T.kernel w p) ⊗ₛ sat (T.kernel v α) := by
  have pb : p ≤ p+b := le_add_of_nonneg_right hb.nonneg
  have pa : p ≤ p+a := le_add_of_nonneg_right ha.nonneg
  have bq : p+b ≤ p+a+b := add_le_add pa le_rfl
  have aq : p+a ≤ p+a+b := le_add_of_nonneg_right hb.nonneg
  have wb := (Profile.mu_mono bq).trans_lt hw
  have k := ok T v hp ((hp.add ha).add hb) hr (pb.trans bq) hw
  rw [← (rat T w hp).sat_tensor (rat T v hβ)]
  refine (((rat T w hp).tensor (rat T v hβ)).sat_mono
    (ok T v hp (hp.add hb) hr pb wb).rational
    (induced_lower T v hp hb hr hβ wb hl)).trans ?_
  rw [k.join (hp.add hb) pb bq,cylL,(rat T _ (hp.add hb)).sat_tensor_top]
  refine sup_le ?_ (le_sup_right.trans le_sup_left)
  have u := sat_upper T (hp.add ha) hα k.rational
    (induced_upper T v hp ha ((hp.add ha).add hb) hr hα aq hw hu)
  have z := k.rational.sat_mono ((rat T w hp).tensor (rational_top _)) k.hi
  rw [(rat T w hp).sat_tensor_top] at z
  have i := (rat T w (hp.add ha)).sat_mono (rat T w hp) (T.kernel_antitone w hp.nonneg pa)
  refine (le_inf u z).trans ?_
  rw [sup_inf_assoc_of_le _ (Subobject.tensor_mono i le_rfl),inf_comm,
    ← (rat T w hp).saturated.tensor_eq_inf]
  exact sup_le_sup le_sup_left le_rfl

private theorem contact_limit {v : ℝ}
    (ha : a.Regular F) (hb : b.Regular F) (hab : a ⊓ b = 0) (hv : (a+b).mu < v) :
    Tendsto (fun w ↦ mass (T.obj w ⊗ T.obj v) - size (T.diag w v a ⊔ T.diag w v b))
      atTop (𝓝 (a.contact b)) := by
  have lim {p : Profile} (hp : p.Regular F) (e : p ≤ a+b) :=
    T.limit_size_diag hp.nonneg hp.compact hp.bv ((Profile.mu_mono e).trans_lt hv)
  have vp := (Profile.mu_nonneg (ha.add hb).nonneg).trans_lt hv
  have h := ((lim ha (le_add_of_nonneg_right hb.nonneg)).add
    (lim hb (le_add_of_nonneg_left ha.nonneg))).sub (lim (ha.add hb) le_rfl)
  rw [show a.contact b = a.energy + b.energy - (a+b).energy + (a.mu*b.nu+b.mu*a.nu)
    by rw [Profile.contact,Profile.cross]; ring]
  refine (h.add_const _).congr' ?_
  have eq : a ⊔ b = a+b := by rw [← inf_add_sup a b,hab,zero_add]
  filter_upwards [eventually_ge_atTop 0] with w hw
  have k := size_inf_add_size_sup (T.diag w v a) (T.diag w v b)
  rw [← T.diag_sup w v ha.nonneg hb.nonneg,eq] at k
  rw [mass_tensor,T.mass_obj,T.mass_obj,posPart_eq_self.mpr hw,posPart_eq_self.mpr vp.le,
    Profile.mu_add,Profile.nu_add]
  linarith only [k]

public theorem wild_pressure {v : ℝ}
    (ha : a.Regular F) (hb : b.Regular F) (hab : a ⊓ b = 0) (hv : (a+b).mu < v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℝ in atTop, ∃ L : Subobject (T.obj w ⊗ T.obj v),
      Saturated L ∧ mass (T.obj w ⊗ T.obj v) - size (liftCut L) < a.contact b + ε ∧
      ∀ f u t : Profile, f.Regular F → u.Regular F → t.Regular F →
        a.TestPair f u → b.TestPair f t →
        L ≤ sat (T.kernel w f) ⊗ₛ ⊤ ⊔ ⊤ ⊗ₛ sat (T.kernel v u) ⊔ ⊤ ⊗ₛ sat (T.kernel v t) := by
  filter_upwards [(contact_limit T ha hb hab hv).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))] with w hw
  have x := T.clear_diag w v ha.nonneg
  have y := T.clear_diag w v hb.nonneg
  have z := (x.sup y).rational
  refine ⟨_,z.saturated, ?_, ?_⟩
  · rw [z.liftCut_sat]
    exact hw
  intro f u t hf hu ht hau hbt
  rw [x.sat_sup y]
  exact sup_le
    ((sat_upper T hf hu x.rational
      (T.diag_le_rect w v ha.lsc hf.basic hu.basic hau)).trans le_sup_left)
    ((sat_upper T hf ht y.rational
      (T.diag_le_rect w v hb.lsc hf.basic ht.basic hbt)).trans (sup_le_sup le_sup_left le_rfl))

end BSD.P2.Tape.Compare

end

end OAI.NumberTheory.BirchSwinnertonDyer
