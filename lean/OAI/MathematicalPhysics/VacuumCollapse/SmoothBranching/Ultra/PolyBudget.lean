module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Local

/-!
# Polynomial bounds

Polynomials of standard (at level l) degree, bounded on limited inputs.
The budget is asked to absorb powers by standard exponents.

Coefficient, jet, Taylor cut and Taylor remainder estimates.
In particular we give two-point estimates (including a two-point first-order
expansion around a third point).
As an application we bound the polynomial Picard approximate inverses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open Taylor
open scoped ContDiff FastInstances FastInstances.Normed

variable {l : ℕ} {b : Budget} {A B : Hy ℝ}

namespace PB

variable {E : Type*} [NormedAddCommGroup E] {x y : Hy E}

theorem le (h : A ≲[b] B) (hx : Ev (‖x‖ ≤ A)) : ‖x‖ ≲[b] B :=
  .trans (.of_le (.of_forall (norm_nonneg _)) hx) h

theorem add (hx : ‖x‖ ≲[b] B) (hy : ‖y‖ ≲[b] B) : ‖x + y‖ ≲[b] B :=
  le (hx.add hy) (.of_forall (norm_add_le ..))

theorem sub (hx : ‖x‖ ≲[b] B) (hy : ‖y‖ ≲[b] B) : ‖x - y‖ ≲[b] B :=
  le (hx.add hy) (.of_forall (norm_sub_le ..))

theorem congr (hx : ‖x‖ ≲[b] B) (he : Ev (x = y)) : ‖y‖ ≲[b] B :=
  le hx (he.mono fun h => (congrArg norm h).ge)

theorem zero (E : Type*) [NormedAddCommGroup E] : ‖(0 : E)‖ ≲[b] B := by
  simp only [norm_zero]; exact .zero

theorem of_std (hb : b.StdPowers l) (hA : Std l A) : A ≲[b] 1 :=
  b.bound_one.mpr (hb.std_ok hA)

theorem sum {ι : Type*} [Nonempty ι] (s : Hy (Finset ι)) (f : Hy (ι → E))
    (hs : ↑(Finset.card s) ≲[b] 1)
    (hf : ∀ i : Hy ι, Ev (i ∈ s) → ‖f i‖ ≲[b] A) :
    ‖∑ i ∈ s, f i‖ ≲[b] A := by
  obtain ⟨C, hC, _, h⟩ := b.uniform (· ∈ s) (fun i => ‖f i‖) (fun _ => A) hf
  apply le (hs.mul_left ((b.bound_one.mpr hC).mul_left (.abs .rfl)))
  filter_upwards [h] with _ h
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact norm_sum_le_of_le s fun i hi => (le_abs_self _).trans (h i hi)

variable [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem map {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] A) (hx : ‖x‖ ≲[b] B) :
    ‖L x‖ ≲[b] A * B :=
  le (hL.mul hx) (.of_forall (L.le_opNorm x))

theorem map_one {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] 1) (hx : ‖x‖ ≲[b] A) :
    ‖L x‖ ≲[b] A := by
  simpa only [one_mul] using map hL hx

/-! Two-point estimates for general functions -/

variable {z a : Hy E} {f : Hy (E → F)}

theorem seg_sub (hx : ‖x - a‖ ≲[b] B) (hy : ‖y - a‖ ≲[b] B)
    (hz : Ev (z ∈ segment ℝ x y)) : ‖z - a‖ ≲[b] B := by
  apply le (hx.max hy)
  filter_upwards [hz] with _ h
  rw [← dist_eq_norm, ← Metric.mem_closedBall]
  exact (convex_closedBall ..).segment_subset
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_left ..)
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_max_right ..) h

theorem seg (hx : ‖x‖ ≲[b] B) (hy : ‖y‖ ≲[b] B)
    (hz : Ev (z ∈ segment ℝ x y)) : ‖z‖ ≲[b] B := by
  simpa only [sub_zero] using seg_sub (sub hx (zero E)) (sub hy (zero E)) hz

theorem mean (L : Hy (E →L[ℝ] F))
    (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ f z) ∧ ‖fderiv ℝ f z - L‖ ≲[b] A) :
    ‖f x - f y - L (x - y)‖ ≲[b] A * ‖x - y‖ := by
  obtain ⟨C, hC, _, h'⟩ := b.uniform (· ∈ segment ℝ x y) (fun z => ‖fderiv ℝ f z - L‖)
    (fun _ => A) (fun z hz => (h z hz).2)
  have hd : Ev (∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => (h z hz).1
  apply le (((b.bound_one.mpr hC).mul_left (.abs .rfl)).mul .rfl)
  filter_upwards [h', hd] with _ h' hd
  exact (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le' hd
    (fun z hz => (le_abs_self _).trans (h' z hz)) (right_mem_segment ..) (left_mem_segment ..)

theorem lip (h : ∀ z : Hy E, Ev (z ∈ segment ℝ x y) → JetAt b 1 A f z) :
    ‖f x - f y‖ ≲[b] A * ‖x - y‖ := by
  simpa only [zero_apply, sub_zero] using
    mean (f := f) (x := x) (y := y) (A := A) (b := b) 0 (fun z hz =>
      ⟨(h z hz).cd.mono (fun hc => hc.differentiableAt (by simp)),
        sub (JetAt.fderiv (k := 0) (h z hz)).val (zero _)⟩)

theorem increment (hx : ‖x - a‖ ≲[b] B) (hy : ‖y - a‖ ≲[b] B)
    (h : ∀ z : Hy E, ‖z - a‖ ≲[b] B → JetAt b 2 A f z) :
    ‖f x - f y - fderiv ℝ f a (x - y)‖ ≲[b] A * B * ‖x - y‖ := by
  apply mean; intro z hz
  have hz := seg_sub hx hy hz
  refine ⟨(h z hz).cd.mono fun hc => hc.differentiableAt (by simp), ?_⟩
  refine (lip (x := z) (y := a) (fun w hw => (h w (seg_sub hz ?_ hw)).fderiv)).trans (.mul .rfl hz)
  simp only [sub_self]
  exact zero _

end PB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

structure PolyBound (l : ℕ) (b : Budget) (f : Hy ((ι → ℝ) → E)) (A : Hy ℝ) : Prop where
  powers : b.StdPowers l
  degree : ∃ d : Hy ℕ, Std l d ∧ Ev (IsPoly d f)
  val {x : Hy (ι → ℝ)} : ‖x‖ ≲[b] 1 → ‖f x‖ ≲[b] A

variable {f g : Hy ((ι → ℝ) → E)} {d : Hy ℕ} {x y : Hy (ι → ℝ)}

namespace PolyBound

theorem congr (h : PolyBound l b f A) (he : Ev (f = g)) : PolyBound l b g A where
  powers := h.powers
  degree := by
    obtain ⟨d, hd, hf⟩ := h.degree
    exact ⟨d, hd, by filter_upwards [hf, he] with _ h e using e ▸ h⟩
  val hx := PB.congr (h.val hx) (he.mono fun e => congrFun e _)

theorem mono (h : PolyBound l b f A) (hA : A ≲[b] B) : PolyBound l b f B :=
  ⟨h.powers, h.degree, fun hx => (h.val hx).trans hA⟩

theorem mono_level {k : ℕ} (h : PolyBound l b f A) (hb : b.StdPowers k) (hl : l ≤ k) :
    PolyBound k b f A := by
  obtain ⟨d, hd, hp⟩ := h.degree
  exact ⟨hb, ⟨d, hd.mono hl, hp⟩, h.val⟩

/-! ## Algebra -/

theorem const {c : Hy E} (hb : b.StdPowers l) (hc : ‖c‖ ≲[b] A) :
    PolyBound l b (fun _ : ι → ℝ => c) A :=
  ⟨hb, ⟨0, .const _, .of_forall (.const _)⟩, fun _ => hc⟩

theorem zero (hb : b.StdPowers l) :
    PolyBound l b (fun _ : ι → ℝ => (0 : E)) A :=
  const hb (PB.zero E)

protected theorem id (hb : b.StdPowers l) : PolyBound l b (fun x : ι → ℝ => x) 1 :=
  ⟨hb, ⟨1, .const _, .of_forall .id⟩, fun hx => hx⟩

theorem add (hf : PolyBound l b f A) (hg : PolyBound l b g A) :
    PolyBound l b (fun x => f x + g x) A where
  powers := hf.powers
  degree := by
    obtain ⟨d, hd, pf⟩ := hf.degree
    obtain ⟨k, hk, pg⟩ := hg.degree
    refine ⟨max d k, hd.map₂ hk max, ?_⟩
    filter_upwards [pf, pg] with _ pf pg
    exact (pf.mono (le_max_left ..)).add (pg.mono (le_max_right ..))
  val hx := PB.add (hf.val hx) (hg.val hx)

theorem clm {L : Hy (E →L[ℝ] F)} (hf : PolyBound l b f A) (hL : ‖L‖ ≲[b] B) :
    PolyBound l b (fun x => L (f x)) (B * A) where
  powers := hf.powers
  degree := by
    obtain ⟨d, hd, pf⟩ := hf.degree
    exact ⟨d, hd, pf.mono fun p => p.clm _⟩
  val hx := PB.map hL (hf.val hx)

theorem clm_one {L : Hy (E →L[ℝ] F)} (hf : PolyBound l b f A) (hL : ‖L‖ ≲[b] 1) :
    PolyBound l b (fun x => L (f x)) A := by
  simpa only [one_mul] using hf.clm hL

theorem map (L : E →L[ℝ] F) (hf : PolyBound l b f A) :
    PolyBound l b (fun x => L (f x)) A :=
  hf.clm_one (.const _)

theorem neg (hf : PolyBound l b f A) : PolyBound l b (fun x => -f x) A :=
  hf.map (-ContinuousLinearMap.id ℝ E)

theorem sub (hf : PolyBound l b f A) (hg : PolyBound l b g A) :
    PolyBound l b (fun x => f x - g x) A := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {κ : Type*} {s : Finset κ} {f : Hy (κ → (ι → ℝ) → E)}
    (hb : b.StdPowers l) (hf : ∀ i ∈ s, PolyBound l b (f i) A) :
    PolyBound l b (fun x => ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hb
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem prodMk {g : Hy ((ι → ℝ) → F)} (hf : PolyBound l b f A) (hg : PolyBound l b g A) :
    PolyBound l b (fun x => (f x, g x)) A :=
  ((hf.map (.inl ..)).add (hg.map (.inr ..))).congr
    (.of_forall (by intro; funext x; ext <;> simp))

theorem fst {p : Hy ((ι → ℝ) → E × F)} (hp : PolyBound l b p A) :
    PolyBound l b (fun x => (p x).1) A := hp.map (.fst ..)

theorem snd {p : Hy ((ι → ℝ) → E × F)} (hp : PolyBound l b p A) :
    PolyBound l b (fun x => (p x).2) A := hp.map (.snd ..)

section Pi

variable {κ : Type*} [Fintype κ] {W : κ → Type*}
  [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  {p : Hy ((ι → ℝ) → ∀ i, W i)}

theorem apply (hp : PolyBound l b p A) (i : κ) : PolyBound l b (fun x => p x i) A :=
  hp.map (.proj i)

theorem pi (hb : b.StdPowers l) (hp : ∀ i, PolyBound l b (fun x => p x i) A) :
    PolyBound l b p A := by
  classical
  have h : PolyBound l b (fun x => ∑ i, Pi.single i (p x i)) A :=
    sum (f := fun i x => Pi.single i (p x i)) hb fun i _ => (hp i).map (.single ℝ W i)
  simpa only [Finset.univ_sum_single] using h

end Pi

theorem comp {κ : Type*} [Fintype κ] [DecidableEq κ] {g : Hy ((κ → ℝ) → (ι → ℝ))}
    (hf : PolyBound l b f A) (hg : PolyBound l b g 1) :
    PolyBound l b (fun x => f (g x)) A where
  powers := hf.powers
  degree := by
    obtain ⟨d, hd, pf⟩ := hf.degree
    obtain ⟨k, hk, pg⟩ := hg.degree
    refine ⟨d * k, hd.map₂ hk (· * ·), ?_⟩
    filter_upwards [pf, pg] with _ pf pg using pf.comp pg
  val hx := hf.val (hg.val hx)

theorem translate (hf : PolyBound l b f A) (hx : ‖x‖ ≲[b] 1) :
    PolyBound l b (fun y => f (x + y)) A :=
  hf.comp ((const hf.powers hx).add (.id hf.powers))

theorem bilinear {g : Hy ((ι → ℝ) → F)} (L : E →L[ℝ] F →L[ℝ] G)
    (hf : PolyBound l b f A) (hg : PolyBound l b g B) :
    PolyBound l b (fun x => L (f x) (g x)) (A * B) where
  powers := hf.powers
  degree := by
    obtain ⟨d, hd, pf⟩ := hf.degree
    obtain ⟨k, hk, pg⟩ := hg.degree
    refine ⟨d + k, hd.map₂ hk (· + ·), ?_⟩
    filter_upwards [pf, pg] with _ pf pg using pf.bilinear L pg
  val hx := PB.map ((hf.map L).val hx) (hg.val hx)

theorem smul {f : Hy ((ι → ℝ) → ℝ)} (hf : PolyBound l b f A) (hg : PolyBound l b g B) :
    PolyBound l b (fun x => f x • g x) (A * B) :=
  hf.bilinear (.lsmul ℝ ℝ) hg

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy ((ι → ℝ) → R)}
    (hf : PolyBound l b f A) (hg : PolyBound l b g B) :
    PolyBound l b (fun x => f x * g x) (A * B) :=
  hf.bilinear (.mul ℝ R) hg

theorem pow {f : Hy ((ι → ℝ) → ℝ)} (hf : PolyBound l b f A) (hd : Std l d) :
    PolyBound l b (fun x => f x ^ d) (A ^ d) where
  powers := hf.powers
  degree := by
    obtain ⟨k, hk, pf⟩ := hf.degree
    exact ⟨d * k, hd.map₂ hk (· * ·), pf.mono fun p => p.pow _⟩
  val hx := by
    simpa only [norm_pow] using (hf.val hx).pow_of_closed (hf.powers hd)

/-! ## Coefficients -/

private theorem std_through (hd : Std l d) {s : Hy (Multiset ι)}
    (hs : Ev (s ∈ through ι d)) : Std l s :=
  (hd.map fun d => (through ι d : Set _)).of_mem_finite (.of_forall (Finset.finite_toSet _)) hs

theorem of_coeff (hb : b.StdPowers l) (hd : Std l d) (hp : Ev (IsPoly d f))
    (hc : ∀ s : Hy (Multiset ι), Ev (Multiset.card s ≤ d) → ‖coeff f s‖ ≲[b] A) :
    PolyBound l b f A := by
  refine ⟨hb, ⟨d, hd, hp⟩, fun {x} hx => ?_⟩
  refine PB.congr (PB.sum (through ι d) (fun s => mon s x • coeff f s) (PB.of_std hb ?_) ?_)
    (hp.mono fun p => (p.eq_sum _).symm)
  · ustd [hd]
  intro s hs
  simp only [norm_smul]
  exact (PB.le (hb ((std_through hd hs).map Multiset.card) hx)
    (.of_forall (norm_mon_le ..))).mul_left (hc s (hs.mono mem_through.mp))

theorem coeff_of_samples (hb : b.StdPowers l) (hd : Std l d) (hp : Ev (IsPoly d f))
    (hf : ∀ x : Hy (ι → ℝ), Std l x → ‖f x‖ ≲[b] A)
    (s : Hy (Multiset ι)) : ‖coeff f s‖ ≲[b] A := by
  have h : Ev (Multiset.card s ≤ d ∨ d < Multiset.card s) := .of_forall (le_or_gt ..)
  rcases ev_or.mp h with hs | hs
  · refine PB.congr (PB.sum (through ι d) (fun t => dual d s t • f (node t)) (PB.of_std hb ?_) ?_)
      (hp.mono fun p => (p.coeff_eq_sum _).symm)
    · ustd [hd]
    intro t ht
    have ss := std_through hd (hs.mono mem_through.mpr)
    have st := std_through hd ht
    simp only [norm_smul]
    exact (PB.of_std hb (by ustd [hd, ss, st])).mul_left (hf _ (st.map node))
  · apply PB.congr (PB.zero E)
    filter_upwards [hp, hs] with _ hp hs using (hp.coeff_zero hs).symm

theorem of_samples (hb : b.StdPowers l) (hd : Std l d) (hp : Ev (IsPoly d f))
    (hf : ∀ x : Hy (ι → ℝ), Std l x → ‖f x‖ ≲[b] A) : PolyBound l b f A :=
  of_coeff hb hd hp fun s _ => coeff_of_samples hb hd hp hf s

protected theorem coeff (h : PolyBound l b f A) (s : Hy (Multiset ι)) :
    ‖coeff f s‖ ≲[b] A := by
  obtain ⟨_, hd, hp⟩ := h.degree
  exact coeff_of_samples h.powers hd hp (fun _ hx => h.val (PB.of_std h.powers (hx.map norm))) s

theorem mono_budget {c : Budget} (h : PolyBound l b f A) (hbc : b ≤ c)
    (hc : c.StdPowers l) : PolyBound l c f A := by
  obtain ⟨_, hd, hp⟩ := h.degree
  exact of_coeff hc hd hp fun s _ => (h.coeff s).mono hbc

/-! ## Jets -/

protected theorem contDiff (h : PolyBound l b f A) (m : Hy ℕ∞ω) : Ev (ContDiff ℝ m f) := by
  obtain ⟨_, _, hp⟩ := h.degree
  exact hp.mono fun p => p.contDiff

protected theorem pds (h : PolyBound l b f A) (s : Hy (List ι)) :
    PolyBound l b (pds s f) A := by
  obtain ⟨d, hd, hp⟩ := h.degree
  refine ⟨h.powers, ⟨d, hd, hp.mono fun p => (p.mono (Nat.le_add_right ..)).pds⟩, ?_⟩
  intro x hx
  apply PB.congr ((h.translate hx).coeff ↑s)
  filter_upwards [hp] with _ hp
  rw [coeff_translate]
  exact pds_perm (Multiset.coe_eq_coe.mp (Multiset.coe_toList _)) hp.contDiffAt

protected theorem pd (h : PolyBound l b f A) (i : Hy ι) : PolyBound l b (pd i f) A :=
  h.pds [i]

/-- No standardness needed on the order: derivatives above the degree vanish. -/
theorem jet (h : PolyBound l b f A) (hx : ‖x‖ ≲[b] 1) (k : Hy ℕ) : JetAt b k A f x := by
  obtain ⟨d, hd, hp⟩ := h.degree
  have hj : JetAt b d A f x :=
    JetAt.of_pds (hp.mono fun p => p.contDiffAt) (fun s _ => (h.pds s).val hx) (h.powers hd)
  apply JetAt.of_bound hj.bound
  filter_upwards [hp] with _ hp
  refine ⟨hp.contDiffAt, jnorm_le_iff.mpr fun i _ => ?_⟩
  rcases le_or_gt i d with hi | hi
  · exact iteratedFDeriv_le_jnorm hi
  · rw [hp.iterated_zero hi, norm_zero]
    exact jnorm_nonneg ..

theorem cut_of_jet (hb : b.StdPowers l) (hd : Std l d) (hj : JetAt b d A f 0) :
    PolyBound l b (cut d f) A := by
  refine of_coeff hb hd (.of_forall isPoly_cut) fun s hs => PB.le hj.bound ?_
  filter_upwards [hs, hj.cd] with _ hs hj
  rw [coeff_cut, ite_eq_left hs]
  exact norm_pds_le_jnorm hj (by simpa only [Multiset.length_toList] using hs)

theorem of_jet (hb : b.StdPowers l) (hd : Std l d) (hp : Ev (IsPoly d f))
    (hj : JetAt b d A f 0) : PolyBound l b f A :=
  (cut_of_jet hb hd hj).congr (hp.mono fun p => p.cut_eq)

protected theorem cut (h : PolyBound l b f A) (k : Hy ℕ) : PolyBound l b (cut k f) A := by
  obtain ⟨d, hd, hp⟩ := h.degree
  have e : Ev (k ≤ d ∨ d ≤ k) := .of_forall (le_total ..)
  rcases ev_or.mp e with hk | hk
  · exact cut_of_jet h.powers (hd.of_le hk) (h.jet (PB.zero _) k)
  · apply h.congr
    filter_upwards [hp, hk] with _ hp hk using (hp.mono hk).cut_eq.symm

/-! ## Remainder estimates -/

theorem lip (h : PolyBound l b f A) (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) :
    ‖f x - f y‖ ≲[b] A * ‖x - y‖ :=
  PB.lip fun _ hz => h.jet (PB.seg hx hy hz) _

theorem lip_one (h : PolyBound l b f 1) (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) :
    ‖f x - f y‖ ≲[b] ‖x - y‖ := by simpa only [one_mul] using h.lip hx hy

theorem lip_zero (h : PolyBound l b f 1) (h0 : Ev (f 0 = 0)) (hx : ‖x‖ ≲[b] 1) :
    ‖f x‖ ≲[b] ‖x‖ := by
  have e := h.lip_one hx (PB.zero _)
  simp only [sub_zero] at e
  exact PB.congr e (by filter_upwards [h0] with _ e; rw [e, sub_zero])

variable {a : Hy (ι → ℝ)}

theorem increment (h : PolyBound l b f A) (ha : ‖a‖ ≲[b] 1) (hB : B ≲[b] 1)
    (hx : ‖x - a‖ ≲[b] B) (hy : ‖y - a‖ ≲[b] B) :
    ‖f x - f y - fderiv ℝ f a (x - y)‖ ≲[b] A * B * ‖x - y‖ :=
  PB.increment hx hy fun _ hz =>
    h.jet (by simpa only [sub_add_cancel] using PB.add (hz.trans hB) ha) _

theorem increment_zero (h : PolyBound l b f A) (hB : B ≲[b] 1)
    (hx : ‖x‖ ≲[b] B) (hy : ‖y‖ ≲[b] B) :
    ‖f x - f y - fderiv ℝ f 0 (x - y)‖ ≲[b] A * B * ‖x - y‖ :=
  h.increment (PB.zero _) hB (PB.sub hx (PB.zero _)) (PB.sub hy (PB.zero _))

theorem quadratic (h : PolyBound l b f A) (hx : ‖x‖ ≲[b] 1) :
    ‖f x - f 0 - fderiv ℝ f 0 x‖ ≲[b] A * ‖x‖ ^ 2 := by
  simpa only [sub_zero, sq, mul_assoc] using h.increment_zero hx (x := x) .rfl (PB.zero _)

end PolyBound

namespace PB

/-- Derivative remainder from jets along the segment. -/
theorem iter_sub_cut {m : Hy ℕ}
    (hj : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) → JetAt b (d + 1) A f (t • x))
    (hm : Ev (m ≤ d + 1)) :
    ‖iteratedFDeriv ℝ m (f - cut d f) x‖ ≲[b] A * ‖x‖ ^ (d + 1 - m) := by
  obtain ⟨C, hC, hp, h⟩ := jetAt_uniform b (· ∈ Set.Icc 0 1)
    (fun _ => d + 1) (fun _ => A) (fun _ => f) (fun t : ℝ => t • x) hj
  refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) ((hC.mul_left (.abs .rfl)).mul .rfl)
  filter_upwards [h, hm, hp] with _ h hm hp
  exact (norm_iterated_sub_cut_le (fun t ht => (h t ht).1)
    (fun t ht => (iteratedFDeriv_le_jnorm le_rfl).trans (h t ht).2) hm).trans
    (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _)))

theorem sub_cut
    (hj : ∀ t : Hy ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) → JetAt b (d + 1) A f (t • x)) :
    ‖f x - cut d f x‖ ≲[b] A * ‖x‖ ^ (d + 1) := by
  simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply, Nat.sub_zero] using
    iter_sub_cut hj (.of_forall (Nat.zero_le _))

end PB

theorem PolyBound.sub_cut (h : PolyBound l b f A) (hx : ‖x‖ ≲[b] 1) (d : Hy ℕ) :
    ‖f x - cut d f x‖ ≲[b] A * ‖x‖ ^ (d + 1) := by
  refine PB.sub_cut fun t ht => h.jet (PB.le hx ?_) _
  filter_upwards [ht] with _ ht
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-! ## Polynomial inverse to arbitrary standard order -/

namespace PB

noncomputable section
open scoped LocalTactic

/-- n Picard steps for inversion of f at zero. -/
def back (f : E → E) (L : E →L[ℝ] E) : ℕ → E → E
  | 0 => fun _ => 0
  | n + 1 => fun p => back f L n p + L (p - f (back f L n p))

theorem back_zero {f : E → E} (L : E →L[ℝ] E) (hf : f 0 = 0) (n : ℕ) : back f L n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [back, ih, hf, sub_self, map_zero, add_zero]

theorem back_degree {f : (ι → ℝ) → (ι → ℝ)} {d : ℕ} (hf : IsPoly d f)
    (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (n : ℕ) : IsPoly ((d + 1) ^ n) (back f L n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    rw [back, pow_succ', add_one_mul]
    exact (ih.mono (Nat.le_add_left ..)).add
      (((IsPoly.id.mono (Nat.succ_le_iff.mpr (by positivity))).sub
        ((hf.comp ih).mono (Nat.le_add_right ..))).clm L)

theorem back_deriv {f : (ι → ℝ) → (ι → ℝ)} {d : ℕ} (hf : IsPoly d f) (h0 : f 0 = 0)
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hL : ∀ v, L (fderiv ℝ f 0 v) = v)
    {n : ℕ} (hn : 0 < n) : fderiv ℝ (back f L n) 0 = L := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hf' : Differentiable ℝ f := (hf.contDiff (k := 1)).differentiable (by simp)
  have hd : Differentiable ℝ (back f L n) :=
    ((back_degree hf L n).contDiff (k := 1)).differentiable (by simp)
  have h := (hd 0).hasFDerivAt
  rw [back]
  refine (h.add (L.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub
    ((hf' _).hasFDerivAt.comp _ h)))).fderiv.trans ?_
  ext v : 1
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply, map_sub,
    back_zero L h0, hL, add_sub_cancel]

variable {f : Hy ((ι → ℝ) → (ι → ℝ))} {L : Hy ((ι → ℝ) →L[ℝ] (ι → ℝ))}
variable {n : Hy ℕ}

theorem back_poly (hb : Local₂ l b.Bound) (hf : PolyBound l b f 1)
    (hL : ‖L‖ ≲[b] 1) (hn : Std l n) : PolyBound l b (back f L n) 1 := by
  refine ⟨hf.powers, ?_, ?_⟩
  · obtain ⟨d, hd, hp⟩ := hf.degree
    exact ⟨(d + 1) ^ n, by ustd [hd, hn], hp.mono fun p => back_degree p _ _⟩
  intro x hx
  have loc : Local l (fun k : Hy ℕ => ‖back f L k x‖ ≲[b] 1) := by show_local [hb]
  exact loc.induction (zero _) (fun _ _ ih => add ih (map_one hL (sub hx (hf.val ih)))) n hn

structure Invertible (l : ℕ) (b : Budget) (f : Hy ((ι → ℝ) → (ι → ℝ)))
    (L : Hy ((ι → ℝ) →L[ℝ] (ι → ℝ))) : Prop where
  loc : Local₂ l b.Bound
  poly : PolyBound l b f 1
  zero : Ev (f 0 = 0)
  limited : ‖L‖ ≲[b] 1
  left : Ev (∀ v, L (fderiv ℝ f 0 v) = v)
  right : Ev (∀ v, fderiv ℝ f 0 (L v) = v)

namespace Invertible

variable (h : Invertible l b f L)
include h

theorem deriv (hn : Ev (0 < n)) : Ev (fderiv ℝ (back f L n) 0 = L) := by
  obtain ⟨_, _, hp⟩ := h.poly.degree
  filter_upwards [hp, h.zero, h.left, hn] with _ hp h0 hL hn using back_deriv hp h0 hL hn

theorem bound (hn : Std l n) : PolyBound l b (back f L n) 1 :=
  back_poly h.loc h.poly h.limited hn

theorem size (hn : Std l n) (hA : A ≲[b] 1) (hx : ‖x‖ ≲[b] A) :
    ‖back f L n x‖ ≲[b] A :=
  ((h.bound hn).lip_zero (h.zero.mono fun h0 => back_zero _ h0 _) (hx.trans hA)).trans hx

private theorem gain (hA : A ≲[b] 1) (hx : ‖x‖ ≲[b] A) (hy : ‖y‖ ≲[b] A)
    (hd : ‖x - y‖ ≲[b] A ^ n) :
    ‖f x - f y - fderiv ℝ f 0 (x - y)‖ ≲[b] A ^ (n + 1) := by
  simpa only [one_mul, pow_succ'] using (h.poly.increment_zero hA hx hy).trans (.mul .rfl hd)

theorem err_left (hn : Std l n) (hA : A ≲[b] 1) (hx : ‖x‖ ≲[b] A) :
    ‖back f L n (f x) - x‖ ≲[b] A ^ (n + 1) := by
  have loc : Local l (fun k : Hy ℕ => ‖back f L k (f x) - x‖ ≲[b] A ^ (k + 1)) := by
    show_local [h.loc]
  refine loc.induction ?_ ?_ n hn
  · simpa only [back, zero_sub, norm_neg, Nat.zero_add, pow_one] using hx
  intro k hk ih
  have hy := h.size hk hA ((h.poly.lip_zero h.zero (hx.trans hA)).trans hx)
  refine congr (map_one h.limited (h.gain hA hx hy ?_)) ?_
  · exact le ih (.of_forall (norm_sub_rev ..).le)
  · filter_upwards [h.left] with _ hl
    rw [map_sub, hl, back]
    dsimp only
    abel

theorem err_right (hn : Std l n) (hA : A ≲[b] 1) (hx : ‖x‖ ≲[b] A) :
    ‖f (back f L n x) - x‖ ≲[b] A ^ (n + 1) := by
  have loc : Local l (fun k : Hy ℕ => ‖f (back f L k x) - x‖ ≲[b] A ^ (k + 1)) := by
    show_local [h.loc]
  refine loc.induction ?_ ?_ n hn
  · simp only [back, Nat.zero_add, pow_one]
    exact sub (congr (PB.zero _) (h.zero.mono Eq.symm)) hx
  intro k hk ih
  have hy := h.size hk hA hx
  have hz := h.size (hk.map (· + 1)) hA hx
  have e : Ev (back f L (k + 1) x - back f L k x = L (x - f (back f L k x))) :=
    .of_forall (by intro; simp only [back, add_sub_cancel_left])
  refine congr (h.gain hA hz hy ?_) ?_
  · exact congr (map_one h.limited (le ih (.of_forall (norm_sub_rev ..).le))) (e.mono Eq.symm)
  · filter_upwards [h.right, e] with _ hr e
    rw [e, hr]
    abel

end Invertible
end
end PB

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
