module

public import OAI.NumberTheory.BSD.C06.Poly.Basic
import OAI.NumberTheory.BSD.C06.Poly.Grid
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.AG.Widths.ProjectPull
import OAI.NumberTheory.BSD.AG.FMat.PDLift

/-!
# Sampling and extrapolation

A pack of samples in a given scope allows extrapolating all
polynomials throughout that scope. Finite sample packs are
available within any tail of good widths.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.EP
open scoped ComplexOrder
open Filter Topology
open FMat

variable {s t : Scope} {P Q : Poly} {U V W : Width}

/-! ## The tail filter -/

private lemma proj_pd : (2 • projW s).PD s := by
  rw [two_smul]
  exact PD.proj.add PD.proj

private lemma big (hp : V.PD s) (hs : U.In s) (he : star U = U) :
    ∀ᶠ n : ℕ in atTop, U ≤ n • V := by
  simpa only [Nat.cast_smul_eq_nsmul] using
    tendsto_natCast_atTop_atTop.eventually (hp.eventually_le_smul hs he)

local instance : Nonempty {W | GoodWidthIn s W} := ⟨⟨0, GoodWidthIn.zero⟩⟩

local instance : IsDirectedOrder {W | GoodWidthIn s W} where
  directed U V := by
    have hU : GoodWidthIn s U := U.property
    have hV : GoodWidthIn s V := V.property
    obtain ⟨n, hu, hv⟩ := ((big proj_pd hU.2 hU.1.herm).and
      (big proj_pd hV.2 hV.1.herm)).exists
    exact ⟨⟨_, GoodWidthIn.two_smul_proj.nsmul n⟩, hu, hv⟩

instance : (tail s).NeBot := by unfold tail; infer_instance

theorem eventually_tail {p : Width → Prop} :
    (∀ᶠ W in tail s, p W) ↔ ∃ U, GoodWidthIn s U ∧
      ∀ W, GoodWidthIn s W → U ≤ W → p W := by
  rw [tail, eventually_map, eventually_atTop]
  exact ⟨fun ⟨U, h⟩ => ⟨U, U.property, fun W hw => h ⟨W, hw⟩⟩,
    fun ⟨U, hu, h⟩ => ⟨⟨U, hu⟩, fun W => h W W.property⟩⟩

theorem eventually_ge_herm (hs : U.In s) (he : star U = U) :
    ∀ᶠ W in tail s, U ≤ W := by
  obtain ⟨n, hn⟩ := (big proj_pd hs he).exists
  exact (eventually_ge (GoodWidthIn.two_smul_proj.nsmul n)).mono fun _ => hn.trans

theorem eventually_sub_pd (hs : U.In s) (he : star U = U) :
    ∀ᶠ W in tail s, (W - U).PD s := by
  filter_upwards [eventually_goodWidthIn s,
    eventually_ge_herm (In.proj.add hs) (by rw [star_add, star_proj, he])] with W hw hw'
  exact PD.proj.mono (hw.2.sub hs) (le_sub_iff_add_le.mpr hw')

theorem eventually_pd (s : Scope) : ∀ᶠ W in tail s, W.PD s := by
  simpa only [sub_zero] using eventually_sub_pd (s := s) In.zero (star_zero ..)

variable {ι : Type*} {l : Filter ι} {f g : ι → Width}

theorem tendsto_tail_iff : Tendsto f l (tail s) ↔
    (∀ᶠ i in l, GoodWidthIn s (f i)) ∧
    (∀ U, GoodWidthIn s U → ∀ᶠ i in l, U ≤ f i) := by
  refine ⟨fun h => ⟨h.eventually (eventually_goodWidthIn s),
    fun U hu => h.eventually (eventually_ge hu)⟩, ?_⟩
  rintro ⟨hv, h⟩ p hp
  obtain ⟨U, hu, e⟩ := (eventually_tail (p := fun x => x ∈ p)).mp hp
  exact (hv.and (h U hu)).mono fun _ ⟨hv, hi⟩ => e _ hv hi

theorem tendsto_tail_nsmul (hv : GoodWidthIn s V) (hp : V.PD s) :
    Tendsto (fun n : ℕ => n • V) atTop (tail s) :=
  tendsto_tail_iff.mpr ⟨Eventually.of_forall hv.nsmul, fun _ hu => big hp hu.2 hu.1.herm⟩

theorem tendsto_tail_proj (s : Scope) :
    Tendsto (fun n : ℕ => n • (2 • projW s)) atTop (tail s) :=
  tendsto_tail_nsmul GoodWidthIn.two_smul_proj proj_pd

theorem tendsto_tail_add_const (hv : GoodWidthIn s V) :
    Tendsto (fun W => W + V) (tail s) (tail s) := by
  refine tendsto_tail_iff.mpr ⟨(eventually_goodWidthIn s).mono (fun _ hw => hw.add hv), ?_⟩
  intro U hu
  exact (eventually_ge (hu.sub hv)).mono fun _ => sub_le_iff_le_add.mp

theorem tendsto_tail_add (hf : Tendsto f l (tail s)) (hg : Tendsto g l (tail t)) :
    Tendsto (fun i => f i + g i) l (tail (s ∪ t)) := by
  rw [tendsto_tail_iff] at *
  refine ⟨?_, ?_⟩
  · filter_upwards [hf.1, hg.1] with i h₁ h₂
    exact (h₁.mono Finset.subset_union_left).add (h₂.mono Finset.subset_union_right)
  · intro U hu
    obtain ⟨n, hn⟩ := (big (proj_pd.add_union proj_pd) hu.2 hu.1.herm).exists
    rw [smul_add] at hn
    exact ((hf.2 _ (.nsmul .two_smul_proj n)).and
      (hg.2 _ (.nsmul .two_smul_proj n))).mono (fun _ h => hn.trans (add_le_add h.1 h.2))

theorem eventually_tail_add {p : Width → Prop} (h : ∀ᶠ W in tail (s ∪ t), p W) :
    ∀ᶠ U in tail s, ∀ᶠ V in tail t, p (U + V) :=
  ((tendsto_tail_add tendsto_fst tendsto_snd).eventually h).curry

theorem tendsto_tail_restrict (h : s ⊆ t) :
    Tendsto (fun W => W.restrict s s) (tail t) (tail s) := by
  refine tendsto_tail_iff.mpr ⟨(eventually_goodWidthIn t).mono (fun _ hw => hw.restrict s), ?_⟩
  intro U hu
  filter_upwards [eventually_ge (hu.mono h)] with W hw
  rw [← hu.2.restrict_eq]
  simpa only [restrict, adj_proj] using FMat.conj_le_conj hw (proj s)

/-! ## Samples -/

/-- Enough points to recover all polynomial values in scope. -/
def Samples (s : Scope) (A : Set Width) : Prop :=
  ∀ ⦃P : Poly⦄, (∀ W ∈ A, P W = 0) → ∀ ⦃W : Width⦄, W.In s → P W = 0

variable {A B : Set Width}

namespace Samples

lemma mono (h : Samples s A) (hs : A ⊆ B) : Samples s B :=
  fun _ he => h (fun _ ha => he _ (hs ha))

lemma smaller (h : Samples s A) (hs : t ⊆ s) : Samples t A :=
  fun _ he _ hw => h he (In.mono hw hs)

lemma agree (h : Samples s A) (he : ∀ W ∈ A, P W = Q W) (hw : W.In s) :
    P W = Q W := by
  have := h (P := P-Q) (fun W hw => by rw [Poly.sub_apply, he W hw, sub_self]) hw
  rwa [Poly.sub_apply, sub_eq_zero] at this

lemma ext (h : Samples s A) (hp : P.On s) (hq : Q.On s)
    (he : ∀ W ∈ A, P W = Q W) : P = Q :=
  hp.ext hq (fun _ => h.agree he)

lemma eq_zero (h : Samples s A) (hp : P.On s) (he : ∀ W ∈ A, P W = 0) : P = 0 :=
  h.ext hp .zero (by simpa only [Poly.zero_apply])

lemma realWidthIn (s : Scope) : Samples s {W | RealWidthIn s W} := by
  intro P hp W hw
  rw [← P.project W]
  exact hp _ ⟨realWidth_projectWidth W, hw.projectWidth⟩

end Samples

private lemma step_good (d : Dir s) : GoodWidthIn s d.step := by
  cases h : d.divided with
  | false =>
    obtain ⟨i, hi, _, hrow⟩ := d.ord h
    rw [Dir.step, hrow]
    exact ⟨i.goodWidth_two_smul, (In.sq hi).smul 2⟩
  | true =>
    obtain ⟨_, hd⟩ := d.div h
    exact hd.outer.nsmul 2

private lemma affine_step (P : Poly) (W : Width) (d : Dir s)
    (h₀ : P W = 0) (h₁ : P (W + d.step) = 0) (r : ℝ) :
    P (W + r • d.step) = 0 := by
  have hd : d.step = (2:ℝ) • outer d.row := by simp [Dir.step, two_smul]
  rw [hd, P.affine d.sqRow, h₀] at h₁
  rw [hd, smul_smul, P.affine d.sqRow, h₀, mul_assoc, show
    2 * (P (W + outer d.row) - 0) = 0 by simpa only [zero_add] using h₁, mul_zero, add_zero]

private lemma cube (d : ι → Dir s) (P : Poly) (u : Finset ι) (r : ι → ℝ) (W : Width)
    (he : ∀ v ⊆ u, P (W + ∑ i ∈ v, (d i).step) = 0) :
    P (W + ∑ i ∈ u, r i • (d i).step) = 0 := by
  classical
  induction u using Finset.induction_on generalizing W with
  | empty => simpa using he ∅ (by rfl)
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, add_comm (r i • _), ← add_assoc]
    apply affine_step
    · exact ih _ (fun v hv => he v (hv.trans (Finset.subset_insert _ _)))
    · rw [add_right_comm]
      apply ih
      intro v hv
      rw [add_assoc, ← Finset.sum_insert (f := fun i => (d i).step) (fun h => hi (hv h))]
      exact he _ (Finset.insert_subset_insert i hv)

theorem exists_finset_samples {p : Width → Prop} (h : ∀ᶠ W in tail s, p W) :
    ∃ S : Finset Width, (∀ W ∈ S, p W) ∧ Samples s S := by
  classical
  obtain ⟨ι, _, d, hd⟩ := exists_grid s
  obtain ⟨U, hu, hp⟩ := eventually_tail.mp h
  refine ⟨Finset.univ.image (fun v : Finset ι => U + ∑ i ∈ v, (d i).step), ?_, ?_⟩
  · intro W hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    apply hp _ (hu.add (.sum (fun i _ => step_good (d i))))
    exact le_add_of_nonneg_right (Finset.sum_nonneg
      (fun i _ => nsmul_nonneg (outer_nonneg _) _))
  · intro P he
    apply Samples.realWidthIn s
    intro W (hw : RealWidthIn s W)
    rw [← add_sub_cancel U W]
    rw [← hd (hw.sub hu.toRealWidthIn)]
    exact cube d P _ (fun i => (d i).coeff (W-U)) U (fun v _ =>
      he _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))

theorem samples_of_tail (h : A ∈ tail s) : Samples s A := by
  obtain ⟨_, e, hS⟩ := exists_finset_samples (p := (· ∈ A)) h
  exact hS.mono (fun _ => e _)

theorem agree_of_tail (h : ∀ᶠ W in tail s, P W = Q W) (hw : W.In s) : P W = Q W :=
  (samples_of_tail h).agree (fun _ hw => hw) hw

theorem Poly.On.ext_tail (hp : P.On s) (hq : Q.On s)
    (h : ∀ᶠ W in tail s, P W = Q W) : P = Q :=
  hp.ext hq (fun _ => agree_of_tail h)

theorem Poly.On.eq_zero_of_tail (hp : P.On s) (h : ∀ᶠ W in tail s, P W = 0) : P = 0 :=
  (samples_of_tail h).eq_zero hp (fun _ hw => hw)

theorem interpolate_eq {f : Width → ℝ} (hp : P.On s)
    (h : ∀ᶠ W in tail s, P W = f W) : interpolate s f = P :=
  (interpolate_on s f).ext_tail hp <| (interpolate_eventually ⟨_, hp, h⟩).trans
    (EventuallyEq.symm h)

theorem Poly.On.interpolate (hp : P.On s) : interpolate s P = P :=
  interpolate_eq hp (Eventually.of_forall fun _ => rfl)

/-- Extending identities between functions that are separately polynomial. -/
theorem agree₂_of_tail {f g : Width → Width → ℝ}
    (hf₁ : ∀ V, ∃ P : Poly, ∀ U, P U = f U V) (hg₁ : ∀ V, ∃ P : Poly, ∀ U, P U = g U V)
    (hf₂ : ∀ U, ∃ P : Poly, ∀ V, P V = f U V) (hg₂ : ∀ U, ∃ P : Poly, ∀ V, P V = g U V)
    (h : ∀ᶠ U in tail s, ∀ᶠ V in tail t, f U V = g U V)
    (hu : U.In s) (hv : V.In t) : f U V = g U V := by
  obtain ⟨_, pf⟩ := hf₁ V
  obtain ⟨_, pg⟩ := hg₁ V
  rw [← pf, ← pg]
  refine agree_of_tail (h.mono ?_) hu
  intro U h
  rw [pf, pg]
  obtain ⟨_, qf⟩ := hf₂ U
  obtain ⟨_, qg⟩ := hg₂ U
  rw [← qf, ← qg]
  exact agree_of_tail (h.mono (fun V h => by rw [qf, qg, h])) hv

theorem split_of_tail {L R : Poly}
    (h : ∀ᶠ U in tail s, ∀ᶠ V in tail t, P (U + V) = L U * R V) :
    Split s t P L R :=
  fun _ _ => agree₂_of_tail (f := fun U V => P (U + V)) (g := fun U V => L U * R V)
    (fun V => ⟨shift V • P, shift_apply' _ _⟩)
    (fun V => ⟨R V • L, fun U => by rw [Poly.smul_apply, mul_comm]⟩)
    (fun U => ⟨shift U • P, shift_apply _ _⟩)
    (fun U => ⟨L U • R, fun _ => Poly.smul_apply ..⟩)
    h

end OAI.NumberTheory.BSD.EP
