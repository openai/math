module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Launch
public import OAI.NumberTheory.Langlands.BlochKato.Assay
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Energy pressure limit

Choose a loaded split chart, with budget controlled by pressure displacement
and a marker-heating response, **before** choosing any tilt. Compare SW
E2 balance and E3 proximal inequality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open EN Lab Assay Filter
open scoped Topology RealInnerProductSpace

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {Y Z : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type} [Fintype ι]
  (U : UFrame I) (E : ∀ i, Engine (B i))
  (P : ∀ i, Plan (E i).remote ((Y i).prod (Z i)))
  (c : ∀ i, V → State (E i).X (Z i))

def screen (y : ∀ i, State (E i).X (Y i)) (i) :
    Assay.Chart (E i).X ((Y i).prod (Z i)) V :=
  ⟨_, _, .refl _, y i, c i⟩

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
@[simp] lemma screen_pt (y : ∀ i, State (E i).X (Y i)) (i x) :
    (screen E c y i).pt x = y i ⊗ₑ c i x := push_refl _

/-- Width hypotheses and quiet marker chart. -/
structure Powered (a : V) (ε s R C χ : ℝ) (M : Bool → ℝ)
    (Γ : ι → Bool → ℝ) : Prop where
  ci : U.CI
  price : 0 ≤ s
  pos : 0 < ε
  models : ∃ m : I → Bool → ℝ, (∀ j, Tendsto (m · j) U.f (𝓝 (M j))) ∧
    ∀ᶠ i in U.f, Ready (E i) (P i) (c i 0) ε s R C χ (m i) Γ
  flat (y : ∀ i, State (E i).X (Y i)) : Flat U E (screen E c y)
  thermal (b : ℝ) :
    Tendsto (fun i => dist (warm (c i 0) b) (c i (b • a))) U.f (𝓝 0)

/-- Revenue certificate, uniform in the tilt test producing
the Tube conclusion. -/
structure Revenue (y : ∀ i, State (E i).X (Y i)) (ε s R : ℝ)
    (Γ : ι → Bool → ℝ) (L : Bool → ℝ) : Prop where
  balance : mixB ε (L false) (L true) = s * R
  cost {g r h} (tube : Tube U E P (screen E c y) ε g r h) :
    h ≤ s * mixA ε (L false) (L true) + fee ε Γ 0

namespace Powered

variable {U E P c} {a : V} {ε s R C χ : ℝ} {M : Bool → ℝ} {Γ : ι → Bool → ℝ}
  (H : Powered U E P c a ε s R C χ M Γ)

private lemma tau : ∀ᶠ x in (zoom U).f, 0 < x.1 :=
  (small.prodFst U).tendsto.eventually (small_le self_mem_nhdsWithin)

private lemma snd (U : UFrame I) : Tendsto Prod.snd (zoom U).f U.f := (small.prodSnd U).tendsto

private lemma quiet {r : ℝ × I → ℝ}
    (h : ∀ t, Tendsto (fun i => r (t,i)) U.f (𝓝 0)) :
    Tendsto r (zoom U).f (𝓝 0) :=
  fun _ hs => (small.eventually_prod).mpr (Eventually.of_forall fun t => h t hs)

private lemma noise (h : U.CI) :
    ∃ δ : I → ℝ, (∀ i, 0 < δ i) ∧ Tendsto δ U.f (𝓝 0) := by
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  exact ⟨fun i => 1 / (n i + 1 : ℝ), fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hn⟩

variable (y : ∀ i, State (E i).X (Y i))

/-- Revenue read directly as derivative in the hidden heat direction. -/
private def Velocity (U : UFrame I) (P : ∀ i, Plan (E i).remote ((Y i).prod (Z i)))
    (c : ∀ i, V → State (E i).X (Z i)) (y : ∀ i, State (E i).X (Y i))
    (L : Bool → ℝ) : Prop :=
  ∀ j b, Tendsto (fun x : ℝ × I =>
    let f := ((E x.2).obj (P x.2)).side j
    (f (warm (y x.2) (x.1 * b) ⊗ₑ c x.2 0) - f (y x.2 ⊗ₑ c x.2 0)) / x.1)
    (zoom U).f (𝓝 (b * L j))

include H in
private lemma velocity (hy : ∀ᶠ i in U.f, y i ⊗ₑ c i 0 ∈ ((E i).obj (P i)).dom)
    {g : Bool → V}
    (hg : ∀ j, Deriv U (fun i v =>
      (E i).ordinary (P i) j ((screen E c y i).pt v)) (g j)) :
    Velocity U P c y (fun j => M j - ⟪g j,a⟫) := by
  obtain ⟨m,hm,h⟩ := H.models
  intro j b
  let o i z := (E i).ordinary (P i) j (y i ⊗ₑ z)
  let z i t := warm (c i 0) (-(t * b))
  let w i (t : ℝ) := c i (t • (-b • a))
  have er : Tendsto (fun x => (o x.2 (z x.2 x.1) - o x.2 (w x.2 x.1)) / x.1)
      (zoom U).f (𝓝 0) := by
    refine quiet fun t => ?_
    have hw : Tendsto (fun i => dist (z i t) (w i t)) U.f (𝓝 0) := by
      simpa only [z,w,smul_smul,mul_neg] using H.thermal (-(t * b))
    have ho : Tendsto (fun i => o i (z i t) - o i (w i t)) U.f (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto _ U.f (𝓝 0) by
        simpa only [mul_zero] using hw.const_mul C)
      filter_upwards [h] with i hi
      rw [Real.norm_eq_abs]
      exact (hi.lip _ _ _).trans_eq (by rw [dist_tens_tens_left])
    simpa using ho.div_const t
  have d : Tendsto (fun x => (o x.2 (w x.2 x.1) - o x.2 (c x.2 0)) / x.1)
      (zoom U).f (𝓝 (-b * ⟪g j,a⟫)) := by
    simpa only [screen_pt, real_inner_smul_right] using hg j (-b • a)
  have lm : Tendsto (fun x => b * m x.2 j) (zoom U).f (𝓝 (b * M j)) :=
    ((hm j).comp (snd U)).const_mul _
  have la := lm.add (er.add d)
  rw [zero_add, neg_mul, ← sub_eq_add_neg, ← mul_sub] at la
  refine la.congr' ?_
  filter_upwards [(snd U).eventually (h.and hy), tau] with ⟨t,i⟩ ⟨hi,hy⟩ ht
  change 0 < t at ht
  dsimp only
  rw [(hi.warm_hidden hy _).2 j]
  unfold z o
  field_simp
  ring

variable {y} {L : Bool → ℝ}

omit [InnerProductSpace ℝ V] in
private lemma Velocity.mix (w : Velocity U P c y L)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (b) :
    Tendsto (fun x : ℝ × I =>
      let f := ((E x.2).obj (P x.2)).mix u v
      (f (warm (y x.2) (x.1 * b) ⊗ₑ c x.2 0) - f (y x.2 ⊗ₑ c x.2 0)) / x.1)
    (zoom U).f (𝓝 (b * (u * L false + v * L true))) := by
  rw [mul_add, mul_left_comm b, mul_left_comm b v]
  refine (((w false b).const_mul u).add ((w true b).const_mul v)).congr fun x => ?_
  dsimp only
  rw [DegreePair.mix_apply _ hu hv, DegreePair.mix_apply _ hu hv,
    DegreePair.side_false, DegreePair.side_true]
  ring

section
variable {δ : I → ℝ}
  (press : ∀ᶠ i in U.f,
    Pressed (((E i).obj (P i)).mix (1 + ε^2) ε) s (δ i) (c i 0) (y i))
  (hδ : Tendsto δ U.f (𝓝 0))

include H press hδ

private lemma balance (w : Velocity U P c y L) :
    mixB ε (L false) (L true) = s * R := by
  obtain ⟨_,_,h⟩ := H.models
  have le (b) : b * mixB ε (L false) (L true) ≤ s * b * R := by
    have hl : Tendsto (fun x : ℝ × I => s * b * R + δ x.2 * |b| * √R)
        (zoom U).f (𝓝 (s * b * R)) := by
      simpa using (((hδ.comp (snd U)).mul_const |b|).mul_const (√R)).const_add (s*b*R)
    refine le_of_tendsto_of_tendsto (w.mix (posB ε) H.pos b) hl ?_
    filter_upwards [(snd U).eventually (h.and press), tau] with x ⟨hi,hp⟩ ht
    have he := hp.warm_le b ht (hi.warm_hidden hp.mem _).1
    rwa [hi.rate] at he
  linarith only [le 1, le (-1)]

private lemma revenue {S} (hd : ∀ i, 0 ≤ δ i)
    (slope : ∀ᶠ i in U.f,
      (((E i).obj (P i)).mix ε 1).SlopeLe (y i ⊗ₑ c i 0) S)
    (w : Velocity U P c y L) :
    Revenue U E P c y ε s R Γ L := by
  refine ⟨H.balance press hδ w, ?_⟩
  intro g r h tube
  obtain ⟨_,_,ready⟩ := H.models
  obtain ⟨σ,hm,hσ,hσ'⟩ := (H.flat y).quiet 0
  let A := mixA ε (L false) (L true)
  have le (v : ℝ) (hv : 0 < v) :
      h ≤ s / v * (S^2 - (-v) * A) + fee ε Γ 0 := by
    have hw := (((w.mix H.pos zero_lt_one (-v)).const_sub (S^2)).const_mul (s/v)).add
      ((hδ.comp (snd U)).mul_const S)
    rw [one_mul, zero_mul, add_zero] at hw
    have hf : Tendsto (fun x => fee ε Γ (σ x.2)) (zoom U).f (𝓝 (fee ε Γ 0)) := by
      have hc : Continuous (fee ε Γ) := by unfold fee mixA mixB; fun_prop
      exact (hc.tendsto _).comp (hσ.comp (snd U))
    have he : Tendsto (fun x => (1 + ε^2 + ε) * (σ x.2 * dist (c x.2 0) 0) / x.1)
        (zoom U).f (𝓝 0) := by
      refine quiet fun t => ?_
      simpa only [screen, mul_zero, zero_div] using!
        (hσ'.const_mul (1 + ε^2 + ε)).div_const t
    rw [← add_zero (_ + fee ε Γ 0)]
    refine le_of_tendsto_of_tendsto tube.cost ((hw.add hf).add he) ?_
    filter_upwards [(snd U).eventually (((ready.and press).and hm).and slope), tau]
      with x ⟨⟨⟨hi, hp⟩, hm⟩, hs⟩ ht
    rw [Assay.cost, Assay.prox, smul_zero, screen_pt]
    exact hi.move H.pos hm H.price (hd _) hp hs ht hv
  have ht : Tendsto (fun v => s * A + fee ε Γ 0 + (s * S^2) / v)
      atTop (𝓝 (s * A + fee ε Γ 0)) := by
    simpa only [add_zero] using! ((tendsto_const_nhds (x := s*S^2)).div_atTop tendsto_id).const_add
      (s*A + fee ε Γ 0)
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
  refine (le v hv).trans_eq ?_
  field_simp
  ring

end

include H

theorem exists_loaded :
    ∃ y S, Loaded U E P (screen E c y) ε S ∧
    ∀ g : Bool → V,
      (∀ j, Deriv U (fun i v =>
        (E i).ordinary (P i) j ((screen E c y i).pt v)) (g j)) →
      Revenue U E P c y ε s R Γ (fun j => M j - ⟪g j,a⟫) := by
  obtain ⟨_,_,ready⟩ := H.models
  obtain ⟨σ,hm,hσ,-⟩ := (H.flat 0).quiet 0
  obtain ⟨δ,hd,hδ⟩ := noise H.ci
  let S := allowance ε s R C χ
  have h : ∀ᶠ i in U.f, ∃ y,
      Pressed (((E i).obj (P i)).mix (1 + ε^2) ε) s (δ i) (c i 0) y ∧
        (((E i).obj (P i)).mix ε 1).SlopeLe (y ⊗ₑ c i 0) S := by
    filter_upwards [ready, hm, hσ.eventually (gt_mem_nhds zero_lt_one),
      hδ.eventually (gt_mem_nhds zero_lt_one)] with i hi hm hs he
    exact hi.launch H.pos hm H.price hs.le (hd _) he.le
  obtain ⟨y,hy⟩ := U.eventually_exists.mp h
  refine ⟨y,S,⟨ready.mono fun i h => h.sound, H.pos, H.flat _,
    ready.mono fun i h => h.valid, ?_, ?_⟩, ?_⟩
  · filter_upwards [ready] with i hi
    obtain ⟨z,hz⟩ := hi.passive
    refine ⟨z, hz.trans ?_⟩
    funext j p
    exact (push_refl _).symm
  · refine ⟨_, tendsto_const_nhds, hy.mono fun i h => ?_⟩
    rw [screen_pt]
    exact h.2
  · intro g hg
    exact H.revenue (hy.mono fun _ => And.left) hδ (fun i => (hd i).le)
      (hy.mono fun _ => And.right) (H.velocity y (hy.mono fun _ h => h.1.mem) hg)

end Powered

end OAI.NumberTheory.Langlands.BlochKato.SW
