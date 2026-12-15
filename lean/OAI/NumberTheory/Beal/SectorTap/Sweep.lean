module

public import OAI.NumberTheory.Beal.SectorTap.SweepDefinitions

import OAI.NumberTheory.Beal.SectorTap.SweepRaise
import OAI.NumberTheory.Beal.SectorTap.SweepBasis
import OAI.NumberTheory.Beal.SectorTap.Casting
import OAI.NumberTheory.Beal.Cone.Geometry

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter NumberField Real
open scoped Matrix

section
variable {K : Type} [Field K] [NumberField K] {A : Type} [Fintype A]
variable {B : Matrix A A (𝓞 K)} {h : A → ℝ}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {c : Cut} {t H δ : ℝ} {E : Env X} {F : Env Y}

private theorem transfer {f : A → X → 𝓞 K} {proj : Y → X} {y : Y → A → 𝓞 K}
    {e : Read L (fun _ => F)} {p : ℝ}
    (ht : t ≤ H) (hh : ∀ a, h a ≤ H)
    (hf : ∀ a, E.Typed c.I (f a)) (hy : F.Typed c.J y)
    (k : Extension E proj e δ)
    (hs : ∀ (W : World L) z, W.Sees e z → ∀ a, W.HasTapMod c H 0
      (fun i v => f a (proj (z i v)) - y (z i v) a))
    (hb : (Finset.univ.sup (fun a => Read.tap (up (h a)) (fun _ x => (B *ᵥ y x) a)) :
      Read L (fun _ => F)).Bound (Read.tap (up t) (fun _ => y)) (Asymptotic.const u p)) :
    (Finset.univ.sup (fun a => Read.tapMod c (h a) 0 (fun x => ∑ b, B a b * f b x)) :
      Read L (fun _ => E)).Bound (Finset.univ.sup fun a => Read.tapMod c t 0 (f a))
      (Asymptotic.const u (p + δ)) := by
  rw [map_add]
  refine k.bound ((hb.sup_right e).mono (Read.le_iff.mpr fun W z => ?_)
    (Read.le_iff.mpr fun W z => ?_))
  · rw [World.sees_sup, k.sees, World.sees_finset_sup, World.sees_finset_sup]
    rintro ⟨⟨hz,hr⟩,he⟩
    have hp := hz.map k.loc_ev
    refine ⟨hz,hp,fun a ha => ?_⟩
    have ht' : E.Typed c.I (fun x => ∑ b, B a b * f b x) := fun _ _ hx =>
      Finset.sum_congr rfl fun b _ => by rw [hf b hx]
    refine World.sees_tapMod_of ht' hp ?_
    have h1 : W.HasTapMod c (h a) 0 (fun i v => (B *ᵥ y (z i v)) a) :=
      (World.hasTapMod_iff_at
        (hz.typed (.of_forall fun _ => hy.post (fun v => (B *ᵥ v) a)))
        (hz.zero.map _)).mpr (World.sees_tap.mp (hr a ha)).2
    have h2 := World.hasTapMod_pointwise_sum (s := Finset.univ) (fun b _ =>
      ((hs W z he b).mono (hh a)).mul_left (B a b))
    refine (h2.add h1).congr (.of_forall fun _ => funext fun _ => ?_)
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  · rw [k.sees_sup, World.sees_sup, World.sees_tap, World.sees_finset_sup]
    rintro ⟨⟨-,hr⟩,he⟩
    refine ⟨⟨he.assigns, World.at_pi.mpr fun a => ?_⟩, he⟩
    have h1 := ((World.sees_tapMod (hf a)).mp (hr a (Finset.mem_univ a))).2
    have h2 : W.HasTapMod c t 0 (fun i v => y (z i v) a) :=
      (h1.sub ((hs W z he a).mono ht)).congr (.of_forall fun _ => funext fun _ => by simp)
    exact h2.at_exact (he.assigns.typed (.of_forall fun _ => hy.post (fun v => v a)))

end

private theorem fee_small {d R H n m : ℝ}
    (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hR : d ≤ R) (hH : 0 ≤ H)
    (hn : 0 ≤ n) (hm0 : 0 ≤ m) :
    2 * fee (n * m) H 2 (3 * R) d ≤ n * (d * H * R * exp (-d/4)) := by
  have hR0 : 0 ≤ R := by linarith
  calc
    _ ≤ 2 * (H * (n*m) * (4*R) * exp (-d/4)) := by
      unfold fee
      gcongr
      linarith
    _ = n * ((8*m) * H * R * exp (-d/4)) := by ring
    _ ≤ _ := by gcongr

private theorem overhead {d m : ℝ} (hd : 50 ≤ d) (hm : 8 * m ≤ d) (hm0 : 0 ≤ m) :
    m * (5 * d + 7) ≤ d ^ 2 := by
  have hd0 : 0 ≤ d := by linarith
  calc
    _ ≤ m * (8 * d) := by gcongr; linarith
    _ = (8*m) * d := by ring
    _ ≤ d * d := by gcongr
    _ = _ := by ring

/-- Sweep entropy bound for sufficiently large slack. -/
theorem sweep_entropy (K : Type) [Field K] [NumberField K] :
    ∀ᶠ d in atTop, SweepEntropy K d := by
  filter_upwards [sweep_basis K, eventually_ge_atTop 50,
    eventually_ge_atTop (8 * (Module.finrank ℚ K : ℝ))] with d hb hd hm
  obtain ⟨b,hbin,hbout⟩ := hb
  have hd0 : 0 ≤ d := le_trans (by norm_num) hd
  intro ι u _ L A _ B h w len r c t H R hc ht htH hh hR hw X _ _ E f hf hn
  have hH := ht.trans htH
  have hR0 := hd0.trans hR
  -- Cast shadows: two expansions of log-radius by d.
  let rad (a : A) := w a + d + d
  have hr (a) : 0 ≤ rad a := add_nonneg (add_nonneg (hw a).1 hd0) hd0
  have hr' (a) : rad a ≤ 3 * R := by
    unfold rad
    linarith only [(hw a).2, hR]
  have hfv : E.Typed c.I (fun x a => f a x) := fun _ _ hx => funext fun a => hf a hx
  obtain ⟨Y,_,_,G,e,proj,k,hs⟩ := exists_cast L b hc hH (by positivity) hd0 hfv hr hr'
    (fun x a => hbin _ _ (fun σ => hn σ a x))
  let Z := Box (K →+* ℂ) (fun a => rad a + d + d)
  let y (x : Y × Z) := Box.val b x.2
  have hy : (G.prod (Env.atom c.J Z)).Typed c.J y :=
    (Env.local_atom.mp Env.local_snd).post (Box.val b)
  -- Symmetry and size of shadows.
  have hflip (a) : ∃ g : Y × Z ≃ Y × Z, (∀ x, y (g x) a = -y x a) ∧
      (∀ x b, b ≠ a → y (g x) b = y x b) := by
    obtain ⟨g,hg,hg'⟩ := Box.exists_flip (r := fun a => rad a + d + d) b a
    exact ⟨(Equiv.refl Y).prodCongr g, fun x => hg x.2, fun x => hg' x.2⟩
  have hyn (x) (σ : K →+* ℂ) (a) : ‖σ (y x a)‖ ≤ exp (w a + 5*d) := by
    rw [show w a + 5*d = rad a + d + d + d by unfold rad; ring]
    exact hbout _ _ (Box.val_bound b x.2 a) σ
  -- Literal bound and transfer.
  have hlit := r.literal_bound L (fun a => (hh a).1) (by positivity) hy hflip hyn
  refine (transfer htH (fun a => (hh a).2) hf hy k hs hlit).weaken
    (Asymptotic.const_le.mpr (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (overhead hd hm (by positivity)))
        (sub_nonneg.mpr (hh a).1)) c.J.mass_pos.le
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, Embeddings.card, Nat.cast_mul]
    exact fee_small hd hm hR hH (by positivity) (by positivity)

end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
