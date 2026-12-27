module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.SmoothPage.Bind

/-!
## Signed symmetrization

On a Book, signed permutations on fibers give smooth self maps. Project
forms to the sign component. Combining with rigidification.

-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate Matrix Module Function Set Metric Filter
open scoped Topology ContDiff

noncomputable section

namespace BSD.P6.Esis
namespace SmoothPage

open Pennant Edge

variable {D t : ℕ} {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) {α β : B.Form} {M N : Label D} {x : Plane t}
variable {f g : (flat t).Form} {z : ℂ}

lemma page_addL (p : Signed t) (n : FCoord t ℤ) (x) :
    p.page (addL n x) = addL (p.on n.1,p.on n.2) (p.page x) := by
  ext <;> simp [addL,Signed.on_apply]

lemma turn_act (p : Signed t) (A) (v : Fiber t) : p.turn (act A v) = act A (p.turn v) := by
  ext <;> simp [act_fst,act_snd] <;> ring

lemma page_move (p : Signed t) (γ : Mob) (x) :
    p.page (move γ x) = move γ (p.page x) :=
  Prod.ext rfl (turn_act ..)

lemma page_wind (p : Signed t) (γ : Mob) (z x) :
    p.page (wind γ z x) = wind γ z (p.page x) :=
  Prod.ext rfl (turn_act ..)

lemma page_smooth (p : Signed t) :
    (flat t).Smooth (flat t) p.page :=
  Stage.smooth_linear p.page.toLinearMap


lemma exists_revolve (p : Signed t) :
    ∃ r : X → X, ∀ M x, 0 < x.1.im → r (b.ch M x) = b.ch M (p.page x) := by
  refine b.exists_fn _ (fun γ M x hx => ?_) (fun M n x hx => ?_)
  · rw [page_move]; exact b.switch _ _ _ hx
  · rw [page_addL]; exact b.periodic _ _ _ hx

def revolve (p : Signed t) := (exists_revolve b p).choose

lemma revolve_ch (p : Signed t) (M x) (hx : 0 < x.1.im) :
    revolve b p (b.ch M x) = b.ch M (p.page x) :=
  (exists_revolve b p).choose_spec _ _ hx

lemma revolve_mul (p q : Signed t) :
    revolve b (p*q) = revolve b p ∘ revolve b q := by
  apply b.fn_ext
  intro M x hx
  rw [revolve_ch _ _ _ _ hx,Function.comp_apply,revolve_ch _ _ _ _ hx,
    revolve_ch _ _ _ (q.page x) hx, Signed.page_mul]

lemma revolve_smooth (p : Signed t) :
    B.Smooth B.toStage (revolve b p) := by
  apply b.smooth_iff.mpr
  intro M x hx
  exact ((page_smooth p x).trans (b.smoothAt (x := p.page x) M hx)).congr
    ((near_high hx).mono fun _ h => (revolve_ch b p M _ h).symm)

def wave (p : Signed t) : B.Form →ₗ[ℂ] B.Form :=
  ((Signed.sign p : ℤ) : ℂ) • (B.pull B.toStage (revolve b p)).toLinearMap

lemma wave_apply (p : Signed t) (α) :
    wave b p α = ((Signed.sign p : ℤ) : ℂ) • B.pull B.toStage (revolve b p) α := rfl

lemma wave_mul (p q : Signed t) (α) :
    wave b q (wave b p α) = wave b (p*q) α := by
  rw [wave_apply,wave_apply,wave_apply,map_smul,
    (revolve_smooth b q).pull_pull (revolve_smooth b p),revolve_mul]
  rw [smul_smul,mul_comm,map_mul,Units.val_mul,Int.cast_mul]; rfl

lemma accent_iff_wave :
    b.Accent α ↔ ∀ p, wave b p α = α := by
  rw [b.accent_iff_turn _ (revolve_smooth b) (revolve_ch b)]
  apply forall_congr'
  intro p
  rw [wave_apply]
  rcases Int.units_eq_one_or (Signed.sign p) with h|h
  · simp [h]
  · simp [h, neg_eq_iff_eq_neg]

def chorus : B.Form →ₗ[ℂ] B.Form :=
  (Fintype.card (Signed t) : ℂ)⁻¹ • ∑ p, wave b p

lemma chorus_apply (α) :
    chorus b α = (Fintype.card (Signed t) : ℂ)⁻¹ • ∑ p, wave b p α := by
  simp [chorus, LinearMap.sum_apply]

lemma accent_chorus (α) : b.Accent (chorus b α) := by
  rw [accent_iff_wave,chorus_apply]
  intro p
  simp only [map_smul,map_sum,wave_mul]
  exact congrArg (_ • ·) (Equiv.sum_comp (Equiv.mulRight p) (fun q => wave b q α))

lemma chorus_of_accent (h : b.Accent α) : chorus b α = α := by
  rw [chorus_apply]
  simp only [(accent_iff_wave b).mp h, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

lemma good_chorus (h : ∀ q, B.Good α q) (q) : B.Good (chorus b α) q := by
  rw [chorus_apply]
  refine Stage.Good.smul (B.good_sum fun p _ => ?_) _
  rw [wave_apply]
  exact ((h _).pull (revolve_smooth b p q)).smul _

lemma d_chorus (h : ∀ q, B.Good α q) :
    B.d (chorus b α) = chorus b (B.d α) := by
  rw [chorus_apply,chorus_apply,map_smul,map_sum]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [wave_apply,wave_apply,map_smul,B.d_pull (revolve_smooth b p) (fun _ => h _)]

lemma pull_wave (p M α) (hx : 0 < x.1.im) :
    b.pull M (wave b p α) x =
      ((Signed.sign p : ℤ) : ℂ) •
        Blade.pull p.page.toLinearMap (b.pull M α (p.page x)) := by
  rw [wave_apply,map_smul,Pi.smul_apply,b.pull_turn (revolve_smooth b p) (revolve_ch b p)
    _ _ hx,Book.pull_page]

lemma compact_chorus [NeZero D] (h : IsCompact (B.supp α)) :
    IsCompact (B.supp (chorus b α)) := by
  rw [b.compact_iff] at h ⊢
  intro M
  have pos : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
    tendsto_comap.eventually (eventually_gt_atTop _)
  filter_upwards [h M,pos] with z hz hp v
  rw [chorus_apply,map_smul,Pi.smul_apply,map_sum,Finset.sum_apply,
    Finset.sum_eq_zero,smul_zero]
  intro p _
  rw [pull_wave b (x := (z,v)) _ _ _ hp, Signed.page_apply,hz,map_zero,smul_zero]

lemma frozen_chorus (h : Frozen b α) : Frozen b (chorus b α) := by
  intro M z hz v w
  rw [chorus_apply,map_smul,map_sum,Pi.smul_apply,Pi.smul_apply,Finset.sum_apply,Finset.sum_apply]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [pull_wave b (x := (z,v)) _ _ _ hz,pull_wave b (x := (z,w)) _ _ _ hz]
  exact congrArg (fun s => _ • Blade.pull _ s) (h M z hz _ _)

lemma frozen_part (h : Frozen b α) (n) : Frozen b (B.part n α) := by
  intro M z hz v w
  rw [Book.pull_part,Stage.part_apply,Stage.part_apply]
  exact congrArg (fun s => Blade.part n s) (h M z hz v w)

lemma freeze_accent [NeZero D] (hD : 4 ≤ D) (h : LocalFreeze t) {n : ℤ}
    (ha : ∀ q, B.Good α q) (da : B.d α = 0) (hd : B.Deg n α) (hs : b.Accent α) :
    ∃ β, (∀ q, B.Good β q) ∧ (IsCompact (B.supp α) → IsCompact (B.supp β)) ∧
      B.Deg (n-1) β ∧ b.Accent β ∧ Frozen b (α + B.d β) := by
  obtain ⟨β,hb,hc,hf⟩ := freeze b hD h ha da
  refine ⟨_, fun q => (good_chorus b hb q).part (n-1), ?_, B.deg_part ..,
    (accent_chorus b _).part _, ?_⟩
  · exact fun k => (compact_chorus b (hc k)).of_isClosed_subset
      (B.isClosed_supp _) (B.supp_part ..)
  · have H := frozen_part b (frozen_chorus b hf) n
    rwa [map_add,map_add,chorus_of_accent b hs,hd.eq,← d_chorus b hb,
      Stage.part_d] at H

lemma concentrate [NeZero D] (hD : 4 ≤ D) (h : LocalFreeze t) {n : ℤ} (α : B.Form)
    (ha : ∀ q, B.Good α q) (da : B.d α = 0)
    (hd : B.Deg n α) (hn : n < t+1)
    (hs : b.Accent α) (ht : t=0 → b.Fresh α) :
    ∃ β, (∀ q, B.Good β q) ∧ B.d β = α ∧ B.Deg (n-1) β ∧ b.Accent β ∧
      (IsCompact (B.supp α) → IsCompact (B.supp β)) := by
  by_cases h0 : t = 0
  · have hr : Frozen b α := by
      subst t
      intro M z _ v w
      rw [Subsingleton.elim v w]
    rw [frozen_zero b ha da hd hn hs ht hr]
    exact ⟨_,fun _ => B.good_zero,map_zero _,B.deg_zero _,b.accent_zero,id⟩
  obtain ⟨β,hb,hc,dβ,sβ,fβ⟩ := freeze_accent b hD h ha da hd hs
  have z := frozen_zero b (fun q => (ha q).add (hb q).d)
    (by rw [map_add,da,B.d_d hb,add_zero])
    (hd.add (by simpa using dβ.d)) hn (hs.add (sβ.d hb)) (fun e => (h0 e).elim) fβ
  refine ⟨-β, fun q => (hb q).neg, ?_, dβ.neg, sβ.neg, ?_⟩
  · rw [map_neg,neg_eq_iff_add_eq_zero, add_comm]; exact z
  · simpa [Stage.supp_neg] using hc

end SmoothPage
end BSD.P6.Esis

end
end OAI.NumberTheory.BirchSwinnertonDyer
