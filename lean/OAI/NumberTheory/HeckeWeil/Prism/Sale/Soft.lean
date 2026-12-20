module

public import OAI.NumberTheory.HeckeWeil.Prism.Ghz
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Filter Topology
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft expBot scaleBot)
open scoped ENNReal

/-- Price in exponential units. -/
def mass (w : ℝ) (x : EReal) : ℝ≥0∞ := EReal.exp (x * ↑(w⁻¹))

variable {w : ℝ}

lemma mass_coe (w x : ℝ) : mass w x = ENNReal.ofReal (Real.exp (x / w)) := by
  rw [mass, ← EReal.coe_mul, div_eq_mul_inv, EReal.exp_coe]

lemma mass_bot (h : 0 < w) : mass w ⊥ = 0 := by
  rw [mass, EReal.bot_mul_coe_of_pos (inv_pos.mpr h), EReal.exp_bot]

lemma mass_strict (h : 0 < w) : StrictMono (mass w) := by
  intro x y e
  rw [mass, mass, EReal.exp_lt_exp_iff, EReal.coe_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact EReal.strictMono_div_right_of_pos (by simpa using h) (by simp) e

lemma mass_cont (h : 0 < w) : Continuous (mass w) := by
  refine ENNReal.continuous_exp.comp (continuous_iff_continuousAt.mpr fun x => ?_)
  have := (EReal.continuousAt_mul (p := (x, ↑(w⁻¹))) (by simp) (by simp)
    (by simp [h.ne']) (by simp [h.ne']))
  exact this.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

variable {I : Type}

lemma mass_cost (h : 0 < w) (x : WithBot ℝ) :
    mass w (costEmb x) = ENNReal.ofReal (expBot (scaleBot w⁻¹ x)) := by
  cases x
  · simp [mass_bot h]
  · rw [costEmb_coe, mass_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_coe, div_eq_mul_inv, mul_comm]

lemma mass_soft [Fintype I] (h : 0 < w) (x : I → WithBot ℝ) :
    mass w (costEmb (soft w x)) = ∑ i, mass w (costEmb (x i)) := by
  simp_rw [mass_cost h]
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h.ne', ENNReal.ofReal_sum_of_nonneg (fun _ _ => OAI.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _)]

/-- Supported on given sites. -/
def Feature.Local {A S : Type} (F : Feature S A) (u : Finset S) :=
  F.v.supp ⊆ (u : Set S)

lemma Feature.local_iff {A S : Type} (F : Feature S A) (u : Finset S) :
    F.Local u ↔ ∀ a ∉ u, ∀ x y, F.v.rel a x y :=
  ⟨fun h _ n => F.v.rel_of_notMem (mt (@h _) n), by
    rintro h a ⟨x, y, n⟩
    exact by_contra fun k => n (h a k x y)⟩

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]

section

variable [Price.ScoreRules]
variable (P : Price Site T)

lemma tendsto_sale (F : Feat K) :
    Tendsto (fun t => costEmb ((F.fin t).score P)) atTop (𝓝 (sale P F)) :=
  tendsto_atTop_iSup fun s t h => costEmb_mono
    (SaleProof.score_mounted P ((mount_fin F s).factor t fun x => h x.2))

lemma mass_direct [Fintype I] {F : Feat K} {u : Finset Site}
    (hu : u.Nonempty) (loc : F.Local u) (pos : 0 < width u)
    (f : I → F.X → K)
    (sep : ∀ a ∈ u, ∀ i j x y, F.v.rel a x y → f i x ≠ 0 → f j y ≠ 0 → i = j) :
    mass (width u) (sale P (F.set (∑ i, f i))) =
      ∑ i, mass (width u) (sale P (F.set (f i))) := by
  have lim (g : F.X → K) :
      Tendsto (fun t : F.boxes => mass (width u) (costEmb (((F.set g).fin t).score P))) atTop
        (𝓝 (mass (width u) (sale P (F.set g)))) :=
    ((mass_cont pos).tendsto _).comp (tendsto_sale P _)
  refine tendsto_nhds_unique_of_eventuallyEq (lim _)
    (tendsto_finsetSum _ fun i _ => lim (f i)) (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mass_soft pos]
  congr 2
  have := Quiet.full T
  let g (i : I) (x : (F.fin t).X) := f i x
  have e := P.score_direct (F.fin t).sep (F.fin t).hs hu
    (fun _ ⟨_, _, n⟩ => loc ⟨_, _, n⟩) g
    (fun a ha i j x y => sep a ha i j x y)
  rw [show T.c = 0 from ite_eq_right Quiet.ultra, add_zero,
      show ∑ i, g i = ((F.set (∑ i, f i)).fin t).val from funext fun x => by
        change _ = (∑ i, f i) x
        rw [Finset.sum_apply, Finset.sum_apply]] at e
  exact e

lemma mass_sectors [SaleAPI] [Fintype I] {F : Feat K} {u : Finset Site}
    (hu : u.Nonempty) (loc : F.Local u) (pos : 0 < width u)
    (k : F.X → I) (has : ∀ a ∈ u, F.v.Has a k) :
    mass (width u) (sale P F) =
      ∑ i, mass (width u) (sale P (F.cut {x | k x = i})) := by
  classical
  let f (i : I) (x : F.X) := if k x = i then F.val x else 0
  have key {i x} (hi : f i x ≠ 0) : k x = i := of_not_not fun ne => hi (ite_eq_right ne)
  have h := mass_direct P hu loc pos f (by
    intro a ha i j x y e hi hj
    exact (key hi).symm.trans ((has a ha e).trans (key hj)))
  rw [show ∑ i, f i = F.val by ext; simp [f]] at h
  refine h.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  refine sale_match Subtype.val id
    ⟨fun _ _ _ => Iff.rfl, ?_, fun x _ => ⟨x, rfl⟩, fun x => ite_eq_left x.2, fun _ _ => rfl⟩
  intro x (hx : f i x ≠ 0)
  exact ⟨⟨x, key hx⟩, rfl⟩

end

variable (P : Price Site T)
variable [SaleAPI] {u : Finset Site} (hu : u.Nonempty)

lemma sale_congr {F G : Feat K} (f : F.X → G.X) (surj : Function.Surjective f)
    (rel : ∀ a i j, F.v.rel a i j ↔ G.v.rel a (f i) (f j))
    (s : ∀ i, F.s i = G.s (f i)) (val : ∀ i, F.val i = G.val (f i)) :
    sale P F = sale P G :=
  sale_match id f ⟨rel, fun x _ => ⟨x, rfl⟩, fun x _ => surj x, val, fun i _ => s i⟩

lemma sale_ghz_prod {J : Type} (s : I → ℝ) (t : J → ℝ) :
    sale P (ghz K hu (fun p : I × J => s p.1 + t p.2)) =
      sale P (ghz K hu s) + sale P (ghz K hu t) := by
  rw [← sale_mul]
  exact sale_congr P id Function.surjective_id
    (fun _ _ _ => ⟨fun h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩,
      fun h e => Prod.ext (h.1 e) (h.2 e)⟩)
    (fun _ => rfl) (fun _ => (one_mul (1 : K)).symm)

lemma sale_ghz_pi [Fintype I] {J : I → Type} (s : ∀ i, J i → ℝ) :
    sale P (ghz K hu (fun p : ∀ i, J i => ∑ i, s i (p i))) =
      ∑ i, sale P (ghz K hu (s i)) := by
  rw [← sale_prod]
  exact sale_congr P id Function.surjective_id
    (fun _ _ _ => ⟨fun h i e => congrFun (h e) i, fun h e => funext fun i => h i e⟩)
    (fun _ => rfl) (fun _ => (Finset.prod_const_one).symm)

lemma sale_stamp {F G : Feat K} (send : F.X ≃ G.X) (msg : F.X → I) (s : I → ℝ)
    (cert : ∀ x j, (∀ a ∈ u, ∃ y, F.v.rel a x y ∧ msg y = j) → msg x = j)
    (route : ∀ ⦃a x y⦄, F.v.rel a x y → (a ∈ u → msg x = msg y) →
      G.v.rel a (send x) (send y))
    (val : ∀ x, F.val x = G.val (send x))
    (score : ∀ x, G.s (send x) ≤ F.s x + s (msg x)) :
    sale P G ≤ sale P F + sale P (ghz K hu s) := by
  rw [← sale_mul, ← Bell.scalar_le]
  refine Bell.select (fun z => (send.symm z, msg (send.symm z))) ?_ ?_ ?_ ?_
  · intro a z w h
    simpa using route h.1 h.2
  · rintro ⟨x, j⟩ _ h
    have e := cert x j fun a ha => let ⟨_, k⟩ := h a; ⟨_, k.1, (k.2 ha).symm⟩
    exact ⟨send x, by simp [e]⟩
  · intro z
    change F.val (send.symm z) * 1 = _
    rw [mul_one, val, send.apply_symm_apply]
  · intro z _
    change _ ≤ F.s (send.symm z) + s _
    simpa using score (send.symm z)

end OAI.NumberTheory.HeckeWeil.Prism
