module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope
public import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Subrank.SubrankQuotient

/-!
# Constructing the bare specialization lattice

We need only expanding shifts from the user. On the separated quotient,
they become order isomorphisms. This is a bare (not yet complete) BT lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]
variable {X : Type} [Lattice X] [Ranked X] (R : Scope L W)

/-- A realization of scope lengths. -/
structure Stencil (p : W → X) : Prop where
  inf {u v} (hu : R.Sees u) (hv : R.Sees v) : p (u ⊓ v) = p u ⊓ p v
  sup {u v} (hu : R.Sees u) (hv : R.Sees v) : p (u ⊔ v) = p u ⊔ p v
  height {u} (hu : R.Sees u) : rk (p u) = R.height u

/-- A realization including shift. -/
structure Stage [Zero X] [BT X] (p : W → X) : Prop extends Stencil R p where
  mass : BT.mass X = 1
  base (t) : p (R.base t) = shift 0 t
  slide {u} (hu : R.Sees u) {t} (ht : 0 ≤ t) : p (R.slide u t) = shift (p u) t
  other {u} (hu : ¬ R.Sees u) : p u = 0

variable {R} {p : W → X} (h : R.Valid) (hp : Stencil R p) {u v : W}
include h hp

theorem Stencil.gap (hu : R.Sees u) (hv : R.Sees v) : gap (p u) (p v) = R.gapAt u v := by
  rw [Langlands.gap, hp.height hu, ← hp.inf hu hv, hp.height (h.sees_inf hu hv)]
  rfl

theorem Stencil.le_iff (hu : R.Sees u) (hv : R.Sees v) :
    p u ≤ p v ↔ R.gapAt u v = 0 := by
  rw [← hp.gap h hu hv, gap_eq_zero]

theorem Stencil.eq_iff (hu : R.Sees u) (hv : R.Sees v) :
    p u = p v ↔ R.Same u v := by
  rw [le_antisymm_iff, hp.le_iff h hu hv, hp.le_iff h hv hu]; rfl

private theorem expand (surj : ∀ x, ∃ u, R.Sees u ∧ p u = x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ f : X → X, Function.Surjective f ∧
      ∀ u, R.Sees u → f (p u) = p (R.slide u t) := by
  choose z hz pz using fun x => surj x
  let f x := p (R.slide (z x) t)
  have hf u (hu : R.Sees u) : f (p u) = p (R.slide u t) := by
    apply (hp.eq_iff h (h.sees_slide (hz _) ht) (h.sees_slide hu ht)).mpr
    rw [Same, h.slide_gap (hz _) hu ht, h.slide_gap hu (hz _) ht]
    exact (hp.eq_iff h (hz _) hu).mp (pz _)
  refine ⟨f, ?_, hf⟩
  rintro x
  obtain ⟨u, hu, rfl⟩ := surj x
  obtain ⟨v, hv, hvu⟩ := h.slide_onto hu ht
  exact ⟨_, (hf v hv).trans ((hp.eq_iff h (h.sees_slide hv ht) hu).mpr hvu)⟩

open Filter

omit h hp in
private theorem extend_shift {Y : Type} (f : ℝ → Y → Y)
    (bij : ∀ {t}, 0 ≤ t → Function.Bijective (f t))
    (add : ∀ {s t}, 0 ≤ s → 0 ≤ t → ∀ x, f t (f s x) = f (s + t) x) :
    ∃ g : Y → ℝ → Y, (∀ x, g x 0 = x) ∧ (∀ x s t, g (g x s) t = g x (s+t)) ∧
      ∀ t, 0 ≤ t → ∀ x, g x t = f t x := by
  have ex (x : Y) (t : ℝ) : ∃ y, ∀ᶠ a in atTop, f a y = f (t+a) x := by
    obtain ⟨b, hb, htb⟩ : ∃ b, 0 ≤ b ∧ 0 ≤ t+b := ⟨|t|, abs_nonneg _, by linarith [neg_le_abs t]⟩
    obtain ⟨y, hy⟩ := (bij hb).2 (f (t+b) x)
    refine ⟨y, ?_⟩
    filter_upwards [eventually_ge_atTop b] with a ha
    replace ha := sub_nonneg.mpr ha
    rw [show a = b+(a-b) by ring, ← add hb ha, hy, add htb ha, add_assoc]
  choose g hg using ex
  have uniq {x y} (h : ∀ᶠ a in atTop, f a x = f a y) : x = y := by
    obtain ⟨a, ha, hxy⟩ := ((eventually_ge_atTop 0).and h).exists
    exact (bij ha).1 hxy
  refine ⟨g, fun x => uniq (by simpa using hg x 0), fun x s t => uniq ?_,
    fun t ht x => uniq ?_⟩
  · have ht : Tendsto (fun a => t+a) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    filter_upwards [hg (g x s) t, ht.eventually (hg x s), hg x (s+t)] with a e e' e''
    rw [e, e', e'', add_assoc]
  · filter_upwards [hg x t, eventually_ge_atTop 0] with a e ha
    rw [e, add ht ha]

private theorem group_action (surj : ∀ x, ∃ u, R.Sees u ∧ p u = x) :
    ∃ g : X → ℝ → X, (∀ x, g x 0 = x) ∧ (∀ x s t, g (g x s) t = g x (s+t)) ∧
      ∀ {u}, R.Sees u → ∀ {t}, 0 ≤ t → g (p u) t = p (R.slide u t) := by
  have : Nonempty X := ⟨p (R.base 0)⟩
  choose! f fsurj hf using fun t (ht : 0 ≤ t) => expand h hp surj ht
  have bij {t} (ht : 0 ≤ t) : Function.Bijective (f t) := by
    refine ⟨?_, fsurj t ht⟩
    intro x y
    obtain ⟨u, hu, rfl⟩ := surj x
    obtain ⟨v, hv, rfl⟩ := surj y
    rw [hf t ht _ hu, hf t ht _ hv, hp.eq_iff h (h.sees_slide hu ht) (h.sees_slide hv ht),
      hp.eq_iff h hu hv, Same, h.slide_gap hu hv ht, h.slide_gap hv hu ht]
    exact id
  have add {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) x : f t (f s x) = f (s+t) x := by
    obtain ⟨u, hu, rfl⟩ := surj x
    rw [hf s hs _ hu, hf t ht _ (h.sees_slide hu hs), hf _ (add_nonneg hs ht) _ hu]
    exact (hp.eq_iff h (h.sees_slide (h.sees_slide hu hs) ht)
      (h.sees_slide hu (add_nonneg hs ht))).mpr (h.slide_slide hu hs ht)
  obtain ⟨g,a,b,c⟩ := extend_shift f bij add
  exact ⟨_,a,b,fun {_} hu {_} ht => (c _ ht _).trans (hf _ ht _ hu)⟩

private theorem stencil_stage [Zero X] (surj : ∀ x, ∃ u, R.Sees u ∧ p u = x)
    (z : p (R.base 0) = 0) (other : ∀ {u}, ¬ R.Sees u → p u = 0) :
    ∃ _ : BT X, R.Stage p := by
  obtain ⟨g, zero, add, hg⟩ := group_action h hp surj
  have gap0 {t} (ht : 0 ≤ t) x y : gap (g x t) (g y t) = gap x y := by
    obtain ⟨u, hu, rfl⟩ := surj x
    obtain ⟨v, hv, rfl⟩ := surj y
    rw [hg hu ht, hg hv ht, hp.gap h (h.sees_slide hu ht) (h.sees_slide hv ht),
      h.slide_gap hu hv ht, hp.gap h hu hv]
  have gap' x y t : gap (g x t) (g y t) = gap x y := by
    rcases le_total 0 t with ht|ht
    · exact gap0 ht x y
    · rw [← gap0 (neg_nonneg.mpr ht), add, add, add_neg_cancel, zero, zero]
  have mono {x y s t} (le : x ≤ y) (st : s ≤ t) : g x s ≤ g y t := by
    apply le_trans (b := g y s)
    · rwa [← gap_eq_zero, gap', gap_eq_zero]
    · rw [show t = s+(t-s) by ring, ← add]
      obtain ⟨u, hu, e⟩ := surj (g y s)
      have a := sub_nonneg.mpr st
      rw [← e, hg hu a]
      exact (hp.le_iff h hu (h.sees_slide hu a)).mpr (h.slide_ge hu a)
  have bas0 s {t} (ht : 0 ≤ t) : g (p (R.base s)) t = p (R.base (s+t)) := by
    rw [hg (h.sees_base _) ht]
    exact (hp.eq_iff h (h.sees_slide (h.sees_base _) ht) (h.sees_base _)).mpr (h.slide_base s ht)
  have bas s t : g (p (R.base s)) t = p (R.base (s+t)) := by
    rcases le_total 0 t with ht|ht
    · exact bas0 s ht
    · have e := bas0 (s+t) (neg_nonneg.mpr ht)
      rw [add_neg_cancel_right] at e
      rw [← e, add, neg_add_cancel, zero]
  have rank x t : rk (g x t) = rk x + 1*t := by
    have e := gap' x (p (R.base 0)) t
    have e' := gap' (p (R.base 0)) x t
    rw [bas, zero_add, gap, gap] at e e'
    rw [inf_comm, inf_comm (p (R.base 0)), hp.height (h.sees_base _), hp.height (h.sees_base _),
      h.height_base, h.height_base] at e'
    linarith
  have bdd x y : ∃ t, x ≤ g y t := by
    obtain ⟨u, hu, rfl⟩ := surj x
    obtain ⟨v, hv, rfl⟩ := surj y
    obtain ⟨_,b,_,hb⟩ := h.bounded hu
    obtain ⟨a,_,ha,_⟩ := h.bounded hv
    refine ⟨b-a, le_trans ?_ (mono ((hp.le_iff h (h.sees_base _) hv).mpr ha) le_rfl)⟩
    rw [bas, add_sub_cancel]
    exact (hp.le_iff h hu (h.sees_base _)).mpr hb
  let := BT.ofBounded 1 zero_le_one g zero add mono rank bdd
  exact ⟨this, hp, rfl, fun t => show _ = g 0 t from by simpa [z] using (bas 0 t).symm,
    fun hu _ ht => (hg hu ht).symm, other⟩

omit hp

/-- Surjective realization on some bare BT lattice. -/
theorem exists_stage : ∃ (X : Type) (_ : Lattice X) (_ : Ranked X)
    (_ : Zero X) (_ : BT X) (p : W → X), R.Stage p ∧ (∀ x, ∃ u, R.Sees u ∧ p u = x) := by
  classical
  let : Lattice (Subtype R.Sees) := Subtype.lattice (fun _ _ => h.sees_sup) (fun _ _ => h.sees_inf)
  let r : Subrank (Subtype R.Sees) := {
    toFun x := R.height x
    mono _ _ := h.height_mono (Subtype.property _) (Subtype.property _)
    mod x y := h.height_mod x.2 y.2
  }
  let : Zero r.Space := ⟨r.proj ⟨_, h.sees_base 0⟩⟩
  let p (u : W) := if hu : R.Sees u then r.proj ⟨u,hu⟩ else 0
  have hp : R.Stencil p := by
    constructor
    · intro u v hu hv; simp only [p, hu,hv,h.sees_inf hu hv,dite_eq_left]; rfl
    · intro u v hu hv; simp only [p, hu,hv,h.sees_sup hu hv,dite_eq_left]; rfl
    · intro u hu; simp only [p,hu,dite_eq_left]; rfl
  have hs x : ∃ u, R.Sees u ∧ p u = x := by
    obtain ⟨⟨u,hu⟩,rfl⟩ := r.surjective_proj x
    exact ⟨_,hu,dite_eq_left hu⟩
  obtain ⟨bt,btp⟩ := stencil_stage h hp hs (dite_eq_left (h.sees_base 0)) (fun hu => dite_eq_right hu)
  exact ⟨_,_,_,_,bt,p,btp,hs⟩

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
