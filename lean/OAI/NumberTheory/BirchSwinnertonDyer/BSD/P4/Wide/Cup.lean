module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Rescale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Mixed

/-!
# A vessel for a low pole

This interface captures what the connecting maps to degree one supply.
In particular there's a mixed-place annihilation property, saying that
on readings of a section the sum of contributions is zero. So it will
give a quotient presentation, even though we only ask for split
exactness at one place at a time.

Nothing needs a quotient category or even abelian category here.
The intended vessel receives principal parts at a low cap (the
word “low” describes the application, not a formal requirement
in this file).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type*} [Category* C] [Preadditive C]

/-- Connecting maps at a pole below the head. -/
structure Cup (X : Wide V C) (a : Pole V) (U : C) where
  pour (v : V) {k l : ℝ} (hl : l = -a v) (hk : k ≤ l) : (X.localData v).B k l ⟶ U
  tr (v) {k' k l} (hl : l = -a v) (hk : k ≤ l) (h : k' ≤ k) :
    (X.localData v).tr h le_rfl ≫ pour v hl (h.trans hk) = pour v hl hk
  split (v) {b} (hb : X.High b) (h : Bump v a b) :
    Splits (X.read v (-a v) hb le_rfl) (pour v rfl (neg_le_neg (h.le v)))
  ash {b} (hb : X.High b) (h : a ≤ b) {s : Finset V} (hs : s.Nonempty) (cs : Covers s a b) :
    ∑ v ∈ s, X.read v (-a v) hb le_rfl ≫ pour v rfl (neg_le_neg (h v)) = 0

namespace Cup

variable {X Y : Wide V C} {a a' b : Pole V} {U U' : C}
variable (J : X.Cup a U) (J' : Y.Cup a' U') {k l k' l' : ℝ}

lemma split' (v) (hb : X.High b) (h : Bump v a b)
    (ek : k = -b v) (hl : l = -a v) (hk : k ≤ l) :
    Splits (X.read v l hb ek.le) (J.pour v hl hk) := by
  subst k l; exact J.split _ hb h

/-- Contribution from a reading, at possibly propositionally equal endpoints. -/
lemma soot (v) (hb : X.High b) (h : a ≤ b)
    (ek : k = -b v) (hl : l = -a v) (hk : k ≤ l) :
    X.read v l hb ek.le ≫ J.pour v hl hk =
      X.read v (-a v) hb le_rfl ≫ J.pour v rfl (neg_le_neg (h v)) := by
  subst k l; rfl

/-- The square formula on all local bands, with the requisite allowances. -/
structure Carries (f : X ⟶ Y) (u : U ⟶ U') : Prop where
  allows : f.Allows a a'
  app {v k l k' l'} (hl : l = -a v) (hk : k ≤ l) (hl' : l' = -a' v) (hk' : k' ≤ l')
    (x : (f.localMap v).Allows k k') (y : (f.localMap v).Allows l l') :
    J.pour v hl hk ≫ u = (f.localMap v).app x y ≫ J'.pour v hl' hk'

variable {J J'} {f : X ⟶ Y} {u : U ⟶ U'}

lemma carries_of_some (h : f.Allows a a')
    (test : ∀ (v : V) (k) (hk : k ≤ -a v),
      ∃ (k' : ℝ) (hk' : k' ≤ -a' v) (x : (f.localMap v).Allows k k'),
        J.pour v rfl hk ≫ u = (f.localMap v).app x (h v) ≫ J'.pour v rfl hk') :
    J.Carries J' f u := by
  refine ⟨h, ?_⟩
  rintro v k l k' l' rfl hk rfl hk' x y
  obtain ⟨r, hr, t, e⟩ := test v k hk
  rw [e, ← J'.tr v rfl hr (min_le_right k' r), ← J'.tr v rfl hk' (min_le_left k' r)]
  exact ((f.localMap v).app_tr_assoc ..).trans ((f.localMap v).app_tr_assoc ..).symm

lemma edge (d : Dilation) {p : Pole V} (e : d.pole p = a)
    {v} (hl : l = -p v) : d.val l = -a v := by
  rw [← e, hl, d.depth_pole]

variable (J)

/-- Changing units of depth. -/
def rescale (d : Dilation) {p : Pole V} (e : d.pole p = a) :
    (X.rescale d).Cup p U where
  pour v _ _ hl hk := J.pour v (edge d e hl) (d.mono hk)
  tr v _ _ _ hl hk h := J.tr v (edge d e hl) (d.mono hk) (d.mono h)
  split v _ hb h := J.split' _ hb.of_rescale (e ▸ (h.rescale d))
    (d.depth_pole ..) (edge d e rfl) (d.mono (neg_le_neg (h.le v)))
  ash := by
    subst a
    intro b hb h s hs cs
    refine Eq.trans ?_ (J.ash hb.of_rescale (d.pole_mono h) hs ?_)
    · exact Finset.sum_congr rfl fun v _ => J.soot v hb.of_rescale (d.pole_mono h)
        (d.depth_pole ..) (d.depth_pole ..) (d.mono (neg_le_neg (h v)))
    · intro w hw
      simpa using d.mono (cs hw)

variable {J}

lemma Carries.rescale (h : J.Carries J' f u)
    (d d' : Dilation) {p p' : Pole V} (e : d.pole p = a) (e' : d'.pole p' = a') :
    (J.rescale d e).Carries (J'.rescale d' e') (f.rescale d d') u := by
  refine ⟨by rw [Hom.rescale_allows,e,e']; exact h.allows, ?_⟩
  intro v k l k' l' hl hk hl' hk' x y
  exact h.app (edge d e hl) (d.mono hk) (edge d' e' hl') (d'.mono hk') x y

end Cup

section
variable {A B D D' : C} {i : A ⟶ B} {p : B ⟶ D} {q : B ⟶ D'}

/-- Two split cokernels of the same arrow. -/
lemma Splits.exists_unique_iso (h : Splits i p) (h' : Splits i q) :
    ∃! e : D ≅ D', p ≫ e.hom = q := by
  obtain ⟨s⟩ := h
  obtain ⟨t⟩ := h'
  let e : D ≅ D' := {
    hom := s.s ≫ q
    inv := t.s ≫ p
    hom_inv_id := by rw [Category.assoc,t.factor_p _ s.zero,s.s_p]
    inv_hom_id := by rw [Category.assoc,s.factor_p _ t.zero,t.s_p] }
  have he : p ≫ e.hom = q := s.factor_p _ t.zero
  have : Epi p := s.ses.epi
  exact ⟨e,he,fun _ hx => Iso.ext ((cancel_epi p).mp (hx.trans he.symm))⟩

lemma Splits.isIso_of_comm (h : Splits i p) (h' : Splits i q) (f : D ⟶ D') (hf : p ≫ f = q) :
    IsIso f := by
  obtain ⟨e,he,_⟩ := h.exists_unique_iso h'
  have := h.ses.epi
  rw [(cancel_epi p).mp (hf.trans he.symm)]
  infer_instance

end

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
