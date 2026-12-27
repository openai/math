module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Dial

/-! # Reaching across a tide before a step -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Shore Rect

variable {R : P2.Realization}

section
variable {X Y Z : Shore R} {s t t' : ℝ} {a b c : Caps}

/-- Read a step after a meromorphic preliminary arrow. -/
def shot (f : X ⟶ Y) (p : Y.QPilot) (j : Slab) (t : ℝ) (a : Caps) :
    (fog R).obj (X.Γ t a) ⟶ (sheet p).K j :=
  let h := Shore.Hom.Pays.mk (f.reaches t).choose_spec (f.spends a).choose_spec
  (fog R).map h.sectionMap ≫ glance p j _ _

lemma shot_eq {f : X ⟶ Y} (h : f.Pays s a t b)
    (p : Y.QPilot) (j : Slab) :
    shot f p j s a = (fog R).map h.sectionMap ≫ glance p j t b := by
  suffices ∀ {u c} (k : f.Pays s a u c),
      (fog R).map k.sectionMap ≫ glance p j u c =
        (fog R).map h.sectionMap ≫ glance p j t b from this _
  intro u c k
  rw [← raise_glance p j (le_max_right t u) (.of_le (le_sup_right (a := b) (b := c))),
    ←raise_glance p j (le_max_left t u) (.of_le (le_sup_left (a := b) (b := c))),
    ←Functor.map_comp_assoc, ←Functor.map_comp_assoc,
    Shore.Hom.Pays.sectionMap_raise, Shore.Hom.Pays.sectionMap_raise]

@[reassoc] lemma section_shot {f : X ⟶ Y} (h : f.Pays s a t b)
    (g : Y ⟶ Z) (p : Z.QPilot) (j) :
    (fog R).map h.sectionMap ≫ shot g p j t b = shot (f≫g) p j s a := by
  obtain ⟨_,hr⟩ := g.reaches t
  obtain ⟨_,hs⟩ := g.spends b
  have k := Shore.Hom.Pays.mk hr hs
  rw [shot_eq k, ← Functor.map_comp_assoc, h.sectionMap_comp]
  exact (shot_eq _ _ _).symm

@[reassoc] lemma raise_shot (l : s ≤ t) (k : Shore.Below a b)
    (f : X ⟶ Y) (p : Y.QPilot) (j) :
    (fog R).map (X.raise l k) ≫ shot f p j t b = shot f p j s a := by
  rw [Shore.raise,section_shot,id_comp]

lemma shot_zero (p : Y.QPilot) (j s a) :
    shot (0 : X ⟶ Y) p j s a = 0 := by
  rw [shot_eq (.zero (r:=s) (b:=a)), Shore.Hom.Pays.zero_sectionMap,
    Functor.map_zero, zero_comp]

lemma shot_id (p : X.QPilot) (j s a) :
    shot (𝟙 X) p j s a = glance p j s a := by
  rw [shot_eq (.id X le_rfl (.refl _))]
  exact raise_glance p j le_rfl (.refl a)

end

variable {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {X Y Z : I → Shore R} {f f' : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

/-- Lifting poles with prices through arbitrary reindexing. -/
def TidyLift (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃J : Type⦄ ⦃v : J → ℝ⦄ ⦃s : J → I⦄, Poly v (u ∘ s) →
    ∀ {a}, TightPole v a →
      ∃ b, TightPole v b ∧ ∀ j, (f (s j)).Spends (a j) (b j)

namespace TidyLift

lemma lift (h : TidyLift u f) {a} (ha : TightPole u a) :
    ∃ b, TightPole u b ∧ ∀ i, (f i).Spends (a i) (b i) :=
  h (s := id) (.refl u) ha

lemma reindex (h : TidyLift u f) (s : J → I) (e : Poly v (u ∘ s)) :
    TidyLift v (fun j => f (s j)) :=
  fun {_ _ t} p => h (s := s ∘ t) ((e.comp t).mono p)

lemma id (u : I → ℝ) (X : I → Shore R) : TidyLift u (fun i => 𝟙 (X i)) :=
  fun _ _ _ _ _ ha => ⟨_,ha,fun _ => .id (.refl _)⟩

lemma comp (h : TidyLift u f) (k : TidyLift u g) :
    TidyLift u (fun i => f i ≫ g i) := by
  intro J v s p a ha
  obtain ⟨b,hb,f⟩ := h p ha
  obtain ⟨c,hc,g⟩ := k p hb
  exact ⟨_,hc, fun j => (f j).comp (g j)⟩

lemma zero : TidyLift u (fun i => (0 : X i ⟶ Y i)) :=
  fun _ _ _ _ _ ha => ⟨_,ha,fun _ => .zero⟩

lemma neg (h : TidyLift u f) : TidyLift u (fun i => -f i) := by
  intro J v s p a ha
  obtain ⟨b,hb,f⟩ := h p ha
  exact ⟨_,hb,fun j => (f j).neg⟩

lemma add (h : TidyLift u f) (k : TidyLift u f') :
    TidyLift u (fun i => f i + f' i) := by
  intro J v s p a ha
  obtain ⟨b,hb,f⟩ := h p ha
  obtain ⟨c,hc,g⟩ := k p ha
  exact ⟨_,hb.sup hc, fun j => ((f j).mono (.refl _) (.of_le le_sup_left)).add
    ((g j).mono (.refl _) (.of_le le_sup_right))⟩

/-- Getting the tight lift from allowances. -/
lemma of_in {S : Set Nat.Primes} (fin : S.Finite)
    (hm : ∀ i, (f i).In S)
    (h : ∀ {J : Type} {v : J → ℝ} {s : J → I}, Poly v (u ∘ s) →
      ∀ (p : Nat.Primes) {x}, Poly v x → ∃ y, Poly v y ∧
        ∀ j, (f (s j)).Allows p (x j) (y j)) :
    TidyLift u f := by
  classical
  intro J v s e a ha
  obtain ⟨t,ht⟩ := ha.supp
  let t' := t ∪ fin.toFinset.image (fun p => (Place.finite p : Place ℚ))
  have init : ∀ j p, Place.finite p ∉ t' →
      (f (s j)).Allows p (-a j (.finite p)) (-a j (.finite p)) := by
    intro j p hp
    have z : Place.finite p ∉ (a j).support :=
      fun g => hp (Finset.mem_union_left _ (ht j g))
    simp only [Finsupp.notMem_support_iff] at z
    rw [z, neg_zero]
    exact hm _ p (fun m => hp (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (fin.mem_toFinset.mpr m))))
  suffices ∀ (U : Finset (Place ℚ)) (b : J → Caps), TightPole v b →
      (∀ j p, Place.finite p ∉ U →
        (f (s j)).Allows p (-a j (.finite p)) (-b j (.finite p))) →
      ∃ c, TightPole v c ∧ ∀ j, (f (s j)).Spends (a j) (c j) from this t' a ha init
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun b hb g => ⟨_,hb,fun j p => g j p (by simp)⟩
  | insert l U _ ih =>
    intro b hb g
    cases l with
    | finite p =>
      obtain ⟨y,hy,q⟩ := h e p (ha.eval (.finite p)).neg
      refine ih _ (hb.update (.finite p) hy.neg) (fun j p' hp' => ?_)
      by_cases e : p' = p
      · subst p'; simpa [update_self_apply] using q j
      · rw [update_of_ne _ _ (by simpa)]
        exact g j p' (by simp [e,hp'])
    | infinite _ => exact ih _ hb (fun j p hp => g j p (by simpa))

end TidyLift

/-- Affordable drift in cutoff, pole and delay. -/
structure Drift (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop where
  cut (s) : ∃ t, ∀ i, (f i).Reaches s t
  tidy : TidyLift u f
  betti : ∃ d, ChargeAt u d (fun i => (fog R).map (f i).betti)

namespace Drift
variable (h : Drift u f)
include h

lemma congr (e : ∀ i, f i = f' i) : Drift u f' :=
  (funext e : f = f') ▸ h

lemma pays (s) {a} (ha : TightPole u a) :
    ∃ t b, TightPole u b ∧ ∀ i, (f i).Pays s (a i) t (b i) :=
  let ⟨t,k⟩ := h.cut s
  let ⟨b,hb,p⟩ := h.tidy.lift ha
  ⟨t,b,hb,fun i => ⟨k i,p i⟩⟩

lemma shot (hx : Fleet u X)
    {p : ∀ i, (Y i).QPilot} (hp : Fair u p) (j : Slab) (s)
    {a} (ha : TightPole u a) :
    ChargeAt u 0 (fun i => Rec.shot (f i) (p i) j s (a i)) := by
  obtain ⟨t,b,hb,g⟩ := h.pays s ha
  obtain ⟨d,k⟩ := h.betti
  have hq := (charge_section hx hp.fleet k ha hb g).then0 (charge_glance hp j t hb)
  exact (hq.hurry_to_core 0).congr fun i => (shot_eq (g i) _ _).symm

lemma reindex (s : J → I) (e : Poly v (u ∘ s)) :
    Drift v (fun j => f (s j)) where
  cut t := (h.cut t).imp fun _ k j => k (s j)
  tidy := h.tidy.reindex s e
  betti := h.betti.imp fun _ k => k.reindex s e

lemma comp (k : Drift u g) : Drift u (fun i => f i ≫ g i) where
  cut s :=
    let ⟨t,p⟩ := h.cut s
    (k.cut t).imp fun _ q i => (p i).comp (q i)
  tidy := h.tidy.comp k.tidy
  betti := by
    obtain ⟨d,p⟩ := h.betti
    obtain ⟨d',q⟩ := k.betti
    exact ⟨_,(p.comp q).congr fun i => by simp [Shore.comp_betti]⟩

lemma add (k : Drift u f') : Drift u (fun i => f i + f' i) where
  cut s :=
    let ⟨t,p⟩ := h.cut s
    let ⟨t',q⟩ := k.cut s
    ⟨max t t',fun i => ((p i).mono le_rfl (le_max_left ..)).add
      ((q i).mono le_rfl (le_max_right ..))⟩
  tidy := h.tidy.add k.tidy
  betti := by
    obtain ⟨d,p⟩ := h.betti
    obtain ⟨d',q⟩ := k.betti
    exact ⟨min d d',((p.weaken (min_le_left ..)).add
      (q.weaken (min_le_right ..))).congr fun i => by simp [Shore.add_betti]⟩

lemma neg : Drift u (fun i => -f i) where
  cut t := (h.cut t).imp fun _ k i => (k i).neg
  tidy := h.tidy.neg
  betti := h.betti.imp fun _ k => k.neg.congr fun i => by simp [Shore.neg_betti]

lemma sub (k : Drift u f') : Drift u (fun i => f i - f' i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

omit h

lemma easy (hx : Fleet u X) :
    EasyAt u (fun i => (fog R).obj (X i).B) :=
  (easy_portFrame hx 0 (TightPole.const _ 0)).pt

lemma id (hx : Fleet u X) : Drift u (fun i => 𝟙 (X i)) where
  cut s := ⟨s,fun i => .id _ le_rfl⟩
  tidy := .id ..
  betti := ⟨_, (ChargeAt.id (easy hx)).congr fun i => by simp [Shore.id_betti]⟩

lemma zero (hx : Fleet u X) (hy : Fleet u Y) :
    Drift u (fun i => (0 : X i ⟶ Y i)) where
  cut s := ⟨s,fun _ => .zero⟩
  tidy := .zero
  betti := ⟨0,(ChargeAt.zero (easy hx) (easy hy)).congr fun i => by simp [Shore.zero_betti]⟩

lemma cast (hx : Fleet u X) (e : ∀ i, X i = Y i) :
    Drift u (fun i => eqToHom (e i)) := by
  obtain rfl := (funext e : X = Y)
  exact id hx

end Drift

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
