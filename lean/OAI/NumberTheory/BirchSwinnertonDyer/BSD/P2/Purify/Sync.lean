module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Sum

/-!
# Synchronization for conditioning

To prove that a grade inherits exchangeability we must see that
calculations upstairs and their renamed counterparts have matching
sizes. This works beyond PP cuts: we synchronize also gap limits of
PP cuts. While synchronizing, we keep track of an axes bound to prove
the spectator property as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.CategoryTheory CategoryTheory Limits Subobject SharedCat PCut

variable {P : Blueprint}
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {X : C}

structure Sync (M : Model P ℕ X) (σ : Equiv.Perm ℕ) (s : Set ℕ) where
  R {I : Type} [Finite I] : PCut X I → PCut X I → Prop
  top (I : Type) [Finite I] : R (I:=I) ⊤ ⊤
  label {I : Type} [Finite I] (i : I) (l : P.Label ℕ) : l.axes ⊆ s →
    R (PCut.label i (M l)) (PCut.label i (M (l.rename σ)))
  add {I : Type} [Finite I] (i j k : I) : R (PCut.add X i j k) (PCut.add X i j k)
  inf {I : Type} [Finite I] {a b c d : PCut X I} :
    R a c → R b d → R (a ⊓ b) (c ⊓ d)
  sup {I : Type} [Finite I] {a b c d : PCut X I} :
    R a c → R b d → R (a ⊔ b) (c ⊔ d)
  pull {I J : Type} [Finite I] [Finite J] (f : I → J) {a b} :
    R a b → R (pullVar f a) (pullVar f b)
  push {I J : Type} [Finite I] [Finite J] (f : I → J) {a b} :
    R a b → R (pushVar f a) (pushVar f b)
  closed (I : Type) [Finite I] :
    IsClosed {p : PCut X I × PCut X I | R p.1 p.2}
  sizes {I : Type} [Finite I] {a b : PCut X I} : R a b → size a = size b
  spectator {I : Type} [Finite I] {a b : PCut X I} (l : P.Label ℕ) :
    R a b → Disjoint l.axes s →
    size (copies I (M l) ⊓ a) = size a * P.fraction l

abbrev Family (M : Model P ℕ X) := ∀ σ s, Sync M σ s

variable {M : Model P ℕ X} {σ : Equiv.Perm ℕ} {s : Set ℕ}
variable {I : Type} [Finite I]

namespace Sync

omit [Length.Complete C]

variable (T : Sync M σ s)

lemma eval (f : Fml (P.Label ℕ) I) (h : f.axes ⊆ s) :
    T.R (f.eval M) (f.eval (M.rename σ)) := by
  induction f with
  | top => exact T.top _
  | label => exact T.label _ _ h
  | add => exact T.add ..
  | inf _ _ ih jh =>
    obtain ⟨a,b⟩ := Set.union_subset_iff.mp h
    exact T.inf (ih a) (jh b)
  | sup _ _ ih jh =>
    obtain ⟨a,b⟩ := Set.union_subset_iff.mp h
    exact T.sup (ih a) (jh b)
  | pull _ _ ih => exact T.pull _ (ih h)
  | push _ _ ih => exact T.push _ (ih h)

lemma finite_inf {J : Type*} (t : Finset J) {x y : J → PCut X I}
    (h : ∀ j, T.R (x j) (y j)) : T.R (t.inf x) (t.inf y) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using T.top I
  | insert j _ _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact T.inf (h j) ih

end Sync

namespace Family

/-- Endpoint that can be used for grading with reserved axes `s`. -/
def Safe (T : Family M) (s : Set ℕ) (K : Subobject X) :=
  ∀ (σ : Equiv.Perm ℕ), s.EqOn σ id → ∀ t, s ⊆ t →
    ∀ {I : Type} [Finite I] (i : I),
      (T σ t).R (label i K) (label i K)

namespace Safe

variable {T : Family M} {K L : Subobject X}

section
omit [Length.Complete C]

lemma columns (h : Safe T s K) (fix : s.EqOn σ id) {t} (sub : s ⊆ t) (I : Type) [Finite I] :
    (T σ t).R (copies I K) (copies I K) := by
  let := Fintype.ofFinite I
  rw [copies_eq_inf_label]
  exact (T σ t).finite_inf _ (h σ fix t sub)

lemma size_inf (h : Safe T s K) (l : P.Label ℕ) (d : Disjoint l.axes s) :
    size (M l ⊓ K) = size K * P.fraction l := by
  have r := (T 1 s).spectator l (h.columns (fun _ _ => rfl) Set.Subset.rfl Unit) d
  rw [← copies_inf, size_copies] at r
  simpa using r


lemma top : Safe T s ⊤ := by
  intro σ _ t _ I _ i
  rw [label, pull_top]
  exact (T σ t).top _

lemma bot : Safe T s ⊥ := by
  intro σ _ t _ I _ i
  have e : label i (⊥ : Subobject X) = PCut.add X i i i := by
    apply rows_ext
    intro; simp
  rw [e]; exact (T σ t).add ..

lemma inf (h : Safe T s K) (g : Safe T s L) : Safe T s (K ⊓ L) := by
  intro σ e t ht I _ i
  rw [label, pull_inf]
  exact (T σ t).inf (h σ e t ht i) (g σ e t ht i)

lemma sup (h : Safe T s K) (g : Safe T s L) : Safe T s (K ⊔ L) := by
  intro σ e t ht I _ i
  have : Epi (Power.π X i) :=
    inferInstanceAs (Epi (biproduct.π (fun _ => X) i))
  rw [label, pull_sup]
  exact (T σ t).sup (h σ e t ht i) (g σ e t ht i)

lemma lab (l : P.Label ℕ) (hs : l.axes ⊆ s) : Safe T s (M l) := by
  intro σ e t ht I _ i
  have a := (T σ t).label i l (hs.trans ht)
  rw [l.rename_congr (e.mono hs), Lab.rename_id] at a
  exact a

lemma closed : IsClosed {K | Safe T s K} := by
  simp only [Safe, _root_.Set.ofPred_forall]
  refine isClosed_iInter fun σ => isClosed_iInter fun _ => isClosed_iInter fun t =>
    isClosed_iInter fun _ => isClosed_iInter fun I => isClosed_iInter fun _ => isClosed_iInter fun i => ?_
  exact ((T σ t).closed I).preimage ((continuous_pull _).prodMk (continuous_pull _))


end

lemma iInf {ι : Sort*} (x : ι → Subobject X) (h : ∀ i, Safe T s (x i)) :
    Safe T s (⨅ i, x i) := by
  classical
  rw [← sInf_range]
  rw [sInf_eq_iInf' _]
  apply closed.mem_of_tendsto (tendsto_finset_inf _)
  refine .of_forall (fun t => Finset.inf_induction top (fun _ h _ => inf h) ?_)
  rintro ⟨_,i,rfl⟩ _
  exact h i

lemma term (h : M.HasFlags)
    (x : Term (ℕ × P.F)) (hs : ∀ j ∈ x.vars, j.1 ∈ s) (t) :
    Safe T s ((x.eval M.flags).level t) := by
  induction x generalizing t with
  | atom j =>
    rw [Term.eval, h.level]
    apply lab
    simpa using hs j (by simp)
  | const =>
    rw [Term.eval, Score.level_const]
    split
    · exact top
    · exact bot
  | shift _ _ ih => exact ih hs _
  | scale _ r ih =>
    rw [Term.eval]
    rcases le_or_gt r 0 with hr|hr
    · rw [Score.scale_of_nonpos _ hr, Score.zero_eq, Score.level_const]
      split
      · exact top
      · exact bot
    · rw [Score.level_scale _ hr]; exact ih hs _
  | inf _ _ ih jh =>
    rw [Term.eval, Score.level_inf]
    exact inf (ih (fun _ hx => hs _ (by simp [hx])) _) (jh (fun _ hx => hs _ (by simp [hx])) _)
  | add _ _ ih jh =>
    rw [Term.eval, Score.level_add]
    exact iInf _ (fun _ => iInf _ fun _ => iInf _ fun _ =>
      sup (ih (fun _ hx => hs _ (by simp [hx])) _) (jh (fun _ hx => hs _ (by simp [hx])) _))


end Safe

/-! ### Construction under model hypotheses -/

def dense (M : Model P ℕ X) (σ : Equiv.Perm ℕ) (s : Set ℕ) (I : Type) [Finite I] :
    Set (PCut X I × PCut X I) :=
  {p | ∃ f : Fml (P.Label ℕ) I, f.axes ⊆ s ∧ p = (f.eval M, f.eval (M.rename σ))}

section
omit [Length.Complete C]

lemma unary {J : Type} [Finite J] (op : PCut X I → PCut X J) (hc : Continuous op)
    (h : Set.MapsTo (Prod.map op op) (dense M σ s I) (dense M σ s J))
    {a b} (ab : (a,b) ∈ closure (dense M σ s I)) :
    (op a,op b) ∈ closure (dense M σ s J) :=
  h.closure (hc.prodMap hc) ab

lemma binary (op : PCut X I → PCut X I → PCut X I)
    (hc : Continuous (Function.uncurry op))
    (h : ∀ x ∈ dense M σ s I, ∀ y ∈ dense M σ s I,
      (op x.1 y.1, op x.2 y.2) ∈ dense M σ s I)
    {a b c d} (ac : (a,c) ∈ closure (dense M σ s I))
    (bd : (b,d) ∈ closure (dense M σ s I)) :
    (op a b, op c d) ∈ closure (dense M σ s I) := by
  let D := dense M σ s I
  have hh : Set.MapsTo (fun z => (op z.1.1 z.2.1, op z.1.2 z.2.2)) (D ×ˢ D) D :=
    fun _ e => h _ e.1 _ e.2
  exact hh.closure
    ((hc.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hc.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
    (show ((a,c),(b,d)) ∈ closure _ from by rw [closure_prod_eq]; exact ⟨ac,bd⟩)
end

def canonical (h : M.Balanced) : Family M := fun σ s => {
  R := fun a b => (a,b) ∈ closure (dense M σ s _)
  top _ := subset_closure ⟨.top,by simp,rfl⟩
  label i l h := subset_closure ⟨.label i l,h,rfl⟩
  add i j k := subset_closure ⟨.add i j k,by simp,rfl⟩
  inf := by
    intro _ _ _ _ _ _
    refine binary _ (continuous_fst.inf continuous_snd) ?_
    rintro _ ⟨f,f',rfl⟩ _ ⟨g,g',rfl⟩
    exact ⟨.inf f g,Set.union_subset f' g',rfl⟩
  sup := by
    intro _ _ _ _ _ _
    refine binary _ (continuous_fst.sup continuous_snd) ?_
    rintro _ ⟨f,f',rfl⟩ _ ⟨g,g',rfl⟩
    exact ⟨.sup f g,Set.union_subset f' g',rfl⟩
  pull f _ _ h := unary (pullVar f) (continuous_pull _) (by
    rintro _ ⟨a,a',rfl⟩; exact ⟨.pull f a,a',rfl⟩) h
  push f _ _ h := unary (pushVar f) (continuous_push _) (by
    rintro _ ⟨a,a',rfl⟩; exact ⟨.push f a,a',rfl⟩) h
  closed _ := isClosed_closure

  sizes := by
    intro I _ a b ab
    refine closure_minimal (t:={p : PCut X I × PCut X I | size p.1 = size p.2}) ?_
      (isClosed_eq (continuous_size.comp continuous_fst)
        (continuous_size.comp continuous_snd)) ab
    rintro _ ⟨f,_,rfl⟩
    exact (h.exchange f σ).symm
  spectator := by
    intro I _ a b l ab d
    refine closure_minimal (t:={p : PCut X I × PCut X I | size (copies I (M l) ⊓ p.1) = size p.1 * P.fraction l})
      ?_ (isClosed_eq (continuous_size.comp (continuous_const.inf continuous_fst))
        ((continuous_size.comp continuous_fst).mul continuous_const)) ab
    rintro _ ⟨f,hf,rfl⟩
    exact h.toValid.spectator l f (d.mono_right hf)
}

end Family

variable (J : Type) [Fintype J]

namespace Model

def copies (M : Model P ℕ X) (J : Type) [Fintype J] : Model P ℕ (Power X J) :=
  sum (fun _ : J => M)

lemma Balanced.copies (h : M.Balanced) : (M.copies J).Balanced :=
  sum_balanced (fun _ => h)

lemma eval_level_copies (h : M.Valid) (x : Term (ℕ × P.F)) (t) :
    (x.eval (M.copies J).flags).level t =
      PCut.copies J ((x.eval M.flags).level t) :=
  sum_ev (fun _ : J => h) x t

end Model

namespace Sync

omit [Length.Complete C]

/-- Same label in all coordinates. -/
lemma copies_lab (T : Sync M σ s) (l : P.Label ℕ) (hl : l.axes ⊆ s) :
    T.R (copies J (M l)) (copies J (M (l.rename σ))) := by
  rw [copies_eq_inf_label, copies_eq_inf_label]
  exact T.finite_inf _ (fun _ => T.label _ _ hl)

def power (T : Sync M σ s) : Sync (M.copies J) σ s where
  R a b := T.R (flat a) (flat b)
  top _ _ := by rw [TopHomClass.map_top]; exact T.top _
  label i l h := by
    rw [flat_label, flat_label]
    exact T.pull _ (copies_lab J T l h)
  add i k l := by
    rw [flat_add]
    exact T.finite_inf _ (fun _ => T.add ..)
  inf a b := by rw [map_inf, map_inf]; exact T.inf a b
  sup a b := by rw [map_sup, map_sup]; exact T.sup a b
  pull f _ _ h := by rw [flat_pullVar, flat_pullVar]; exact T.pull _ h
  push f _ _ h := by rw [flat_pushVar, flat_pushVar]; exact T.push _ h
  closed I _ := by
    have h : Continuous (PCut.flat (X:=X) (J:=J) (I:=I)) := continuous_push _
    exact (T.closed _).preimage (h.prodMap h)
  sizes h := by rw [← size_flat, ← size_flat]; exact T.sizes h
  spectator := by
    intro I _ a b l h d
    change size (copies I (copies J (M l)) ⊓ a) = _
    rw [← size_flat, map_inf, flat_copies_copies, ← size_flat a]
    exact T.spectator l h d

end Sync

namespace Family

def power (T : Family M) : Family (M.copies J) :=
  fun σ s => Sync.power J (T σ s)

lemma safe_pp (T : Family M) (f : Fml (P.Label ℕ) J) :
    (power J T).Safe f.axes (f.eval M) := by
  intro σ e t ht I _ i
  change (T σ t).R (flat (label i (f.eval M))) (flat (label i (f.eval M)))
  rw [flat_label]
  apply (T σ t).pull
  have h := (T σ t).eval f ht
  simpa only [Model.eval_rename, f.map_axes_congr e, Lab.rename_id, Fml.map_id] using h

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
