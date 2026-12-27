module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir.Products
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sim transformations

Free local wiring and filtering; also attaching gates.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir

open scoped Classical

section Mass

variable {Ω A B : Type} [Fintype Ω] (x : Ω → A) (v : Ω → ℚ)

lemma mass_map [Fintype A] [DecidableEq B] (u : A → B) :
    (fun b => ∑ a, if u a = b then mass x v a else 0) =
      mass (fun ω => u (x ω)) v := by
  funext b
  simp_rw [mass, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (x ω)] <;> simp +contextual [eq_comm]

lemma mass_fiber (e : A → B) (g : B → A)
    (eq : ∀ a b, a = g b ↔ e a = b) :
    (fun b => mass x v (g b)) = mass (fun ω => e (x ω)) v := by
  funext b; simp [mass, eq]

lemma mass_filter (p : A → Prop) [DecidablePred p] :
    (fun a => if p a then mass x v a else 0) =
      mass (fun ω : {ω // p (x ω)} => x ω) (fun ω => v ω) := by
  funext a
  rw [mass, mass, Finset.ite_sum_zero]
  symm
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ ?_ ?_
  · intro ω h
    split_ifs with hp hx
    · exact False.elim (h ⟨⟨ω, hx.symm ▸ hp⟩,rfl⟩)
    all_goals rfl
  · intro ω
    by_cases e : x ω = a
    · subst a; simp [ω.property]
    · simp [e]

lemma mass_restrict (p : A → Prop) [DecidablePred p] (u : B → A)
    (valid : ∀ b, p (u b)) (r : {ω // p (x ω)} → B)
    (eq : ∀ t b, x t.1 = u b ↔ r t = b) :
    (fun b => mass x v (u b)) = mass r (fun ω => v ω) := by
  funext b
  have h := congrFun (mass_filter x v p) (u b)
  simpa [mass, valid b, eq] using h

lemma mass_hidden {C : Type} [Fintype C] (e : A → B) (f : A → C) (g : B → C → A)
    (eq : ∀ a b c, a = g b c ↔ f a = c ∧ e a = b) :
    (fun b => ∑ c, mass x v (g b c)) = mass (fun ω => e (x ω)) v := by
  funext b; unfold mass; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [eq, ite_and]

private lemma mass_weight (w : A → ℚ) :
    (fun a => mass x v a * w a) =
      mass (fun ω : {ω // w (x ω) ≠ 0} => x ω) (fun ω => v ω * w (x ω)) := by
  funext a
  rw [mass,Finset.sum_mul,mass]
  symm
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ ?_ ?_
  · intro ω h
    split
    · rename_i e
      have : w (x ω) = 0 := by
        by_contra k; exact h ⟨⟨ω,k⟩,rfl⟩
      rw [← e,this,mul_zero]
    · rw [zero_mul]
  · intro ω
    by_cases e : x ω = a <;> simp [e]

end Mass

variable {α β I L : Type} [View α] [View β] {c d : ℕ}
variable [AddMonoid L] [Masks L] [Fintype L] {x : (L → α) → ℚ}

lemma mono (h : Sim c x) (l : c ≤ d) : Sim d x := by
  obtain ⟨_,_,r,v,F,rfl⟩ := sim_frame.mp h
  exact (F.mono l).sim

lemma map [Fintype (L → α)] [DecidableEq (L → β)] (h : Sim c x)
    {u : α → β} (w : Wired u) :
    Sim c (fun b : L → β ↦ ∑ a, if (fun l ↦ u (a l)) = b then x a else 0) := by
  obtain ⟨_,_,r,v,F,rfl⟩ := sim_frame.mp h
  refine sim_frame.mpr ⟨_,_,_,_,F.map w,?_⟩
  exact mass_map r v (fun a l => u (a l))

lemma sum_right [Fintype (L → β)] {z : (L → α × β) → ℚ} (h : Sim c z) :
    Sim c (fun a ↦ ∑ b : L → β, z (fun l ↦ (a l,b l))) := by
  obtain ⟨_,_,r,v,F,rfl⟩ := sim_frame.mp h
  refine sim_frame.mpr ⟨_,_,_,_,F.map Wired.id.fst,?_⟩
  exact mass_hidden r v (fun a l => (a l).1) (fun a l => (a l).2) (fun a b l => (a l,b l))
      (by simp [funext_iff, Prod.ext_iff, forall_and, and_comm])

lemma reindex (h : Sim c x) (e : α ≃ β) (w : Wired (fun a ↦ e a)) :
    Sim c (fun b ↦ x (fun l ↦ e.symm (b l))) := by
  obtain ⟨_,_,r,v,F,rfl⟩ := sim_frame.mp h
  refine sim_frame.mpr ⟨_,_,_,_,F.map w,?_⟩
  exact mass_fiber r v (fun a l => e (a l)) (fun b l => e.symm (b l))
    (by simp [funext_iff, Equiv.eq_symm_apply])

lemma Frame.keep {Ω : Type} [Fintype Ω] {r : Ω → L → α} {w : Ω → ℚ}
    (F : Frame c r w) {u v : α → β} (hu : Wired u) (hv : Wired v)
    {p : Ω → Prop} [DecidablePred p]
    (eq : ∀ ω, p ω ↔ (fun l => u (r ω l)) = (fun l => v (r ω l))) :
    Frame c (fun ω : {ω // p ω} => r ω) (fun ω => w ω) := by
  refine F.trim _ Subtype.val_injective ?_
  intro f ω h
  have e : p ω := by
    have a := h.map hu
    have b := h.map hv
    have e := funext fun t : {ω // p ω} => (eq _).mp t.2
    rw [e] at a
    exact (eq _).mpr (a.unique b)
  exact ⟨⟨ω,e⟩,rfl,h⟩

lemma filter_eq (h : Sim c x) [DecidableEq (L → β)]
    {u v : α → β} (hu : Wired u) (hv : Wired v) :
    Sim c (fun a ↦ if (fun l ↦ u (a l)) = (fun l ↦ v (a l)) then x a else 0) := by
  obtain ⟨_,_,r,w,F,rfl⟩ := sim_frame.mp h
  let p (a : L → α) := (fun l ↦ u (a l)) = (fun l ↦ v (a l))
  let : DecidablePred p := fun a => inferInstanceAs (Decidable (_ = _))
  exact sim_frame.mpr ⟨_,_,_,_,F.keep hu hv (fun _ => .rfl),mass_filter r w p⟩

lemma pull (h : Sim c x) {u : β → α} {v : α → β}
    (hu : Wired u) (hv : Wired v) (l : Function.LeftInverse v u) :
    Sim c (fun b ↦ x (fun i ↦ u (b i))) := by
  obtain ⟨_,_,r,w,F,rfl⟩ := sim_frame.mp h
  let p (a : L → α) := a = fun i => u (v (a i))
  have g := (F.keep Wired.id (hu.comp hv) (p := fun ω => p (r ω))
    (fun _ => .rfl)).map hv
  refine sim_frame.mpr ⟨_,_,_,_,g,mass_restrict r w p (fun (b : L → β) i => u (b i)) ?_ _ ?_⟩
  · exact fun b => funext fun i => congrArg u (l _).symm
  · intro t b
    constructor
    · intro e; rw [e]
      exact funext fun i => l _
    · rintro rfl
      exact t.2

lemma join (h : Sim c x) {y : (L → β) → ℚ} (k : Sim d y)
    {u : α → β} (w : Wired u) :
    Sim (c+d) (fun a ↦ x a * y (fun l ↦ u (a l))) :=
  pull (tensor h k) (Wired.id.pair w) Wired.id.fst (fun _ => rfl)

section Gates

variable [Fintype I]

lemma gates (h : Sim c x) (g : I → Gate3 L)
    (p : I → α → Fin 3 → Bool) (w : ∀ i, Wired (p i)) :
    Sim (c + Fintype.card I)
      (fun a ↦ x a * ∏ i, (g i).eval (fun j l ↦ p i (a l) j)) := by
  obtain ⟨Ω,_,r,v,F,rfl⟩ := sim_frame.mp h
  let wt (a : L → α) := ∏ i, (g i).eval (fun j l ↦ p i (a l) j)
  let W := {ω // wt (r ω) ≠ 0}
  let s : Sheet W L :=
    { T := I, gate := g, read := fun i j t l => p i (r t.1 l) j
      actual := fun i t => Finset.prod_ne_zero_iff.mp t.2 i (Finset.mem_univ _) }
  have val (f : Oracle W L) (ω : Ω) (h : f.Sees (fun t => r t.1) (r ω))
      (i : I) (j : Fin 3) : f.run (s.read i j) = fun l => p i (r ω l) j :=
    h.map ((w i).app j) id rfl
  have bill : Charge (Fintype.card I) (fun t : W => wt (r t.1)) s.pass
      (fun f t => f.Sees (fun t => r t.1) (r t.1)) := by
    refine ⟨s,le_rfl,rfl,fun f h => ⟨h,?_⟩⟩
    rintro t k _ ⟨i,j,rfl⟩
    exact val f _ k i j
  refine sim_frame.mpr ⟨_,_,(fun t : W => r t.1),_,
    F.change _ Subtype.val_injective bill ?_, mass_weight r v wt⟩
  intro f pass ω k
  refine ⟨⟨ω,Finset.prod_ne_zero_iff.mpr fun i _ => ?_⟩,rfl,k,k⟩
  rw [← funext (val f ω k i)]
  exact pass i

private def link (a : L) : Gate3 L where
  table _ b := if b 0 = b 1 then 1 else 0
  small _ _ := by split <;> simp
  shift i := if i = 0 then a else 0
  mask _ := false
  allowed := Masks.no

lemma glue (h : Sim c x) (shift : I → L)
    {u v : I → α → Bool} (hu : ∀ i, Wired (u i)) (hv : ∀ i, Wired (v i)) :
    Sim (c + Fintype.card I) (fun a ↦
      if ∀ i l, u i (a (l + shift i)) = v i (a l) then x a else 0) := by
  let p i (t : α) (j : Fin 3) := (if j = 0 then u i else v i) t
  have w i : Wired (p i) := Wired.pi fun j => by
    by_cases k : j = 0
    · simpa [p,k] using hu i
    · simpa [p,k] using hv i
  simpa [Gate3.eval, Gate3.atLane, link, p, Finset.prod_ite_zero] using
    gates h (fun i => link (shift i)) p w

end Gates
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cir
