module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.API

import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Layout.Solutions
import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool.Fold

/-!
# Script compilation

Given a finite set of equations, we request funding for all letters in
them. We choose the atoms in one final pool actually serving the requested
letters and also meeting the demands incurred in folding the requested
equations.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
open Pool Stock Spec

section plan
variable {ι R A T σ : Type} [CommRing R] [Ring A] {n : ℕ}
    (L : Layout ι T σ n) (V : Finset T)

private def extra : Set T := {t | t ∈ V ∧ ¬L.Direct t}

variable (g : Speed) (S : Site ι R A g.N)
    (s : T → Stencil ι R) (B : T → Box ι)
    (v : T → R)

private def Entry (t : T) (p : Pool R) : Prop :=
  (L.Direct t → p.Has S (s t)) ∧
  (¬L.Direct t → ∃ f, p.Powered g S (B t) (v t) f)

private def Writ (C : ℕ) (q : Word T) (p : Pool R) : Prop :=
  ((∀ t ∈ q.vars, L.Direct t) ∧
    ((∀ t ∈ q.vars, p.Has S (s t)) →
    ∀ (u : T → R) (F : T → p.Code ι),
      (∀ t ∈ q.vars, F t = p.direct S (s t)) →
      q.eval F ∈ (p.script S u F).certifiable C g.N))
  ∨
  ((∀ t ∈ q.vars, L.Direct t → (s t).Thin) ∧ q.eval v = 0)

variable {L V g S s B v} {C : ℕ} {D δ : ℝ} {E : Set (Word T)}

private lemma can_writ (guard : Guard g C D δ) (stage : L.Stage S.shift s B E g.N D)
    (dir : ∀ t, L.Direct t → v t = (s t).total)
    (sol : ∀ k, (L.contact k).Solution n v)
    {q} (hq : q ∈ E)
    (hb : ∀ t ∈ q.vars, B t ≤ pad (C/4)) :
    Can (Tiny g S) (chips g C) (Writ L g S s v C q) := by
  rcases stage.check q hq with ⟨hd,h⟩ | ⟨k,h⟩
  · cases h with
    | exact _ ht eq =>
      refine Can.free (chips_nonneg _ _) fun _ => .inr ⟨fun t h _ => ht t h,?_⟩
      exact (q.via_eq fun t h => dir t (hd t h)).trans eq
    | fold _ _ _ _ ha hx eq =>
      exact (can_fold (S := S) guard ha hx eq
        (fun t h => trim guard (hb t h) (stage.fits t (hd t h)))).imp
          fun _ k => .inl ⟨hd,k⟩
  · refine Can.free (chips_nonneg _ _) fun _ => .inr ⟨h.vars ?_ ?_ ?_,sol k q h⟩
    · exact fun l hl hd => (hd k l hl rfl).elim
    · exact fun a h h' r hr _ => stage.scalar k a h h' r hr
    · exact fun i hi r hr _ => stage.marker k ⟨i,hi⟩ r hr

private lemma run (guard : Guard g C D δ) (stage : L.Stage S.shift s B E g.N D)
    (dir : ∀ t, L.Direct t → v t = (s t).total)
    (sol : ∀ k, (L.contact k).Solution n v)
    (paid : ∀ t ∈ V, ¬L.Direct t → Funded g S.toReactor (v t) (B t))
    (hb : ∀ t ∈ V, B t ≤ pad (C/4))
    (fs : Finset (Word T)) (sub : ↑fs ⊆ E)
    (vars : ∀ q ∈ fs, ∀ t ∈ q.vars, t ∈ V)
    (budget : (V.card + fs.card) • chips g C ≤ ((g.limit:ℝ)^120,(g.limit:ℝ)^203)) :
    ∃ Atom : Type, ∃ script : Script ι T Atom A, Finite Atom ∧
      script.Valid B fs (extra L V) C g.limit g.tick g.N δ := by
  classical
  have letters (t) (ht : t ∈ V) : Can (Tiny g S) (chips g C) (Entry L g S s B v t) := by
    by_cases h : L.Direct t
    · exact (can_direct guard (trim guard (hb t ht) (stage.fits t h)) (stage.narrow t h)).imp
        fun _ hp => ⟨fun _ => hp,fun k => (k h).elim⟩
    · exact (can_power guard (paid t ht h)).imp
        fun _ hp => ⟨fun k => (h k).elim,fun _ => hp⟩
  have equations := Can.all (fun q hq => can_writ guard stage dir sol (sub hq)
    (fun t h => hb t (vars q hq t h)))
  rw [add_nsmul] at budget
  obtain ⟨p,tiny,cd,cp,hp⟩ := ((Can.all letters).and equations).mono budget
  obtain ⟨entry,writ⟩ := hp p le_rfl
  let u : T → R := fun t => if t ∈ V then v t else 0
  have value : ∀ t ∈ V, u t = v t := fun _ h => ite_eq_left h
  have aux (t : T) : ∃ f : p.Code ι,
      (t ∈ V → L.Direct t → f = p.direct S (s t)) ∧
      (t ∈ extra L V → p.Powered g S (B t) (u t) f) ∧
      (t ∉ V → f = 0) := by
    by_cases ht : t ∈ V
    · rw [value _ ht]
      by_cases h : L.Direct t
      · exact ⟨_,fun _ _ => rfl,fun k => (k.2 h).elim,fun k => (k ht).elim⟩
      · obtain ⟨_,hf⟩ := (entry t ht).2 h
        exact ⟨_,fun _ k => (h k).elim,fun _ => hf,fun k => (k ht).elim⟩
    · exact ⟨0,fun k => (ht k).elim,fun k => (ht k.1).elim,fun _ => rfl⟩
  choose F directF powered zeroF using aux
  have only t (ht : t ∈ extra L V) : (p.script S u F).DriverOnly t :=
    driver_only (powered t ht).fine
  refine ⟨p.Atom,p.script S u F,inferInstance,{
    drivers := p.driver_card.trans ?_
    passengers := p.passenger_card.trans ?_
    commute := fun _ _ => (Commute.all _ _).map S.showMap
    commute_left := fun _ _ => (Commute.all _ _).map S.showMap
    commute_both := fun _ _ => (Commute.all _ _).map S.showMap
    small := fun a => tiny _ a.property
    direct := ?_
    extra_small := ?_
    extra_power := fun t ht => ⟨only t ht,g.power,g.power_pos,guard.power,
      (powered t ht).valid guard (hb t ht.1)⟩
    equations := ?_
  }⟩
  · dsimp only at cd
    exact_mod_cast cd
  · dsimp only at cp
    exact_mod_cast cp
  · intro t ht
    by_cases hv : t ∈ V
    · have h : L.Direct t := by_contra fun k => ht ⟨hv,k⟩
      exact ((entry t hv).1 h).valid guard (hb t hv) (stage.fits t h)
        ((value t hv).trans (dir t h)) (directF t hv h)
    · exact formula_zero (zeroF t hv) (ite_eq_right hv)
  · intro t ht
    change Short S (C*g.N) (u t)
    rw [value _ ht.1]
    exact short_funded guard (hb t ht.1) (paid t ht.1 ht.2)
  · intro q hq
    rcases writ q hq with ⟨hd,h⟩ | ⟨ht,h⟩
    · exact .inl ⟨fun t hm k => k.2 (hd t hm), h
        (fun t hm => (entry t (vars q hq t hm)).1 (hd t hm)) u F
        (fun t hm => directF t (vars q hq t hm) (hd t hm))⟩
    · refine .inr ⟨?_,?_⟩
      · intro t hm
        have hv := vars q hq t hm
        by_cases hd : L.Direct t
        · have f := ((entry t hv).1 hd).fine (stage.fits t hd) (m := 0) (.inr (ht t hm hd))
          rw [← directF t hv hd] at f
          exact driver_only f
        · exact only t ⟨hv,hd⟩
      · change q.eval (S.showMap ∘ u) = 0
        rw [← Word.via_map, q.via_eq (fun t hm => value t (vars q hq t hm)),h,map_zero]

end plan

private lemma bound {ι T : Type} [Finite ι] (B : T → Box ι) (V : Finset T) :
    ∃ C : ℕ, 1200 ≤ C ∧ ∀ t ∈ V, B t ≤ pad (C/4) := by
  let f : V × ι → ℝ := fun z => max (B z.1 z.2).1 (B z.1 z.2).2
  obtain ⟨x,hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge (x*4)
  refine ⟨max 1200 n,le_max_left ..,fun t ht i => ?_⟩
  have h : x ≤ ((max 1200 n:ℕ):ℝ)/4 :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
      (hn.trans (Nat.cast_le.mpr (le_max_right ..)))
  exact max_le_iff.mp ((hx (Set.mem_range_self (f := f) ⟨⟨t,ht⟩,i⟩)).trans h)

public theorem compile : CompilerAPI := by
  classical
  intro ι T σ _ _ Good B E n L D hL hD mesh F sub fin
  let fs := fin.toFinset
  let V := fs.biUnion (fun q => q.vars.toFinset)
  have vars : ∀ q ∈ fs, ∀ t ∈ q.vars, t ∈ V :=
    fun q hq t ht => Finset.mem_biUnion.mpr ⟨q,hq,List.mem_toFinset.mpr ht⟩
  obtain ⟨C,hC,hb⟩ := bound B V
  refine ⟨extra L V,C,V.finite_toSet.subset (fun _ h => h.1),?_⟩
  intro δ hδ L₀
  obtain ⟨g,hsol,guard,range,budget⟩ :=
    ((Layout.solutions hL hD E V).and ((Guard.eventually hC hD hδ).and
      ((Guard.limits L₀).and (Guard.budget C (V.card+fs.card))))).exists
  refine ⟨g.limit,range,g.tick,g.N,Guard.radius g,guard.limit_eq.le,guard.mesh,?_⟩
  obtain ⟨R,_,shift,s,stage,move,h0,hadd,hshift,A,_,good,φ,step,support⟩ := mesh g.N g.N_pos
  let S : Site ι R A g.N := ⟨⟨shift,stage.laws,move,h0,hadd,hshift⟩,φ,step,support⟩
  obtain ⟨v,dir,sol,paid⟩ := hsol S.toReactor s stage
  obtain ⟨Atom,script,few,valid⟩ :=
    run (S := S) guard stage dir sol paid hb fs
      (fun _ h => sub (fin.mem_toFinset.mp h)) vars budget
  refine ⟨Atom,A,inferInstance,script,few,good,?_⟩
  simpa only [fs,Set.Finite.coe_toFinset] using valid

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
