import OAI.Geometry.Skein.SeamGrammar.Substitution

/-!
Tracking a marked occurrence through substitution gives a lift of the corresponding expression.
-/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Function _root_.CategoryTheory Category

universe u u' v

open Inset

variable {C : Type u} [WordGrammar C] {c : C} {x : TermContext C}

def Symbol.keyBit : WordGrammar.Symbol x → ℕ
  | .key _ => 1
  | .var .. => 0

def keyCount (l : Word x) := (l.map fun a => Symbol.keyBit a.sym).sum

def totalKeyCount (t : Expr x c) := ∑ f, keyCount (t.word f)

namespace KeyColors

variable (L : KeyColors C) (k : Key C)

private theorem keyCount_le (l : Word (L.extendContext k x)) :
    keyCount l ≤ keyCount (l.map (L.trim k)) := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    change _ + keyCount l ≤ _ + keyCount _
    refine Nat.add_le_add ?_ ih
    rcases a with ⟨_|_,_⟩
    · exact Nat.zero_le _
    · exact le_rfl

private theorem keyCount_lt (l : Word (L.extendContext k x))
    (h : ∃ a ∈ l, a.sym = L.top k x) :
    keyCount l < keyCount (l.map (L.trim k)) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change _ + keyCount l < _ + keyCount _
    obtain ⟨b, m, k⟩ := h
    rcases List.mem_cons.mp m with rfl | m
    · apply Nat.add_lt_add_of_lt_of_le _ (keyCount_le ..)
      change Symbol.keyBit b.sym < Symbol.keyBit (L.substituteKey _ b.sym)
      rw [k]
      exact Nat.zero_lt_succ _
    · apply Nat.add_lt_add_of_le_of_lt _ (ih ⟨_, m, k⟩)
      rcases a with ⟨_|_,_⟩
      · exact Nat.zero_le _
      · exact le_rfl

theorem totalKeyCount_plug (t : Expr (L.extendContext k x) c) :
    totalKeyCount t ≤ totalKeyCount (substitute t (L.plug k x)) :=
  Finset.sum_le_sum fun _ _ => by rw [L.plug_word]; exact keyCount_le ..

theorem totalKeyCount_plug_lt (t : Expr (L.extendContext k x) c) (m : first x ∈ t.support) :
    totalKeyCount t < totalKeyCount (substitute t (L.plug k x)) := by
  obtain ⟨f,b,h⟩ := (t.support_iff (first x) (L.edge k)).mp m
  apply Finset.sum_lt_sum
  · intro e _; rw [L.plug_word]; exact keyCount_le ..
  exact ⟨f, Finset.mem_univ _, by rw [L.plug_word]; exact keyCount_lt _ _ _ ⟨_, h, rfl⟩⟩

end KeyColors

def Hit (t : Expr x c) (f : Edge c) (n : ℕ) (s : WordGrammar.Symbol x) :=
  ∃ h : n < (t.word f).length, (t.word f)[n].sym = s

variable {t : Expr x c} {f : Edge c} {n : ℕ}

theorem Hit.used {i e} (p : Hit t f n (.var i e)) : i ∈ t.support := by
  obtain ⟨h, k⟩ := p
  exact SeamGrammar.used (List.getElem_mem h) k

theorem Hit.not_keyFree {k} (p : Hit t f n (.key k)) : ¬KeyFree t := by
  obtain ⟨h, q⟩ := p
  intro a
  obtain ⟨_, _, r⟩ := a _ _ (List.getElem_mem h)
  cases q.symm.trans r

theorem hit_key (h : ¬KeyFree t) : ∃ f n k, Hit t f n (.key k) := by
  contrapose! h
  intro f a m
  obtain ⟨n, rfl⟩ := List.mem_iff_get.mp m
  cases q : ((t.word f).get n).sym with
  | var => exact ⟨_,_,rfl⟩
  | key k => exact (h f n.val k ⟨n.isLt,q⟩).elim

theorem Hit.eq_var {f' : Edge c} {n' : ℕ} {i e}
    (p : Hit t f n (.var i e)) (q : Hit t f' n' (.var i e)) :
    f = f' ∧ n = n' := by
  have u := p.used
  obtain ⟨h, k⟩ := p
  obtain ⟨h', k'⟩ := q
  have eq : (⟨f, n, h⟩ : t.Occ) = ⟨f', n', h'⟩ := (t.unique_occ i u e).unique k k'
  cases eq
  exact ⟨rfl, rfl⟩

namespace KeyColors
variable (L : KeyColors C) (k : Key C)

theorem hit_plug {s : Expr (L.extendContext k x) c} {j : Key C}
    (p : Hit (substitute s (L.plug k x)) f n (.key j)) :
    (Hit s f n (L.top k x) ∧ j = k) ∨ Hit s f n (.key j) := by
  rw [Hit, L.plug_word] at p
  obtain ⟨h, q⟩ := p
  rw [List.getElem_map] at q
  rcases L.collarProfile_key _ _ _ q with ⟨a,b⟩ | a
  · exact .inl ⟨⟨_, a⟩, b⟩
  · exact .inr ⟨_, a⟩

theorem plug_inj_hit
    (s s' : Expr (L.extendContext k x) c)
    (p : Hit s f n (L.top k x)) (p' : Hit s' f n (L.top k x))
    (eq : substitute s (L.plug k x) = substitute s' (L.plug k x)) :
    s = s' := by
  apply Expr.ext
  · ext i
    cases i using Fin.cases with
    | zero => exact iff_of_true p.used p'.used
    | succ i => rw [← L.plug_used,← L.plug_used,eq]
  · funext g
    have he := congrArg (fun t => t.word g) eq
    rw [L.plug_word, L.plug_word] at he
    apply List.ext_getElem
    · simpa using congrArg List.length he
    intro m h h'
    have b := congrArg (fun l => l[m]?) he
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
      Option.map_some, Option.some.injEq] at b
    by_cases atKey : g = f ∧ m = n
    · obtain ⟨rfl, rfl⟩ := atKey
      have q := congrArg Letter.label b
      exact Letter.ext (p.choose_spec.trans p'.choose_spec.symm) q
    have ne : (s.word g)[m].sym ≠ L.top k x :=
      fun e => atKey (Hit.eq_var ⟨_, e⟩ p)
    have ne' : (s'.word g)[m].sym ≠ L.top k x :=
      fun e => atKey (Hit.eq_var ⟨_, e⟩ p')
    rw [← L.weak_trim k _ ne, ← L.weak_trim k _ ne', b]

/-- Lift an arrow over a new variable in both contexts. -/
abbrev lift {y : TermContext C} (g : x ⟶ y) :
    L.extendContext k x ⟶ L.extendContext k y :=
  Inset.lift id (x := x) (y := y) (L.color k) g

private def substituteSecondKey (j : Key C) :
    WordGrammar.Symbol (L.extendContext k (L.extendContext j x)) → WordGrammar.Symbol
      (L.extendContext k x)
  | .var i e =>
    (Fin.cases
      (motive := fun i => Edge ((L.extendContext k (L.extendContext j x)).color i) → WordGrammar.Symbol (L.extendContext k x))
      (fun e => .var (first x) e)
      (Fin.cases
        (motive := fun i => Edge ((L.extendContext k (L.extendContext j x)).color i.succ) → WordGrammar.Symbol (L.extendContext k x))
        (fun _ => .key j)
        (fun i e => .var i.succ e))
      i) e
  | .key j => .key j

private theorem under_symbol (j : Key C) (x : TermContext C)
    (s : WordGrammar.Symbol (L.extendContext k (L.extendContext j x))) :
    Expr.write (L.lift k (L.plug j x)).term s = [⟨L.substituteSecondKey k j s, 1⟩] := by
  cases s with
  | var i e =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        change (substitute ((L.plug j x).term (first x)) (L.drop k x)).word _ = _
        rw [L.plug_term, L.substitute_key]; rfl
      | succ i =>
        change (substitute (SubstitutionSystem.var x i) (L.drop k x)).word e = _
        rw [substitute_var]; rfl
  | key => rfl

theorem hit_under (j : Key C) (s : Expr (L.extendContext k (L.extendContext j x)) c)
    (p : Hit s f n (L.top k (L.extendContext j x))) :
    Hit (substitute s (L.lift k (L.plug j x))) f n (L.top k x) := by
  have eq : (substitute s (L.lift k (L.plug j x))).word f = _ :=
    expand_map _ _ (L.under_symbol k j x) _
  obtain ⟨h, e⟩ := p
  rw [Hit, eq]
  refine ⟨by rw [List.length_map]; exact h, ?_⟩
  rw [List.getElem_map]
  dsimp only
  rw [e]
  rfl

end KeyColors

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Function _root_.CategoryTheory Category

universe u u' v

open Inset

variable {C : Type u} [WordGrammar C] {c : C} {x y : TermContext C}

namespace KeyColors
variable (L : KeyColors C) (k : Key C)

theorem trim_profile (a : Letter (L.extendContext k x)) :
    (L.trim k a).profile = a.profile := by
  rcases a with ⟨(⟨i,e⟩|_),_⟩
  · cases i using Fin.cases with
    | zero => exact (L.path k e).symm
    | succ => rfl
  · rfl

theorem of_trim (v : DirectedEdge (Vertex C)) (l : Word (L.extendContext k x))
    (h : Spans v (l.map (L.trim k))) : Spans v l where
  runs := (Runs.map_iff _ (L.trim_profile k) ..).mp h.runs
  fits := by
    intro a m
    have s := h.fits _ (List.mem_map.mpr ⟨_, m, rfl⟩)
    rw [trim_profile] at s
    exact s
  order := by
    have d := List.pairwise_map.mp h.order
    exact d

theorem exists_markedInput (s : Expr (L.extendContext k x) c)
    (m : first x ∉ s.support)
    (h : ∃ f b, ⟨.key k, b⟩ ∈ s.word f) :
    ∃ s' : Expr (L.extendContext k x) c, first x ∈ s'.support ∧
      substitute s' (L.plug k x) = substitute s (L.plug k x) := by
  classical
  obtain ⟨f, b, h⟩ := h
  obtain ⟨u, v, eq⟩ := List.append_of_mem h
  let a : Letter (L.extendContext k x) := ⟨L.top k x, b⟩
  let word g := if g = f then u ++ a :: v else s.word g
  have ww (g) : (word g).map (L.trim k) = (substitute s (L.plug k x)).word g := by
    rw [L.plug_word]
    unfold word
    split
    · next h => rw [h, eq, List.map_append, List.map_append, List.map_cons, List.map_cons]; rfl
    · rfl
  have spans (g) : Spans (arc g) (word g) := by
    apply L.of_trim
    rw [ww]; exact Expr.spans ..
  have lin (w : WordGrammar.Symbol (L.extendContext k x) → ℤ) (hw : (fun j => w (.key j)) ∈
        charge) :
      ∑ g, weight w (word g) =
        ∑ i ∈ insert (first x) s.support, ∑ e, w (.var i e) := by
    have zero : w (.key k) = 0 := by
      rw [L.free, Set.mem_singleton_iff] at hw; exact congrFun hw k
    have inc (g) : weight w (word g) =
        (if g = f then w a.sym else 0) + weight w (s.word g) := by
      unfold word
      split
      · next h =>
        rw [h, eq, weight_append, weight_append, weight_cons, weight_cons]
        rw [show w _ = _ from zero]
        omega
      · rw [zero_add]
    simp_rw [inc]
    erw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_insert m, s.linear _ hw]
    have key : ∑ e, w (.var (first x) e) = w a.sym := by
      refine Fintype.sum_eq_single (L.edge k) ?_
      exact fun e ne => (ne (L.only k e)).elim
    rw [key]
    rfl
  refine ⟨⟨_, word, spans, lin⟩, Finset.mem_insert_self _ _, ?_⟩
  refine Expr.ext ?_ (funext fun g => (L.plug_word k _ g).trans (ww g))
  ext i
  rw [L.plug_used, L.plug_used]
  exact (Finset.mem_insert).trans (or_iff_right (Fin.succ_ne_zero i))

theorem drop_support (t : Expr x c) :
    (substitute t (L.drop k x)).used = Fin.succ '' t.used :=
  used_drop (x := x) id (L.color k) t

theorem uncover (t : Expr x c) (h : ¬KeyFree t) :
    ∃ k, ∃ s : Expr (L.extendContext k x) c, first x ∈ s.support ∧ substitute s (L.plug k x) = t := by
  obtain ⟨f, n, k, m, e⟩ := hit_key h
  let s : Expr _ c := substitute t (L.drop k x)
  have unused : first x ∉ s.used := by
    rw [show s.used = _ from L.drop_support k t]
    simp [first]
  have key : ∃ f' b, ⟨.key k, b⟩ ∈ s.word f' := by
    refine ⟨f, (t.word f)[n].label, ?_⟩
    unfold s
    rw [L.drop_word]
    exact List.mem_map.mpr ⟨_, List.getElem_mem m, Letter.ext
      (show Symbol.weaken _ _ = _ from (congrArg (Symbol.weaken (x := L.extendContext k x) (m := x.len) Fin.succ) e)) rfl⟩
  obtain ⟨s', h0, eq⟩ := L.exists_markedInput k s unused key
  refine ⟨k, s', h0, eq.trans ?_⟩
  have ee : L.plug k x ≫ L.drop k x = 𝟙 _ :=
    plug_drop id (L.color k) (L.key k _) x
  unfold s; rw [←substitute_comp, ee, substitute_id]

end KeyColors

def KeyFreeHom (f : x ⟶ y) := ∀ i, KeyFree (f.term i)

def arrowKeyCount (f : x ⟶ y) := ∑ i, totalKeyCount (f.term i)

namespace KeyColors
variable (L : KeyColors C)

theorem uncoverArrow (f : x ⟶ y) (h : ¬KeyFreeHom f) :
    ∃ (k : Key C) (g : L.extendContext k x ⟶ y), L.plug k x ≫ g = f ∧ arrowKeyCount g <
      arrowKeyCount f := by
  obtain ⟨i, h⟩ := not_forall.mp h
  obtain ⟨k, s, m, e⟩ := L.uncover _ h
  let terms := Function.update (fun j => substitute (f.term j) (L.drop k x)) i s
  have m0 : first x ∈ (terms i).support := by
    rw [show terms i = s from update_self ..]; exact m
  have eq (j) : substitute (terms j) (L.plug k x) = f.term j := by
    by_cases hij : j = i
    · subst j
      unfold terms
      rw [update_self]; exact e
    have ee : L.plug k x ≫ L.drop k x = 𝟙 _ :=
      plug_drop id (L.color k) (L.key k _) x
    unfold terms
    rw [update_of_ne hij, ← substitute_comp, ee, substitute_id]
  have only (j) : first x ∈ (terms j).support → j = i := by
    contrapose!
    intro hij
    unfold terms
    rw [update_of_ne hij]
    change first x ∉ (substitute (f.term j) (L.drop k x)).used
    rw [L.drop_support]
    simp [first]
  have apart : DisjointSupports (fun j => (terms j).used) := by
    intro j j' l a a'
    cases l using Fin.cases with
    | zero => exact (only _ a).trans (only _ a').symm
    | succ l =>
      have q (j) : l.succ ∈ (terms j).support → l ∈ (f.term j).support := by
        rw [←eq, L.plug_used]
        exact id
      exact f.apart (q j a) (q j' a')
  let g : L.extendContext k x ⟶ y := ⟨terms, apart⟩
  refine ⟨k, g, TermContext.hom_ext eq, ?_⟩
  apply Finset.sum_lt_sum
  · intro j _; rw [←eq]
    exact L.totalKeyCount_plug k (terms j)
  · exact ⟨i, Finset.mem_univ _, by rw [←eq]; exact L.totalKeyCount_plug_lt k _ m0⟩

theorem generate {y : TermContext C}
    (P : {x : TermContext C} → (x ⟶ y) → Prop)
    (plain : ∀ {x} (f : x ⟶ y), KeyFreeHom f → P f)
    (plug : ∀ (k) {x} (g : L.extendContext k x ⟶ y), P g → P (L.plug k x ≫ g)) :
    ∀ {x} (f : x ⟶ y), P f := by
  intro x f
  induction hn : arrowKeyCount f using Nat.strong_induction_on generalizing x with
  | h _ ih =>
    by_cases h : KeyFreeHom f
    · exact plain f h
    obtain ⟨k, g, e, lt⟩ := L.uncoverArrow f h
    rw [← e]
    exact plug k g (ih _ (lt.trans_eq hn) g rfl)

end KeyColors

end

end OAI.Geometry.Skein.SeamGrammar
