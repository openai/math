module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Clauses

/-!
# Reduction to a countable signature; downward Löwenheim–Skolem for clauses
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Raw

universe u v w

variable {S : Type v} {T : Type w}

def Tm.keys : Tm S → List S
  | .x | .y | .unit => []
  | .pair a b => a.keys ++ b.keys
  | .fst a | .snd a => a.keys
  | .act s a => s :: a.keys

def Clause.keys (c : Clause S) : List S :=
  (c.1 ++ c.2).flatMap (fun p => p.1.keys ++ p.2.keys)

def Tm.map (f : S → T) : Tm S → Tm T
  | .x => .x
  | .y => .y
  | .unit => .unit
  | .pair a b => .pair (a.map f) (b.map f)
  | .fst a => .fst (a.map f)
  | .snd a => .snd (a.map f)
  | .act s a => .act (f s) (a.map f)

def Clause.map (f : S → T) (c : Clause S) : Clause T :=
  (c.1.map fun p => (p.1.map f, p.2.map f), c.2.map fun p => (p.1.map f, p.2.map f))

def Model.reduct (m : Model T) (f : S → T) : Model S :=
  { m with act := fun s => m.act (f s) }

lemma Model.eval_map (m : Model T) (f : S → T) (x y : m.R) (t : Tm S) :
    m.eval x y (t.map f) = (m.reduct f).eval x y t := by
  induction t <;> simp only [Tm.map, eval, *] <;> rfl

lemma exists_mem_map {α : Type v} {β : Type w} {f : α → β} {l : List α} {P : β → Prop} :
    (∃ x ∈ l.map f, P x) ↔ ∃ x ∈ l, P (f x) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ⟨a,ha,h⟩
  · exact fun ⟨_,ha,h⟩ => ⟨_,List.mem_map.mpr ⟨_,ha,rfl⟩,h⟩

lemma Model.has_map (m : Model T) (f : S → T) (c : Clause S) :
    m.Has (c.map f) ↔ (m.reduct f).Has c := by
  simp only [Has, ClauseAt, Clause.map, List.forall_mem_map, exists_mem_map, eval_map]
  rfl

lemma Tm.map_cancel (f : S → T) (g : T → S) (t : Tm S)
    (h : ∀ s ∈ t.keys, g (f s) = s) :
    (t.map f).map g = t := by
  induction t with
  | x | y | unit => rfl
  | pair a b ih jh =>
    rw [map, map, ih, jh]
    · exact fun s hs => h s (List.mem_append_right _ hs)
    · exact fun s hs => h s (List.mem_append_left _ hs)
  | fst a ih | snd a ih => rw [map, map, ih h]
  | act s a ih =>
    rw [map, map, h s (List.mem_cons_self ..), ih]
    exact fun s hs => h s (List.mem_cons_of_mem _ hs)

lemma Clause.map_cancel (f : S → T) (g : T → S) (c : Clause S)
    (h : ∀ s ∈ c.keys, g (f s) = s) :
    (c.map f).map g = c := by
  have aux (l : List (Tm S × Tm S)) (hl : ∀ p ∈ l, p ∈ c.1 ++ c.2) :
      l.map (fun p => ((p.1.map f).map g, (p.2.map f).map g)) = l := by
    refine Eq.trans ?_ (List.map_id' l)
    apply List.map_congr_left
    intro p hp
    rw [Tm.map_cancel, Tm.map_cancel]
    · exact fun s hs => h s (List.mem_flatMap.mpr ⟨p,hl p hp,List.mem_append_right _ hs⟩)
    · exact fun s hs => h s (List.mem_flatMap.mpr ⟨p,hl p hp,List.mem_append_left _ hs⟩)
  simp only [map,List.map_map]
  exact Prod.ext (aux _ fun _ => List.mem_append_left _) (aux _ fun _ => List.mem_append_right _)

/-- Having a model. -/
def Consistent (cs : List (Clause S)) : Prop :=
  ∃ m : Model.{u} S, ∀ c ∈ cs, m.Has c

lemma codes [Nonempty S] (l : List S) :
    ∃ (f : S → ℕ) (g : ℕ → S), ∀ s ∈ l, g (f s) = s := by
  classical
  exact ⟨fun s => l.idxOf s, fun n => (l[n]?).getD Classical.ofNonempty, fun s hs => by
    dsimp only; rw [List.getElem?_idxOf hs]; rfl⟩

lemma consistent_map (f : S → T) (g : T → S) (cs : List (Clause S))
    (h : ∀ s ∈ cs.flatMap Clause.keys, g (f s) = s) :
    Consistent.{u} (cs.map (Clause.map f)) ↔ Consistent.{u} cs := by
  simp only [Consistent,List.forall_mem_map]
  constructor
  · exact fun ⟨m,hm⟩ => ⟨m.reduct f, fun c hc => (m.has_map f c).mp (hm c hc)⟩
  · rintro ⟨m,hm⟩
    refine ⟨m.reduct g, fun c hc => ?_⟩
    rw [← m.has_map, Clause.map_cancel]
    · exact hm c hc
    · exact fun s hs => h s (List.mem_flatMap.mpr ⟨_,hc,hs⟩)

namespace Down

variable {L : Type} (m : Model.{u} L)

def ker : Setoid (Tm L) where
  r a b := m.eval m.unit m.unit a = m.eval m.unit m.unit b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def small : Model.{0} L where
  R := Quotient (ker m)
  unit := Quotient.mk _ .unit
  pair := Quotient.map₂ Tm.pair fun _ _ h _ _ h' => congrArg₂ m.pair h h'
  fst := Quotient.map Tm.fst fun _ _ h => congrArg m.fst h
  snd := Quotient.map Tm.snd fun _ _ h => congrArg m.snd h
  act s := Quotient.map (Tm.act s) fun _ _ h => congrArg (m.act s) h

def emb : (small m).R → m.R :=
  Quotient.lift (m.eval m.unit m.unit) fun _ _ h => h

lemma inj : Function.Injective (emb m) := by
  intro x y
  obtain ⟨_,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨_,rfl⟩ := Quotient.mk_surjective y
  intro e
  apply Quotient.sound
  exact e

lemma eval (x y : (small m).R) (t : Tm L) :
    m.eval (emb m x) (emb m y) t = emb m ((small m).eval x y t) := by
  induction t with
  | x | y | unit => rfl
  | pair a b ha hb =>
    rw [Model.eval, Model.eval, ha, hb]
    obtain ⟨_,ea⟩ := Quotient.mk_surjective ((small m).eval x y a)
    obtain ⟨_,eb⟩ := Quotient.mk_surjective ((small m).eval x y b)
    erw [← ea, ← eb]
    rfl
  | fst a ha | snd a ha | act _ a ha =>
    rw [Model.eval, Model.eval, ha]
    obtain ⟨_,ea⟩ := Quotient.mk_surjective ((small m).eval x y a)
    erw [← ea]
    rfl

lemma has (c : Clause L) (h : m.Has c) : (small m).Has c := by
  intro x y
  specialize h (emb m x) (emb m y)
  simpa only [Model.ClauseAt, eval, (inj m).eq_iff] using h

end Down

lemma Consistent.down [Nonempty S] {cs : List (Clause S)} (h : Consistent.{u} cs) :
    Consistent.{0} cs := by
  obtain ⟨f,g,hg⟩ := codes (cs.flatMap Clause.keys)
  obtain ⟨m,hm⟩ := (consistent_map f g cs hg).mpr h
  exact (consistent_map f g cs hg).mp ⟨_, fun c hc => Down.has m c (hm c hc)⟩

end Raw
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
