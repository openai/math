module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Meridian
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TurnTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Rotation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
## Cyclic states at the angle word

Read states from the `TurnStates` calculus
at the words underlying our fixed-angle chambers.
Explicit transports across adjacent exchanges and rotations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

/-! ### Changing parenthesization and indexing of cyclic states -/

namespace Paygrade

open AG AG.Space Cyclic MarkCH

universe u

variable {n : ℕ} [NeZero n] {E : Type} [Finite E] {θ : Equiv.Perm E}
  {p : ℕ} [Fact p.Prime] {k : Type}
  {W : Type u} [AddCommGroup W] [Module ℂ W]
variable [CommRing k] [ZeroCast k p] [PerfectRing k p]
  [BM (Space k)]
  {ρ : J p k n θ →* Module.End ℂ W}
variable {w u v : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E)}

omit [NeZero n] in
lemma transfer_twice (e : u = v) (e' : v = w) (x : MarkCH ρ u) :
    transfer ρ e' (transfer ρ e x) = transfer ρ (e.trans e') x := by
  subst u w
  rfl

variable [Biv (Space k)]

omit [NeZero n] [Finite E] in
lemma corr_cast_twice {u' v' u'' v'' : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E)}
    (eu : u = u') (ev : v = v') (eu' : u' = u'') (ev' : v' = v'')
    (x : Corr p k u v) :
    Corr.cast eu' ev' (Corr.cast eu ev x) =
      Corr.cast (eu.trans eu') (ev.trans ev') x := by
  subst u v u'' v''
  rfl

variable [Good (pt k)] [MarkActionLaws p k n E] [Crossing p k n E]
  {A B : List (Letter E)}
  {d : Lists n E} {roots : E → Fin n → ℂˣ}
  (t : TurnStates d roots (markedTurns ρ))

def stateAt (a : TurnConfig d θ A) (e : A.map (Letter.toStep n) = w) :
    t.orbit.V →ₗ[ℂ] MarkCH ρ w :=
  transfer ρ e ∘ₗ t.state a

lemma stateAt_transfer (a : TurnConfig d θ A)
    (e : A.map (Letter.toStep n) = u) (e' : u = v) (z) :
    transfer ρ e' (stateAt t a e z) = stateAt t a (e.trans e') z :=
  transfer_twice ..

lemma stateAt_eq (a : TurnConfig d θ A) (b : TurnConfig d θ B)
    (e : A.map (Letter.toStep n) = w) (e' : B.map (Letter.toStep n) = w)
    (ho : a.order = b.order) (ht : a.turn = b.turn) :
    stateAt t a e = stateAt t b e' := by
  have h : A = B :=
    a.word.symm.trans ((show a.order.map _ = b.order.map _ from by rw [ho, ht]).trans b.word)
  subst B
  have h : a = b := TurnConfig.ext ht ho
  subst b
  rfl

lemma stateAt_move (a b : TurnConfig d θ A)
    (e : A.map (Letter.toStep n) = w) (j : d.High → ℤ)
    (ho : b.order = a.order) (ht : b.turn = a.turn + d.fullTurns θ j) (z) :
    stateAt t a e (t.orbit.move j z) = stateAt t b e z :=
  congrArg (transfer ρ e) (t.state_move a b j ho ht z)

variable {x y : Letter E}

lemma stateAt_rotate (a : TurnConfig d θ (A ++ [x]))
    (b : TurnConfig d θ (x.map θ :: A))
    (l : List d.Leg) (i : d.Leg)
    (ord : a.order = l ++ [i]) (ord' : b.order = i :: l)
    (ht : b.turn = a.turn + Pi.single i 1)
    {s : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E} (hw : w = A.map (Letter.toStep n)) (hs : s = x.toStep n)
    (eu : u = w ++ [s]) (ev : v = [s].map (Step.map θ) ++ w)
    (e e') (z) :
    stateAt t b (w := v) e' z =
      tate p (n-1) • rotation ρ w [s] eu ev (stateAt t a e z) := by
  subst w s
  change transfer _ _ (t.state b z) = _ • (rotation _ _ _ _ _).toLinearMap _
  rw [← t.state_rotate a b l i ord ord' ht, markedTurns_rotate,
    rotation_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply,
    stateAt_transfer]
  exact map_smul (transfer ρ e') (tate p (n-1)) _

lemma stateAt_swap (a : TurnConfig d θ (A ++ x :: y :: B))
    (b : TurnConfig d θ (A ++ y :: x :: B))
    (l : List d.Leg) (i j : d.Leg) (r : List d.Leg)
    (len : l.length = A.length)
    (ord : a.order = l ++ i :: j :: r) (ord' : b.order = l ++ j :: i :: r)
    (ht : b.turn = a.turn)
    {s s' : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E} {w' : List (_root_.OAI.NumberTheory.Langlands.LatticeModifications.Step n E)}
    (hw : w = A.map (Letter.toStep n)) (hs : s = x.toStep n)
    (hs' : s' = y.toStep n) (hw' : w' = B.map (Letter.toStep n))
    (eu : w ++ s :: s' :: w' = u) (ev : w ++ s' :: s :: w' = v)
    (e e') (z) :
    stateAt t b e' z =
      act ρ (Corr.cast eu ev (Corr.cross p k w s s' w')) (stateAt t a e z) := by
  subst w s s' w' eu ev
  change transfer _ _ (t.state b z) = _
  rw [← t.state_swap a b l i j r len ord ord' ht, markedTurns_swap]
  exact transfer_twice (x := _) _ e'

end Paygrade

/-! ### Configurations and cycles at fixed-angle words -/

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

open FieldSetup AG AG.Space Cyclic MarkCH

namespace Paygrade

variable {f r : Fold g.d.Leg}

section
variable (l) (f : Fold g.d.Leg)

/-- The letter configuration for a chamber. -/
abbrev symbol := g.d.turned l.perm f.turn

abbrev symbolList := f.order.map (symbol l f)

abbrev wrist := (g.ripple l f f).shape.step

abbrev wristList := ((g.ripple l f f).profile false).word

lemma map_symbol (m : List g.d.Leg) :
    (m.map (symbol l f)).map (Letter.toStep g.n) = m.map (wrist l f) :=
  List.map_map

lemma symbolList_word :
    (symbolList l f).map (Letter.toStep g.n) = wristList l f :=
  map_symbol l f f.order

lemma word_cast {A} (e : symbolList l f = A) :
    A.map (Letter.toStep g.n) = wristList l f := by
  subst A; exact symbolList_word ..

abbrev figure {A} (e : symbolList l f = A) :
    TurnConfig g.d l.perm A where
  turn := f.turn
  order := f.order
  perm := (List.perm_ext_iff_of_nodup f.nodup g.d.nodup_order).mpr
    (fun i => iff_of_true (f.mem i) (g.d.mem_order i))
  word := e

end

namespace Quarter
variable {m : List g.d.Leg} {i : g.d.Leg} (l)

lemma turn (a : Quarter f r m i) :
    r.turn = f.turn + Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j; simp [a.here]
  · simp [h, a.there j h]

lemma symbolLeft (a : Quarter f r m i) :
    symbolList l f = m.map (symbol l f) ++ [symbol l f i] := by
  rw [symbolList, a.left, List.map_append]; rfl

lemma symbolRight (a : Quarter f r m i) :
    symbolList l r = (symbol l f i).map l.perm :: m.map (symbol l f) := by
  have hi : symbol l r i = (symbol l f i).map l.perm := by
    unfold symbol Lists.turned
    rw [a.here, add_comm, zpow_add, zpow_one]
    rfl
  have hn : i ∉ m := (List.nodup_cons.mp (a.right ▸ r.nodup)).1
  have hj (j : g.d.Leg) (hj : j ∈ m) : symbol l r j = symbol l f j := by
    unfold symbol Lists.turned
    rw [a.there j (ne_of_mem_of_not_mem hj hn)]
  rw [symbolList, a.right, List.map_cons, hi, List.map_congr_left hj]

lemma wristLeft (a : Quarter f r m i) :
    wristList l f = m.map (wrist l f) ++ [wrist l f i] := by
  rw [← symbolList_word, a.symbolLeft, List.map_append, map_symbol]; rfl

lemma wristRight (a : Quarter f r m i) :
    wristList l r = [wrist l f i].map (Step.map l.perm) ++ m.map (wrist l f) := by
  rw [← symbolList_word, a.symbolRight, List.map_cons, map_symbol]; rfl

end Quarter

abbrev Hinge (l : g.setup.Scope p) (f r : Fold g.d.Leg) :=
  (g.ripple l f r).shape.Pivot

lemma hinge (l : g.setup.Scope p) (w : f.Wall r) : Nonempty (Hinge l f r) := by
  obtain ⟨u, x, y, v, hf, hr, _⟩ := w.2
  exact ⟨⟨x, y, u, v, hf, hr⟩⟩

lemma otherWrist (l : g.setup.Scope p) (w : f.Wall r) :
    ((g.ripple l f r).profile true).word = wristList l r := by
  change r.order.map (wrist l f) = _
  rw [← symbolList_word, ← map_symbol, symbolList]
  have e : symbol l f = symbol l r := congrArg (g.d.turned l.perm) w.1
  rw [e]

namespace Hinge

lemma symbolLeft (P : Hinge l f r) :
    symbolList l f = P.pre.map (symbol l f) ++
      symbol l f P.x :: symbol l f P.y :: P.post.map (symbol l f) := by
  rw [symbolList, show f.order = _ from P.src, List.map_append]; rfl

lemma symbolRight (P : Hinge l f r) (w : f.Wall r) :
    symbolList l r = P.pre.map (symbol l f) ++
      symbol l f P.y :: symbol l f P.x :: P.post.map (symbol l f) := by
  have e : symbol l f = symbol l r := congrArg (g.d.turned l.perm) w.1
  rw [symbolList, show r.order = _ from P.tgt, List.map_append, e]; rfl

end Hinge

universe u
variable [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k g.n g.setup.Emb]
variable [Crossing p l.ground.k g.n g.setup.Emb]
variable {roots : g.setup.Emb → Fin g.n → ℂˣ}
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
  {ρ : J p l.ground.k g.n l.perm →* Module.End ℂ W}
  (t : TurnStates g.d roots (markedTurns ρ))

/-- Read a state's cycle in the chamber configuration. -/
def clew (f : Fold g.d.Leg) :
    t.orbit.V →ₗ[ℂ] MarkCH ρ (wristList l f) :=
  stateAt t (figure l f rfl) (symbolList_word l f)

lemma clew_cast {A} (e : symbolList l f = A) :
    clew t f = stateAt t (figure l f e) (word_cast l f e) :=
  stateAt_eq _ _ _ _ _ rfl rfl

lemma clew_rotate {m i} (a : Quarter f r m i) (z) :
    clew t r z =
      tate p (g.n-1) • rotation ρ (m.map (wrist l f)) [wrist l f i]
        (a.wristLeft l) (a.wristRight l) (clew t f z) := by
  rw [clew_cast t (a.symbolLeft l), clew_cast t (a.symbolRight l)]
  refine stateAt_rotate t _ _ m i a.left a.right a.turn ?_ ?_ _ _ _ _ _
  · exact (map_symbol _ _ _).symm
  · rfl

lemma clew_exchange (w : f.Wall r) (P : Hinge l f r) (z) :
    clew t f z =
      act ρ (Corr.cast (otherWrist l w)
        (show ((g.ripple l f r).profile false).word = wristList l f from rfl)
        (P.back l)) (clew t r z) := by
  rw [clew_cast t P.symbolLeft, clew_cast t (P.symbolRight w)]
  unfold QuakeShape.Pivot.back
  rw [corr_cast_twice]
  refine stateAt_swap t _ _ P.pre P.y P.x P.post ?_ P.tgt P.src w.1 ?_ ?_ ?_ ?_ _ _ _ _ _
  · simp
  · exact (map_symbol _ _ _).symm
  · rfl
  · rfl
  · exact (map_symbol _ _ _).symm

end Paygrade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
