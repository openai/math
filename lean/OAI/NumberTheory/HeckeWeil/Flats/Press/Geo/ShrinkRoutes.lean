module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Shrink

/-! # Verify paths and routing for shrink -/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Nonempty D] [Fintype B] [Fintype Y] [AddCommGroup Y]
  (u : ℕ) (f : Fabric D B (Y × Vec k)) (good : f.Good) (m : Bool)

-- Both boxes and cells indexed by position (forget packet slot).
abbrev Position (B Y : Type) := (B × Unit) × Y

def forget (z : B × Y × Vec k) : Position B Y := ((z.1, ()), z.2.1)

/-- Walk at position level. -/
def go (l : List (Port D)) (z : Position B Y) : Position B Y :=
  let res := f.graph.walk l (z.1.1, 0)
  ((res.1, ()), res.2.1 + z.2)

section
omit [Fintype D] [Nonempty D] [Fintype B] [Fintype Y]

lemma translate (l : List (Port D)) (b : B) (x y : Y × Vec k) :
    f.graph.walk l (b, x + y) =
      ((f.graph.walk l (b, x)).1, (f.graph.walk l (b, x)).2 + y) := by
  induction l generalizing b x with
  | nil => rfl
  | cons p l ih => simp [Frame.walk, Frame.send, ← add_assoc, ih]

lemma go_forget (z : B × Y × Vec k) (l) :
    go f l (forget z) = forget (f.graph.walk l z) := by
  have h := translate f l z.1 0 z.2
  rw [zero_add, Prod.eta] at h
  rw [h]
  rfl

lemma go_cons (z : B × Y × Vec k) (p l) :
    go f (p :: l) (forget z) = go f l (forget (f.graph.send p z)) := by
  rw [go_forget, go_forget]; rfl

omit [AddCommGroup Y] in
lemma all_forget (k : ℕ) (z : Position B Y) :
    ∃ y : B × Y × Vec k, forget y = z :=
  ⟨(z.1.1, z.2, 0), rfl⟩

lemma go_nil z : go f [] z = z := by
  obtain ⟨_, rfl⟩ := all_forget k z
  rw [go_forget]; rfl

lemma go_append l r z : go f (l ++ r) z = go f r (go f l z) := by
  induction l generalizing z with
  | nil => rw [go_nil, List.nil_append]
  | cons p l ih =>
    obtain ⟨_, rfl⟩ := all_forget k z
    rw [List.cons_append, go_cons, go_cons, ih]

include good in
lemma back l z : go f (undo l) (go f l z) = z := by
  induction l generalizing z with
  | nil => simp [undo, go_nil]
  | cons p l ih =>
    obtain ⟨_, rfl⟩ := all_forget k z
    rw [show undo (p :: l) = undo l ++ [rev p] by simp [undo],
      go_cons, go_append, ih, go_cons, good.1, go_nil]

include good in
lemma forth l z : go f l (go f (undo l) z) = z := by
  have eq : undo (undo l) = l := by simp [undo, ← List.map_reverse, Function.comp_def]
  simpa only [eq] using back f good (undo l) z

end

local notation "pat" => pattern u f

lemma dart e t z : ((pat).plan m).graph.send (e, t) z =
    go f (place m (endpt e (!t))) (go f (undo (place m (endpt e t))) z) := by
  rw [← go_append]
  rfl

/-- Cell location of a box site. -/
def host (z : Box (shape D k) B Y) (a : Site D) :=
  go f (place m a) z

lemma pull z a : ((pat).plan m).pullNode (z, a) =
    (go f (undo (place m a)) z, a) := by
  change (go f (undo (place m a) ++ place m center) z, a) = _
  rw [still, List.append_nil]

include good

lemma graph_good : ((pat).plan m).graph.Good := by
  rintro ⟨e, t⟩ z
  rw [rev, dart, dart, Bool.not_not, back f good, forth f good]

lemma bij : Function.Bijective ((pat).plan m).pullNode := by
  exact (Equiv.mk ((pat).plan m).pullNode
    (fun z => (host f m z.1 z.2, z.2))
    (by rintro ⟨z, a⟩; simp only [pull, host, forth f good])
    (by rintro ⟨z, a⟩; simp only [pull, host, back f good])).bijective

/-- Supply delivery: internal if same paths, otherwise new direction. -/
lemma supply z e :
    (pat).supplyAt m (host f m) z e true =
      shift ((pat).plan m).graph false ((pat).supplyAt m (host f m) z e false) := by
  refine Prod.ext ?_ rfl
  change go f (place m e.2) z = (emit m e).elim (go f (place m e.1) z)
    (fun d => ((pat).plan m).graph.send (d, false) (go f (place m e.1) z))
  unfold emit
  split
  · rename_i h; rw [h]; rfl
  · simp only [Option.elim_some, dart, endpt, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      back f good]

/-- Old cable delivery is internal; tags match by reconstructing slot. -/
lemma old z d :
    (pat).oldAt m (host f m) (f.graph.send (d, false) z) (d, true) =
      shift ((pat).plan m).graph false ((pat).oldAt m (host f m) z (d, false)) := by
  let z' := f.graph.send (d, false) z
  let j := label u (win u f z'.1) here z'.2.2
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change go f (place m (none, j)) (forget z') = go f (place m (some d, j)) (forget z)
    rw [place_dest, go_cons]
  · change (Sum.inl ((some d, j), (f.graph.send (rev (d, false)) z').2.2) : _ ⊕ Edge D) =
      Sum.inl ((some d, j), z.2.2)
    unfold z'
    rw [good.1]

/-- Recover source: walk back using outgoing site, determined by tag. -/
def decode (x : At (shape D k) (Edge D) B Y) :
    ((B × Y × Vec k) × D) ⊕ (Position B Y × Edge D) :=
  Sum.elim
    (fun (l : Site D × Vec k) =>
      let z := go f (undo (place m l.1)) x.1
      Sum.inl ((z.1.1, z.2, l.2), l.1.1.getD (Classical.arbitrary D)))
    (fun (e : Edge D) => Sum.inr (go f (undo (place m e.1)) x.1, e))
    x.2.2

lemma inject : Function.Injective ((pat).srcBoth m (host f m)) := by
  refine Function.LeftInverse.injective (g := decode f m) ?_
  rintro (⟨z, d⟩ | ⟨z, e⟩)
  · let l := place m (dest u (win u f z.1) z.2.2 d)
    change (let y := go f (undo l) (go f l (forget z)); Sum.inl ((y.1.1, y.2, z.2.2), d)) = _
    rw [back f good]
    rfl
  · let l := place m e.1
    change Sum.inr (go f (undo l) (go f l z), e) = _
    rw [back f good]

lemma valid : (pat).Valid f.graph where
  partition _ _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  graph := graph_good u f good
  bij := bij u f good
  hosted m := by
    refine ⟨host f m, ?_, old u f good m, supply u f good m, inject u f good m⟩
    rintro ⟨z, a⟩
    rw [pull]
    exact forth f good _ _

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Shrink
