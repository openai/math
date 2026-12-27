module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Wide

/-!
# Actual scalar panels on stars

Sections:
* `D.view p a` as a functor in finite coefficients on a sheet and a star;
* `D.V a` when using admissible stars at a node;
* `D.Y a` principal objects.

Operations:
* `h.change p hready` (Pass): same panel; usable on all panels
  when the root is unchanged.
* `move` on V (can vary node), `moveY` on Y.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common P4
open _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} {D E F : Sheet C}
variable {n n' n'' : Node}

namespace Sheet

variable (D : Sheet C) (p : Panel) (a : Spokes)

/-- View of a star at a panel, as a functor on coefficients. -/
abbrev view : FAb ⥤ Curr C where
  obj M := p.obj (D.wide a M)
  map f := p.map (D.coeff a f) (p.ready (D.coeff_fits a f))
  map_id M := by rw [Panel.congr_map (D.coeff_id a M), Panel.map_id]
  map_comp f g := by rw [Panel.map_map, Panel.congr_map (D.coeff_comp a f g)]

instance : (D.view p a).Additive where
  map_add {M N} f g := by
    change p.map (D.coeff a (f + g)) _ = _
    rw [Panel.congr_map (D.coeff_add a f g),
      Panel.map_add (p.ready (D.coeff_fits a f)) (p.ready (D.coeff_fits a g))]

/-- Sections on admissible stars at a node. -/
abbrev V (a : Wheel C n) := D.view n.panel a.val

/-- Principal sections on admissible global stars. -/
abbrev Y {S} (a : Wheel C (.glob S)) := D.view (.prin S) a.val

lemma view_map {M N} (f : M ⟶ N) :
    (D.view p a).map f = p.map (D.coeff a f) (p.ready (D.coeff_fits a f)) := rfl

/-- Node change. -/
def jump (e : n ≤ n') : D.view n.panel a ⟶ D.view n'.panel a where
  app M := Node.jump (D.wide a M) e
  naturality _ _ f := Node.map_jump e (n.panel.ready (D.coeff_fits a f))

@[simp] lemma jump_refl (n) : D.jump a (le_refl n) = 𝟙 _ := by
  ext M : 2; exact Node.jump_refl (D.wide a M) n

@[reassoc (attr := simp)] lemma jump_jump (e : n ≤ n') (e' : n' ≤ n'') :
    D.jump a e ≫ D.jump a e' = D.jump a (e.trans e') := by
  ext M : 2; exact Node.jump_jump (D.wide a M) e e'

end Sheet

namespace Pass

variable {a b c : Spokes}

/-- Scalar restriction on a panel. -/
def change (_h : Pass D E a b) (p : Panel)
    (r : ∀ M, p.Ready (D.shift E a b M)) :
    D.view p a ⟶ E.view p b where
  app M := p.map _ (r M)
  naturality _ _ f := by
    rw [Sheet.view_map,Sheet.view_map,Panel.map_map,Panel.map_map,
        Panel.congr_map (D.coeff_shift E a b f)]

lemma rootReady (h : Pass D E a b) (hr : a.root = b.root) (p : Panel) (M) :
    p.Ready (D.shift E a b M) :=
  p.ready (h.strict hr M)

lemma nodeReady (h : Pass D E a b) (n : Node) (M) :
    n.panel.Ready (D.shift E a b M) :=
  Node.ready (h.integral M)

lemma prinReady (h : Pass D E a b) (S) (M) :
    (Panel.prin S).Ready (D.shift E a b M) := by
  rintro v d ⟨_,rfl⟩
  exact h.integral M v (by simp)

@[simp] lemma change_refl (h : Pass D D a a) (p r) : h.change p r = 𝟙 _ := by
  ext M : 2
  exact (Panel.congr_map (D.shift_refl h.src M) (r M)).trans (Panel.map_id ..)

lemma transReady (h : Pass D E a b) (k : Pass E F b c) {p : Panel} {M}
    (r : p.Ready (D.shift E a b M)) (t : p.Ready (E.shift F b c M)) :
    p.Ready (D.shift F a c M) := by
  rw [← h.shift_shift k]
  exact r.comp t

@[reassoc] lemma change_change (h : Pass D E a b) (k : Pass E F b c) (p r t) :
    h.change p r ≫ k.change p t = (h.trans k).change p
      (fun M => h.transReady k (r M) (t M)) := by
  ext M : 2
  exact (Panel.map_map (r M) (t M)).trans (Panel.congr_map (h.shift_shift k M) _)

@[reassoc] lemma change_jump (h : Pass D E a b) (e : n ≤ n') :
    h.change n.panel (h.nodeReady n) ≫ E.jump b e =
    D.jump a e ≫ h.change n'.panel (h.nodeReady n') := by
  ext M : 2
  exact Node.map_jump e (h.nodeReady n M)

end Pass

section
variable {a : Wheel C n} {b : Wheel C n'} {c : Wheel C n''}

/-- Restriction of scalar sections along maps of sheets and stars and nodes. -/
def move (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val) :
    D.V a ⟶ E.V b :=
  let H := Pass.ofWheel d h
  D.jump a.val e ≫ H.change n'.panel (H.nodeReady n')

@[simp] lemma move_refl (D : Sheet C) (a : Wheel C n) :
    move (le_refl D) (le_refl n) (le_refl a.val) = 𝟙 _ := by simp [move]

@[reassoc] lemma move_move
    (d : D ≤ E) (e : n ≤ n') (h : a.val ≤ b.val)
    (d' : E ≤ F) (e' : n' ≤ n'') (h' : b.val ≤ c.val) :
    move d e h ≫ move d' e' h' = move (d.trans d') (e.trans e') (h.trans h') := by
  unfold move
  dsimp only
  rw [Category.assoc,Pass.change_jump_assoc,Sheet.jump_jump_assoc,Pass.change_change]

lemma move_change {b : Wheel C n} (d : D ≤ E) (h : a.val ≤ b.val) :
    move d (le_refl n) h =
    (Pass.ofWheel d h).change n.panel ((Pass.ofWheel d h).nodeReady n) := by
  simp [move]

lemma move_app {b : Wheel C n} (d : D ≤ E) (h : a.val ≤ b.val) (M) :
    (move d (le_refl n) h).app M =
    n.panel.map _ ((Pass.ofWheel d h).nodeReady n M) := by
  rw [move_change]
  rfl

lemma move_up (D : Sheet C) (a : Wheel C n) (e : n ≤ n') :
    move (a := a) (b := a.up e) (le_refl D) e le_rfl = D.jump a.val e := by
  simp [move,Wheel.up]

end

section
variable {S : Finset Nat.Primes} {a b c : Wheel C (.glob S)}

/-- Restriction on principal objects. -/
def moveY (d : D ≤ E) (h : a.val ≤ b.val) : D.Y a ⟶ E.Y b :=
  (Pass.ofWheel d h).change (.prin S) ((Pass.ofWheel d h).prinReady S)

@[simp] lemma moveY_refl (D : Sheet C) (a : Wheel C (.glob S)) :
    moveY (le_refl D) (le_refl a.val) = 𝟙 _ := Pass.change_refl ..

@[reassoc] lemma moveY_moveY
    (d : D ≤ E) (h : a.val ≤ b.val)
    (d' : E ≤ F) (h' : b.val ≤ c.val) :
    moveY d h ≫ moveY d' h' = moveY (d.trans d') (h.trans h') := by
  unfold moveY
  rw [Pass.change_change]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
