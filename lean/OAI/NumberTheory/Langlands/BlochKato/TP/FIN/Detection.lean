module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Cable

/-!
# Propagating detection around triangles

Abstract principal parts. `deep v X n` means a contribution from
place v alone, through a tail depth growing with n. At a triangle,
third side means with its different root. A contribution unobservable
on that side gains depth when moved; hence the two outgoing restrictions
agree modulo deeper. Pairing with a thin window (of critical area)
reflects depth so this forces remaining coefficients deeper too.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function CMP Board

variable {R V : Type} [Ring R] {J : Finset ℕ} {b : Board}

def Edge.long (e : Edge J) (b : Board) : Fan := e.fan (b.win e)

def Edge.view (e : Edge J) (b : Board) (p : Pane) : Fan := e.fan (b.pane e p)

structure Current (R : Type) [Ring R] (V : Type) (J : Finset ℕ) (b : Board) where
  ob : Fan → Ob R
  see (X Y : Fan) : ob Y →ₗ[R] ob X
  deep (v : V) (X : Fan) (n : ℕ) : Submodule R (ob X)
  read (v : V) (x : ↥J) : Submodule R (ob (.vertex x))
  obs (v : V) (e : Edge J) : Submodule R (ob (e.long b))

namespace Current
variable (A : Current R V J b)

abbrev P := Ob.of R (∀ x : ↥J, A.ob (.vertex x))
abbrev Q := Ob.of R (∀ e : Edge J, A.ob (e.long b))

def cable : Cable A.P A.Q V where
  port v := Submodule.pi Set.univ (A.read v)
  wire v := Submodule.pi Set.univ (A.obs v)
  d := LinearMap.pi fun e =>
    (A.see _ (.vertex e.y)) ∘ₗ LinearMap.proj e.y -
    (A.see _ (.vertex e.x)) ∘ₗ LinearMap.proj e.x

lemma diff (x : A.P) (e : Edge J) :
    A.cable.d x e =
      A.see (e.long b) (.vertex e.y) (x e.y) - A.see _ (.vertex e.x) (x e.x) := rfl

structure Reads (X Y : Fan) (critical : Prop) : Prop where
  desc (v n) : ∀ z ∈ A.deep v Y n, A.see X Y z ∈ A.deep v X n
  reflects (v n) (c : critical) :
    ∀ z ∈ A.deep v Y 0, A.see X Y z ∈ A.deep v X n → z ∈ A.deep v Y n

variable [Fintype V]

structure Field (h : ℝ) : Prop where
  card : J.card=4
  ready : b.Ready
  narrow : 16*b.τ < h
  through {X Y Z : Fan} : X ≤ Y → Y ≤ Z → X.Short h → Y.Short h →
    ∀ z, A.see X Y (A.see Y Z z) = A.see X Z z
  subsurface (v e) : A.obs v e ≤ A.deep v (e.long b) 0
  pane_anti (v) (e : Edge J) (p) : Antitone (A.deep v (Edge.view e b p))
  pane (v) (e : Edge J) (p n) : ∀ z ∈ A.deep v (Edge.long e b) n,
    A.see (e.view b p) (e.long b) z ∈ A.deep v (e.view b p) n
  split (v) (e : Edge J) (n) : ∀ z ∈ A.deep v (Edge.long e b) 0,
    (∀ d, A.see (e.view b (.half d)) (e.long b) z ∈
      A.deep v (e.view b (.half d)) (n+1)) →
    z ∈ A.deep v (e.long b) n

  near (t : Triangle J) : A.Reads (t.tree b) (t.i.view b t.p) t.q.Thin
  far (t : Triangle J) : A.Reads (t.tree b) (t.k.view b t.q) t.p.Thin
  anti (t : Triangle J) (v) : Antitone (A.deep v (t.tree b))
  gain (v) (t : Triangle J) (n) : ∀ z ∈ A.obs v t.j,
    z ∈ A.deep v (t.j.long b) n →
    A.see (t.tree b) (t.j.long b) z ∈ A.deep v (t.tree b) (n+2)
  indep (t : Triangle J) (z : V → A.ob (t.tree b)) :
    (∀ v, z v ∈ A.deep v (t.tree b) 0) → (∑ v, z v) = 0 → ∀ v, z v = 0

def row (t : Triangle J) (e : Edge J) : A.Q →ₗ[R] A.ob (t.tree b) :=
  (A.see _ (e.long b)) ∘ₗ LinearMap.proj e

def curl (t : Triangle J) :=
  A.row t t.i - A.row t t.k + A.row t t.j

abbrev glimpse (e : Edge J) (p : Pane) (z : A.Q) :=
  A.see (e.view b p) (e.long b) (z e)

namespace Field
variable {A} {h : ℝ} (F : A.Field h)
include F

lemma short (e : Edge J) : (e.long b).Short h :=
  e.fan_short (F.ready.short F.card e F.narrow)

lemma subedge (e : Edge J) (p : Pane) : e.view b p ≤ e.long b :=
  e.fan_mono (F.ready.pane_le F.card e p)


lemma short_view (e : Edge J) (p) : (e.view b p).Short h :=
  e.fan_short ((F.ready.short F.card e F.narrow).of_le (F.ready.pane_le F.card e p))

lemma short_tri (t : Triangle J) : (t.tree b).Short h :=
  t.short F.ready F.card F.narrow

lemma row_d (t : Triangle J) (e : Edge J) (he : t.tree b ≤ e.long b) (x) :
    A.row t e (A.cable.d x) =
    A.see _ (.vertex e.y) (x e.y) - A.see _ (.vertex e.x) (x e.x) := by
  have xle : e.long b ≤ Fan.vertex e.x := e.fan_x _
  have yle : e.long b ≤ Fan.vertex e.y := e.fan_y _
  change A.see _ (e.long b) (A.cable.d x e) = _
  rw [diff,map_sub,
    F.through he yle (F.short_tri _) (F.short _),
    F.through he xle (F.short_tri _) (F.short _)]

lemma curl_d (t) (x) : A.curl t (A.cable.d x) = 0 := by
  simp only [curl, LinearMap.add_apply, LinearMap.sub_apply]
  rw [F.row_d t t.i ((t.le_i b).trans (F.subedge t.i t.p)),
    F.row_d t t.k ((t.le_k b).trans (F.subedge t.k t.q)),
    F.row_d t t.j (t.le_j F.ready F.card),t.root]
  rw [show t.j.x = t.i.y from rfl, show t.j.y = t.k.y from rfl]
  rw [sub_sub_sub_cancel_right, sub_add_sub_cancel,sub_self]


lemma row_eq (t : Triangle J) (e : Edge J) (p) (he : t.tree b ≤ e.view b p) (z) :
    A.row t e z = A.see _ (e.view b p) (A.glimpse e p z) :=
  (F.through he (F.subedge e p) (F.short_tri _) (F.short_view _ _) (z e)).symm

variable {v : V} {z : A.Q}

lemma zero (hz : z ∈ A.cable.wire v) (e) : z e ∈ A.deep v (e.long b) 0 :=
  F.subsurface v e (hz e trivial)

lemma pane_zero (hz : z ∈ A.cable.wire v) (e p) :
    A.glimpse e p z ∈ A.deep v (e.view b p) 0 :=
  F.pane _ _ _ _ _ (F.zero hz e)

lemma curl_wire (hz : z ∈ A.cable.wire v) (t : Triangle J) :
    A.curl t z ∈ A.deep v (t.tree b) 0 := by
  rw [curl, LinearMap.add_apply, LinearMap.sub_apply,
    F.row_eq t t.i t.p (t.le_i _), F.row_eq t t.k t.q (t.le_k _)]
  exact add_mem
    (sub_mem
      ((F.near t).desc _ _ _ (F.pane_zero hz ..))
      ((F.far t).desc _ _ _ (F.pane_zero hz ..)))
    (F.anti t v (Nat.zero_le 2)
      (F.gain v t 0 _ (hz t.j trivial) (F.zero hz _)))

lemma curl_valid (hz : z ∈ A.cable.valid v) (t) : A.curl t z = 0 := by
  obtain ⟨y,m,⟨x,e⟩,rfl⟩ := hz
  exact F.indep t _ (fun i => F.curl_wire (m i) t) (by rw [← map_sum,← e,F.curl_d]) v


lemma detect (hz : z ∈ A.cable.valid v) (n : ℕ)
    (center : ∀ e, e.step = 1 →
      A.glimpse e .mid z ∈ A.deep v (e.view b .mid) (n+1)) :
    ∀ e, z e ∈ A.deep v (e.long b) n := by
  have hw := A.cable.valid_le v hz
  induction n with
  | zero => exact F.zero hw
  | succ n ih =>
    have all := ih (fun e k => F.pane_anti _ _ _ (Nat.le_succ _) (center e k))
    let ok (e : Edge J) (p) := A.glimpse e p z ∈ A.deep v (e.view b p) (n+2)
    intro e
    refine F.split _ _ _ _ (F.zero hw _) (Board.chase ok F.card center ?_ e)
    intro t
    have eq := F.curl_valid hz t
    rw [curl,LinearMap.add_apply,LinearMap.sub_apply,
      F.row_eq t t.i t.p (t.le_i _),F.row_eq t t.k t.q (t.le_k _)] at eq
    have w : A.row t t.j z ∈ A.deep v (t.tree b) (n+2) :=
      F.gain v t n _ (hw _ trivial) (all _)
    rw [sub_add_eq_add_sub,sub_eq_zero] at eq
    constructor
    · intro k left
      apply (F.far t).reflects _ _ k _ (F.pane_zero hw _ _)
      rw [←eq]
      exact add_mem ((F.near t).desc _ _ _ left) w
    · intro k right
      apply (F.near t).reflects _ _ k _ (F.pane_zero hw _ _)
      rw [← eq_sub_iff_add_eq] at eq
      rw [eq]
      exact sub_mem ((F.far t).desc _ _ _ right) w

end Field
end Current

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
