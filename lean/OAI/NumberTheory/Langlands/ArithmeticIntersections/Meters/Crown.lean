module

import OAI.NumberTheory.Langlands.UltraBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.Cabinet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Latch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Wide

/-!
# Registers for a proto-frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab Filter Stack
open scoped SG _root_.Topology

def rehomeGate {U V} (h : U = V) {A B : Stock U} (g : GA A B) :
    GA (G := Stock V) A B := by
  subst V
  exact g

@[instance_reducible]
def rehome {G : SG} {U V} (h : U = V) (F : SGFun G (Stock U)) :
    SGFun G (Stock V) where
  obj := F.obj
  map g := rehomeGate h (F.map g)
  map_id := by subst V; exact F.map_id
  map_seq := by subst V; exact F.map_seq
  mul A B := rehomeGate h (F.mul A B)
  unit := rehomeGate h F.unit
  mul_nat := by subst V; exact F.mul_nat
  assoc := by subst V; exact F.assoc
  braid := by subst V; exact F.braid
  lunit := by subst V; exact F.lunit
  runit := by subst V; exact F.runit

structure Crown (U : UFrame ℕ) (o : OrdFrame) where
  belt (n : ℕ) : Belt (Draw n)
  home : o.U = U

namespace Crown

variable {U : UFrame ℕ} {o : OrdFrame} (c : Crown U o)

abbrev shelf (A : Lab o.kit) : Stock U := fun n => (c.belt n).register (A.seq n)

@[instance_reducible] def broad : SGFun o.wide.groupoid (Stock U) :=
  rehome c.home <| Cabinet.kit _ fun n => (c.belt n).functor

def mul (A B : Lab o.kit) : GA (c.shelf A ⋄₉ c.shelf B) (c.shelf (A.prod B)) :=
  c.broad.mul (o.enlarge A) (o.enlarge B)


def gate {A B : Lab o.kit} (e : Gate A B) : GA (c.shelf A) (c.shelf B) :=
  c.broad.map (o.enlarge.gate e)

lemma shows_mul (A B : Lab o.kit) :
    Display (c.mul A B) (fun n => (c.belt n).mul (A.seq n) (B.seq n)) := by
  have h := c.home
  subst U
  exact Cabinet.display_mul _ (fun n => (c.belt n).functor)
    (o.enlarge A) (o.enlarge B)

lemma shows_gate {A B : Lab o.kit} (e : Gate A B)
    (g : ∀ n, Gate (A.seq n) (B.seq n))
    (hg : A.Reps B e (fun n => g n)) :
    Display (c.gate e) (fun n => (c.belt n).gate (g n)) := by
  have h := c.home
  subst U
  exact Cabinet.display_gate _ (fun n => (c.belt n).functor)
    (o.enlarge.gate e) g hg

/-- Belts calibrated at proto weight up to a factor tending to 1. -/
def On : Prop := ∃ f : ℕ → ℝ, Tendsto f U.f (𝓝 1) ∧
  ∀ n, Drawer.Calibrated (c.belt n) (f n * (o.R n)⁻¹)

lemma tendsto_inertia (h : c.On) (A : Lab o.kit) :
    Tendsto (fun n => Drawer.inertia (c.shelf A n))
      U.f (𝓝 (o.labScale.rate A)) := by
  have eq := c.home
  subst U
  obtain ⟨f,hf,h⟩ := h
  rw [← one_mul (o.labScale.rate A)]
  refine (hf.mul (o.labScale.tendsto_rate A)).congr fun n => ?_
  rw [(h n).inertia, mul_assoc (f n), mul_comm ((o.R n)⁻¹), ← div_eq_mul_inv]
  rfl


/-- Gate on a pair, back across the register pair isomorphism. -/
def paired {A B : Lab o.kit} (e : Gate (A.prod B) (A.prod B)) :
    GA (c.shelf A ⋄₉ c.shelf B) (c.shelf A ⋄₉ c.shelf B) :=
  c.mul A B ≫₉ c.gate e ≫₉ (c.mul A B).inv

lemma lock {A B : Lab o.kit} (e : Gate (A.prod B) (A.prod B))
    (he : ∀ x y, (e (x,y)).1 = x) :
    ∀ᶠ n in U.f, ∃ g, Shows n (c.paired e) g ∧
      ∀ᶠ k in haze.f, ∀ (x : (c.shelf A n).flat k × (c.shelf B n).flat k), (g.rep k x).1 = x.1 := by
  have eq := c.home
  subst U
  obtain ⟨g,hg⟩ := e.exists_reps (fun _ => .refl _)
  have k := (((Reps.fst A B).comp hg).eq_iff (Reps.fst A B)).mp
    (funext fun ⟨x,y⟩ => he x y)
  let u := c.mul A B
  let z n := (c.belt n).mul (A.seq n) (B.seq n)
  have hd : Display u.inv (fun n => (z n).inv) := by
    unfold Display
    filter_upwards [showinv u,c.shows_mul A B] with n hn hm using hn _ hm
  have hd' := (c.shows_mul A B).seq ((c.shows_gate e g hg).seq hd)
  filter_upwards [hd', k] with n h1 h2
  exact ⟨_,h1,(c.belt n).lock _ _ (g n) (fun i j => congrFun h2 (i,j)) _
    (by simp [z])⟩

end Crown
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
