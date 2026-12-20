module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Render

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

/-- Equivalence by upper bounds. -/
def Ties {α : Type*} [LE α] (x y : α) := ∀ t, x ≤ t ↔ y ≤ t

namespace Ties

variable {α : Type*} [LE α] {x y z : α}

@[refl] theorem refl (x : α) : Ties x x := fun _ => .rfl
@[symm] theorem symm (h : Ties x y) : Ties y x := fun t => (h t).symm
@[trans] theorem trans (h : Ties x y) (k : Ties y z) : Ties x z :=
  fun t => (h t).trans (k t)

end Ties

namespace Ties

variable {α : Type*} [Preorder α] {x y : α}

theorem le (h : Ties x y) : x ≤ y := (h y).mpr le_rfl
theorem ge (h : Ties x y) : y ≤ x := h.symm.le

theorem both (h : x ≤ y) (k : y ≤ x) : Ties x y :=
  fun _ => ⟨fun a => k.trans a,fun a => h.trans a⟩

variable {P : Ports} {X Y : Type} {t u s r : Test P X}

theorem add (h : Ties t u) (k : Ties s r) : Ties (t+s) (u+r) := by
  intro; rw [Test.add_le,Test.add_le,h _,k _]

theorem pull (h : Ties t u) (f : Y → X) : Ties (t.pull f) (u.pull f) :=
  both (Test.pull_mono h.le _) (Test.pull_mono h.ge _)

theorem shift (h : Ties t u) (d) : Ties (t.shift d) (u.shift d) :=
  both (Test.shift_mono h.le _) (Test.shift_mono h.ge _)

end Ties

variable {F : Frame}

def roots (g : (letters F).Guard) := g.biUnion fun c => c.expr.support

namespace Assign

variable {X Y : Material F} (p q : Assign X) (v : V F)
variable (g h : (letters F).Guard)

def probe (c : (letters F).Claim) : Test (F.K.ports v) X.A :=
  (ping c.sensor c.offset v).pull (p.render c.expr)

/-- Guard interpreted in assignment: combined test. -/
def panel : Test (F.K.ports v) X.A := ∑ c ∈ g, p.probe v c

@[simp] theorem panel_empty : p.panel v ∅ = 0 := by simp [panel]
@[simp] theorem panel_single (c) : p.panel v {c} = p.probe v c := by simp [panel]

theorem panel_le {t} : p.panel v g ≤ t ↔ ∀ c ∈ g, p.probe v c ≤ t := Test.sum_le

theorem probe_le {c} (m : c ∈ g) : p.probe v c ≤ p.panel v g :=
  (p.panel_le v g).mp le_rfl c m

theorem panel_mono (l : g ⊆ h) : p.panel v g ≤ p.panel v h :=
  (p.panel_le v g).mpr fun _ m => p.probe_le v h (l m)

theorem panel_union : Ties (p.panel v (g ∪ h)) (p.panel v g + p.panel v h) := by
  intro; simp [panel_le,or_imp,forall_and]

@[simp] theorem panel_pre (f : Y.Hom X) :
    (p.pre f).panel v g = (p.panel v g).pull f := by simp [panel,probe]

theorem panel_agree (r : ∀ j ∈ roots g, p j = q j) :
    p.panel v g = q.panel v g := by
  apply Finset.sum_congr rfl
  intro c m
  rw [probe,probe,p.render_agree q]
  exact fun j k => r j (Finset.mem_biUnion.mpr ⟨c,m,k⟩)

theorem panel_load (u : (letters F).Op)
    (r : ∀ a (x : (letters F).Expr a), p.render (u _ x) = q.render x) :
    Ties (p.panel v (u.load g)) (q.panel v g) := by
  intro; simp [panel_le,Alphabet.Op.load,probe,Alphabet.Op.claim,r]

theorem panel_cut (U) :
    Ties (p.panel v ((Alphabet.cut U).load g)) ((p.cut U).panel v g) :=
  panel_load _ _ _ _ _ (fun _ _ => render_cut ..)

theorem panel_post (i d) :
    Ties (p.panel v ((Alphabet.post i d).load g)) ((p.inner i d).panel v g) :=
  panel_load _ _ _ _ _ (fun _ _ => render_post ..)

theorem panel_shift (d) :
    Ties (p.panel v (g.shift d)) ((p.panel v g).shift (δ v d)) := by
  intro
  simp [panel,Alphabet.Guard.shift,Alphabet.Claim.shift,probe,ping_shift]

theorem panel_move (i d) :
    Ties (p.panel v (g.move i d)) (((p.inner i d).panel v g).shift (δ v d)) :=
  (panel_shift _ _ _ _).trans ((panel_post p v g i d).shift _)
