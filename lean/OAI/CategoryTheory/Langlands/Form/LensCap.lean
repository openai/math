module

public import OAI.CategoryTheory.Langlands.Form.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-!
# Checks

Cone tests over station seeds (importing Form's block moves).
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Form

open _root_.CategoryTheory Limits NumberTheory.Langlands.DG NumberTheory.Langlands.LatticeModifications.Emission

variable {G H : Graph}

-- No instance on G.Obj, which need not have unique Quiver structure.
def Stage (G : Graph) := G.Obj

instance : Quiver (Stage G) := ⟨G.edge⟩

@[instance_reducible]
def model {C : Type*} [Category* C] (X : G.Rep C) : Stage G ⥤q C :=
  ⟨X.obj, X.map⟩

structure Ticket (G : Graph) where
  src : Term (Stage G)
  tgt : Term (Stage G)
  proof : Expr src tgt

namespace Ticket

open NumberTheory.Langlands

variable {C D : TriCat} (a : Ticket G) (X : G.Rep C)

def eval : C := (exists_cone (a.proof.eval (model X))).choose

theorem cone : IsCone (a.proof.eval (model X)) (a.eval X) :=
  (exists_cone _).choose_spec


def point (v : G.Obj) : Ticket G := ⟨.zero, .var v, .zero⟩

theorem eval_point (v : G.Obj) :
    Nonempty ((point v).eval X ≅ X.obj v) :=
  ((point v).cone X).iso ⟨𝟙 _, C.id₂ _⟩

theorem eval_post (F : C ⥤ D) (h : TriCat.Exact F) :
    Nonempty (F.obj (a.eval X) ≅ a.eval (X.post F)) :=
  (a.proof.isConeMap (N := model (X.post F)) h (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (a.cone X)).iso (a.cone _)

variable {X}

theorem eval_iso {Y : G.Rep C} (e : X ≅ Y) :
    Nonempty (a.eval X ≅ a.eval Y) :=
  (a.proof.isConeMap (M := model X) (N := model Y) (TriCat.exact_id C)
    (Graph.Rep.isoAt e) (fun f => e.hom.naturality f) (a.cone X)).iso (a.cone Y)

structure Room (s : Signal G H) where
  cat : TriCat.{0}
  x : G.Rep cat
  y : H.Rep cat
  table : s.Carry x y

variable (s : Signal G H)

def follows (b : Ticket H) :=
  s.Full → ∀ i : Room s, Nonempty (a.eval i.x ≅ b.eval i.y)

theorem follows_nonempty : ∃ b, a.follows s b := by
  by_cases h : s.Full; swap
  · exact ⟨⟨.zero, .zero, .zero⟩,fun g => (h g).elim⟩

  let M (i : Room s) := model i.x
  let N (i : Room s) := model i.y
  let ρ (x : Stage G) : Term (Stage H) := .var (s.v x)
  have c : Cloud M (fun i => a.eval i.x) := ⟨_,_,a.proof,fun _ => a.cone _⟩
  suffices d : Cloud N (fun i => a.eval i.x) by
    obtain ⟨x,y,e,k⟩ := d
    let b : Ticket H := ⟨x,y,e⟩
    exact ⟨b,fun _ i => (k i).iso (b.cone _)⟩
  refine c.map N (fun _ => 𝟭 _) (fun i => TriCat.exact_id i.cat)
    ρ (fun i => i.table.iso) ?_
  intro x y e
  obtain ⟨p⟩ := h e
  have den : Fraction N (ρ x) (ρ x) (fun i => s.peg i.y e p) := by
    unfold Signal.peg
    cases s.den e p
    · exact Fraction.id N _
    case some d => exact Fraction.edge N d
  have (i : Room s) : IsIso (s.peg i.y e p) := i.table.isIso _ _
  refine ((@Fraction.inv _ _ _ _ _ _ _ _ _ _ _ _ (fun i => i.table.isIso _ _) den).comp (Fraction.edge N (s.num e p))).congr fun i => ?_
  exact (IsIso.inv_comp_eq (s.peg i.y e p)).mpr (i.table.commute _ _).symm

/-- Move a cone test through any full signal. The proof `carry` only needs
fullness and the equations at all paths in that signal, so this choice is
uniform across all evaluations into small targets. -/
def push : Ticket H := (follows_nonempty a s).choose

variable {s}

theorem carry {C : TriCat.{0}} {X : G.Rep C} {Y : H.Rep C}
    (h : s.Full) (k : s.Carry X Y) :
    Nonempty (a.eval X ≅ (a.push s).eval Y) :=
  (follows_nonempty a s).choose_spec h ⟨C, X, Y, k⟩

theorem post_carry {D : TriCat.{0}} {Y : H.Rep D}
    {F : C ⥤ D} (hf : TriCat.Exact F)
    (h : s.Full) (k : s.Carry (X.post F) Y) :
    Nonempty (F.obj (a.eval X) ≅ (a.push s).eval Y) := by
  obtain ⟨u⟩ := a.eval_post X F hf
  obtain ⟨v⟩ := a.carry h k
  exact ⟨u ≪≫ v⟩

end Ticket
end OAI.CategoryTheory.Langlands.Form
