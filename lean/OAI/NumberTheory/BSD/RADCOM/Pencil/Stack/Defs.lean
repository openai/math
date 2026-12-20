module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Canon

/-!
# Direct sums of pencil modules

`stackPen` is a sum over a finite index type (domain/support specified, permitting
the empty case), `plus` the binary sum (domain intersection). Their common API is
via `Stacked`; see `Basic`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet

variable {T : Tower} {C : Sheet}
variable {ι : Type*} [Finite ι]

/-- Direct sum on given support and domain. In applications one typically uses
common support and a domain in the intersection. -/
def stackPen (S : Finset ℕ) (D : Set (HMat ℕ)) (F : ι → Pen T C) : Pen T C where
  supp := S
  dom := D
  obj u := (stack fun i => (F i).obj u).total
  map u v s := (stack fun i => (F i).obj u).diag
    (stack fun i => (F i).obj v) (fun i => (F i).map u v s)
  map_on _ _ _ := ⟨rfl, rfl⟩

/-- Binary direct sum. In applications one typically assumes common support. -/
def plus (F G : Pen T C) : Pen T C where
  supp := F.supp
  dom := F.dom ∩ G.dom
  obj u := F.obj u ⊞ G.obj u
  map u v s := F.map u v s ⊞ G.map u v s
  map_on u v s := by
    rw [← src_map F u v s, ← src_map G u v s,
      ← tgt_map F u v s, ← tgt_map G u v s]
    exact ⟨rfl, rfl⟩

/-- A sum presentation. Domain, support and laws not assumed here;
maps match even on junk (convenient e.g. for `LexAt`). -/
structure Stacked (G : Pen T C) (F : ι → Pen T C)
    (d : HMat ℕ → C.Stack ι) : Prop where
  total (u) : (d u).total = G.obj u
  part (u i) : (d u).part i = (F i).obj u
  map (u v s) : G.map u v s =
    (d u).diag (d v) (fun i => (F i).map u v s)

section
variable (S : Finset ℕ) (D : Set (HMat ℕ)) (F : ι → Pen T C)

theorem stacked_stackPen : (stackPen S D F).Stacked F
    (fun u => stack fun i => (F i).obj u) where
  total _ := rfl
  part _ _ := rfl
  map _ _ _ := rfl

@[simp] theorem stackPen_supp : (stackPen S D F).supp = S := rfl
@[simp] theorem stackPen_dom : (stackPen S D F).dom = D := rfl
theorem stackPen_obj (u) : (stackPen S D F).obj u =
    (stack fun i => (F i).obj u).total := rfl
theorem stackPen_map (u v s) : (stackPen S D F).map u v s =
    (stack fun i => (F i).obj u).diag (stack fun i => (F i).obj v)
      (fun i => (F i).map u v s) := rfl
end

section
variable (F G : Pen T C)

@[simp] theorem plus_supp : (F.plus G).supp = F.supp := rfl
@[simp] theorem plus_dom : (F.plus G).dom = F.dom ∩ G.dom := rfl
@[simp] theorem plus_obj (u) : (F.plus G).obj u = F.obj u ⊞ G.obj u := rfl
@[simp] theorem plus_map (u v s) :
    (F.plus G).map u v s = F.map u v s ⊞ G.map u v s := rfl
end

end OAI.NumberTheory.BSD.RADCOM.Pen
