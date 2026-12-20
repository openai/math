module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Cert
public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Tensor
public import OAI.NumberTheory.BSD.C12.Diag.Tensor

/-!
# Badges under tensor and finite copies
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mid.Setup

variable {G : PhaseGroup} {B D : Deck G} {z : B.Ext D}
variable {I : Type} {s : D.Screen I} {f : Facet}
variable (p : Setup z s.tr)
variable {a : I → B.A.N.Obj} {d : I → D.A.N.Obj} {y : s.B.G.Obj}
variable (K : Mask B a)
variable (g : ∀ i, z.F.Link (B.A.nb (a i)) (D.A.nb (d i)))
variable (h : s.tr.G.Link (fun i => D.A.nG.obj (d i)) y)
variable (r : s.Rep f y)
variable (α : ∀ i, D.A.nb (d i) ⟶ᵦ r.amb i)

variable {p K g h r α} {w : f.Zs I G}
variable {a' : I → B.A.N.Obj} {d' : I → D.A.N.Obj} {y' : s.B.G.Obj}
variable {K' : Mask B a'}
variable {g' : ∀ i, z.F.Link (B.A.nb (a' i)) (D.A.nb (d' i))}
variable {h' : s.tr.G.Link (fun i => D.A.nG.obj (d' i)) y'}
variable {r' : s.Rep f y'}
variable {α' : ∀ i, D.A.nb (d' i) ⟶ᵦ r'.amb i}

namespace Badge

variable (b : p.Badge K g h r α w) (b' : p.Badge K' g' h' r' α' w)

def tens :
    p.Badge (a := fun i => a i ⊗ₒ a' i) (d := fun i => d i ⊗ₒ d' i)
      (fun i j => (K i j).tens (K' i j))
      (fun i => (g i).tens (g' i)) (h.tens h') (r.tens r')
      (fun i => (α i).tens (α' i)) w where
  S t := b.S t ⊗ᵦ b'.S t
  j t := b.j t ⊗ₕ b'.j t
  sleeve t := (b.sleeve t).tens (b'.sleeve t)
  l i := (b.l i).tens (b'.l i)
  row := b.row.tens b'.row
  u i := b.u i ⊗ₕ b'.u i
  inn i := by
    have k := (b.inn i).tens (b'.inn i)
    rw [← p.row_tens] at k
    exact k
  out := by
    have k := b.out.tens b'.out
    rw [id_tens_id y y'] at k
    exact k
  bridge i := by
    have k := congrArg₂ Hom.tens (b.bridge i) (b'.bridge i)
    rw [Hom.tens_comp, Hom.tens_comp] at k
    exact k

def copies (κ : Type) [Finite κ] :
    p.Badge (a := fun i => B.A.N.pi (fun _ : κ => a i))
      (d := fun i => D.A.N.pi (fun _ : κ => d i))
      (fun i j => (K i j).copies κ)
      (fun i => .pi (fun _ : κ => g i)) (.pi (fun _ : κ => h)) (.pi (fun _ : κ => r))
      (fun i => .piMap (fun _ : κ => α i)) w where
  S t := .pi (fun _ : κ => b.S t)
  j t := .piMap (fun _ : κ => b.j t)
  sleeve t := (b.sleeve t).copies κ
  l i := .pi (fun _ : κ => b.l i)
  row := .pi (fun _ : κ => b.row)
  u i := .piMap (fun _ : κ => b.u i)
  inn i := by
    have k := Transport.Link.rel_piMap (fun _ : κ => b.inn i)
    rw [← p.row_pi] at k
    exact k
  out := Transport.Link.rel_piMap (fun _ : κ => b.out)
  bridge i := congrArg (fun x => Hom.piMap (fun _ : κ => x)) (b.bridge i)

end Badge
end OAI.NumberTheory.BSD.C10.Mid.Setup
