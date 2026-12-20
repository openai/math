module

public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Cert
public import OAI.NumberTheory.BSD.C10.Twins.Device.Mid.Tensor

/-!
# Drawing in a setup

Existence, pressure, upper bound, change of ambient, tensor and copies,
immediately from drawing on the joint transport.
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

variable {K}

namespace Draw

theorem exists_draw (lt : K.Light s.u) :
    ∃ F, p.Draw K g h F ∧ F.bundle.Neutral := by
  obtain ⟨F, d⟩ := Mid.Draw.exists_draw (p.joint (fun i => (g i).fiber) h)
    (fun t => lt.good t.1 t.2) lt.full lt.mom
  exact ⟨F, d, d.neutral lt.mom⟩

variable {p g h} {F : s.B.Form y} (dr : p.Draw K g h F)
include dr

theorem pressure {T : Type*} (t : ℝ) (q : Penalty T)
    (c : T → ∀ i, (a i).Cut) (U : T → y.Cut)
    (hc : ∀ x, h.relCut (fun i => (g i).fiber.cut (B.A.nG.cut (c x i))) (U x)) :
    Tendsto (fun ij : (_ : I) × ℕ => (K ij.1 ij.2).W t (q.push fun x => c x ij.1))
      (plusJ s.u) (𝓝 (F.bundle.D.pressure t (q.push U))) :=
  Mid.Draw.pressure dr t q (fun x t => c x t.1) U
    (fun x => p.joint_relCut (v := fun i => B.A.nG.cut (c x i)) (hc x))

theorem upper (hp : K.Pure .ver)
    {V : ∀ i, (B.A.nb (a i)).Cut} {U : y.Cut} {q : ℝ}
    (hg : ∀ i, (B.A.nb (a i)).Good (V i)) (hle : ∀ i, V i ≤ (K i 0).cut)
    (rel : h.relCut (fun i => (g i).fiber.cut (V i)) U)
    (ht : Tendsto (fun i => (K i 0).d (V i)) s.u (𝓝 q)) :
    F.bundle.Good U ∧ q ≤ F.bundle.price U := by
  refine Mid.Draw.upper dr (fun t => hg t.1) ?_ (p.joint_relCut rel) ?_
  · intro t
    rw [hp.ver rfl t.1 t.2]
    exact hle t.1
  · refine tendsto_uSum (.of_forall fun i => tendsto_const_nhds.congr fun j => ?_) ht
    change _ = (K i j).d (V i)
    rw [hp.ver rfl i j]

variable {a' : I → B.A.N.Obj} {d' : I → D.A.N.Obj} {y' : s.B.G.Obj}
variable {g' : ∀ i, z.F.Link (B.A.nb (a' i)) (D.A.nb (d' i))}
variable {h' : s.tr.G.Link (fun i => D.A.nG.obj (d' i)) y'}

theorem via {e : ∀ i, a i ≅ₒ a' i} {v : ∀ i, d i ≅ₒ d' i} {w : y ≅ₒ y'}
    (he : ∀ i, (g i).fiber.relHom (g' i).fiber
      (B.A.nG.map (e i).hom) (D.A.nG.map (v i).hom))
    (hv : h.relHom h' (fun i => D.A.nG.map (v i).hom) w.hom) :
    p.Draw (K.via e) g' h' (F.transport w) :=
  Mid.Draw.via dr (e := fun t => e t.1) (p.joint_relHom he hv)

theorem tens {K' : Mask B a'} {F'} (dr' : p.Draw K' g' h' F') :
    p.Draw (a := fun i => a i ⊗ₒ a' i) (d := fun i => d i ⊗ₒ d' i)
      (fun i j => (K i j).tens (K' i j))
      (fun i => (g i).tens (g' i)) (h.tens h') (F.tens F') := by
  have k := Mid.Draw.tens dr dr'
  rw [← p.joint_tens] at k
  exact k

theorem copies (κ : Type) [Finite κ] :
    p.Draw (a := fun i => B.A.N.pi (fun _ : κ => a i))
      (d := fun i => D.A.N.pi (fun _ : κ => d i))
      (fun i j => (K i j).copies κ)
      (fun i => .pi (fun _ : κ => g i)) (.pi (fun _ : κ => h)) (.pi (fun _ : κ => F)) := by
  have k := Mid.Draw.copies dr κ
  rw [← p.joint_pi] at k
  exact k

end Draw
end OAI.NumberTheory.BSD.C10.Mid.Setup
