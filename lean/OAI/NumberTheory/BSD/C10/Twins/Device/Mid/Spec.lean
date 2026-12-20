module

public import OAI.NumberTheory.BSD.C10.Twins.Device.MaskOps
public import OAI.NumberTheory.BSD.C12.Diag.Tensor
public import OAI.NumberTheory.BSD.Central.Deck.Plot

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10

variable {G : PhaseGroup} {B D : Deck G} {I : Type}
variable (z : B.Ext D) (s : D.Screen I)

namespace Ledger

abbrev Inn (a : I → B.A.N.Obj) (d : I → D.A.N.Obj) :=
  ∀ i, z.F.Link (B.A.nb (a i)) (D.A.nb (d i))

abbrev Out (d : I → D.A.N.Obj) (y : s.B.G.Obj) :=
  s.tr.G.Link (fun i => D.A.nG.obj (d i)) y

end Ledger

open Ledger

structure Ledger where
  Draw {a d y} : Mask B a → Inn z a d → Out s d y → s.B.Form y → Prop
  Cert {a d y f} : Mask B a → Inn z a d → Out s d y → s.Rep f y → Prop

variable {z s}

structure Ledger.Good (L : Ledger z s) : Prop where
  exists_draw {a d y} {K : Mask B a} (g : Inn z a d) (h : Out s d y) :
    K.Light s.u → ∃ F, L.Draw K g h F ∧ F.bundle.Neutral
  unique {a d y} {K : Mask B a} {g : Inn z a d} {h : Out s d y} {F F'} :
    L.Draw K g h F → L.Draw K g h F' → F = F'

  exists_cert {a d y f} {K : Mask B a} (g : Inn z a d) (h : Out s d y) :
    K.Light s.u → K.Pure f → ∃ (r : s.Rep f y), ∃ b, L.Cert K g h r ∧ r.Valid b
  cert_blank {a d} {X : s.B.Bundle} (f) (g : Inn z a d)
      (l : s.tr.Link (fun i => D.A.nb (d i)) X) :
    L.Cert (Mask.blank B a) g l.fiber (s.plain f l (fun _ => D.A.nb_neutral _))

  draw {a d y f} {K : Mask B a} {g : Inn z a d} {h : Out s d y} {r : s.Rep f y} :
    L.Cert K g h r → ∀ w : f.Zs I G, L.Draw (K.tr w.vv) g h (r.form w)

  pressure {a d y} {K : Mask B a} {g : Inn z a d} {h : Out s d y} {F}
      (_ : L.Draw K g h F)
      {T : Type 1} (t : ℝ) (p : Penalty T) (c : T → ∀ i, (a i).Cut) (U : T → y.Cut)
      (_ : ∀ x, h.relCut (fun i => (g i).fiber.cut (B.A.nG.cut (c x i))) (U x)) :
    Tendsto (fun ij : (_ : I) × ℕ => (K ij.1 ij.2).W t (p.push fun x => c x ij.1))
      (plusJ s.u) (𝓝 (F.bundle.D.pressure t (p.push U)))

  upper {a d y} {K : Mask B a} {g : Inn z a d} {h : Out s d y} {F}
      (_ : L.Draw K g h F) (_ : K.Pure .ver)
      {V : ∀ i, (B.A.nb (a i)).Cut} {U : y.Cut} {p : ℝ}
      (_ : ∀ i, (B.A.nb (a i)).Good (V i)) (_ : ∀ i, V i ≤ (K i 0).cut)
      (_ : h.relCut (fun i => (g i).fiber.cut (V i)) U)
      (_ : Tendsto (fun i => (K i 0).d (V i)) s.u (𝓝 p)) :
    F.bundle.Good U ∧ p ≤ F.bundle.price U

  witness {a d y f} {K : Mask B a} {g : Inn z a d} {h : Out s d y} {r : s.Rep f y} {b}
      (_ : L.Cert K g h r) (_ : r.Valid b) (_ : K.Good)
      {c : ∀ i, (a i).Cut} {U : y.Cut} (_ : (r.bundle 1).Good U)
      (_ : h.relCut (fun i => (g i).fiber.cut (B.A.nG.cut (c i))) U)
      (_ : K.Up s.u f c ((r.bundle 1).price U)) :
    r.Witness U

  draw_tens {a d y a' d' y'} {K : Mask B a} {g : Inn z a d} {h : Out s d y}
      {K' : Mask B a'} {g' : Inn z a' d'} {h' : Out s d' y'} {F F'}
      (_ : L.Draw K g h F) (_ : L.Draw K' g' h' F') :
    L.Draw (K.tens K') (d := fun i => d i ⊗ₒ d' i)
      (fun i => (g i).tens (g' i)) (h.tens h') (F.tens F')

  draw_copies {a d y} {K : Mask B a} {g : Inn z a d} {h : Out s d y} {F}
      (_ : L.Draw K g h F) (κ : Type) [Finite κ] :
    L.Draw (K.copies κ) (d := fun i => D.A.N.pi (fun _ : κ => d i))
      (fun i => .pi (fun _ : κ => g i)) (.pi (fun _ : κ => h))
      (.pi (fun _ : κ => F))

  draw_via {a d y a' d' y'} {K : Mask B a} {g : Inn z a d} {h : Out s d y}
      {g' : Inn z a' d'} {h' : Out s d' y'} {F}
      (_ : L.Draw K g h F) {e : ∀ i, a i ≅ₒ a' i} {v : ∀ i, d i ≅ₒ d' i} {w : y ≅ₒ y'}
      (_ : ∀ i, (g i).fiber.relHom (g' i).fiber
        (B.A.nG.map (e i).hom) (D.A.nG.map (v i).hom))
      (_ : h.relHom h' (fun i => D.A.nG.map (v i).hom) w.hom) :
    L.Draw (K.via e) g' h' (F.transport w)

  cert_tens {a d y a' d' y' f} {K : Mask B a} {g : Inn z a d} {h : Out s d y}
      {K' : Mask B a'} {g' : Inn z a' d'} {h' : Out s d' y'} {r : s.Rep f y} {r' : s.Rep f y'}
      (_ : L.Cert K g h r) (_ : L.Cert K' g' h' r') (_ : K.Good) (_ : K'.Good) :
    L.Cert (K.tens K') (d := fun i => d i ⊗ₒ d' i)
      (fun i => (g i).tens (g' i)) (h.tens h') (r.tens r')

  cert_copies {a d y f} {K : Mask B a} {g : Inn z a d} {h : Out s d y} {r : s.Rep f y}
      (_ : L.Cert K g h r) (_ : K.Good) (κ : Type) [Finite κ] :
    L.Cert (K.copies κ) (d := fun i => D.A.N.pi (fun _ : κ => d i))
      (fun i => .pi (fun _ : κ => g i)) (.pi (fun _ : κ => h))
      (.pi (fun _ : κ => r))

class LedgerSpec : Prop where
  exists_ledger {G : PhaseGroup} {A D : Deck G} {I : Type}
      (p : A.Plot D) (s : D.Screen I) (_ : s.rate = BareRate.base s.u) :
    ∃ L : Ledger p.z s, L.Good

end OAI.NumberTheory.BSD.C10
