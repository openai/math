module
public import OAI.NumberTheory.BSD.C10.Twins.Display
public import OAI.NumberTheory.BSD.C10.Twins.Darkroom
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Darkroom to display

The whole-link laws on easels take care of the block/column
reassociations; this file uses the unpadded case only.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Darkroom

open ShaFiniteness Stage C11
open scoped ShaFiniteness.Stage.Transport.External

variable {G : PhaseGroup} {A D : Deck G} {ι : Type} {L : Stage} [L.Tensor]
variable {s : D.Shop ι} {forget : ι → Ind}
variable {T : Transport (fun _ : Ind => A.A.N) L} [T.Exact] [T.Monoidal]
variable {P : Carrier L s.M}
variable {S : Darkroom A s forget T P}
variable {I J : Idx} {f : Facet}

section
variable {E F : T.External}
variable {e : Easel false s (P.base I E)} {e' : Easel false s (P.base J F)}
variable {c : I → Pick G ι} {d : J → Pick G ι}
variable {V : s.B.Form e.y} {V' : s.B.Form e'.y}
variable {x : QCol I} {x' : QCol J}
variable {r : s.toScreen.Rep f e.y} {r' : s.toScreen.Rep f e'.y}

theorem Read.sheet (h : S.Read c E e.allRaw V) (κ : Type) [Finite κ] :
    S.Read c (T.pi (fun _ : κ => E)) (e.sheet (P.columns I E.lim κ)).allRaw (V.copies κ) := by
  rw [Easel.allRaw_sheet_false]
  exact h.copies κ

theorem Read.blockEasel (h : S.Read c E e.allRaw V) (h' : S.Read d F e'.allRaw V') :
    S.Read (I := I.sum J) (Sum.elim c d) (E ⊗ₓ F)
      (P.blockEasel e e').allRaw (V.tens V') := by
  unfold Carrier.blockEasel
  rw [Easel.allRaw_pre, Easel.allRaw_tens_false]
  exact h.block h'

theorem Pass.sheet (h : S.Pass x E e.allRaw r) (κ : Type) [Finite κ] :
    S.Pass x (T.pi (fun _ : κ => E)) (e.sheet (P.columns I E.lim κ)).allRaw
      (.pi (fun _ : κ => r)) := by
  rw [Easel.allRaw_sheet_false]
  exact h.copies κ

theorem Pass.blockEasel (h : S.Pass x E e.allRaw r) (h' : S.Pass x' F e'.allRaw r') :
    S.Pass (I := I.sum J) (Matrix.fromRows x x') (E ⊗ₓ F)
      (P.blockEasel e e').allRaw (r.tens r') := by
  unfold Carrier.blockEasel
  rw [Easel.allRaw_pre, Easel.allRaw_tens_false]
  exact h.block h'

namespace Projects
variable {π : P.Profile} (p : S.Projects π) [Nonempty I]
include p

theorem shows (h : S.Read c E e.allRaw V) :
    π.ShowsColumns e (probes c s.u) V :=
  fun κ _ => p.horizontal (h.sheet κ)

theorem lit (h : S.Pass x E e.allRaw r) :
    π.LitColumns e r :=
  fun κ _ => p.witness (h.sheet κ)

theorem claims {H : s.B.Form e.y}
    (h : S.Read (plains .hor x) E e.allRaw H)
    (v : S.Read (plains .ver x) E e.allRaw V) :
    Sketch (π.D I E.lim).reg e.image e.gen.defect H.D V.D :=
  p.sketch (j := e.viaRaw) (k := e.gen) h v

end Projects
end

variable (S)

/-- Choose diagrams. -/
def twin (I : Idx) (E : L.Obj) : Twin false s I (P.cube I E) where
  toEasel := .bare _ _
  pic f x := (S.passes x (S.extOf E) f (Easel.bare _ _).allRaw).choose

theorem pic (I : Idx) (E : L.Obj) (f : Facet) (x : QCol I) :
    S.Pass x (S.extOf E) (S.twin I E).allRaw ((S.twin I E).pic f x) :=
  (S.passes x (S.extOf E) f _).choose_spec

theorem twin_pass (I : Idx) (E : L.Obj) (f : Facet) (x : Option (QCol I)) :
    S.Pass (x.getD 0) (S.extOf E) (S.twin I E).allRaw ((S.twin I E).rep f x) := by
  cases x with
  | some x => exact S.pic I E f x
  | none =>
    have h : (S.twin I E).allRaw = s.look.root _ :=
      (s.view.root_comp s.old _).symm
    rw [h]
    exact S.pass_blank I (S.extOf E) f

theorem probe_plot (u : Ultrafilter ι) (x : Option (QCol I)) (z : f.Zs ι G) :
    probes (fun k => (plains f (x.getD 0) k).tr z.vv) u = Twin.probe u x z := by
  rw [probes_tr, probes_plains]
  rfl

variable {S} {π : P.Profile}

def Projects.display (p : S.Projects π) : π.Display where
  t I _ E := S.twin I E
  valid I _ E f x := (S.twin_pass I E f x).valid
  witness I _ E f x := p.witness (S.twin_pass I E f x)
  lit I _ E f x := p.lit (S.twin_pass I E f x)
  lit₂ I J _ _ E F f x x' :=
    p.lit ((S.twin_pass I E f x).blockEasel (S.twin_pass J F f x'))
  shows I _ E f x z := by
    rw [← probe_plot]
    exact p.shows ((S.twin_pass I E f x).rotate z)
  shows₂ I J _ _ E F f x z f' x' z' := by
    rw [← probe_plot, ← probe_plot, ← probes_sum]
    exact p.shows (((S.twin_pass I E f x).rotate z).blockEasel ((S.twin_pass J F f' x').rotate z'))
  claims I _ E κ _ x :=
    p.claims ((S.pic I E .hor x).read.sheet κ) ((S.pic I E .ver x).read.sheet κ)

end OAI.NumberTheory.BSD.C10.Darkroom
