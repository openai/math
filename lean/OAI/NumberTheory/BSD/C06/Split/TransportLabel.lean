module

public import OAI.NumberTheory.BSD.C06.Split.TransportAction
public import OAI.NumberTheory.BSD.C06.Split.Wire
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import OAI.NumberTheory.BSD.Prob.Label.UltraJoint
import OAI.NumberTheory.BSD.Prob.Label.UltraStage

/-!
# Weak label limits through Transport

Wrappers for RelUltra; and applications to cocycles and splitting.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport
open BSD Filter TopologicalSpace

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Full] [D.Full] {T : Transport C D} [T.Exact]
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}
variable {l : T.Link X x} {m : T.Link Y y} {n : T.Link Z z}
variable {U : Ultrafilter ι} {s : ι → ℝ}

section
variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
variable [MeasurableSpace α] [MeasurableSpace β]
variable {u w : ∀ i, Label (X i).Cut α} {u' w' : Label x.Cut α}
variable {v : ∀ i, Label (X i).Cut β} {v' : Label x.Cut β}
variable {a : ∀ i, Label (Y i).Cut α} {a' : Label y.Cut α}

namespace Link

theorem relLabel.relUltra (h : l.relLabel u u') : Label.RelUltra l.cut u u' := h

theorem tight.isTight (h : l.tight u) : Label.Tight l.cut u := h

theorem relLabel.tight (h : l.relLabel u u') : l.tight u :=
  h.relUltra.tight

theorem tight_compact (l : T.Link X x) [CompactSpace α] (u : ∀ i, Label (X i).Cut α) :
    l.tight u :=
  Label.tight_compact l.cutTransfer u

section
variable [PolishSpace α] [BorelSpace α]

theorem tight.exists_relLabel (h : l.tight u) : ∃ u', l.relLabel u u' :=
  h.isTight.exists_relUltra l.cutTransfer

theorem tight.rel_label [Nonempty α] (h : l.tight u) : l.relLabel u (l.label u) :=
  h.isTight.ultra_spec l.cutTransfer

variable [CompactSpace α] (l u)

theorem exists_relLabel : ∃ u', l.relLabel u u' :=
  (l.tight_compact u).exists_relLabel

theorem rel_label [Nonempty α] : l.relLabel u (l.label u) :=
  (l.tight_compact u).rel_label

end

@[xfer] theorem rel_const_label [OpensMeasurableSpace α] (l : T.Link X x) (r : α) :
    l.relLabel (fun _ => Label.const r) (Label.const r) :=
  Label.relUltra_const l.cutTransfer r

namespace relLabel

@[xfer] theorem ev (h : l.relLabel u u') {r : Set α} (hr : u'.mass (frontier r) = 0) :
    l.relCut (fun i => (u i).ev r) (u'.ev r) :=
  h.relUltra.ev l.cut_mono hr

@[xfer] theorem cell [OpensMeasurableSpace α] (h : l.relLabel u u')
    {r : Set α} (hr : u'.mass (frontier r) = 0) :
    l.relCell (fun i => (u i).cell r) (u'.cell r) :=
  h.relUltra.cell l.cutTransfer hr

@[xfer] theorem map [OpensMeasurableSpace α] [BorelSpace β] (h : l.relLabel u u')
    {f : α → β} (hf : Continuous f) :
    l.relLabel (fun i => (u i).map f) (u'.map f) :=
  h.relUltra.map hf

variable [BorelSpace α] [BorelSpace β]
section
variable [PseudoMetrizableSpace α] [PseudoMetrizableSpace β]

theorem eq [Nonempty α] (h : l.relLabel u u') : l.label u = u' :=
  (h.relUltra.eq_ultra l.cut_mono).symm

theorem unique (h : l.relLabel u u') (k : l.relLabel u w') : u' = w' :=
  h.relUltra.unique l.cut_mono k

theorem congr_eq (h : l.relLabel u u') (k : l.relLabel w w')
    (e : ∀ i, u i = w i) : u' = w' :=
  (h.congr e).unique k

theorem preserves (h : l.relLabel u u') {S : ∀ i, (X i).Cut} {S' : x.Cut}
    (k : l.relCut S S') (hp : ∀ i, (u i).Preserves (S i)) :
    u'.Preserves S' :=
  k.eq ▸ h.relUltra.preserves l.cutTransfer hp

theorem intertwines (h : l.relLabel u u') {f : ∀ i, X i ⟶ₒ Y i} {f' : x ⟶ₒ y}
    (hf : l.relHom m f f') (k : m.relLabel a a')
    (hp : ∀ i, (u i).Intertwines (f i) (a i)) :
    u'.Intertwines f' a' :=
  h.relUltra.intertwines k l.cutTransfer m.cutTransfer
    (fun S => (hf.map (l.rel_cut S)).eq.ge) hp

theorem comm (h : l.relLabel u u') (k : l.relLabel v v')
    (hp : ∀ i, (u i).Comm (v i)) :
    u'.Comm v' :=
  h.relUltra.comm k l.cutTransfer hp

end
variable [PolishSpace α] [PolishSpace β]

@[xfer] theorem pair (h : l.relLabel u u') (k : l.relLabel v v')
    (hp : ∀ i, (u i).Comm (v i)) :
    l.relLabel (fun i => (u i).pair (v i)) (u'.pair v') :=
  h.relUltra.pair k l.cutTransfer hp

@[xfer] theorem joint {κ : Type*} [Countable κ] {A : κ → Type*}
    [∀ j, TopologicalSpace (A j)] [∀ j, MeasurableSpace (A j)]
    [∀ j, BorelSpace (A j)] [∀ j, PolishSpace (A j)]
    {q : ∀ i j, Label (X i).Cut (A j)} {q' : ∀ j, Label x.Cut (A j)}
    (h : ∀ j, l.relLabel (fun i => q i j) (q' j)) (hp : ∀ i, Label.Compatible (q i)) :
    l.relLabel (fun i => Label.joint (q i)) (Label.joint q') :=
  Label.relUltra_joint l.cutTransfer hp h

end relLabel
end Link

namespace Limit
variable (hl : T.Limit U s)
include hl

theorem cutAlong (l : T.Link X x) : CutAlong (U : Filter ι) l.cut :=
  (l.cutLimit hl).along

theorem rel_const_label [OpensMeasurableSpace α] (l : T.Link X x)
    {r : ι → α} {r' : α} (hr : Tendsto r U (nhds r')) :
    l.relLabel (fun i => Label.const (r i)) (Label.const r') :=
  Label.relUltra_const_of_tendsto (hl.cutAlong l) hr

variable [BorelSpace α] [BorelSpace β]
section
variable [PseudoMetrizableSpace α] [PseudoMetrizableSpace β]

theorem label_eq (h : l.relLabel u u') (k : l.relLabel w w')
    (e : ∀ᶠ i in U, u i = w i) : u' = w' :=
  (hl.label_congr h e).unique k

theorem label_preserves (h : l.relLabel u u') {S : ∀ i, (X i).Cut} {S' : x.Cut}
    (k : l.relCut S S') (hp : ∀ᶠ i in U, (u i).Preserves (S i)) :
    u'.Preserves S' :=
  k.eq ▸ h.relUltra.preserves₀ (hl.cutAlong l) hp

theorem label_intertwines (h : l.relLabel u u') {f : ∀ i, X i ⟶ₒ Y i} {f' : x ⟶ₒ y}
    (hf : l.relHom m f f') (k : m.relLabel a a')
    (hp : ∀ᶠ i in U, (u i).Intertwines (f i) (a i)) :
    u'.Intertwines f' a' :=
  h.relUltra.intertwines₀ k l.cutTransfer (hl.cutAlong m)
    (fun S => (hf.map (l.rel_cut S)).eq.ge) hp

theorem label_comm (h : l.relLabel u u') (k : l.relLabel v v')
    (hp : ∀ᶠ i in U, (u i).Comm (v i)) :
    u'.Comm v' :=
  h.relUltra.comm₀ k (hl.cutAlong l) hp

end
variable [PolishSpace α] [PolishSpace β]

theorem label_pair (h : l.relLabel u u') (k : l.relLabel v v')
    (hp : ∀ᶠ i in U, (u i).Comm (v i)) :
    l.relLabel (fun i => (u i).pair (v i)) (u'.pair v') :=
  h.relUltra.pair₀ k (hl.cutAlong l) hp

theorem label_joint {κ : Type*} [Countable κ] {A : κ → Type*}
    [∀ j, TopologicalSpace (A j)] [∀ j, MeasurableSpace (A j)]
    [∀ j, BorelSpace (A j)] [∀ j, PolishSpace (A j)]
    {q : ∀ i j, Label (X i).Cut (A j)} {q' : ∀ j, Label x.Cut (A j)}
    (h : ∀ j, l.relLabel (fun i => q i j) (q' j)) (hp : ∀ᶠ i in U, Label.Compatible (q i)) :
    l.relLabel (fun i => Label.joint (q i)) (Label.joint q') :=
  Label.relUltra_joint₀ (hl.cutAlong l) hp h

end Limit

namespace Link.relLabel
variable [∀ i, (C i).Tensor] [D.Tensor]
variable [∀ i, (C i).TensorVol] [D.TensorVol] [T.Monoidal]

@[xfer] theorem edge12 {q : ∀ i, Label (X i ⊗ₒ Y i).Cut α} {p : Label (x ⊗ₒ y).Cut α}
    (h : (l.tens m).relLabel q p) (n : T.Link Z z) :
    ((l.tens m).tens n).relLabel (fun i => (q i).edge12 (Z i)) (p.edge12 z) :=
  h.left n

@[xfer] theorem edge23 {q : ∀ i, Label (Y i ⊗ₒ Z i).Cut α} {p : Label (y ⊗ₒ z).Cut α}
    (h : (m.tens n).relLabel q p) (l : T.Link X x) :
    ((l.tens m).tens n).relLabel (fun i => (q i).edge23 (X i)) (p.edge23 x) :=
  (h.right l).iso (l.rel_assoc m n).symm

@[xfer] theorem edge13 {q : ∀ i, Label (X i ⊗ₒ Z i).Cut α} {p : Label (x ⊗ₒ z).Cut α}
    (h : (l.tens n).relLabel q p) (m : T.Link Y y) :
    ((l.tens m).tens n).relLabel (fun i => (q i).edge13 (Y i)) (p.edge13 y) :=
  (h.edge23 m).iso ((m.rel_braid l).tens n.rel_refl)

end Link.relLabel
end

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
variable [BorelSpace K] [PolishSpace K] [Group K] [IsTopologicalGroup K]

section
variable {u v w : ∀ i, Label (X i).Cut K} {u' v' w' : Label x.Cut K}

theorem Link.relLabel.mulRel (hu : l.relLabel u u') (hv : l.relLabel v v') (hw : l.relLabel w w')
    (h : ∀ i, Label.MulRel (u i) (v i) (w i)) : Label.MulRel u' v' w' where
  comm := hu.comm hv fun i => (h i).comm
  eq := hw.congr_eq ((hu.pair hv fun i => (h i).comm).map continuous_mul) fun i => (h i).eq

theorem Limit.mulRel (hl : T.Limit U s)
    (hu : l.relLabel u u') (hv : l.relLabel v v') (hw : l.relLabel w w')
    (h : ∀ᶠ i in U, Label.MulRel (u i) (v i) (w i)) : Label.MulRel u' v' w' where
  comm := hl.label_comm hu hv (h.mono fun _ h => h.comm)
  eq := hl.label_eq hw
    ((hl.label_pair hu hv (h.mono fun _ h => h.comm)).map continuous_mul)
    (h.mono fun _ h => h.eq)

end

variable [∀ i, (C i).Tensor] [D.Tensor]
variable [∀ i, (C i).TensorVol] [D.TensorVol] [T.Monoidal]
variable {u : ∀ i, Label (X i ⊗ₒ Y i).Cut K} {u' : Label (x ⊗ₒ y).Cut K}
variable {v : ∀ i, Label (Y i ⊗ₒ Z i).Cut K} {v' : Label (y ⊗ₒ z).Cut K}
variable {w : ∀ i, Label (X i ⊗ₒ Z i).Cut K} {w' : Label (x ⊗ₒ z).Cut K}
variable {a : ∀ i, Label (X i ⊗ₒ X i).Cut K} {a' : Label (x ⊗ₒ x).Cut K}

namespace Link.relLabel

theorem triangle (hu : (l.tens m).relLabel u u') (hv : (m.tens n).relLabel v v')
    (hw : (l.tens n).relLabel w w')
    (h : ∀ i, Label.Triangle (u i) (v i) (w i)) :
    Label.Triangle u' v' w' :=
  mulRel (hu.edge12 n) (hv.edge23 l) (hw.edge13 m) h

theorem isCocycle (ha : (l.tens l).relLabel a a') (h : ∀ i, (a i).IsCocycle) :
    a'.IsCocycle :=
  triangle ha ha ha h

@[xfer] theorem coboundary {r : ∀ i, Label (X i).Cut K} {r' : Label x.Cut K}
    (h : l.relLabel r r') :
    (l.tens l).relLabel (fun i => (r i).coboundary) r'.coboundary :=
  ((h.left l).pair (h.right l) fun i => Label.comm_left_right (r i) (r i)).map
    (continuous_fst.inv.mul continuous_snd)

theorem isSplit [CompactSpace K] (ha : (l.tens l).relLabel a a') (h : ∀ i, (a i).IsSplit) :
    a'.IsSplit := by
  choose r hr using h
  exact ⟨l.label r, (l.rel_label r).coboundary.congr_eq ha hr⟩

end Link.relLabel

namespace Limit
variable (hl : T.Limit U s)
include hl

theorem triangle (hu : (l.tens m).relLabel u u') (hv : (m.tens n).relLabel v v')
    (hw : (l.tens n).relLabel w w')
    (h : ∀ᶠ i in U, Label.Triangle (u i) (v i) (w i)) :
    Label.Triangle u' v' w' :=
  hl.mulRel (hu.edge12 n) (hv.edge23 l) (hw.edge13 m) h

theorem isCocycle (ha : (l.tens l).relLabel a a') (h : ∀ᶠ i in U, (a i).IsCocycle) :
    a'.IsCocycle :=
  hl.triangle ha ha ha h

theorem isSplit [CompactSpace K] (ha : (l.tens l).relLabel a a')
    (h : ∀ᶠ i in U, (a i).IsSplit) : a'.IsSplit := by
  have hex : ∀ i, ∃ r : Label (X i).Cut K, (a i).IsSplit → r.coboundary = a i := fun i => by
    by_cases hi : (a i).IsSplit
    · obtain ⟨r,hr⟩ := hi
      exact ⟨r, fun _ => hr⟩
    · exact ⟨.const 1, fun hi' => (hi hi').elim⟩
  choose r hr using hex
  exact ⟨l.label r, hl.label_eq (l.rel_label r).coboundary ha (h.mono hr)⟩

end Limit
end OAI.NumberTheory.ShaFiniteness.Stage.Transport

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open BSD TopologicalSpace

variable {ι : Type*} {C : ι → Stage} {A : Stage}
variable [∀ i, (C i).Full] [A.Full] {T : Transport C A} [T.Exact]
variable {X : ∀ i, (C i).Obj} {x : A.Obj} {t : T.Link X x}
variable {κ : Type*} {D : κ → Stage} {E : Stage}
variable [∀ j, (D j).Full] [E.Full] {B : Transport D E} [B.Exact]
variable {Y : ∀ j, (D j).Obj} {y : E.Obj} {b : B.Link Y y}
variable {R : AddFun A E} {r : R.Link x y}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)}
variable {σ : Square ρ L R T B} {l : ∀ j, (L j).Link (X (ρ j)) (Y j)}
variable [R.RExact] [R.Scaling] [∀ j, (L j).RExact] [∀ j, (L j).Scaling]
variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable [PseudoMetrizableSpace α] [BorelSpace α]
variable {u : ∀ i, Label (X i).Cut α} {u' : Label x.Cut α}
variable {v : ∀ j, Label (Y j).Cut α} {v' : Label y.Cut α}

theorem Compat.relLabel (h : σ.Compat l r t b)
    (ht : t.relLabel u u') (hl : ∀ j, (l j).relLabel (u (ρ j)) (v j)) :
    r.relLabel u' v' ↔ b.relLabel v v' :=
  ⟨h.bottom_relLabel ht hl, (h.bottom_relLabel ht hl (r.rel_label u')).unique⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
