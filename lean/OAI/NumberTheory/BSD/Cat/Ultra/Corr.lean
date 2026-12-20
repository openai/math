module

public import OAI.NumberTheory.BSD.Cat.Cyl.Corr
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Transport of correspondences

As for cuts, this is for exact `Transport`, no limit assumptions required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open Obj
open scoped Corr

variable {I : Type*} {C : I → Stage} {D : Stage} {P : Transport C D} [P.Exact]
variable {X Y Z : ∀ i, (C i).Obj} {x y z : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

/-- Transport a correspondence, as a cut in the product. -/
def corr (R : ∀ i, Corr (X i) (Y i)) : Corr x y :=
  Corr.ofCut ((l.prod m).cut (fun i => (R i).cut))

def relCorr (R : ∀ i, Corr (X i) (Y i)) (r : Corr x y) : Prop :=
  l.corr m R = r

theorem rel_corr (R : ∀ i, Corr (X i) (Y i)) : l.relCorr m R (l.corr m R) := rfl

@[xfer] theorem rel_diag :
    l.relCorr l (fun i => Corr.diag (X i)) (Corr.diag x) :=
  l.rel_id.graph

@[xfer] theorem rel_top_corr :
    l.relCorr m (fun _ => ⊤) ⊤ := (l.prod m).rel_top

@[xfer] theorem rel_bot_corr :
    l.relCorr m (fun _ => ⊥) ⊥ := (l.prod m).rel_bot

@[xfer] theorem rel_zero_corr :
    l.relCorr m (fun _ => 0) 0 := (l.rel_zero m).graph

variable {l m n}

@[xfer] theorem relHom.corr {f : ∀ i, X i ⟶ₒ Y i} {g}
    (h : l.relHom m f g) :
    l.relCorr m (fun i => (f i).corr) g.corr :=
  h.graph

@[xfer] theorem relCut.ofCut
    {U : ∀ i, (X i ×ₒ Y i).Cut} {u}
    (h : (l.prod m).relCut U u) :
    l.relCorr m (fun i => Corr.ofCut (U i)) (Corr.ofCut u) :=
  h

/-- Existential projection, here packaged to match definitions directly made
with `IsCut.ex`, e.g. composition of correspondences. -/
private def existsCut (u : (x ×ₒ y).Cut) : x.Cut :=
  (IsCut.ex (P := fun a b => (a, b) ∈ u) u.isCut).cut

private theorem existsCut_eq (u : (x ×ₒ y).Cut) :
    existsCut u = (x.fst y).map u := by
  ext a
  rw [Hom.mem_map]
  change (∃ b, (a, b) ∈ u) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨(a, b), hb, rfl⟩
  · rintro ⟨⟨a, b⟩, hb, rfl⟩
    exact ⟨b, hb⟩

private theorem rel_existsCut
    {U : ∀ i, (X i ×ₒ Y i).Cut} {u} (h : (l.prod m).relCut U u) :
    l.relCut (fun i => existsCut (U i)) (existsCut u) := by
  simp only [existsCut_eq]
  exact (l.rel_fst m).map h

namespace relCorr
variable {R T : ∀ i, Corr (X i) (Y i)} {r t : Corr x y}
variable (h : l.relCorr m R r)

include h

theorem eq : l.corr m R = r := h

theorem unique (g : l.relCorr m R t) : r = t := h.eq.symm.trans g

theorem congr (e : ∀ i, R i = T i) : l.relCorr m T r := funext e ▸ h

theorem congr_eq (k : l.relCorr m T t) (e : ∀ i, R i = T i) : r = t :=
  (h.congr e).unique k

@[xfer] theorem cut : (l.prod m).relCut (fun i => (R i).cut) r.cut := h

theorem le (k : l.relCorr m T t) (e : ∀ i, R i ≤ T i) : r ≤ t := h.cut.le k.cut e

@[xfer] theorem sup (k : l.relCorr m T t) :
    l.relCorr m (fun i => R i ⊔ T i) (r ⊔ t) :=
  h.cut.sup k.cut

@[xfer] theorem inf (k : l.relCorr m T t) :
    l.relCorr m (fun i => R i ⊓ T i) (r ⊓ t) :=
  h.cut.inf k.cut

@[xfer] theorem rev :
    m.relCorr l (fun i => (R i).rev) r.rev :=
  ((m.rel_snd l).prod (m.rel_fst l)).comap h.cut

@[xfer] theorem neg :
    l.relCorr m (fun i => -R i) (-r) :=
  ((l.rel_fst m).prod (l.rel_snd m).neg).comap h.cut

@[xfer] theorem map {U : ∀ i, (X i).Cut} {u} (hu : l.relCut U u) :
    m.relCut (fun i => (R i).map (U i)) (r.map u) :=
  (l.rel_snd m).map (h.cut.inf ((l.rel_fst m).comap hu))

@[xfer] theorem comap {V : ∀ i, (Y i).Cut} {v} (hv : m.relCut V v) :
    l.relCut (fun i => (R i).comap (V i)) (r.comap v) :=
  h.rev.map hv

@[xfer] theorem range : m.relCut (fun i => (R i).range) r.range := h.map l.rel_top
@[xfer] theorem indet : m.relCut (fun i => (R i).indet) r.indet := h.map l.rel_bot
@[xfer] theorem dom : l.relCut (fun i => (R i).dom) r.dom := h.comap m.rel_top
@[xfer] theorem ker : l.relCut (fun i => (R i).ker) r.ker := h.comap m.rel_bot

@[xfer] theorem trans {S : ∀ i, Corr (Y i) (Z i)} {s}
    (k : m.relCorr n S s) :
    l.relCorr n (fun i => R i ;;ₒ S i) (r ;;ₒ s) :=
  let f := (l.prod n).rel_fst m
  let b := (l.prod n).rel_snd m
  let a := (l.rel_fst n).comp f
  let c := (l.rel_snd n).comp f
  without_expected_type (rel_existsCut (((a.prod b).comap h.cut).inf ((b.prod c).comap k.cut))).ofCut

@[xfer] theorem add (k : l.relCorr m T t) :
    l.relCorr m (fun i => R i + T i) (r + t) :=
  let f := (l.prod m).rel_fst m
  let b := (l.prod m).rel_snd m
  let a := (l.rel_fst m).comp f
  let c := (l.rel_snd m).comp f
  without_expected_type
    (rel_existsCut (((a.prod b).comap h.cut).inf ((a.prod (c.sub b)).comap k.cut))).ofCut

@[xfer] theorem sub (k : l.relCorr m T t) :
    l.relCorr m (fun i => R i - T i) (r - t) :=
  h.add k.neg

variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]

@[xfer] theorem tensRight (n : P.Link Z z) :
    (l.tens n).relCorr (m.tens n) (fun i => (R i).tensRight (Z i)) (r.tensRight z) :=
  let hu := (((l.prod m).rel_incl h.cut).tens n.rel_id).range
  let f := (l.tens n).rel_id.comp ((l.rel_fst m).tens n.rel_id)
  let g := (m.tens n).rel_id.comp ((l.rel_snd m).tens n.rel_id)
  without_expected_type ((f.prod g).map hu).ofCut

@[xfer] theorem tensLeft (n : P.Link Z z) :
    (n.tens l).relCorr (n.tens m) (fun i => (R i).tensLeft (Z i)) (r.tensLeft z) :=
  let hu := (n.rel_id.tens ((l.prod m).rel_incl h.cut)).range
  let f := (n.tens l).rel_id.comp (n.rel_id.tens (l.rel_fst m))
  let g := (n.tens m).rel_id.comp (n.rel_id.tens (l.rel_snd m))
  without_expected_type ((f.prod g).map hu).ofCut

end relCorr
end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
