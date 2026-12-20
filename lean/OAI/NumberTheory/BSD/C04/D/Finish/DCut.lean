module

public import OAI.NumberTheory.BSD.C14.DCut
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Exact transport on dual cuts

Analogues of the cut lemmas (exact transport and limit) in the dual lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

open Obj OrderDual

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable [P.Exact]
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj}
variable {l : P.Link X x} {m : P.Link Y y}
variable {U U' : ∀ i, (X i).DCut} {V : ∀ i, (Y i).DCut}
variable {a a' : x.DCut} {b : y.DCut}

namespace Link

section

variable (l)

/-- Transport a dual cut. -/
def dcut (U : ∀ i, (X i).DCut) : x.DCut :=
  toDual (l.cut fun i => ofDual (U i))

/-- Relation between families of dual cuts and dual cuts at limit. -/
def relDCut (U : ∀ i, (X i).DCut) (a : x.DCut) : Prop :=
  l.dcut U = a

theorem rel_dcut (U : ∀ i, (X i).DCut) : l.relDCut U (l.dcut U) := rfl

theorem relDCut_iff :
    l.relDCut U a ↔ l.relCut (fun i => ofDual (U i)) (ofDual a) := .rfl

@[xfer]
theorem rel_dbot : l.relDCut (fun _ => ⊥) ⊥ :=
  l.rel_top

@[xfer]
theorem rel_dtop : l.relDCut (fun _ => ⊤) ⊤ :=
  l.rel_bot

end

theorem relDCut.undual (h : l.relDCut U a) :
    l.relCut (fun i => ofDual (U i)) (ofDual a) := h

theorem relCut.dual {Z : ∀ i, (X i).Cut} {c : x.Cut} (h : l.relCut Z c) :
    l.relDCut (fun i => toDual (Z i)) (toDual c) := h

namespace relDCut

theorem eq (h : l.relDCut U a) : l.dcut U = a := h

theorem unique (h : l.relDCut U a) (k : l.relDCut U a') : a = a' :=
  h.eq.symm.trans k.eq

theorem congr (h : l.relDCut U a) (e : ∀ i, U i = U' i) : l.relDCut U' a :=
  funext e ▸ h

theorem congr_eq (h : l.relDCut U a) (k : l.relDCut U' a') (e : ∀ i, U i = U' i) : a = a' :=
  (h.congr e).unique k

@[xfer]
theorem inf (h : l.relDCut U a) (k : l.relDCut U' a') :
    l.relDCut (fun i => U i ⊓ U' i) (a ⊓ a') :=
  h.undual.sup k.undual

@[xfer]
theorem sup (h : l.relDCut U a) (k : l.relDCut U' a') :
    l.relDCut (fun i => U i ⊔ U' i) (a ⊔ a') :=
  h.undual.inf k.undual

theorem le (h : l.relDCut U a) (k : l.relDCut U' a') (hle : ∀ i, U i ≤ U' i) : a ≤ a' :=
  k.undual.le h.undual hle

end relDCut

variable {f : ∀ i, X i ⟶ₒ Y i} {g : x ⟶ₒ y}

@[xfer]
theorem relHom.dmap (h : l.relHom m f g) (k : m.relDCut V b) :
    l.relDCut (fun i => (f i).dmap (V i)) (g.dmap b) :=
  h.comap k.undual

@[xfer]
theorem relHom.dcomap (h : l.relHom m f g) (k : l.relDCut U a) :
    m.relDCut (fun i => (f i).dcomap (U i)) (g.dcomap a) :=
  h.map k.undual

@[xfer]
theorem relHom.dker (h : l.relHom m f g) :
    m.relDCut (fun i => (f i).dker) g.dker :=
  h.dcomap l.rel_dbot

@[xfer]
theorem relHom.drange (h : l.relHom m f g) :
    l.relDCut (fun i => (f i).drange) g.drange :=
  h.dmap m.rel_dtop

section Finite

variable {κ : Type*} {s : Finset κ}
variable {W : κ → ∀ i, (X i).DCut} {w : κ → x.DCut}

@[xfer]
theorem relDCut.finset_inf (h : ∀ j ∈ s, l.relDCut (W j) (w j)) :
    l.relDCut (fun i => s.inf fun j => W j i) (s.inf w) :=
  rel_finset_sup (fun j hj => (h j hj).undual)

@[xfer]
theorem relDCut.finset_sup (h : ∀ j ∈ s, l.relDCut (W j) (w j)) :
    l.relDCut (fun i => s.sup fun j => W j i) (s.sup w) :=
  rel_finset_inf (fun j hj => (h j hj).undual)

variable [Finite κ] [∀ i, (C i).Full] [D.Full]

theorem relDCut.iInf (h : ∀ j, l.relDCut (W j) (w j)) :
    l.relDCut (fun i => ⨅ j, W j i) (⨅ j, w j) := by
  let := Fintype.ofFinite κ
  simp_rw [← Finset.inf_univ_eq_iInf]
  exact relDCut.finset_inf (fun j _ => h j)

theorem relDCut.iSup (h : ∀ j, l.relDCut (W j) (w j)) :
    l.relDCut (fun i => ⨆ j, W j i) (⨆ j, w j) := by
  let := Fintype.ofFinite κ
  simp_rw [← Finset.sup_univ_eq_iSup]
  exact relDCut.finset_sup (fun j _ => h j)

end Finite

variable (l m)

theorem dcut_mono : Monotone l.dcut :=
  fun {_ _} h => (l.rel_dcut _).le (l.rel_dcut _) h

@[simp] theorem dcut_bot : l.dcut (fun _ => ⊥) = ⊥ :=
  l.rel_dbot

@[simp] theorem dcut_top : l.dcut (fun _ => ⊤) = ⊤ :=
  l.rel_dtop

variable (f U U' V)

theorem dcut_inf : l.dcut (fun i => U i ⊓ U' i) = l.dcut U ⊓ l.dcut U' :=
  (l.rel_dcut _).inf (l.rel_dcut _)

theorem dcut_sup : l.dcut (fun i => U i ⊔ U' i) = l.dcut U ⊔ l.dcut U' :=
  (l.rel_dcut _).sup (l.rel_dcut _)

theorem dcut_dmap : l.dcut (fun i => (f i).dmap (V i)) = (l.map m f).dmap (m.dcut V) :=
  (l.rel_map m f).dmap (m.rel_dcut _)

theorem dcut_dcomap : m.dcut (fun i => (f i).dcomap (U i)) = (l.map m f).dcomap (l.dcut U) :=
  (l.rel_map m f).dcomap (l.rel_dcut _)

theorem dcut_dker : m.dcut (fun i => (f i).dker) = (l.map m f).dker :=
  (l.rel_map m f).dker

theorem dcut_drange : l.dcut (fun i => (f i).drange) = (l.map m f).drange :=
  (l.rel_map m f).drange

end Link

/-! ### Limits -/

open HeckeWeil.AR Filter
open scoped Topology HeckeWeil.AR.DualLen

variable {u : Ultrafilter ι} {s : ι → ℝ}

namespace Limit

variable (h : P.Limit u s)
include h

theorem tendsto_dual_len (k : l.relDCut U a) :
    Tendsto (fun i => s i * len (U i)) u (𝓝 (len a)) := by
  simp_rw [DCut.len_def, mul_sub]
  exact (h.tendsto_vol l).sub (h.tendsto_len k.undual)

theorem tendsto_dual_gap (k : l.relDCut U a) (k' : l.relDCut U' a') :
    Tendsto (fun i => s i * gap (U i) (U' i)) u (𝓝 (gap a a')) := by
  simp_rw [DCut.gap_def]
  exact h.tendsto_gap k'.undual k.undual

theorem tendsto_dual_d1 (k : l.relDCut U a) (k' : l.relDCut U' a') :
    Tendsto (fun i => s i * d1 (U i) (U' i)) u (𝓝 (d1 a a')) := by
  simp_rw [d1, mul_add]
  exact (h.tendsto_dual_gap k k').add (h.tendsto_dual_gap k' k)

variable [D.Strict]

theorem dle_iff (k : l.relDCut U a) (k' : l.relDCut U' a') :
    a ≤ a' ↔ Tendsto (fun i => s i * gap (U i) (U' i)) u (𝓝 0) := by
  simp_rw [DCut.gap_def]
  exact h.le_iff k'.undual k.undual

theorem deq_iff (k : l.relDCut U a) (k' : l.relDCut U' a') :
    a = a' ↔ Tendsto (fun i => s i * d1 (U i) (U' i)) u (𝓝 0) := by
  rw [eq_comm]
  simp_rw [d1, DCut.gap_def]
  exact h.eq_iff k'.undual k.undual

theorem dle (k : l.relDCut U a) (k' : l.relDCut U' a')
    (e : ∀ᶠ i in (u : Filter ι), U i ≤ U' i) : a ≤ a' :=
  h.le k'.undual k.undual e

theorem deq (k : l.relDCut U a) (k' : l.relDCut U' a')
    (e : ∀ᶠ i in (u : Filter ι), U i = U' i) : a = a' :=
  h.eq k.undual k'.undual e

theorem dcongr (k : l.relDCut U a)
    (e : ∀ᶠ i in (u : Filter ι), U i = U' i) :
    l.relDCut U' a :=
  h.congr k.undual e

end Limit

theorem Limit.tendsto_dual_len_one (h : P.Limit u) (k : l.relDCut U a) :
    Tendsto (fun i => len (U i)) u (𝓝 (len a)) := by
  simpa only [Pi.one_apply, one_mul] using h.tendsto_dual_len k

theorem Ultra.dcut_lift (h : P.Ultra u s) (l : P.Link X x) (a : x.DCut) :
    ∃ U, l.relDCut U a :=
  h.cut_lift l (ofDual a)

theorem Ultra.dcut_surj (h : P.Ultra u s) (l : P.Link X x) :
    Function.Surjective l.dcut :=
  h.dcut_lift l

/-- Dual cut lattices as a rank limit. -/
def Link.drLim [D.Strict] (l : P.Link X x) (h : P.Ultra u s) :
    BSD.RLim u s (fun i => (X i).DCut) x.DCut where
  lim := l.dcut
  surj := h.dcut_surj l
  lim_inf := l.dcut_inf
  lim_sup := l.dcut_sup
  tendsto_len U := h.tendsto_dual_len (l.rel_dcut U)
  nonneg := .of_forall fun i => (h.scale_pos i).le

end OAI.NumberTheory.ShaFiniteness.Stage.Transport
