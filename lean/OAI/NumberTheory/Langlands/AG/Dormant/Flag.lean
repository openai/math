module

public import OAI.NumberTheory.Langlands.AG.Dormant.Pane
import OAI.NumberTheory.Langlands.AG.Dormant.Exact

/-!
# Flags with a price

A flag may be a tree of exact sequences; leaves are intervals, zero included.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

namespace Room

def Full (X : Room k) := Set.univ ⊆ X.cap

def Thin (X : Room k) (s : Set X.space.Pt) := ∃ d, X.Haze d ∧ s ⊆ d

variable {X Y : Room k}

lemma Full.pull (u : Arrow Y X) (h : X.Full) : Y.Full := fun _ _ => u.cap (h trivial)

lemma Thin.pull (u : Arrow Y X) {s} (h : X.Thin s) : Y.Thin (ptMap u.f ⁻¹' s) :=
  let ⟨_,a,b⟩ := h; ⟨_,u.haze a,Set.preimage_mono b⟩

lemma Thin.mono {s t} (h : X.Thin s) (a : t ⊆ s) : X.Thin t :=
  let ⟨_,b,c⟩ := h; ⟨_,b,a.trans c⟩

end Room

structure Cut (X : Pane k) (s : EStamp X.gd) : Prop where
  seen : Seen X s.L
  sub : s.supp ⊆ X.cap
  thin : X.Thin s.supp

inductive Band (X : Pane k) (M : EQC X.gd) : X.V → Prop
  | van (h : Van M) : Band X M 0
  | line {L} (full : X.Full) (a : Seen X L) (e : M ≅ L.sheaf) :
      Band X M (X.price L)
  | slice {s L} (c : Cut X s) (a : Seen X L) (h : Slice M L s) :
      Band X M (X.price L - X.price (L.mul s.L))

inductive Flag (X : Pane k) : EQC X.gd → X.V → Prop
  | band {M v} (h : Band X M v) : Flag X M v
  | pair {L M N : EQC X.gd} {f : L ⟶ M} {g : M ⟶ N} (e : Short f g)
      {a b} (l : Flag X L a) (r : Flag X N b) :
      Flag X M (a+b)

variable {X Y : Pane k} {M : EQC X.gd} {v : X.V}

lemma Cut.pull (u : Rise X Y) {s} (c : Cut X s) : Cut Y (s.pull u.gd) := by
  refine ⟨u.seen c.seen, ?_, ?_⟩ <;> rw [EStamp.pull_supp]
  · exact (Set.preimage_mono c.sub).trans u.cap
  · exact c.thin.pull _

lemma Band.pull (u : Rise X Y) (h : Band X M v) :
    Band Y (u.pull.obj M) (u.push v) := by
  cases h with
  | van z => rw [map_zero]; exact .van (z.pull _)
  | line full a e =>
    rw [u.pay a]
    exact .line (full.pull u.toArrow) (u.seen a) (u.pull.mapIso e)
  | slice c a b =>
    rw [map_sub,u.pay a,u.pay (a.mul c.seen)]
    exact .slice (c.pull u) (u.seen a) (b.pull _)

def Flies (X : Pane k) (M : EQC X.gd) : Prop := ∃ v, Flag X M v


variable {N : EQC X.gd}

lemma Band.transport (h : Band X M v) (e : M ≅ N) : Band X N v := by
  cases h with
  | van z => exact .van (z.transport e)
  | line a b g => exact .line a b (e.symm ≪≫ g)
  | slice c a b => exact .slice c a (b.transport e)

lemma Flag.transport (h : Flag X M v) (e : M ≅ N) : Flag X N v := by
  cases h with
  | band b => exact .band (b.transport e)
  | pair g l r => exact .pair (g.transport e) l r

lemma Flies.transport (h : Flies X M) (e : M ≅ N) : Flies X N :=
  let ⟨_,b⟩ := h; ⟨_,b.transport e⟩

lemma Flies.van (h : Van M) : Flies X M := ⟨_,.band (.van h)⟩

lemma Flies.pair {L : EQC X.gd} {f : L ⟶ M} {g : M ⟶ N} (e : Short f g)
    (l : Flies X L) (r : Flies X N) : Flies X M :=
  let ⟨_,l⟩ := l; let ⟨_,r⟩ := r; ⟨_,.pair e l r⟩

variable [CladAPI k]

lemma Band.clad (h : Band X M v) : Clad X.toRoom M := by
  cases h with
  | van z => exact X.tailor.van z
  | line f _ e => exact X.tailor.iso e.symm (X.tailor.line f _)
  | slice c _ b =>
    obtain ⟨_,p,q⟩ := c.thin
    exact X.tailor.slice c.sub p q b

lemma Flag.clad (h : Flag X M v) : Clad X.toRoom M := by
  induction h with
  | band b => exact b.clad
  | pair e _ _ l r => exact X.tailor.extension e l r

lemma Flag.pull (u : Rise X Y) (h : Flag X M v) :
    Flag Y (u.pull.obj M) (u.push v) := by
  induction h with
  | band b => exact .band (b.pull u)
  | pair e _ b l r =>
    rw [map_add]
    exact .pair (e.pull u.toArrow b.clad) l r

lemma Flies.clad (h : Flies X M) : Clad X.toRoom M :=
  let ⟨_,b⟩ := h; b.clad

lemma Flies.pull (u : Rise X Y) (h : Flies X M) : Flies Y (u.pull.obj M) :=
  let ⟨_,b⟩ := h; ⟨_,b.pull u⟩

end OAI.NumberTheory.Langlands.AG.Dormant
