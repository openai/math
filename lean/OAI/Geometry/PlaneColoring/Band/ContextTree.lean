module

public import OAI.Geometry.PlaneColoring.Book.View

/-!
# Contexts and preferred frames

A static binary subdivision per signature type. Each context is assigned a
preorder number; epoch is a level (or any coarsening) to identify a
frontier. A stabilization group is attached to each context, shrinking on
descent.

`PreferredFrames` chooses a terminal context and frame at each node. This allows
fitting all ancestor contexts, in the terminal frame and any frame in
the orbit of its stabilization group.

`Tree.Good` is the needed dictionary invariant. Construction of trees and
preferences, including the splitting rule itself, is separate.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes SIMD

abbrev Ctx := BitVec 24
abbrev Epoch := BitVec 24
abbrev Mark := BitVec 24

namespace Tree

structure Entry where
  ty : Ty
  grp : BitVec 10
  tin : Ctx
  last : Ctx
  first : Ctx
  parent : Ctx
  birth : Epoch
  split : Epoch
  active : Bool
  twice : Bool
  mask : BitVec 24
  keep : Mark
deriving Inhabited, Codec

end Tree

structure Tree where
  size : Ctx
  info : Table Tree.Entry
  groups : Table Bool
  roots : Table Ctx
  masks : Table Bool

namespace Tree
variable (d : Tree)

def get (i : Ctx) : Entry := d.info.row i.toNat

def valid (i : Ctx) : Bool := i.ult d.size
def ty (i : Ctx) : Ty := (d.get i).ty
def K (i : Ctx) (g : GI) : Bool := d.groups.row ((d.get i).grp ++ g).toNat

def root (t : Ty) : Ctx := d.roots.row t.toNat

/-- Ancestor or equal. -/
def anc (i j : Ctx) : Bool :=
  d.valid i && d.valid j && !((d.get j).tin.ult (d.get i).tin) &&
    !((d.get i).last.ult (d.get j).tin)

def leaf (i : Ctx) : Bool := (d.get i).tin == (d.get i).last

def child (i : Ctx) (b : Bool) : Ctx :=
  if b then (d.get i).first + 1 else (d.get i).first

def birth (i : Ctx) : Epoch := (d.get i).birth

/-- Available at epoch e (born, not split yet). May never be available,
if split at birth. -/
def front (e : Epoch) (i : Ctx) : Bool :=
  d.valid i && !(e.ult (d.birth i)) &&
    (d.leaf i || e.ult (d.get i).split)

/-- Obligatory mark. -/
def mark (i : Ctx) (m : Mark) : Bool := (d.get m).active && d.anc m i
def twice (m : Mark) : Bool := (d.get m).twice
def hit (m : Mark) (p : Q) : Bool := d.masks.row ((d.get m).mask ++ p.idx).toNat

class Good (d : Tree) : Prop where
  anc_valid {i j} : d.anc i j → d.valid i
  anc_refl {i} : d.valid i → d.anc i i
  anc_trans {i j k} : d.anc i j → d.anc j k → d.anc i k
  anc_ty {i j} : d.anc i j → d.ty i = d.ty j
  anc_K {i j g} : d.anc i j → d.K j g → d.K i g
  K_stab {i g} : d.valid i → d.K i g → g.stab (d.ty i)
  K_zero {i} : d.valid i → d.K i 0
  K_comp {i g h} : d.valid i → d.K i g → d.K i h → d.K i (g.comp h)
  K_inv {i g} : d.valid i → d.K i g → d.K i g.inv
  root_K {g : GI} {t} : g.stab t → d.K (d.root t) g
  root_anc {k} : d.valid k → d.anc (d.root (d.ty k)) k

  child_anc {i k} : d.anc i k → d.leaf k → ¬d.leaf i → ∃ b, d.anc (d.child i b) k
  front_anc {k} : d.valid k → d.leaf k → ∀ e, ∃ i, d.front e i ∧ d.anc i k
  front_mono {i j k e} : d.anc i k → d.anc j k → d.front e j → d.birth i ≤ e → d.anc i j

end Tree

variable {H : Cover}

structure PreferredFrames (d : Tree) (s : Score H) where
  view : View s → View s
  ctx : View s → Ctx
  view_x (v) : (view v).x = v.x
  view_eq {v w} : v.x = w.x → view v = view w
  ctx_eq {v w} : v.x = w.x → ctx v = ctx w
  valid (v) : d.valid (ctx v)
  leaf (v) : d.leaf (ctx v)
  ty (v) : d.ty (ctx v) = v.ty
  mark_spec {v i m} : d.anc i (ctx v) → d.K i ((view v).delta v) → d.mark i m →
    ∃ a b, d.hit m (v.pipe a) ∧ d.hit m (v.pipe b) ∧ (d.twice m → a ≠ b)

attribute [simp] PreferredFrames.view_x

namespace PreferredFrames
open Tree.Good Sound
variable {s : Score H} {d : Tree}

def fits (p : PreferredFrames d s) (v : View s) (i : Ctx) : Prop :=
  d.anc i (p.ctx v) ∧ d.K i ((p.view v).delta v)

variable {p : PreferredFrames d s} {v : View s} {i : Ctx}

theorem fits.mark (h : p.fits v i) {m} (hm : d.mark i m) :
    ∃ a b, d.hit m (v.pipe a) ∧ d.hit m (v.pipe b) ∧ (d.twice m → a ≠ b) :=
  p.mark_spec h.1 h.2 hm

variable [d.Good]

theorem fits.valid (h : p.fits v i) : d.valid i := anc_valid h.1

theorem fits.ty (h : p.fits v i) : d.ty i = v.ty :=
  (anc_ty h.1).trans (p.ty v)

theorem fits.ancestor (h : p.fits v i) {j} (hji : d.anc j i) : p.fits v j :=
  ⟨anc_trans hji h.1, anc_K hji h.2⟩

theorem fits.stab (h : p.fits v i) {g} (hg : d.K i g) : g.stab v.ty :=
  h.ty ▸ K_stab h.valid hg

variable [Sound]

theorem fits.transfer (h : p.fits v i) {w : View s} (e : v.x = w.x)
    (hw : d.K i (v.delta w)) : p.fits w i := by
  unfold fits
  rw [← p.ctx_eq e, ← p.view_eq e]
  refine ⟨h.1, ?_⟩
  have eq : (p.view v).delta w = (v.delta w).comp ((p.view v).delta v) :=
    frame_inj (View.valid_delta ..) (valid_comp ..) (by simp [View.frame_delta, mul_assoc])
  rw [eq]
  exact K_comp h.valid hw h.2

theorem fits.turn (h : p.fits v i) {g} (hg : d.K i g) :
    p.fits (v.turn g (h.stab hg)) i :=
  h.transfer rfl (by rw [View.delta_turn]; exact hg)

variable (p v)

omit [d.Good] in
@[simp] theorem view_ty : (p.view v).ty = v.ty := View.ty_eq _ _ (p.view_x v)

theorem fits_root : p.fits v (d.root v.ty) := by
  constructor
  · rw [← p.ty v]
    exact root_anc (p.valid v)
  · apply root_K
    simpa using View.stab_delta _ _ (p.view_x v)

theorem fits_ctx : p.fits (p.view v) (p.ctx v) := by
  unfold fits
  rw [p.ctx_eq (p.view_x v), p.view_eq (p.view_x v)]
  have eq : (p.view v).delta (p.view v) = 0 :=
    frame_inj (View.valid_delta ..) GI.valid_zero (by rw [View.frame_delta, mul_inv_cancel, frame_zero])
  rw [eq]
  exact ⟨anc_refl (p.valid v), K_zero (p.valid v)⟩

theorem fits_view (h : d.anc i (p.ctx v)) : p.fits (p.view v) i :=
  (p.fits_ctx v).ancestor h

end PreferredFrames
end OAI.Geometry.PlaneColoring.Band
