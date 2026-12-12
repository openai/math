module

public import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleCoord
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleOpen
import OAI.AlgebraicGeometry.ZilberPink.AG.EtaleExist
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineOpen
import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm

/-!
# Affine snips
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence AG _root_.AlgebraicGeometry Set Filter

variable (X : Type) [Var X] [QForm X]

structure Snip where
  T : Type
  [inst : Var T]
  [q : QForm T]
  [smooth : Smooth (model T).π]
  [aff : IsAffine (qmodel T).X]
  [conn : ConnectedSpace T]
  j : T → X
  op : OpenImm j
  map : QMorph j
  n : ℕ
  z : T → Fin n → ℂ
  qz : QMorph z
  chart (x) : EtaleCoord z x

attribute [instance] Snip.inst Snip.q Snip.smooth Snip.aff Snip.conn

lemma snip (zi : ZI (univ : Set X)) [Smooth (model X).π] {x : X} {p : X → Prop}
    (h : ∀ᶠ y in qnhds x, p y) :
    ∃ a : Snip X, x ∈ range a.j ∧ ∀ y, p (a.j y) := by
  obtain ⟨n,z,c,q⟩ := (smoothPt x).exists_etaleCoord_q
  obtain ⟨t,_,_,o,m,s,af⟩ := exists_affine_open_q
    ((c.eventually_q q).and (q.eventually.and h))
  have : ConnectedSpace t := ZI.connectedSpace (o.openImm_val.zi_preimage zi ⟨⟨x,m⟩,trivial⟩)
  have := o.openImm_val.smooth inferInstance
  exact ⟨⟨_,_,o.openImm_val,qmorph_val,n,t.domRestrict z,
      qmorph_restrict (fun _ k => (s k).2.1),
      fun y => o.etaleCoord_iff.mpr (s y.prop).1⟩,⟨⟨x,m⟩,rfl⟩,
    fun y => (s y.prop).2.2⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
