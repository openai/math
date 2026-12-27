module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Atom

/-!
# Atoms in transit

Entrywise, across equivalences and through renamings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open CategoryTheory Log
variable {A P S : Type*}
  [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  {r : P} {G : Layout A P S r}
variable {R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']
variable {φ : R →+* R'} {ψ : R' →+* R''}
variable {L : Plot R} {L' : Plot R'} {L'' : Plot R''}
variable {M : Support A R} {M' : Support A R'} {M'' : Support A R''}

namespace ScalarCore
variable {W : ScalarCore G L M} {W' : ScalarCore G L' M'} {W'' : ScalarCore G L'' M''}

namespace Atom

structure Sent (φ : R →+* R') (x : W.Atom) (x' : W'.Atom) : Prop where
  deg : x.deg = x'.deg
  val : Raw.Sent φ x.val.hom x'.val.hom

namespace Sent

variable {x : W.Atom} {x' : W'.Atom} {x'' : W''.Atom}

theorem refl (x : W.Atom) : Sent (RingHom.id R) x x := ⟨rfl,.refl _⟩

theorem trans (h : Sent φ x x') (k : Sent ψ x' x'') :
    Sent (ψ.comp φ) x x'' := ⟨h.deg.trans k.deg,h.val.trans k.val⟩

theorem unique {y' : W'.Atom} (h : Sent φ x x') (k : Sent φ x y') : x' = y' := by
  obtain ⟨D,_,v⟩ := x'
  obtain ⟨E,_,w⟩ := y'
  have e : D = E := h.deg.symm.trans k.deg
  subst E
  exact congrArg _ (Vec.ext (h.val.unique k.val rfl))

end Sent
end Atom

namespace Eqv
variable {V : ScalarCore G L M} {V' : ScalarCore G L' M'}

def walk (e : W.Eqv V) (x : W.Atom) : V.Atom :=
  ⟨_, x.good, x.val.ap (e.rawApp x.good)⟩

theorem walk_local (e : W.Eqv V) {s D} (d : G.On s D) (v : Vec (W.here d)) :
    e.walk (W.localAtom d v) = V.localAtom d (v.ap (e.hereApp d)) := rfl

theorem Sent.walk {e : W.Eqv V} {e' : W'.Eqv V'} (h : Sent φ e e')
    {x x'} (k : Atom.Sent φ x x') :
    Atom.Sent φ (e.walk x) (e'.walk x') := by
  obtain ⟨D,d,v⟩ := x
  obtain ⟨E,_,v'⟩ := x'
  have a : D = E := k.deg
  subst E
  exact ⟨rfl,k.val.comp (h.app d)⟩

theorem walk_over (e : W.Eqv V) {x s} (h : Atom.Over s x) : (e.walk x).Over s := by
  cases h; rw [walk_local]; exact .localAtom _ _

theorem walk_injective (e : W.Eqv V) : Function.Injective e.walk := by
  rintro ⟨D,d,v⟩ ⟨E,_,w⟩ h
  have a : D = E := congrArg Atom.deg h
  subst E
  exact congrArg _ (Vec.ap_injective (e.rawApp d) (eq_of_heq (Atom.mk.inj h).2))

end Eqv
end ScalarCore

open ScalarCore

namespace Scalar.Eqv
variable {W V : Scalar G L M}

theorem walk_unit (e : W.Eqv V) : e.walk W.unitAtom = V.unitAtom := by
  have d := G.on_base ∅
  rw [W.unitAtom_local d rfl,V.unitAtom_local d rfl,Eqv.walk_local]
  exact congrArg _ (Vec.ext (e.app_unit d le_rfl))

theorem walk_mul (e : W.Eqv V) {x y s t}
    (hx : Atom.Over s x) (hy : Atom.Over t y) (hd : Disjoint s t) :
    e.walk (W.mulAtom x y) = V.mulAtom (e.walk x) (e.walk y) := by
  obtain ⟨d,v⟩ := hx
  obtain ⟨d',w⟩ := hy
  have p := Forked.union hd
  have f := d.boxplus d' p
  rw [W.mulAtom_local p d d' f rfl,Eqv.walk_local,Eqv.walk_local,Eqv.walk_local,
    V.mulAtom_local p d d' f rfl]
  unfold mvMul
  erw [← Vec.prod_ap, ← Vec.ap_comp, ← Vec.ap_comp, e.app_mul p]
  rfl
end Scalar.Eqv

namespace ScalarOps.Sent
private theorem pair {m n m' n' : Shape} {a : Matrix m (1 : Shape) R} {b : Matrix n (1 : Shape) R}
    {a' : Matrix m' (1 : Shape) R'} {b' : Matrix n' (1 : Shape) R'}
    (h : Entrywise φ a a') (k : Entrywise φ b b') :
    Entrywise φ
      (Matrix.of fun (i : (m*n : Shape)) (_ : (1 : Shape)) => a i.1 () * b i.2 ())
      (Matrix.of fun (i : (m'*n' : Shape)) (_ : (1 : Shape)) => a' i.1 () * b' i.2 ()) := by
  cases h.row; cases k.row
  rw [← h.eq, ← k.eq]
  refine ⟨rfl,rfl,heq_of_eq ?_⟩
  ext i j
  exact map_mul φ _ _

variable {W : Scalar G L M} {W' : Scalar G L' M'}
  (h : ScalarOps.Sent φ W.toScalarOps W'.toScalarOps)

include h

theorem unitAtom : Atom.Sent φ W.unitAtom W'.unitAtom :=
  ⟨rfl,h.unit G.base le_rfl⟩

theorem mulAtom {x y x' y'} (hx : Atom.Sent φ x x') (hy : Atom.Sent φ y y') :
    Atom.Sent φ (W.mulAtom x y) (W'.mulAtom x' y') := by
  obtain ⟨D,d,v⟩ := x; obtain ⟨D',_,v'⟩ := x'
  obtain ⟨E,e,w⟩ := y; obtain ⟨E',_,w'⟩ := y'
  have a : D = D' := hx.deg
  have b : E = E' := hy.deg
  subst D' E'
  unfold Scalar.mulAtom
  by_cases hd : Disjoint (D.live r) (E.live r)
  · erw [_root_.dite_eq_left hd,_root_.dite_eq_left hd]
    have t := (h.mul d e hd (G.good_boxplus d e hd) le_rfl).matrix.mul
      (pair hx.val.matrix hy.val.matrix)
    exact ⟨rfl,t⟩
  · erw [_root_.dite_eq_right hd,_root_.dite_eq_right hd]
    exact h.unitAtom

end ScalarOps.Sent

namespace ScalarCore
variable {H : Layout A P S r} {W : ScalarCore G L M} {W' : ScalarCore G L' M'}

def unpack (W : ScalarCore G L M) (g : H ≤ G) (x : (W.restrict g).Atom) : W.Atom :=
  ⟨_, g.good x.good, x.val⟩

theorem unpack_injective (W : ScalarCore G L M) (g : H ≤ G) : Function.Injective (W.unpack g) := by
  rintro ⟨D,d,v⟩ ⟨E,_,w⟩ e
  have : D = E := congrArg Atom.deg e
  subst E
  exact congrArg _ (eq_of_heq (Atom.mk.inj e).2)

theorem Atom.Sent.unpack_iff (g : H ≤ G) {x x'} :
    Atom.Sent φ (W.unpack g x) (W'.unpack g x') ↔ Atom.Sent φ x x' :=
  ⟨fun h => ⟨h.deg,h.val⟩, fun h => ⟨h.deg,h.val⟩⟩
end ScalarCore

namespace Scalar
variable (W : Scalar G L M) {H : Layout A P S r} (g : H ≤ G)

theorem unpack_unit : W.unpack g (W.restrict g).unitAtom = W.unitAtom := rfl

theorem unpack_mul (x y) :
    W.unpack g ((W.restrict g).mulAtom x y) =
    W.mulAtom (W.unpack g x) (W.unpack g y) := by
  unfold mulAtom
  by_cases hd : Disjoint (x.deg.live r) (y.deg.live r)
  · erw [_root_.dite_eq_left hd,_root_.dite_eq_left hd]; rfl
  · erw [_root_.dite_eq_right hd,_root_.dite_eq_right hd]; rfl
end Scalar

variable {A₀ P₀ S₀ : Type*}
  [AddCommGroup P₀] [PartialOrder P₀] [AddCommGroup S₀] [PartialOrder S₀] [SeamFlip S₀]
  {r₀ : P₀} {G₀ : Layout A₀ P₀ S₀ r₀}
variable {N : Support A₀ R} {N' : Support A₀ R'}
namespace ScalarCore
variable (W : ScalarCore G L M) {W' : ScalarCore G L' M'}
variable (ρ : Layout.Rename G₀ G) (m : ρ.Admits N M) (m' : ρ.Admits N' M')

def spread (x : (W.rename ρ m).Atom) : W.Atom :=
  ⟨_,ρ.good x.good,x.val⟩

theorem spread_injective (h : Function.Injective ρ) :
    Function.Injective (W.spread ρ m) := by
  rintro ⟨D,d,v⟩ ⟨E,_,w⟩ e
  have : D = E := h (congrArg Atom.deg e)
  subst E
  exact congrArg _ (eq_of_heq (Atom.mk.inj e).2)

variable {W}

theorem Atom.Sent.spread {x x'} (h : Atom.Sent φ x x') :
    Atom.Sent φ (W.spread ρ m x) (W'.spread ρ m' x') :=
  ⟨congrArg ρ h.deg,h.val⟩

theorem Atom.Sent.of_spread {x x'} (hi : Function.Injective ρ)
    (h : Atom.Sent φ (W.spread ρ m x) (W'.spread ρ m' x')) : Atom.Sent φ x x' :=
  ⟨hi h.deg,h.val⟩

theorem Atom.Over.live {x : W.Atom} {s} (h : x.Over s) : x.deg.live r ⊆ s := by
  obtain ⟨d,_⟩ := h; exact d.span

end ScalarCore

namespace Scalar
variable (W : Scalar G L M)

theorem mulAtom_raw (x y : W.Atom) (h : Disjoint (x.deg.live r) (y.deg.live r))
    {F} (f : G.Good F) (e : x.deg.boxplus r y.deg = F) :
    W.mulAtom x y = ⟨F, f, mv (W.rawMul x.good y.good h f e.le)
      (Matrix.of fun i _ => x.val.hom.matrix i.1 () * y.val.hom.matrix i.2 ())⟩ := by
  subst F; rw [mulAtom,_root_.dite_eq_left h]; rfl

variable (ρ : Layout.Rename G₀ G) (m : ρ.Admits N M)

theorem spread_unit : W.spread ρ m (W.rename ρ m).unitAtom = W.unitAtom := by
  rw [W.unitAtom_local (ρ.on (G₀.on_base ∅)) ρ.base.symm]
  rfl

theorem spread_mul {x y : (W.rename ρ m).Atom}
    (h : Disjoint (x.deg.live r₀) (y.deg.live r₀)) :
    W.spread ρ m ((W.rename ρ m).mulAtom x y) =
    W.mulAtom (W.spread ρ m x) (W.spread ρ m y) := by
  have f := G₀.good_boxplus x.good y.good h
  rw [(W.rename ρ m).mulAtom_raw x y h f rfl,
    W.mulAtom_raw _ _ (ρ.disjoint h) (ρ.good f) (ρ.boxplus x.good y.good h).symm]
  rfl
end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
