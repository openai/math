module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Enter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Emit

/-!
# Engraving (evaluation of raw labels)

`D.print` and `D.engrave` extend a vector-valued raw label linearly,
as current maps on ordinary and inserted systems respectively.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite BSD.Common

namespace BSD.P4.Pin
open P3.Raw

variable {p : Nat.Primes} {n : ℕ}

abbrev first (p : Nat.Primes) (n : ℕ) : (flake p n).obj :=
  (1 : ZMod (p.val ^ n))

lemma by_first {M : ModuleCat ℤ} {f g : (flake p n).obj ⟶ M}
    (h : f (first p n) = g (first p n)) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext ?_)
  intro x
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective x
  have e : x = k • first p n := hk.symm.trans (zsmul_one _).symm
  change f x = g x
  rw [e,map_zsmul,map_zsmul,h]

lemma flake_ext {M : FAb} {f g : flake p n ⟶ M}
    (h : f.hom (first p n) = g.hom (first p n)) : f = g :=
  finiteAb.hom_ext (by_first h)

end BSD.P4.Pin

namespace BSD.P4.Coeff
open Pin P3.Raw

variable (X : Coeff) (p : Nat.Primes) (n : ℕ)

lemma exists_dart (x : (X.floe p n).obj) :
    ∃ f : flake p n ⟶ X.floe p n, f.hom (first p n) = x := by
  let f : ℤ →+ (X.floe p n).obj :=
    (LinearMap.toSpanSingleton ℤ _ x).toAddMonoidHom
  let h : f ((p.val^n : ℕ) : ℤ) = 0 :=
    (natCast_zsmul x _).trans (ModPow.nsmul_eq_zero _)
  refine ⟨⟨ModuleCat.ofHom (ZMod.lift _ ⟨f,h⟩).toIntLinearMap⟩, ?_⟩
  unfold first
  rw [← Int.cast_one]
  exact (ZMod.lift_castAddHom (p.val^n) ⟨f,h⟩ 1).trans (one_smul ℤ x)

/-- A vector as a finite coefficient column. -/
@[no_expose] def dart (x : (X.floe p n).obj) : flake p n ⟶ X.floe p n :=
  (X.exists_dart p n x).choose

lemma dart_first (x) : (X.dart p n x).hom (first p n) = x :=
  (X.exists_dart p n x).choose_spec

end BSD.P4.Coeff

namespace BSD.P3.Raw.Sheet
open P4 P4.Pin

variable {C : Context} {N : Node}
variable (D : Sheet C) (a : Wheel C N)
variable (X : Coeff) (p : Nat.Primes) (n : ℕ)

/-- Power wiring. -/
abbrev paper := D.W.obj (flake p n).obj

/-- Emit a vector label. -/
def print (z : Paint → (X.floe p n).obj) :
    D.paper p n ⟶ (D.V a).obj (X.floe p n) :=
  D.tap a _ ≫ D.act a (fun x => X.dart p n (z x))

/-- Emit into an inserted system. -/
def engrave (A : Primary) (c : ℝ) (p n) (z : Paint → (A.obj.floe p n).obj) :
    D.paper p n ⟶ N.panel.obj (D.deck a.val A c p n) :=
  D.print a A.obj p n z ≫ D.enter a A c p n

variable {X p n} {z z' : Paint → (X.floe p n).obj}

lemma print_ext (hz : N.Label a.val.face z) (hz' : N.Label a.val.face z')
    (e : ∀ x, Good a.val x → z x = z' x) :
    D.print a X p n z = D.print a X p n z' := by
  unfold print
  rw [act_ext D a (hz.map (X.dart p n)) (hz'.map (X.dart p n))]
  intro x hx
  rw [e x hx]

lemma print_emit (hz : N.Label a.val.face z) :
    D.print a X p n z =
      D.emit a (X.floe p n) (fun x => (X.dart p n (z x)).hom) := by
  rw [print]
  have tap' : D.emit a (flake p n) (fun _ => 𝟙 _) = D.tap a (flake p n) := by
    rw [emit_const, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← tap', emit_act D a (fun _ => .const _) (hz.map (X.dart p n))]
  simp

lemma print_eq_emit {f : Paint → ((flake p n).obj ⟶ (X.floe p n).obj)}
    (hf : ∀ t, N.Label a.val.face (fun x => f x t))
    (hz : N.Label a.val.face z)
    (e : ∀ x, Good a.val x → z x = f x (first p n)) :
    D.print a X p n z = D.emit a _ f := by
  rw [D.print_emit a hz]
  refine D.emit_ext a (fun t => hz.map (fun u => (X.dart p n u).hom t)) hf ?_
  intro x hx
  apply by_first
  rw [Coeff.dart_first, e x hx]

@[reassoc] lemma print_move {N'} {a : Wheel C N} {b : Wheel C N'}
    (e : N ≤ N') (h : a.val ≤ b.val) (hz : N.Label a.val.face z) :
    D.print a X p n z ≫ (move (le_refl D) e h).app _ =
      D.print b X p n z := by
  rw [print, Category.assoc, act_move _ e h (hz.map (X.dart p n)), tap_move_assoc,
    inc_refl]
  simp [print]

variable (A : Primary)
variable {z z' : Paint → (A.obj.floe p n).obj}

lemma engrave_ext (c) (hz : N.Label a.val.face z) (hz' : N.Label a.val.face z')
    (e : ∀ x, Good a.val x → z x = z' x) :
    D.engrave a A c p n z = D.engrave a A c p n z' := by
  rw [engrave, engrave, print_ext D a hz hz' e]

@[reassoc] lemma engrave_res {v} {a b : Wheel C (.laur v)}
    (h : a.val ≤ b.val) (r : a.val.root = b.val.root)
    {c d} (w : c ≤ d) (hz : (Node.laur v).Label a.val.face z) :
    D.engrave a A c p n z ≫ ((D.deckRes D a.val b.val A c d p n).localMap v).mapL =
      D.engrave b A d p n z := by
  have t : a.val.CanSwitch b.val c d := by
    exact ⟨fun _ => w, fun h => (h r).elim⟩
  rw [engrave, Category.assoc, enter_switch_laur le_rfl h t A p n]
  have e : (fun x : Paint => (A.obj.ice p n).spin (x b.val.root * (x a.val.root)⁻¹)) =
      fun _ => 𝟙 (A.obj.floe p n) := by
    ext x : 1
    rw [r, mul_inv_cancel, FRep.spin_one]
  rw [e, act_const, CategoryTheory.Functor.map_id, Category.id_comp,
    print_move_assoc D _ h hz]
  rfl

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
