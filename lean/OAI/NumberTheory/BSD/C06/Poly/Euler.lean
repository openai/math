module

public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C06.Poly.Defs
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Euler polynomials of section functors

Euler polynomial for an additive invariant `v` and a `LexMod` on a
width chart. Intended for functors having some good width. Basic
definitions and properties by congruence.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
open Filter
namespace OAI.NumberTheory.BSD

variable {C D : Stage}

/-- Additivity on short exact sequences. -/
structure AdditiveInvariant (v : C.Obj → ℝ) : Prop where
  short : ∀ {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}, f.Short g → v Y = v X + v Z

namespace AdditiveInvariant

variable {v w : C.Obj → ℝ}

theorem iso (hv : AdditiveInvariant v) {X Y : C.Obj} (e : X ≅ₒ Y) : v X = v Y := by
  have formula {X : C.Obj} (e : X ≅ₒ Y) : v Y = v X + v (⊤ : Y.Cut).quot :=
    hv.short (f := e.hom) (g := (⊤ : Y.Cut).proj)
      ⟨e.injective, e.range_hom.trans (Obj.Cut.ker_proj _).symm, Obj.Cut.proj_surjective _⟩
  exact add_right_cancel ((formula e).symm.trans (formula (.refl Y)))

theorem prod (hv : AdditiveInvariant v) (X Y : C.Obj) : v (X ×ₒ Y) = v X + v Y := by
  apply hv.short (f := X.inl Y) (g := X.snd Y)
  refine ⟨Obj.inl_injective, Obj.Hom.exact_iff.mpr ?_, fun y => ⟨(0, y), rfl⟩⟩
  rintro ⟨x, y⟩
  constructor
  · rintro ⟨z,h⟩
    rw [← h]
    rfl
  · exact fun h => ⟨x, Prod.ext rfl h.symm⟩

theorem subsingleton (hv : AdditiveInvariant v) (X : C.Obj) [Subsingleton X] : v X = 0 := by
  let e : X ≅ₒ X ×ₒ X :=
    ⟨X.inl X, Obj.inl_injective, fun (x, y) => ⟨x, Prod.ext rfl (Subsingleton.elim ..)⟩⟩
  exact add_left_cancel ((hv.prod X X).symm.trans ((hv.iso e).symm.trans (add_zero _).symm))

theorem vol : AdditiveInvariant (Obj.vol : C.Obj → ℝ) :=
  ⟨fun h => h.vol⟩

theorem add (hv : AdditiveInvariant v) (hw : AdditiveInvariant w) :
    AdditiveInvariant (v + w) where
  short h := by simp only [Pi.add_apply, hv.short h, hw.short h]; rw [add_add_add_comm]

theorem smul (r : ℝ) (hv : AdditiveInvariant v) :
    AdditiveInvariant (r • v) where
  short h := by simp only [Pi.smul_apply, hv.short h, smul_add]

theorem sub (hv : AdditiveInvariant v) (hw : AdditiveInvariant w) :
    AdditiveInvariant (v - w) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hv.add (hw.smul (-1))

end AdditiveInvariant

namespace LexMod

variable {E E' : Geo} {s : Scope} (F : LexMod (widthChart E s) C)
variable {v : C.Obj → ℝ} {w : D.Obj → ℝ}

/-- Euler polynomial for an additive invariant. -/
def euler (v : C.Obj → ℝ) : EP.Poly :=
  EP.interpolate s fun W => v (F.eval W)

theorem euler_on (v : C.Obj → ℝ) : (F.euler v).On s :=
  EP.interpolate_on _ _

def volEuler : EP.Poly := F.euler Obj.vol

theorem volEuler_on : F.volEuler.On s := F.euler_on Obj.vol

variable {F} {G : LexMod (widthChart E s) C} {H : LexMod (widthChart E' s) D}

theorem euler_congr (h : ∀ᶠ W in EP.tail s, v (F.eval W) = w (H.eval W)) :
    F.euler v = H.euler w := EP.interpolate_congr h

theorem volEuler_congr (h : ∀ᶠ W in EP.tail s, (F.eval W).vol = (H.eval W).vol) :
    F.volEuler = H.volEuler := euler_congr h

theorem Iso.euler_eq (e : F.Iso G) (hv : AdditiveInvariant v) : F.euler v = G.euler v :=
  euler_congr (Eventually.of_forall fun W => hv.iso (e.eval W))

theorem Iso.volEuler_eq (e : F.Iso G) : F.volEuler = G.volEuler :=
  e.euler_eq .vol

variable {J : LexMod (widthChart E s) D}

theorem euler_push (F : LexMod (widthChart E s) C) (P : AddFun C D) [P.LExact]
    (w : D.Obj → ℝ) :
    (F.push P).euler w = F.euler (w ∘ P.obj) := rfl

theorem Link.euler_push_eq {P : AddFun C D} [P.LExact] (l : Link P F J)
    (hw : AdditiveInvariant w) (he : ∀ X, w (P.obj X) = v X) :
    J.euler w = F.euler v := by
  have : w ∘ P.obj = v := funext he
  rw [← l.euler_eq hw, euler_push, this]

theorem Link.volEuler_push_eq {P : AddFun C D} [P.LExact] (l : Link P F J)
    (he : ∀ X, (P.obj X).vol = X.vol) :
    J.volEuler = F.volEuler :=
  l.euler_push_eq .vol he

end LexMod
end OAI.NumberTheory.BSD
