module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Silence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Opens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Line

/-!
# Resetting negative widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

open Dawn

namespace Perf

variable (X : Perf C T v u)

def liftCut (c : Cut ℝ) : Cut (Ctrl (Budget.basic u).u ℝ) :=
  ⟨X.S.sc (.const v c.val),map_nonneg _ (fun _ => c.2)⟩

lemma magnify_pin (o : Voice) (hx : x ∈ o.axes T) (p) :
    X.magnify (o.axes T) (T.pin x p) = (X.W o).rays.rayCut ⟨x,hx⟩ p
      (X.liftCut ⟨T.b,T.good.b_pos.le⟩) := by
  apply Subtype.ext
  rw [magnify_val,T.coe_pin,X.amp_unary hx]
  have h : X.S.sc (.const v (T.stop p)) =
      (atlas (Ctrl (Budget.basic u).u Pole)).ray p (X.S.sc (.const v T.b)) := by
    apply Ctrl.ext; funext j
    change (X.S.place j).len • T.stop p =
      ((X.S.place j).len * T.b) • Pole.atBase (RefinesPole.place p)
    rw [Theme.stop,mul_smul]
    cases p <;> rfl
  rw [h]
  rfl

end Perf

variable {A : Type*} [Category* A] [Abelian A] {X : Perf C T v u}

namespace Perf.Player.Record

section
variable {D : X.Player o} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))
variable {F : List (Edge ℝ)}

lemma opens {d} {σ : State T (o.axes T)} (fr : Forest F)
    (sub : s ⊆ o.axes T) (neg : s ⊆ T.A)
    (clear : ∀ x ∈ s, σ.off x ∧ Mute d x)
    (av : ∀ x ∈ s, ∀ e ∈ F, x ≠ e.1 ∧ x ≠ e.2) :
    Opens T ((R.deck.v σ).slot F ⋙ cc O) d s where
  cart hx := by
    refine CartSq.of_iso (CartSq.map (CartSq.precomp (X.pitch σ) ?_) D.fold)
      (R.sheet σ F).iso.symm
    rw [pitch_cut,magnify_pin X o (sub hx),magnify_pin X o (sub hx)]
    exact (D.stavePM σ fr).toIsWeak.ray_cartSq _ _ _
  cocart hx := by
    refine CoCartSq.of_iso (CoCartSq.map (CoCartSq.precomp (X.pitch σ) ?_) D.fold)
      (R.sheet σ F).iso.symm
    rw [pitch_cut,magnify_pin X o (sub hx),magnify_pin X o (sub hx)]
    exact (D.stavePM σ fr).toIsWeak.ray_cocartSq _ _ _
  vanish {x} hx {u} _ xu p := by
    apply pass
    apply R.single
      ((Leaf.pin (clear x hx).1 (sub hx) (neg hx) p).add_left
        ((clear x hx).2.add (Mute.raise T xu))) _ fr (av x hx)
    rw [SeamTuple.diagonal]
    exact (nulls _).zero_mem

lemma opensVac (sub : T.A ⊆ o.axes T) : Opens T (R.deck.vac.obj ⋙ cc O) 0 T.A :=
  R.opens (σ := .vac) (F := []) (by simp) sub le_rfl
    (fun _ _ => ⟨trivial,.zero⟩) (by simp)

private lemma missed (hx : x ∈ T.A) (hy : y ∈ T.posLists) : x ≠ y := by
  rintro rfl
  exact Finset.disjoint_right.mp T.disjoint hx hy

lemma opensLine {K} (l : Line T o K) (i : Faces K) {d}
    (sub : T.A ⊆ o.axes T) (neg : s ⊆ T.A)
    (clear : ∀ x ∈ s, (l.tip i).off x ∧ Mute d x) :
    Opens T ((R.line l).faces.obj i ⋙ cc O) d s :=
  R.opens (forest_rays i) (neg.trans sub) neg clear (fun _ hx _ he =>
    let f := lit_rays l.pos i _ he
    ⟨missed (neg hx) f.tail,missed (neg hx) f.head⟩)

end

variable {a : ℝ}

section
variable {D : X.Player .joint} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma opensJoint (i) :
    Opens T (R.deck.triple.joint.faces.obj i ⋙ cc O) 0 T.A :=
  R.opensLine .joint i T.A_all le_rfl
    (fun _ hx => ⟨missed hx (apex_in i),.zero⟩)

end

section
variable {D : X.Player .a} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma opensNeg (ha : a ∈ T.A) :
    Opens T ((R.deck.a.v ha).obj ⋙ cc O) (T.scene.prev T.A a) (after T a) :=
  R.opens (σ := .a ha) (F := []) (by simp) (after_sub ..) (after_sub ..)
    (fun _ hx =>
      let ax := (mem_after.mp hx).2
      ⟨ax.ne',.prev_lt T _ ax⟩)
    (by simp)

end

section
variable {D : X.Player .ba} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma opensBA (ha : a ∈ T.A) (i) :
    Opens T ((R.deck.ba.swap.row ha).faces.obj i ⋙ cc O) (T.scene.prev T.A a) (after T a) :=
  R.opensLine (.ba ha) i T.A_BA (after_sub ..)
    (fun _ hx =>
      let ax := (mem_after.mp hx).2
      let ne := missed ((after_sub T a) hx) (T.B_pos (apex_in i))
      ⟨⟨ne,ax.ne'⟩,.prev_lt T _ ax⟩)

end

section
variable {D : X.Player .al} {O : A ⥤ Obj D.P}
  [O.Additive] [PreservesFiniteColimits O] [PreservesFiniteLimits O] [O.Faithful]
  (R : D.Record (cc O))

lemma opensAL (ha : a ∈ T.A) (i) :
    Opens T ((R.deck.al.row ha).faces.obj i ⋙ cc O) (T.scene.prev T.A a) (after T a) :=
  R.opensLine (.al ha) i T.A_AL (after_sub ..)
    (fun _ hx =>
      let ax := (mem_after.mp hx).2
      let ne := missed ((after_sub T a) hx) (T.L_pos (apex_in i))
      ⟨⟨ax.ne',ne⟩,.prev_lt T _ ax⟩)

end

end Perf.Player.Record
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
