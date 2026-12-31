module

public import OAI.GroupTheory.Langlands.GC.Compact
public import OAI.GroupTheory.Langlands.GC.Prism
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Quasi
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Bound

/-! # Enlarging local vertices -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open Function

open GroupTheory.Langlands.GC (GMod Cx Row Loc)

variable {G V : Type} [Group G] [TopologicalSpace G] [TopologicalSpace V]
    {A B C : GMod G}

/-- `GMod.Hom.map` with arbitrary vertices. -/
def mapVertices (s : G → V → V) (f : GMod.Hom A B) :
    Cx.Hom (A.homog s) (B.homog s) where
  f _ := AddMonoidHom.mk' (fun x ↦ ⟨f.f ∘ x.1, f.cont.comp x.2.1, fun g t ↦ by
    rw [comp_apply, comp_apply, x.2.2, f.comm]⟩)
    fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add f.f _ _)
  comm _ x := Subtype.ext (funext (Row.cob_val f.f x.1))

lemma mapVertices_surj [IsTopologicalGroup G] [DiscreteTopology B]
    (s : G → V → V) (u : GMod.Vert s (fun g h : G ↦ g*h))
    (f : GMod.Hom A B) (surj : Surjective f.f) (i : ℕ) :
    Surjective ((mapVertices s f).f i) := by
  choose l hl using surj
  let c (t : Row V (i+1)) := u.f t.1
  have hc := u.cont.comp (continuous_fst (X := V) (Y := Row V i))
  have ce g t : c (Row.map (s g) t) = g * c t := u.comm ..
  intro y
  let w t := l (B.ρ (c t)⁻¹ (y.1 t))
  have hw : Continuous w := continuous_of_discreteTopology.comp (B.continuous_act_comp hc.inv y.2.1)
  have eq g t : w (Row.map (s g) t) = w t := by
    unfold w
    rw [ce, y.2.2, mul_inv_rev, B.act_mul, B.act_inv_act]
  refine ⟨⟨fun t ↦ A.ρ (c t) (w t), A.continuous_act_comp hc hw, fun g t ↦ by
    dsimp only; rw [ce, eq, A.act_mul]⟩, Subtype.ext (funext fun t ↦ ?_)⟩
  exact (f.comm ..).trans (by unfold w; rw [hl, B.act_act_inv])

lemma mapVertices_exact [IsTopologicalGroup G] [DiscreteTopology B] [DiscreteTopology C]
    (s : G → V → V) (u : GMod.Vert s (fun g h : G ↦ g*h))
    (f : GMod.Hom A B) (g : GMod.Hom B C) (inj : Injective f.f) (ex : Exact f.f g.f)
    (surj : Surjective g.f) :
    Cx.Exact (mapVertices s f) (mapVertices s g) where
  inj _ _ _ h := Subtype.ext (funext fun t ↦ inj (congrFun (congrArg Subtype.val h) t))
  exact _ y := by
    constructor
    · intro hy
      obtain ⟨l,hl⟩ := inj.hasLeftInverse
      have eq (t) : f.f (l (y.1 t)) = y.1 t := by
        obtain ⟨x,h⟩ := (ex (y.1 t)).mp (congrFun (congrArg Subtype.val hy) t)
        rw [← h, hl]
      exact ⟨⟨l ∘ y.1, continuous_of_discreteTopology.comp y.2.1, fun a t ↦ by
        apply inj
        rw [f.comm, comp_apply, comp_apply, eq, eq, y.2.2]⟩,Subtype.ext (funext eq)⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (funext fun _ ↦ ex.apply_apply_eq_zero _)
  surj := mapVertices_surj s u g surj

/-- A common larger vertex space for local cochains. -/
structure Large (V : Type) [TopologicalSpace V] (L : Loc G) where
  p : V → G
  cont : Continuous p
  surj : Surjective p
  s (v : L.I) : L.J v → V → V
  act : ∀ v g t, p (s v g t) = L.r v g * p t
  into (v : L.I) : GMod.Vert (fun g h ↦ g*h) (s v)
  back (v : L.I) : Nonempty (GMod.Vert (s v) (fun g h ↦ g*h))
  through : ∀ v g, p ((into v).f g) = L.r v g

namespace Large

variable {L : Loc G} (D : Large V L)

abbrev locCx (A : GMod G) : Cx :=
  Cx.pi fun v ↦ (A.res (L.r v)).homog (D.s v)

def loc (A : GMod G) : Cx.Hom A.cx (D.locCx A) :=
  .pi fun v ↦ GMod.change D.p (.id _) D.cont continuous_id
    (fun g ↦ ⟨L.r v g, D.act v g, fun _ ↦ rfl⟩)

lemma loc_val {i} (x : A.C i) (v) (t) :
    ((D.loc A).f i x v).1 t = x.1 (Row.map D.p t) := rfl

lemma loc_inj [Nonempty L.I] (A : GMod G) (i : ℕ) : Injective ((D.loc A).f i) := by
  intro x y h
  apply Subtype.ext
  funext t
  obtain ⟨l,hl⟩ := D.surj.hasRightInverse
  have e : Row.map D.p (Row.map l t) = t := (Row.map_map ..).trans
    ((Row.map_congr (u' := fun a ↦ a) hl t).trans (Row.map_id t))
  let v := Classical.ofNonempty (α := L.I)
  rw [← e, ← D.loc_val x v, ← D.loc_val y v, h]

abbrev compact (A : GMod G) : Cx := (D.loc A).rel

def pull (A : GMod G) : Cx.Hom (D.locCx A) (L.localCx A) :=
  .piMap fun v ↦ (D.into v).pull _

lemma pull_loc {i} (x : A.C i) :
    (D.pull A).f i ((D.loc A).f i x) = (L.loc A).f i x := by
  funext v
  apply Subtype.ext
  funext t
  exact congrArg x.1 ((Row.map_map ..).trans (Row.map_congr (D.through v) t))

def res (A : GMod G) : Cx.Hom (D.compact A) (L.compact A) :=
  (D.loc A).relMap (L.loc A) (.id _) (D.pull A) (fun _ x ↦ (D.pull_loc x).symm)

lemma quasi (A : GMod G) (i : ℕ) : Bijective ((D.res A).h i) := by
  apply quasi_rel
  · intro j
    exact ⟨fun {x y} e ↦ by simpa only [Cx.Hom.id_h] using e,
      fun x ↦ ⟨x,Cx.Hom.id_h _⟩⟩
  · exact fun j ↦ quasi_piMap _ _ (fun v ↦ (D.into v).bijective _ (D.back v).some _)

def mapLocal (f : GMod.Hom A B) : Cx.Hom (D.locCx A) (D.locCx B) :=
  .piMap fun v ↦ mapVertices _ (f.res (L.r v))

def map (f : GMod.Hom A B) : Cx.Hom (D.compact A) (D.compact B) :=
  (D.loc A).relMap (D.loc B) f.map (D.mapLocal f) (fun _ _ ↦ rfl)

lemma res_map (f : GMod.Hom A B) (i : ℕ) (x) :
    (D.res B).f i ((D.map f).f i x) = (f.mapCompact L).f i ((D.res A).f i x) := by
  cases i <;> rfl

lemma exact_map [IsTopologicalGroup G] [DiscreteTopology B] [DiscreteTopology C]
    (f : GMod.Hom A B) (g : GMod.Hom B C) (inj : Injective f.f) (ex : Exact f.f g.f)
    (surj : Surjective g.f) :
    Cx.Exact (D.map f) (D.map g) := by
  apply Cx.Exact.relMap (GMod.exact_map_discrete f g inj ex surj)
  exact Cx.Exact.piMap fun v ↦ mapVertices_exact _ (D.back v).some _ _ inj ex surj

lemma bound_loc (h : Bound A) (i : ℕ) : Bound ((D.locCx A).X i) := by
  obtain ⟨n,hn,e⟩ := h
  exact ⟨n,hn,fun _ ↦ funext fun _ ↦ Subtype.ext (funext fun _ ↦ e _)⟩

lemma bound (h : Bound A) (i : ℕ) : Bound ((D.compact A).X i) := by
  apply Bound.prod
  · obtain ⟨n,hn,e⟩ := h
    exact ⟨n,hn,fun _ ↦ Subtype.ext (funext fun _ ↦ e _)⟩
  · cases i with
    | zero => exact Bound.finite (A := Unit)
    | succ i => exact D.bound_loc h i

end Large
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
