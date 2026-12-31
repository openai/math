module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ShHom

/-!
# Steps between probe points

A map from probe to probe defines transport in the opposite direction
on stalks. We call such an arrow (in this opposite direction) a step.
To construct transport, we identify sections over a probe with the stalk
at the identity point of the probe.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory Site

variable {S : Site} {X Y : Spc}

namespace Site.Pt

abbrev origin (i : S.Probe) : S.Pt (S.space i) := ⟨i,𝟙 _⟩

/-- A step from p to q is a probe-space map making q factor through p. -/
@[ext]
structure Step (p q : S.Pt X) where
  σ : S.space q.probe ⟶ S.space p.probe
  w : σ ≫ p.x = q.x

namespace Step

variable {p q r : S.Pt X}

@[simps]
def trans (a : Step p q) (b : Step q r) : Step p r where
  σ := b.σ ≫ a.σ
  w := by rw [Category.assoc, a.w, b.w]

@[simps]
def map (a : Step p q) (u : X ⟶ Y) : Step (p.map u) (q.map u) where
  σ := a.σ
  w := congrArg (· ≫ u) a.w

/-- A step given a point of the source probe. -/
@[simps]
def into (p : S.Pt X) (r : S.Pt (S.space p.probe)) : Step p (r.map p.x) where
  σ := r.x
  w := rfl

@[simps]
def refl (p : S.Pt X) : Step p p := ⟨𝟙 _,rfl⟩

def eq (e : p = q) : Step p q := e ▸ refl p

@[elab_as_elim]
lemma induction (motive : ∀ q, Step p q → Prop)
    (h : ∀ r, motive _ (into p r)) {q} (a : Step p q) : motive q a := by
  obtain ⟨i,x⟩ := q
  obtain ⟨σ,e⟩ := a
  change S.space i ⟶ S.space p.probe at σ
  change σ ≫ p.x = x at e
  subst x
  exact h ⟨_,σ⟩

instance : Monoid (Step p p) where
  mul a b := b.trans a
  one := refl p
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

end Step

lemma of_near_origin {i : S.Probe} {P : S.Pt (S.space i) → Prop}
    (h : (origin i).Near (fun u => ∀ q, P (Pt.map q u))) (q) : P q := by
  obtain ⟨_,u,_,k,⟨j,x⟩,e⟩ := h
  obtain ⟨rfl,e⟩ := Pt.mk.inj e
  have t : x ≫ u = 𝟙 _ := eq_of_heq e
  have : P (q.map (x ≫ u)) := k (q.map x)
  rw [t] at this
  exact this

end Site.Pt

namespace Sh

variable (F : Sh S X) {p q r : S.Pt X}

/-- Evaluation of global sections. -/
def globalAt (p : S.Pt X) : F.Γ →+ F.pt p where
  toFun s := s.val p
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eval_probe : ∀ p : S.Pt X,
    Function.Bijective ((F.pull p.x).globalAt (Pt.origin p.probe)) := by
  refine fun p => ⟨(injective_iff_map_eq_zero _).mpr (fun s h => ?_),?_⟩
  · have g := F.zero_local s.property (Pt.origin p.probe) h
    exact Subtype.ext (funext (Pt.of_near_origin g))
  · revert p
    exact F.induction_pt _ (fun _ _ _ hs q => ⟨⟨_, F.mem_pull hs q.x⟩, rfl⟩)

/-- Sections over the probe, evaluated at the identity, give the stalk. -/
def evalEquiv (p : S.Pt X) : F.sec p.x ≃+ F.pt p :=
  AddEquiv.ofBijective _ (F.eval_probe p)

lemma evalEquiv_apply (s : F.sec p.x) :
    F.evalEquiv p s = s.val (Pt.origin _) := rfl

/-- Transport along a step. -/
def step (a : Pt.Step p q) : F.pt p →+ F.pt q :=
  let t : S.Pt (S.space p.probe) := ⟨q.probe,a.σ⟩
  have e : t.map p.x = q := congrArg (Pt.mk q.probe) a.w
  (F.transport e).comp (((F.pull p.x).globalAt t).comp (F.evalEquiv p).symm.toAddMonoidHom)

lemma step_into (t : S.Pt (S.space p.probe)) (s : F.sec p.x) :
    F.step (.into p t) (F.evalEquiv p s) = s.val t := by
  change ((F.evalEquiv p).symm (F.evalEquiv p s)).val t = _
  rw [AddEquiv.symm_apply_apply]

@[simp] lemma step_refl (p : S.Pt X) : F.step (.refl p) = AddMonoidHom.id _ := by
  ext x
  obtain ⟨s,rfl⟩ := (F.evalEquiv p).surjective x
  exact F.step_into (Pt.origin _) s

lemma step_eq (e : p = q) : F.step (.eq e) = F.transport e := by
  cases e
  exact F.step_refl p

lemma step_map (a : Pt.Step p q) (u : X ⟶ Y) (G : Sh S Y) :
    G.step (a.map u) = (G.pull u).step a := by
  induction a using Pt.Step.induction with
  | h => rfl

lemma step_global (a : Pt.Step p q) {s} (hs : F.Global s) :
    F.step a (s p) = s q := by
  induction a using Pt.Step.induction with
  | h t => exact F.step_into t ⟨_, F.mem_pull hs p.x⟩

lemma step_section {p q : S.Pt Y} (a : Pt.Step p q) {u : Y ⟶ X} {s} (hs : F.Mem u s) :
    F.step (a.map u) (s p) = s q := by
  rw [step_map]
  exact (F.pull u).step_global a hs

lemma step_trans (a : Pt.Step p q) (b : Pt.Step q r) (x) :
    F.step (a.trans b) x = F.step b (F.step a x) := by
  induction a using Pt.Step.induction with
  | h t =>
    induction b using Pt.Step.induction with
    | h v =>
      obtain ⟨s,rfl⟩ := (F.evalEquiv p).surjective x
      rw [step_into]
      exact (F.step_into (v.map t.x) s).trans (F.step_into (p := t.map p.x)
        v ⟨_, F.mem_pull s.property t.x⟩).symm

def stepAction (p : S.Pt X) : Pt.Step p p →* AddMonoid.End (F.pt p) where
  toFun := F.step
  map_one' := F.step_refl p
  map_mul' a b := AddMonoidHom.ext (F.step_trans b a)

variable {F} {G H : Sh S X}

lemma Hom.step (f : F.Hom G) (a : Pt.Step p q) (x) :
    G.step a (f.pt p x) = f.pt q (F.step a x) := by
  induction a using Pt.Step.induction with
  | h t =>
    obtain ⟨s,rfl⟩ := (F.evalEquiv p).surjective x
    rw [step_into]
    exact G.step_into t ⟨_,f.mem s.property⟩

lemma Pair.step (f : F.Pair G H) (a : Pt.Step p q) (x y) :
    H.step a (f.pt p x y) = f.pt q (F.step a x) (G.step a y) := by
  induction a using Pt.Step.induction with
  | h t =>
    obtain ⟨s,rfl⟩ := (F.evalEquiv p).surjective x
    obtain ⟨u,rfl⟩ := (G.evalEquiv p).surjective y
    rw [step_into, step_into]
    exact H.step_into t ⟨_,f.mem s.property u.property⟩

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
