module

public import OAI.GroupTheory.Langlands.GC.Size
public import OAI.GroupTheory.Langlands.GC.Perfect
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Finite-index coinduction

Coinduce topological modules along an open embedding of finite index.
Represent as right-translating functions on G transforming on the left.
Use chosen coset representatives to give a function-space model.
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open Topology

/-- An open embedding of finite index. -/
structure Incl (J G : Type) [Group J] [TopologicalSpace J] [Group G] [TopologicalSpace G] where
  r : J →ₜ* G
  inj : Function.Injective r
  openMap : IsOpenMap r
  finite : Finite (G ⧸ r.toMonoidHom.range)

namespace Incl

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]
  (j : Incl J G)

/-- Left cosets model J\G by inversion. -/
abbrev Cos := G ⧸ j.r.toMonoidHom.range

instance : Finite j.Cos := j.finite

def cos (g : G) : j.Cos := QuotientGroup.mk g⁻¹

def rep (i : j.Cos) : G := i.out⁻¹

theorem cos_rep (i) : j.cos (j.rep i) = i := by
  rw [cos,rep,inv_inv]
  exact Quotient.out_eq i

theorem cos_eq (g h) :
    j.cos g = j.cos h ↔ ∃ a, g = j.r a * h := by
  rw [cos,cos,QuotientGroup.eq,inv_inv]
  exact exists_congr fun a ↦ (eq_mul_inv_iff_mul_eq.trans eq_comm)

theorem cos_left (a g) : j.cos (j.r a * g) = j.cos g :=
  (j.cos_eq _ _).mpr ⟨_,rfl⟩

theorem cos_mul (g h) : j.cos (g*h) = h⁻¹ • j.cos g := by
  rw [cos,mul_inv_rev]
  rfl

theorem exists_proj (g) : ∃ a, g = j.r a * j.rep (j.cos g) :=
  (j.cos_eq _ _).mp (j.cos_rep _).symm

/-- An equivariant map back to J. Not necessarily normalized. -/
def proj (g) := (j.exists_proj g).choose

theorem decomp (g) : j.r (j.proj g) * j.rep (j.cos g) = g :=
  (j.exists_proj g).choose_spec.symm

theorem proj_rep (i) : j.proj (j.rep i) = 1 := by
  apply j.inj
  apply mul_right_cancel
  rw [j.decomp,j.cos_rep,map_one,one_mul]

theorem proj_left (a g) : j.proj (j.r a * g) = a * j.proj g := by
  apply j.inj
  apply mul_right_cancel
  rw [j.decomp,j.cos_left,map_mul,mul_assoc,j.decomp]

theorem isOpenEmbedding : IsOpenEmbedding j.r :=
  .of_continuous_injective_isOpenMap j.r.continuous j.inj j.openMap

section

variable [IsTopologicalGroup G]

instance : DiscreteTopology j.Cos :=
  QuotientGroup.discreteTopology_iff.mpr j.openMap.isOpen_range

theorem continuous_cos : Continuous j.cos :=
  QuotientGroup.continuous_mk.comp continuous_inv

theorem continuous_proj : Continuous j.proj := by
  have h : Continuous j.rep := continuous_of_discreteTopology
  exact j.isOpenEmbedding.isInducing.continuous_iff.mpr
    ((continuous_id.mul (h.comp j.continuous_cos).inv).congr
      (fun g ↦ ((eq_mul_inv_iff_mul_eq).mpr (j.decomp g)).symm))

end

variable (A : GMod J)

def val (g : G) : (j.Cos → A) →+ A :=
  AddMonoidHom.mk' (fun f ↦ A.ρ (j.proj g) (f (j.cos g)))
    (fun _ _ ↦ map_add _ _ _)

theorem val_eq (g f) :
    j.val A g f = A.ρ (j.proj g) (f (j.cos g)) := rfl

theorem val_rep (i f) : j.val A (j.rep i) f = f i := by
  rw [val_eq,proj_rep,cos_rep,A.act_one]

theorem val_left (a g f) :
    j.val A (j.r a * g) f = A.ρ a (j.val A g f) := by
  rw [val_eq,proj_left,cos_left,A.act_mul,val_eq]

theorem val_mk (f : G → A) (h : ∀ a g, f (j.r a * g) = A.ρ a (f g)) (g) :
    j.val A g (fun i ↦ f (j.rep i)) = f g := by
  rw [val_eq,← h,decomp]

variable [IsTopologicalGroup G]

theorem continuous_val :
    Continuous (fun z : G × (j.Cos → A) ↦ j.val A z.1 z.2) :=
  have ev : Continuous (fun z : (j.Cos → A) × j.Cos ↦ z.1 z.2) :=
    continuous_prod_of_discrete_right.mpr continuous_apply
  A.continuous_act_comp (j.continuous_proj.comp continuous_fst)
    (ev.comp (continuous_snd.prodMk (j.continuous_cos.comp continuous_fst)))

/-- Coinduced module. -/
abbrev co : GMod G where
  carrier := j.Cos → A
  ρ g := AddMonoidHom.mk' (fun f i ↦ j.val A (j.rep i * g) f)
    (fun _ _ ↦ funext fun _ ↦ map_add _ _ _)
  act_one f := funext fun i ↦ show j.val A (j.rep i * 1) f = _ by rw [mul_one,val_rep]
  act_mul g h f := by
    funext i
    change j.val A (j.rep i * (g*h)) f = _
    rw [← mul_assoc]
    exact (j.val_mk A (fun s ↦ j.val A (s*h) f)
      (fun _ _ ↦ by rw [mul_assoc,val_left]) _).symm
  continuous_act := continuous_pi fun _ ↦
    (j.continuous_val A).comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)

theorem val_act (g h x) : j.val A g ((j.co A).ρ h x) = j.val A (g*h) x :=
  j.val_mk A (fun s ↦ j.val A (s*h) x) (fun _ _ ↦ by rw [mul_assoc,val_left]) g

theorem co_act (g x i) : (j.co A).ρ g x i = j.val A (j.rep i * g) x := rfl

theorem finiteP {p : ℕ} (h : A.FiniteP p) : (j.co A).FiniteP p :=
  letI := h.finite
  letI := h.discrete
  let ⟨n,k⟩ := h.killed
  ⟨inferInstance,inferInstance,n,fun _ ↦ funext fun _ ↦ k _⟩

/-- Evaluation at the identity. -/
def eval : GMod.Hom ((j.co A).res j.r) A where
  f := j.val A 1
  cont := (j.continuous_val A).comp (continuous_const.prodMk continuous_id)
  comm a x := by
    rw [GMod.res_act,val_act,one_mul,← val_left,mul_one]

/-- Adjunction unit. -/
def diag (B : GMod G) : GMod.Hom B (j.co (B.res j.r)) where
  f := AddMonoidHom.mk' (fun x i ↦ B.ρ (j.rep i) x)
    (fun _ _ ↦ funext fun _ ↦ map_add _ _ _)
  cont := continuous_pi fun _ ↦ B.continuous_act_const _
  comm g x := funext fun i ↦ by
    change B.ρ (j.rep i) (B.ρ g x) = _
    rw [← B.act_mul]
    exact (j.val_mk (B.res j.r) (fun s ↦ B.ρ s x) (fun _ _ ↦ B.act_mul _ _ _) _).symm

theorem val_diag (B : GMod G) (g x) :
    j.val _ g ((j.diag B).f x) = B.ρ g x :=
  j.val_mk (B.res j.r) (fun s ↦ B.ρ s x) (fun _ _ ↦ B.act_mul _ _ _) _

variable {A} {B C : GMod J}

def map (f : GMod.Hom A B) : GMod.Hom (j.co A) (j.co B) where
  f := AddMonoidHom.mk' (fun x i ↦ f.f (x i)) (fun _ _ ↦ funext fun _ ↦ map_add _ _ _)
  cont := continuous_pi fun _ ↦ f.cont.comp (continuous_apply _)
  comm _ _ := funext fun _ ↦ f.comm _ _

theorem map_apply (f : GMod.Hom A B) (x i) : (j.map f).f x i = f.f (x i) := rfl

theorem eval_map (f : GMod.Hom A B) (x) :
    (j.eval B).f ((j.map f).f x) = f.f ((j.eval A).f x) :=
  (f.comm _ _).symm

theorem map_ses (f : GMod.Hom A B) (g : GMod.Hom B C) (s : SES f.f g.f) :
    SES (j.map f).f (j.map g).f where
  inj _ _ e := funext fun i ↦ s.inj (congrFun e i)
  exact x := by
    constructor
    · intro h
      choose y hy using fun i ↦ (s.exact (x i)).mp (congrFun h i)
      exact ⟨y,funext hy⟩
    · rintro ⟨x,rfl⟩
      exact funext fun _ ↦ s.comp_zero _
  surj y := by
    choose x hx using fun i ↦ s.surj (y i)
    exact ⟨x,funext hx⟩

def pair (e : GMod.Pair A B C) : GMod.Pair (j.co A) (j.co B) (j.co C) where
  mul := biadd (fun x y i ↦ e.mul (x i) (y i))
    (fun _ _ _ ↦ funext fun _ ↦ AddMonoidHom.map_mul₂ _ _ _ _)
    (fun _ _ _ ↦ funext fun _ ↦ map_add _ _ _)
  cont := continuous_pi fun i ↦
    have hx : Continuous (fun z : j.co A × j.co B ↦ z.1 i) := by fun_prop
    have hy : Continuous (fun z : j.co A × j.co B ↦ z.2 i) := by fun_prop
    e.cont.comp (hx.prodMk hy)
  comm _ _ _ := funext fun _ ↦ e.comm _ _ _

theorem eval_pair (e : GMod.Pair A B C) (x y) :
    (j.eval C).f ((j.pair e).mul x y) = e.mul ((j.eval A).f x) ((j.eval B).f y) :=
  (e.comm _ _ _).symm

variable (D : GMod G)

def term (i : j.Cos) : j.co (D.res j.r) →+ D :=
  AddMonoidHom.mk' (fun x ↦ D.ρ (j.rep i)⁻¹ (x i)) (fun _ _ ↦ map_add _ _ _)

theorem term_cos (g x) :
    j.term D (j.cos g) x = D.ρ g⁻¹ (j.val (D.res j.r) g x) := by
  rw [val_eq,GMod.res_act,← D.act_mul]
  exact congrArg (fun a ↦ D.ρ a _) (by
    rw [← mul_right_cancel_iff (a := j.rep (j.cos g)),inv_mul_cancel,mul_assoc,
      decomp,inv_mul_cancel])

theorem term_act (g i x) :
    j.term D i ((j.co (D.res j.r)).ρ g x) =
      D.ρ g (j.term D (g⁻¹ • i) x) := by
  rw [← j.cos_rep i,← j.cos_mul,term_cos,term_cos,val_act,
    mul_inv_rev,← D.act_mul,mul_inv_cancel_left]

/-- Trace. -/
def trace : GMod.Hom (j.co (D.res j.r)) D :=
  letI := Fintype.ofFinite j.Cos
  { f := AddMonoidHom.mk' (fun x ↦ ∑ i, j.term D i x)
      (fun _ _ ↦ by simp only [map_add,Finset.sum_add_distrib])
    cont := continuous_finsetSum _ fun i _ ↦ (D.continuous_act_const _).comp (continuous_apply i)
    comm g x := by
      change ∑ i, j.term D i _ = D.ρ g (∑ i, j.term D i x)
      rw [map_sum]
      exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun i ↦ j.term_act D g i x) }

theorem trace_apply [Fintype j.Cos] (x) :
    (j.trace D).f x = ∑ i, j.term D i x := by
  rename_i t
  obtain rfl : t = Fintype.ofFinite j.Cos := Subsingleton.elim _ _
  rfl

theorem trace_diag (x) :
    (j.trace D).f ((j.diag D).f x) = Nat.card j.Cos • x := by
  let := Fintype.ofFinite j.Cos
  have h (i) : j.term D i ((j.diag D).f x) = x := D.act_inv_act _ _
  rw [j.trace_apply D]
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem trace_supported (x : j.co (D.res j.r)) (i) (h : ∀ k, k ≠ i → x k = 0)
    (hx : (j.trace D).f x = 0) : x i = 0 := by
  let := Fintype.ofFinite j.Cos
  rw [trace_apply, Fintype.sum_eq_single i] at hx
  · exact D.act_injective _ (hx.trans (map_zero _).symm)
  · intro k hk
    change D.ρ _ (x k) = 0
    rw [h k hk,map_zero]

theorem pair_trace (e : GMod.Pair A B (D.res j.r))
    (h : Nondegenerate e.mul) :
    Nondegenerate ((j.pair e).post (j.trace D)).mul := by
  classical
  constructor
  · intro x hx
    funext i
    apply h.left
    intro b
    let y : j.co B := fun k ↦ if k = i then b else 0
    rw [← show y i = b from ite_eq_left rfl]
    apply j.trace_supported D ((j.pair e).mul x y) i _ (hx y)
    intro k hk
    change e.mul _ (y k) = 0
    rw [show y k = 0 from ite_eq_right hk,map_zero]
  · intro y hy
    funext i
    apply h.right
    intro a
    let x : j.co A := fun k ↦ if k = i then a else 0
    rw [← show x i = a from ite_eq_left rfl]
    apply j.trace_supported D ((j.pair e).mul x y) i _ (hy x)
    intro k hk
    change e.mul (x k) _ = 0
    rw [show x k = 0 from ite_eq_right hk,AddMonoidHom.map_one₂]

end Incl

end OAI.GroupTheory.Langlands.GC
