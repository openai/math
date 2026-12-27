module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.SpaceDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Sub

/-!
## Banach objects and relabeling

A reiso is an isometric identification covering a relabeling: in particular,
it preserves the ball parts exactly. It transports arrows, their operator costs
(up to scale), and the space lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P3.Vol.Ban
open Probe

universe u
variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

/-- An isometric relabeling. -/
structure Reiso (σ : P.Relabel) (X Y : Ban 𝕜 P) extends σ.Iso X.obj Y.obj where
  part_ball (r : ℝ) : toIso.part (X.ball r) = Y.ball r
  conj_scalar (a : 𝕜) : toIso.conj toIso (X.scalar a) = Y.scalar a

namespace Reiso

attribute [simp] part_ball conj_scalar

variable {σ τ : P.Relabel} {X X' X'' Y Y' Y'' Z Z' : Ban 𝕜 P}
variable (e : Reiso σ X Y) (d : Reiso σ X' Y')

@[ext] theorem ext {e e' : Reiso σ X Y} (h : e.toIso = e'.toIso) : e = e' := by
  cases e; cases e'; cases h; rfl

def symm : Reiso σ⁻¹ Y X where
  toIso := e.toIso.symm
  part_ball r := by rw [Relabel.Iso.part_symm, ← e.part_ball]; exact OrderIso.symm_apply_apply ..
  conj_scalar a := by rw [Relabel.Iso.conj_symm, ← e.conj_scalar]; exact AddEquiv.symm_apply_apply ..

@[simp] theorem symm_toIso : e.symm.toIso = e.toIso.symm := rfl

def refl (X : Ban 𝕜 P) : Reiso 1 X X where
  toIso := Relabel.Iso.refl _
  part_ball := by simp
  conj_scalar := by simp

def trans (p : Reiso τ Y Z) : Reiso (τ * σ) X Z where
  toIso := e.toIso.trans p.toIso
  part_ball := by simp
  conj_scalar := by simp

def cast (h : σ = τ) : Reiso τ X Y := h ▸ e

@[simp] theorem refl_toIso : (refl X).toIso = Relabel.Iso.refl _ := rfl

@[simp] theorem trans_toIso (p : Reiso τ Y Z) :
    (e.trans p).toIso = e.toIso.trans p.toIso := rfl

@[simp] theorem cast_toIso (h : σ = τ) :
    (e.cast h).toIso = e.toIso.cast h := by subst h; rfl

def arrowFun (f : X ⟶ X') : Y ⟶ Y' where
  hom := e.conj d.toIso f.hom
  linear a := by
    rw [← e.conj_scalar, ← d.conj_scalar, ← Relabel.Iso.conj_comp, ← Relabel.Iso.conj_comp]
    congr 1
    exact f.linear a

def arrow : (X ⟶ X') ≃ₗ[𝕜] (Y ⟶ Y') where
  toFun := e.arrowFun d
  invFun := e.symm.arrowFun d.symm
  left_inv := by intro f; apply hom_ext; simp [arrowFun]
  right_inv := by intro f; apply hom_ext; simp [arrowFun]
  map_add' := by intros; apply hom_ext; simp [arrowFun]
  map_smul' a f := by
    change _ = a • _
    apply hom_ext
    simp only [smul_hom, arrowFun]
    rw [Relabel.Iso.conj_comp _ d.toIso, d.conj_scalar]

@[simp] theorem arrow_hom (f : X ⟶ X') :
    (e.arrow d f).hom = e.conj d.toIso f.hom := rfl

@[simp] theorem arrow_id :
    e.arrow e (𝟙 _) = 𝟙 _ := hom_ext (Relabel.Iso.conj_id _)

theorem arrow_comp (c : Reiso σ X'' Y'') (f : X ⟶ X') (g : X' ⟶ X'') :
    e.arrow c (f ≫ g) = e.arrow d f ≫ d.arrow c g :=
  hom_ext (e.conj_comp d.toIso c.toIso ..)

def oper : End X ≃ₐ[𝕜] End Y :=
  AlgEquiv.ofLinearEquiv (e.arrow e) e.arrow_id (fun _ _ => e.arrow_comp e e _ _)

@[simp] theorem arrow_symm : e.symm.arrow d.symm = (e.arrow d).symm :=
  LinearEquiv.ext fun _ => rfl

@[simp] theorem arrow_refl (f : X ⟶ X') :
    (refl X).arrow (refl X') f = f := by apply hom_ext; simp

@[simp] theorem arrow_trans (p : Reiso τ Y Z) (q : Reiso τ Y' Z') (f : X ⟶ X') :
    (e.trans p).arrow (d.trans q) f = p.arrow q (e.arrow d f) := by apply hom_ext; simp

@[simp] theorem arrow_cast (h : σ = τ) :
    (e.cast h).arrow (d.cast h) = e.arrow d := by subst h; rfl

theorem ocost_arrow [P.Saturated] (f : X ⟶ X') (t : ℝ) :
    ocost (e.arrow d f) t = σ.scale * ocost f t := by
  rw [ocost_eq, ocost_eq, ← d.h_part,
    Relabel.Iso.part_image e.toIso]
  simp

theorem stable {S : Subobject X.obj} (h : X.Stable S) : Y.Stable (e.sub S) := by
  intro a
  rw [← e.conj_scalar, ← Relabel.Iso.sub_push]
  exact e.sub.monotone (h a)

@[simp] theorem part_cl (A : X.obj.Part) :
    e.part (X.gauge.cl A) = Y.gauge.cl (e.part A) := by
  simp [Balls.cl]

@[simp] theorem closed_part_iff (A : X.obj.Part) :
    Y.gauge.Closed (e.part A) ↔ X.gauge.Closed A := by
  unfold Balls.Closed; rw [← e.part_cl]; exact e.part.le_iff_le

@[simp] theorem closed_iff (S : Subobject X.obj) :
    Y.gauge.IsClosed (e.sub S) ↔ X.gauge.IsClosed S := by simp [Balls.IsClosed]

def space : X.Space ≃o Y.Space where
  toFun S := ⟨e.sub S.sub, e.stable S.stable, (e.closed_iff _).mpr S.closed⟩
  invFun T := ⟨e.symm.sub T.sub, e.symm.stable T.stable, (e.symm.closed_iff _).mpr T.closed⟩
  left_inv S := by apply Space.ext; simp
  right_inv T := by apply Space.ext; simp
  map_rel_iff' := e.sub.le_iff_le

@[simp] theorem sub_space (S : X.Space) :
    (e.space S).sub = e.sub S.sub := rfl

@[simp] theorem part_space (S : X.Space) :
    (e.space S).part = e.part S.part := by simp [Space.part]

@[simp] theorem space_symm : e.symm.space = e.space.symm := by
  apply OrderIso.ext
  funext S
  exact Space.ext rfl

@[simp] theorem space_refl (S : X.Space) :
    (refl X).space S = S := by apply Space.ext; simp

@[simp] theorem space_trans (p : Reiso τ Y Z) (S : X.Space) :
    (e.trans p).space S = p.space (e.space S) := by apply Space.ext; simp

@[simp] theorem space_cast (h : σ = τ) : (e.cast h).space = e.space := by subst h; rfl

include e in
theorem rank_eq : Y.rank = σ.scale * X.rank := by
  unfold rank Banach.rank
  simp_rw [ENNReal.mul_iInf_of_ne σ.scale_ne_zero ENNReal.coe_ne_top]
  refine iInf_congr fun b => iInf_congr fun _ => ?_
  rw [← mul_div_assoc, ← e.h_part, e.part_ball, e.part_ball]

def restrict {S : X.Space} {T : Y.Space} (h : e.space S = T) : Reiso σ S.obj T.obj where
  toIso := e.toIso.restrict ((e.sub_space S).symm.trans (congrArg Space.sub h))
  part_ball r := by
    erw [Space.obj_ball, Space.obj_ball, Relabel.Iso.part_preimage _ e.toIso, Space.ι_hom, Space.ι_hom,
      Relabel.Iso.restrict_conj, e.part_ball]
  conj_scalar a := by
    rw [← cancel_mono T.ι.hom, T.ι.comm]
    erw [Space.ι_hom,
      ← Relabel.Iso.restrict_conj e.toIso ((e.sub_space S).symm.trans (congrArg Space.sub h)),
      ← Relabel.Iso.conj_comp,
      ← e.conj_scalar, ← Relabel.Iso.conj_comp, ← Space.ι_hom, S.ι.comm]
    rfl

theorem rank_space (S : X.Space) :
    (e.space S).rank = σ.scale * S.rank := (e.restrict (S := S) rfl).rank_eq

theorem space_range (f : X ⟶ X') :
    d.space (range f) = range (e.arrow d f) := by
  apply Space.ext
  rw [← Subobject.part_injective.eq_iff, sub_space, Relabel.Iso.sub_part, sub_range, sub_range]
  rw [Balls.part_closure, Balls.part_closure, part_cl, arrow_hom,
    ← Relabel.Iso.sub_image e.toIso, Relabel.Iso.sub_part]

theorem rk_arrow (f : X ⟶ X') :
    rk (e.arrow d f) = σ.scale * rk f := by
  unfold rk
  rw [← space_range, rank_space]

variable {I : Type} [Finite I] {S T : I → Ban 𝕜 P}
variable (v : ∀ i, Reiso σ (S i) (T i))

def pi : Reiso σ (Ban.pi S) (Ban.pi T) where
  toIso := Relabel.Iso.pi (fun i => (v i).toIso)
  part_ball r := by
    have eq (X : I → Ban 𝕜 P) : (Ban.pi X).ball r = RAb.Part.pi (fun i => (X i).ball r) := by
      ext; simp [RAb.Part.pi_apply,pi_ball]
    erw [eq, eq, Relabel.Iso.part_pi]
    simp
  conj_scalar a := by
    rw [Relabel.Iso.conj_eq_iff_app]
    intro U x
    funext i
    erw [pi_scalar, Relabel.Iso.pi_app, Relabel.Iso.pi_app, pi_scalar]
    exact (Relabel.Iso.conj_eq_iff_app ..).mp ((v i).conj_scalar a) _

theorem pi_toIso : (pi v).toIso = Relabel.Iso.pi (fun i => (v i).toIso) := rfl

theorem arrow_π (i : I) : (pi v).arrow (v i) (π S i) = π T i :=
  hom_ext (Relabel.Iso.conj_proj (fun i => (v i).toIso) i)

theorem arrow_ι (i : I) : (v i).arrow (pi v) (ι S i) = ι T i := by
  classical
  apply pi_ext
  intro j
  rw [ι_π, ← arrow_π v j, ← arrow_comp, ι_π]
  split
  · subst j; simp
  · simp

end Reiso

/-- An action by isometric relabelings. -/
structure Reaction {G : Type*} [Monoid G] (ρ : G →* P.Relabel) (X : Ban 𝕜 P)
    extends Relabel.Action ρ X.obj where
  part_ball (g : G) (r : ℝ) : (act g).part (X.ball r) = X.ball r
  conj_scalar (g : G) (a : 𝕜) : (act g).conj (act g) (X.scalar a) = X.scalar a

namespace Reaction

attribute [simp] part_ball conj_scalar

variable {G : Type*} [Monoid G] {ρ : G →* P.Relabel} {X : Ban 𝕜 P}
  (x : Reaction ρ X)

def reiso (g : G) : Reiso (ρ g) X X := ⟨x.act g,x.part_ball g,x.conj_scalar g⟩

@[simp] theorem reiso_toIso (g : G) : (x.reiso g).toIso = x.act g := rfl

theorem reiso_one : x.reiso 1 = (Reiso.refl X).cast (map_one ρ).symm := by
  apply Reiso.ext; simpa using x.act_one

theorem reiso_mul (g h : G) :
    x.reiso (g * h) = ((x.reiso h).trans (x.reiso g)).cast (map_mul ρ g h).symm := by
  apply Reiso.ext; simpa using x.act_mul g h

def oper : G →* (End X ≃ₐ[𝕜] End X) where
  toFun g := (x.reiso g).oper
  map_one' := by
    apply AlgEquiv.ext
    intro f
    change (x.reiso 1).arrow (x.reiso 1) f = f
    simp [x.reiso_one]
  map_mul' g h := by
    apply AlgEquiv.ext
    intro f
    change (x.reiso (g*h)).arrow (x.reiso (g*h)) f =
      (x.reiso g).arrow (x.reiso g) ((x.reiso h).arrow (x.reiso h) f)
    simp [x.reiso_mul]

def spacePerm : G →* Equiv.Perm X.Space where
  toFun g := (x.reiso g).space.toEquiv
  map_one' := by
    apply Equiv.ext; intro S
    change (x.reiso 1).space S = S
    simp [x.reiso_one]
  map_mul' g h := by
    apply Equiv.ext; intro S
    change (x.reiso (g*h)).space S = (x.reiso g).space ((x.reiso h).space S)
    simp [x.reiso_mul]

def operPerm : G →* Equiv.Perm (End X) where
  toFun g := (x.oper g).toEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

@[simp] theorem operPerm_apply (g : G) (f : End X) :
    x.operPerm g f = x.oper g f := rfl

@[simp] theorem spacePerm_apply (g : G) (S : X.Space) :
    x.spacePerm g S = (x.reiso g).space S := rfl

@[simp] theorem oper_asHom (g : G) (f : End X) :
    (x.oper g f).asHom = (x.reiso g).arrow (x.reiso g) f.asHom := rfl

end Reaction
end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
