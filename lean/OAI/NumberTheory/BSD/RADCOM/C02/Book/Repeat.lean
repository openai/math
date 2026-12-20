module
public import OAI.NumberTheory.BSD.RADCOM.C02.Lift
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
import OAI.NumberTheory.HeckeWeil.EN.Tensor
import OAI.NumberTheory.HeckeWeil.G.Recode

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.BookData

open OAI.NumberTheory.HeckeWeil Ent AR G ProbabilityTheory

variable {P : Type} {ν : P → ℝ}

/-- A hosted conical geometry, relative Gaussian, anchors free. -/
public structure Entrance (s : Scale) (T : Stage ν) where
  geo : Geo s
  [cone : Conical geo]
  r : Recode (frame s) T.F
  site : Site geo T.X r
  free (A t) : T.h (site (anch geo A t)) = 0
  normal {A} (x y : geo A) :
    displ (site x) (site y) = gaussianReal 0 (dist x y ^ 2).toNNReal

public section
attribute [instance] Entrance.cone
end

variable {s : Scale}

structure Repetitions (s : Scale) where
  n : s.idx → ℕ
  normalization : ∀ i, s.weight i * n i = 1

namespace Repetitions
open Filter

variable (r : Repetitions s) {A B : Reg .single}

lemma cost (A : Reg .single) (i : s.idx) :
    s.cost (fun j => Fin (r.n j) → A ()) i = A.rate := by
  rw [Scale.cost, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, ← mul_assoc,
    r.normalization, one_mul, Reg.rate_single]

abbrev enlarge (A : Reg .single) : Reg s where
  carrier i := Fin (r.n i) → A ()
  bd := ⟨A.rate, Eventually.of_forall fun i => (r.cost A i).le⟩

lemma rate (A : Reg .single) : (r.enlarge A).rate = A.rate :=
  tendsto_nhds_unique (r.enlarge A).tendsto_rate (tendsto_const_nhds.congr'
    (Eventually.of_forall fun i => (r.cost A i).symm))

def map (g : Gate A B) : Gate (r.enlarge A) (r.enlarge B) :=
  fun _ => (Equiv.refl _).arrowCongr (g ())

def zip (A B : Reg .single) :
    Gate (r.enlarge A ×ₑ r.enlarge B) (r.enlarge (A ×ₑ B)) :=
  fun _ => {
    toFun := fun p j => (p.1 j,p.2 j)
    invFun := fun q => (fun j => (q j).1,fun j => (q j).2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

def recode : Recode (frame .single) (frame s) where
  obj := r.enlarge
  map g := (r.map g.down).up
  zip A B := (r.zip A B).up
  start := ⟨fun _ => {
    toFun := fun _ _ => ()
    invFun := fun _ => ()
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }⟩
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par _ _ := rfl
  zip_swap _ _ := rfl
  zip_assoc _ _ _ := rfl
  zip_unitor _ := rfl

lemma prodR {G : Geo s} {C D E : Reg s} (g : Gate D E) (x : G C) (y : G D) :
    ((Gate.refl C).prod g).act (x ⊗ₑ y) = x ⊗ₑ g.act y := by
  rw [Gate.act_prod, Gate.act_refl]

lemma prodL {G : Geo s} {C D E : Reg s} (g : Gate C E) (x : G C) (y : G D) :
    (g.prod (Gate.refl D)).act (x ⊗ₑ y) = g.act x ⊗ₑ y := by
  rw [Gate.act_prod, Gate.act_refl]

def restrict (G : Geo s) : Geo .single where
  Pt A := G (r.enlarge A)
  rate_eq A := (G.rate_eq _).trans (r.rate A)
  on g := (r.map g).act
  cross x y := (r.zip _ _).act (x ⊗ₑ y)
  on_refl x := Gate.act_refl x
  on_trans g h x := Gate.act_trans (r.map g) (r.map h) x
  dist_on g := Gate.dist_act (r.map g)
  dist_cross x x' y y' := by rw [Gate.dist_act, dist_sq_tensor]
  on_prod g h x y := by
    rw [← Gate.act_prod, ← Gate.act_trans, ← Gate.act_trans]
    rfl
  on_swap x y := by
    rw [← Gate.act_swap x y, ← Gate.act_trans, ← Gate.act_trans]
    rfl
  on_assoc x y z := by
    rw [← prodL, ← prodR, ← Gate.act_assoc x y z]
    simp only [← Gate.act_trans]
    rfl
  on_anchor g := Gate.act_anchor (r.map g)
  cross_anchor A B t := by rw [tensor_anchor, Gate.act_anchor]
  control {A B} f {t u} h := by
    let q (i) (a : r.enlarge A i) : r.enlarge B i ≃ r.enlarge B i :=
      Equiv.piCongrRight (fun j => f () (a j))
    let g : Gate (r.enlarge A ×ₑ r.enlarge B) _ := Gate.ctrl q
    have hc : g.act (anch G _ t ⊗ₑ anch G _ u) = anch G _ t ⊗ₑ anch G _ u :=
      G.control q h
    rw [← Gate.act_trans]
    exact (Gate.act_trans g (r.zip A B) _).trans (congrArg _ hc)

instance (G : Geo s) [Conical G] : Conical (r.restrict G) where
  scale {A} := Conical.scale (G := G) (A := r.enlarge A)
  nonpos {A} := Conical.nonpos (G := G) (A := r.enlarge A)
  one {A} := Conical.one (G := G) (A := r.enlarge A)
  mul {A} := Conical.mul (G := G) (A := r.enlarge A)
  dist_scale {A} := Conical.dist_scale (G := G) (A := r.enlarge A)
  radial {A} := Conical.radial (G := G) (A := r.enlarge A)

variable {T : Stage ν}

def reduce (w : Entrance s T) : Entrance .single T where
  geo := r.restrict w.geo
  r := r.recode.trans w.r
  site := {
    apply := w.site.apply
    dist := w.site.dist
    zero := w.site.zero
    act := fun g x => w.site.act (r.map g) x
    tensor := by
      intro A B x y
      change w.site ((r.zip A B).act
        (tensor (G := w.geo) (A := r.enlarge A) (B := r.enlarge B) x y)) = _
      rw [w.site.act, w.site.tensor, Recode.trans_zip, Web.act_seq]
      rfl
  }
  free := fun A => w.free (r.enlarge A)
  normal := w.normal

end Repetitions

public theorem single {T : Stage ν} (n : s.idx → ℕ)
    (h : ∀ i, s.weight i * n i = 1) (w : Entrance s T) :
    Nonempty (Entrance .single T) :=
  ⟨Repetitions.reduce ⟨n,h⟩ w⟩

end OAI.NumberTheory.BSD.RADCOM.BookData
