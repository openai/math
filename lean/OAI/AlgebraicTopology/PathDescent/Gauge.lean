module

public import OAI.AlgebraicTopology.PathDescent.Generation
public import OAI.AlgebraicTopology.PathDescent.Functoriality

namespace OAI

@[expose] public section

/-!
A gauge acts on transport from x to y by multiplying on the left by v(x) and on the right by
the inverse of v(y). Homotopic maps induce pullbacks related by such a gauge, obtained by
evaluating transport on the homotopy paths.
-/
set_option autoImplicit false
namespace AlgebraicTopology.PathDescent
open Set Function unitInterval
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {G H J : Type*} [Group G] [Group H] [Group J]

/-- An arrow representing a path (in general not relatively-based, so endpoints included below). -/
def pathClass (c : Curve X) : PathClass (c 0) (c 1) := Path.Homotopic.Quotient.mk (asPath c)

def chosenPathClass [PathConnectedSpace X] (a b : X) : PathClass a b :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)
lemma joined_iff_nonempty_pathClass {x y : X} : Joined x y ↔ Nonempty (PathClass x y) :=
  ⟨fun ⟨p⟩ => ⟨Path.Homotopic.Quotient.mk p⟩, fun ⟨a⟩ => (Path.Homotopic.Quotient.mk_surjective a).nonempty⟩

def normalizedPathSystem [PathConnectedSpace X] (x : X) : PathSystem x := by
  classical
  exact fun u => if h : u = x then (refl x).cast rfl h else chosenPathClass x u
lemma normalizedPathSystem_self [PathConnectedSpace X] (x : X) :
    normalizedPathSystem x x = refl x := by simp [normalizedPathSystem]

namespace Transport
variable (T A B : Transport X G)

/-- Evaluate a path (idiomatic wrapper to write endpoints or param paths). -/
abbrev evalPath {x y : X} (p : Path x y) := T.read p.toContinuousMap
lemma evalPath_eval {x y : X} (p : Path x y) : T.evalPath p = T.eval
    (Path.Homotopic.Quotient.mk p) := rfl
lemma trans_evalPath {x y z : X} (p : Path x y) (q : Path y z) : T.evalPath
    (p.trans q) = T.evalPath p * T.evalPath q :=
    T.eval_trans (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.mk _)
lemma symm_evalPath {x y : X} (p : Path x y) : T.evalPath p.symm = (T.evalPath p)⁻¹ :=
    T.eval_symm (Path.Homotopic.Quotient.mk _)

lemma eval_pathClass (c : Curve X) : T.eval (pathClass c) = T.read c := rfl
lemma pull_id : T.pull (ContinuousMap.id X) = T := rfl
lemma pull_comp (r : C(Y, X)) (s : C(W, Y)) : (T.pull r).pull s = T.pull (r.comp s) := rfl
lemma pull_congr (r s : C(Y, X)) (h : ∀ x, r x = s x) :
    T.pull r = T.pull s := by rw [ContinuousMap.ext h]
lemma ext_eval (h : ∀ (x y : X) (a : PathClass x y), T.eval a = A.eval a) : T = A :=
  Transport.ext (funext fun c => h _ _ (pathClass c))

def mapGroup (f : G →* H) : Transport X H where
  read c := f (T.read c)
  const x := by rw [T.const, map_one]
  split := by intro c t; rw [T.split c t, map_mul]
  square := by intro r; rw [← map_mul, T.square, map_mul]

lemma mapGroup_eval (f : G →* H) {x y : X} (a : PathClass x y) : (T.mapGroup f).eval a = f
    (T.eval a) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => rfl
lemma mapGroup_pull (f : G →* H) (r : C(Y, X)) : (T.mapGroup f).pull r = (T.pull r).mapGroup f := rfl
lemma mapGroup_id : T.mapGroup (.id G) = T := rfl
lemma mapGroup_comp (f : G →* H) (g : H →* J) : (T.mapGroup f).mapGroup g = T.mapGroup
    (g.comp f) := rfl
lemma rep_mapGroup (x : X) (f : G →* H) : (T.mapGroup f).rep x = f.comp (T.rep x) :=
  MonoidHom.ext fun g => T.mapGroup_eval f (LoopGroup.pathClass g)
lemma rep_pull (r : C(Y, X)) (x : Y) : (T.pull r).rep x = (T.rep (r x)).comp (mapLoops r x) :=
  MonoidHom.ext fun g => T.pull_eval _ (LoopGroup.pathClass g)
lemma rep_changeBasepoint (x y : X) (a : PathClass x y) (g : LoopGroup X y) : T.rep x
    (changeBasepoint a g) =
    MulAut.conj (T.eval a) (T.rep y g) := by
  change T.eval (a ◇> LoopGroup.pathClass g ◇> a.symm) = _ * _ * _
  rw [T.eval_trans, T.eval_trans, T.eval_symm]; rfl
lemma rep_refl_eq_id [PathConnectedSpace X] (x : X) :
    (basedTransport (normalizedPathSystem x)).rep x = MonoidHom.id _ := by
  apply MonoidHom.ext; intro a
  rw [rep_basedTransport, normalizedPathSystem_self]
  apply LoopGroup.ext; simp

variable {A T B}
def Gauge (v : X → G) (A T : Transport X G) : Prop := ∀ c : Curve X,
  A.read c = v (c 0) * T.read c * (v (c 1))⁻¹

variable (T)
def gaugeTransform (v : X → G) : Transport X G where
  read c := v (c 0) * T.read c * (v (c 1))⁻¹
  const := by intro; simp [T.const]
  split c t := by
    rw [T.split c t]
    simp only [part_apply, Icc.convexComb_zero, Icc.convexComb_one]; group
  square H := by
    suffices ∀ a b c d s t u v : G, a*b = c*d → (s*a*t⁻¹)*(t*b*v⁻¹) = (s*c*u⁻¹)*(u*d*v⁻¹) from
      this _ _ _ _ _ _ _ _ (T.square H)
    intro a b c d s t u v H
    rw [show s*a*t⁻¹*(t*b*v⁻¹) = s*(a*b)*v⁻¹ by group, H]; group

lemma Gauge.gaugeTransform (v : X → G) : Gauge v (T.gaugeTransform v) T := fun _ => rfl
variable {T} {u v w : X → G}

namespace Gauge
variable (D : Gauge v A T)
include D
lemma eval {x y : X} (a : PathClass x y) : A.eval a = v x * T.eval a * (v y)⁻¹ := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => simpa using D a.toContinuousMap
lemma eq_gaugeTransform : A = T.gaugeTransform v := Transport.ext (funext D)
lemma rep (x : X) (g : LoopGroup X x) : A.rep x g = MulAut.conj (v x) (T.rep x g) :=
    D.eval (LoopGroup.pathClass g)

lemma pull (r : C(Y, X)) : Gauge (v ∘ r) (A.pull r) (T.pull r) := fun c => D (r.comp c)
lemma mapGroup (f : G →* H) : Gauge (f ∘ v) (A.mapGroup f) (T.mapGroup f) := by
  intro c; change f (A.read c) = f _ * f _ * (f _)⁻¹; rw [D c]; simp
lemma symm : Gauge (fun x => (v x)⁻¹) T A := by intro c; rw [D c]; group
lemma trans (h : Gauge u T B) : Gauge (fun x => v x * u x) A B := by intro c; rw [D c, h c]; group
lemma of_eq (e : ∀ x, v x = u x) : Gauge u A T := by rwa [← funext e]
variable (T) in
omit D in lemma refl : Gauge (fun _ => (1 : G)) T T := fun c => by simp
omit D in lemma of_eval (h : ∀ {x y} (a : PathClass x y), A.eval a = v x * T.eval a * (v y)⁻¹) : Gauge v A T :=
  fun c => h (pathClass c)
-- form for loops based on two sides of a homotopy using natural comparison, transport.
end Gauge

-- gauge from homotopy
variable {r s : C(Y, X)}
def homotopyPath (H : r.Homotopy s) (x : Y) : Curve X :=
    ⟨fun t => H (t, x), H.continuous.comp (by fun_prop)⟩
lemma homotopyPath_zero (H : r.Homotopy s) (x : Y) : homotopyPath H x 0 = r x := H.map_zero_left x
lemma homotopyPath_one (H : r.Homotopy s) (x : Y) : homotopyPath H x 1 = s x := H.map_one_left x

lemma Gauge.homotopy (T : Transport X G) (H : r.Homotopy s) :
    Gauge (fun x => T.read (homotopyPath H x)) (T.pull r) (T.pull s) := by
  intro c
  change T.read (r.comp c) = _ * T.read (s.comp c) * _
  rw [eq_mul_inv_iff_mul_eq]; let L : ParamSquare X := ⟨fun t => H (t.1, c t.2), H.continuous.comp (by fun_prop)⟩
  rw [show r.comp c = row L 0 from ContinuousMap.ext (fun t => (H.map_zero_left (c t)).symm),
      show s.comp c = row L 1 from ContinuousMap.ext (fun t => (H.map_one_left (c t)).symm)]
  exact T.square L

def GaugeEquivalent (A T : Transport X G) : Prop := ∃ v : X → G, Gauge v A T
namespace GaugeEquivalent
lemma symm (D : GaugeEquivalent A T) : GaugeEquivalent T A := ⟨_, D.choose_spec.symm⟩
lemma trans (D : GaugeEquivalent A T) (F : GaugeEquivalent T B) : GaugeEquivalent A B :=
    ⟨_, D.choose_spec.trans F.choose_spec⟩
lemma refl (T : Transport X G) : GaugeEquivalent T T := ⟨_, Gauge.refl T⟩
lemma pull (D : GaugeEquivalent A T) (r : C(Y, X)) : GaugeEquivalent (A.pull r) (T.pull r) :=
    ⟨_, D.choose_spec.pull r⟩
lemma mapGroup (D : GaugeEquivalent A T) (f : G →* H) : GaugeEquivalent (A.mapGroup f)
    (T.mapGroup f) := ⟨_, D.choose_spec.mapGroup f⟩
lemma homotopic (T : Transport X G) (h : r.Homotopic s) : GaugeEquivalent (T.pull r) (T.pull s) :=
  ⟨_, Gauge.homotopy T (Classical.choice h)⟩
end GaugeEquivalent
lemma gauge_of_conjugate_rep (b : X) (P : PathSystem b) (g : G)
    (h : ∀ p : LoopGroup X b, A.rep b p = MulAut.conj g (T.rep b p)) :
    Gauge (fun x => (A.eval (P x))⁻¹ * g * T.eval (P x)) A T := by
  apply Gauge.of_eval; intro x y p
  have e := h (basedLoop (P x) (P y) p)
  change A.eval (P x ◇> p ◇> (P y).symm) = g * T.eval (P x ◇> p ◇> (P y).symm) * _ at e
  rw [A.eval_trans, A.eval_trans, A.eval_symm, T.eval_trans, T.eval_trans, T.eval_symm] at e
  calc
    _ = (A.eval (P x))⁻¹ * (A.eval (P x) * A.eval p * (A.eval (P y))⁻¹) * A.eval (P y) := by group
    _ = _ := by rw [e]; group

lemma Gauge.recover (b : X) (P : PathSystem b) (T : Transport X G) :
    Gauge (fun x => T.eval (P x)) ((basedTransport P).mapGroup (T.rep b)) T := by
  apply Gauge.of_eval; intro x y p; rw [(basedTransport P).mapGroup_eval, basedTransport_eval]
  change T.eval (P x ◇> p ◇> (P y).symm) = _; rw [T.eval_trans, T.eval_trans, T.eval_symm]
end Transport
end
end AlgebraicTopology.PathDescent

end

end OAI
