module

public import OAI.AlgebraicTopology.PathDescent.Gauge

namespace OAI

@[expose] public section

/-! # Checking containment in subgroups. Loop-image generation -/
set_option autoImplicit false
namespace AlgebraicTopology.PathDescent.Transport
open Set Function unitInterval Subgroup
open scoped PathOrder
open Path.Homotopic.Quotient
noncomputable section
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
 [TopologicalSpace Z]
 {G H J : Type*} [Group G] [Group H] [Group J]
variable {S T A : Transport X G} {K : Subgroup G} {u : X → G} {a b : X}

/-- *Open* paths also have transport lying in K. -/
def TakesValuesIn (T : Transport X G) (K : Subgroup G) := ∀ c : Curve X, T.read c ∈ K
/-- K contains image of loops at x, no growth condition on others. -/
def MonodromyIn (T : Transport X G) (x : X) (K : Subgroup G) : Prop := (T.rep x).range ≤ K
/-- Trivial on loops at any point. Useful even for nonconnected subspaces. -/
def TrivialMonodromy (T : Transport X G) : Prop := ∀ x, T.rep x = 1

lemma TakesValuesIn.eval (D : TakesValuesIn T K) {x y : X} (p : PathClass x y) : T.eval p ∈ K := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => exact D p.toContinuousMap
lemma TakesValuesIn.pull (D : TakesValuesIn T K) (r : C(Y, X)) : TakesValuesIn (T.pull r) K := fun c => D (r.comp c)
lemma TakesValuesIn.of_eval (D : ∀ {x y : X} (p : PathClass x y), T.eval p ∈ K) : TakesValuesIn T K := fun c => D (pathClass c)
lemma TakesValuesIn.monodromyIn (D : TakesValuesIn T K) (x : X) :
    MonodromyIn T x K := by rintro _ ⟨p, rfl⟩; exact D.eval (LoopGroup.pathClass p)
lemma MonodromyIn.mem (D : T.MonodromyIn a K) (p : PathClass a a) : T.eval p ∈ K :=
    D ⟨LoopGroup.mk p, rfl⟩
lemma MonodromyIn.iff_pathClass : T.MonodromyIn a K ↔ ∀ p : PathClass a a, T.eval p ∈ K :=
  ⟨MonodromyIn.mem, fun h _ ⟨g, e⟩ => e ▸ h (LoopGroup.pathClass g)⟩
lemma MonodromyIn.of_base (D : T.MonodromyIn a K) (p : PathClass a b) (hp : T.eval p ∈ K) :
    T.MonodromyIn b K := by
  rintro _ ⟨g, rfl⟩
  rw [show T.rep b g = (T.eval p)⁻¹ * T.rep a (changeBasepoint p g) * T.eval p by rw [T.rep_changeBasepoint, MulAut.conj_apply]; group]
  exact K.mul_mem (K.mul_mem (K.inv_mem hp) (D ⟨_, rfl⟩)) hp
lemma MonodromyIn.pull (f : C(Y, X)) (b : Y) (D : T.MonodromyIn (f b) K) :
    (T.pull f).MonodromyIn b K := by
  rintro _ ⟨g, rfl⟩; rw [T.rep_pull]; exact D ⟨_, rfl⟩
lemma MonodromyIn.takesValuesIn_gaugeTransform (P : PathSystem a) (h : T.MonodromyIn a K) :
    (T.gaugeTransform (fun x => T.eval (P x))).TakesValuesIn K := by
  apply TakesValuesIn.of_eval; intro x y p
  rw [(Gauge.gaugeTransform _ _).eval]
  simpa only [eval_trans, eval_symm] using h.mem (P x ◇> p ◇> (P y).symm)
lemma TakesValuesIn.of_base (P : PathSystem a) (h : T.MonodromyIn a K)
    (g : ∀ x, T.eval (P x) ∈ K) : T.TakesValuesIn K := by
  intro c
  rw [(Gauge.gaugeTransform T fun x => T.eval (P x)).symm c]
  exact K.mul_mem (K.mul_mem (K.inv_mem (g _)) (MonodromyIn.takesValuesIn_gaugeTransform P h c)) (K.inv_mem (K.inv_mem (g _)))
lemma TakesValuesIn.gauge (D : TakesValuesIn T K) (E : Gauge u A T) (v : ∀ x, u x ∈ K) :
    TakesValuesIn A K := by
  intro c; rw [E c]; exact K.mul_mem (K.mul_mem (v _) (D c)) (K.inv_mem (v _))
lemma MonodromyIn.gauge (D : MonodromyIn T a K) (E : Gauge u A T) (h : u a ∈ K) :
    MonodromyIn A a K := by
  rintro _ ⟨g, rfl⟩; rw [E.rep]; exact K.mul_mem (K.mul_mem h (D ⟨_, rfl⟩)) (K.inv_mem h)
lemma MonodromyIn.homeomorph (D : X ≃ₜ Y) (R : Transport Y G) :
    (R.pull (homeoMap D)).MonodromyIn a K ↔ R.MonodromyIn (D a) K := by
  refine ⟨fun h => ?_, fun h => h.pull ..⟩
  rintro _ ⟨g, rfl⟩; obtain ⟨g, rfl⟩ := (mapLoops_homeo_bij D a).2 g
  exact h ⟨g, DFunLike.congr_fun (R.rep_pull ..) _⟩
lemma TrivialMonodromy.bot (D : TrivialMonodromy T) (x : X) :
    T.MonodromyIn x ⊥ := by rw [MonodromyIn, D x]; rintro _ ⟨g, rfl⟩; rfl
lemma TrivialMonodromy.iff_pathClass : T.TrivialMonodromy ↔ ∀ (x : X)
    (p : PathClass x x), T.eval p = 1 :=
  ⟨fun D x => D.bot x |>.mem, fun h x => MonoidHom.ext fun g => h x (LoopGroup.pathClass g)⟩
lemma MonodromyIn.bot_iff : T.MonodromyIn a ⊥ ↔ T.rep a = 1 :=
  ⟨fun h => MonoidHom.ext fun x => h ⟨x, rfl⟩, fun e => by rw [MonodromyIn, e]; rintro _ ⟨g, rfl⟩; rfl⟩
lemma TrivialMonodromy.eval (D : T.TrivialMonodromy) : ∀ p : PathClass a a, T.eval p = 1 :=
    D.bot a |>.mem
lemma TrivialMonodromy.eval_eq (D : T.TrivialMonodromy) (p q : PathClass a b) :
    T.eval p = T.eval q := by
  have h := D.eval (p ◇> q.symm)
  simpa only [T.eval_trans, T.eval_symm, mul_inv_eq_one] using h
lemma TrivialMonodromy.of_takesValuesIn (D : T.TakesValuesIn ⊥) : T.TrivialMonodromy :=
    TrivialMonodromy.iff_pathClass.mpr fun _ p => D.eval p
lemma TrivialMonodromy.of_base [PathConnectedSpace X] (D : T.rep a = 1) : T.TrivialMonodromy := by
  intro x; apply MonoidHom.ext; intro g
  have e : T.rep a (changeBasepoint (chosenPathClass a x) g) = 1 := D ▸ rfl
  rw [T.rep_changeBasepoint] at e
  exact (MulAut.conj _).map_eq_one_iff.mp e
lemma TrivialMonodromy.gaugeEquivalent (D : T.TrivialMonodromy) (E : GaugeEquivalent A T) :
    A.TrivialMonodromy := TrivialMonodromy.iff_pathClass.2 fun x p => by
  rw [E.choose_spec.eval, D.eval p]; group
lemma TrivialMonodromy.gauge (D : T.TrivialMonodromy) (E : Gauge u A T) : A.TrivialMonodromy :=
    D.gaugeEquivalent ⟨_, E⟩
lemma TrivialMonodromy.pull (D : T.TrivialMonodromy) (r : C(Y, X)) :
    (T.pull r).TrivialMonodromy := TrivialMonodromy.iff_pathClass.mpr fun _ p =>
  (T.pull_eval ..).trans (D.eval (p.map r))
lemma TrivialMonodromy.homeomorph (D : X ≃ₜ Y) (R : Transport Y G) :
    (R.pull (homeoMap D)).TrivialMonodromy ↔ R.TrivialMonodromy := by
  constructor
  · intro h x; obtain ⟨x, rfl⟩ := D.surjective x
    exact MonodromyIn.bot_iff.1 ((MonodromyIn.homeomorph D R).1 (h.bot _))
  exact fun h => h.pull _
lemma TrivialMonodromy.mapGroup (D : T.TrivialMonodromy) (f : G →* H) :
    (T.mapGroup f).TrivialMonodromy := by intro x; rw [T.rep_mapGroup, D x]; simp
lemma TrivialMonodromy.coboundary (u : X → G) : (Transport.coboundary u).TrivialMonodromy := by
  apply TrivialMonodromy.iff_pathClass.2; intro x p
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  change (u (p 0))⁻¹ * u (p 1) = _; rw [p.source, p.target, inv_mul_cancel]
lemma Gauge.constant (h : Gauge u A T) (p : PathClass a b) :
    u a = A.eval p * u b * (T.eval p)⁻¹ := by rw [h.eval]; group
/-- Expose trivialization with controlled values. -/
lemma TrivialMonodromy.eq_coboundary (P : PathSystem a) (h : TrivialMonodromy T) :
    T = Transport.coboundary (fun x => T.eval (P x)) := by
  apply Transport.ext; funext c
  let p := pathClass c
  have e := h.eval_eq (P (c 0) ◇> p) (P (c 1))
  rw [T.eval_trans] at e
  exact eq_inv_mul_of_mul_eq e

/-- Constant one transport. -/
def trivialTransport (X : Type*) (G : Type*) [TopologicalSpace X] [Group G] : Transport X G where
  read _ := 1
  const _ := rfl
  split _ _ := (one_mul _).symm
  square _ := rfl
lemma TakesValuesIn.eq_trivialTransport (h : TakesValuesIn T ⊥) : T = trivialTransport _ _ :=
    Transport.ext (funext h)
lemma trivialTransport_eval (x y : X) (p : PathClass x y) : (trivialTransport X G).eval p = 1 := by
  induction p using Path.Homotopic.Quotient.ind with | mk a => rfl
lemma trivialTransport_takesValuesIn_bot (X G : Type*) [TopologicalSpace X] [Group G] : (trivialTransport X G).TakesValuesIn ⊥ := fun _ => rfl
lemma coboundary_eq_gaugeTransform (u : X → G) : coboundary u =
    (trivialTransport _ _).gaugeTransform (fun x => (u x)⁻¹) := by
  apply Transport.ext; funext x; simp [coboundary, trivialTransport, gaugeTransform]
lemma eval_coboundary (u : X → G) {x y : X} (p : PathClass x y) : (coboundary u).eval p =
    (u x)⁻¹ * u y := by
  rw [coboundary_eq_gaugeTransform, (Gauge.gaugeTransform _ _).eval, trivialTransport_eval]; simp
lemma TrivialMonodromy.exists_trivialTransport (P : PathSystem a) (h : TrivialMonodromy T) :
    GaugeEquivalent T (trivialTransport _ _) := by
  -- apply `coboundary_eq_gaugeTransform`
  nth_rw 1 [TrivialMonodromy.eq_coboundary P h, coboundary_eq_gaugeTransform]; exact ⟨_, Gauge.gaugeTransform _ _⟩
end
end AlgebraicTopology.PathDescent.Transport

end

end OAI
