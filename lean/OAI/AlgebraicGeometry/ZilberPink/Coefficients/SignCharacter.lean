module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathContinuity

/-!
# The sign character for transport of a square root
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.Sign

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {H J : Hall} (a : H.Aˣ)
variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

/-- Rigidity of continuous square roots. -/
public lemma cross {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (ng : ∀ x, g x ≠ 0) (sq : ∀ x, f x ^ 2 = g x ^ 2) (x y : X) :
    f x * g y = f y * g x := by
  have h : Set.range (fun t => f t / g t) ⊆ {1, -1} := by
    rintro _ ⟨t,rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq t) with e|e <;> simp [e, ng]
  have sub := (isPreconnected_range (hf.div hg ng)).isDiscrete_iff_subsingleton.mp
    (((Set.finite_singleton _).insert _).subset h).isDiscrete
  exact (div_eq_div_iff (ng x) (ng y)).mp (sub (Set.mem_range_self x) (Set.mem_range_self y))

private def E : EtRoot H.A :=
  ⟨2, by decide, a.val, a.isUnit,
    by simpa only [map_ofNat, Nat.cast_ofNat] using (show IsUnit (2 : ℚ) by norm_num).map (algebraMap ℚ H.A)⟩

private abbrev Fiber (s : H.Mark) :=
  Sol (H.loc s).toRingHom (E a).Alg

private lemma sq (s) (u : Fiber a s) : u (E a).root ^ 2 = H.eval s a.val :=
  ((E a).equiv _ u).property

private lemma ne (s) (u : Fiber a s) : u (E a).root ≠ 0 :=
  fun e => (a.isUnit.map (H.eval s)).ne_zero (by rw [← sq a s u, e]; norm_num)

private lemma neg (s) {u v : Fiber a s} (h : u ≠ v) :
    u (E a).root = -v (E a).root :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp ((sq a s u).trans (sq a s v).symm)).resolve_left
    fun e => h (((E a).equiv _).injective (Subtype.ext e))

local notation "PathQ" => Path.Homotopic.Quotient

private lemma start : Nonempty (Fiber a H.zero) := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (H.eval H.zero a.val) (by decide : 0 < 2)
  exact ⟨((E a).equiv _).symm ⟨z,h⟩⟩

private def path (s : H.Mark) : PathQ H.zero s :=
  .mk (PathConnectedSpace.somePath _ _)

private def mark (s : H.Mark) : Fiber a s :=
  (H.sail ((path s).map H.loc)).sol (start a).some

private lemma sail (s t : H.Mark) (p : PathQ s t) :
    (H.sail (p.map H.loc)).sol (mark a s) = mark a t := by
  unfold mark
  rw [Subsingleton.elim (path t) ((path s).trans p), Curves.πpath.map_trans,
    H.sail_trans, Hall.Route.sol_trans, Equiv.trans_apply]

public def root (s : H.Mark) : ℂ := mark a s (E a).root

public lemma root_sq (s) : root a s ^ 2 = H.eval s a.val := sq a s (mark a s)

public lemma root_ne (s) : root a s ≠ 0 := ne a s (mark a s)

public lemma continuous_root : Continuous (root a) :=
  Hall.sail_continuous _ _ (sail a) _

section
variable (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t))

open scoped Classical in
/-- Multiplier of arithmetic continuation, using our continuous root. -/
public def eps : ℤ :=
  if r.sol (mark a s) = mark a t then 1 else -1

public lemma eps_cases : eps a s t r = 1 ∨ eps a s t r = -1 := by
  unfold eps; split <;> simp

public lemma locallyConstant_eps : IsLocallyConstant (eps a s t) := by
  classical
  exact Hall.Route.locallyConstant_sol.comp
    (fun e : Fiber a s ≃ Fiber a t => if e (mark a s) = mark a t then 1 else -1)

private lemma goes :
    (r.sol (mark a s)) (E a).root = eps a s t r * root a t := by
  unfold eps root; split
  · rename_i h; simp [h]
  · rename_i h; simpa using neg a t h

private lemma action (u : Fiber a s) :
    (r.sol u) (E a).root * root a s =
      eps a s t r * root a t * u (E a).root := by
  by_cases h : u = mark a s
  · subst u; rw [goes]; rfl
  rw [neg a s h, neg a t (r.sol.injective.ne h), goes]
  change _ = _ * -root a s
  ring

public lemma eps_trans (v) (p : H.Route (H.loc t) (H.loc v)) :
    eps a s v (r.trans p) = eps a t v p * eps a s t r := by
  apply_fun (fun i : ℤ => (i:ℂ))
  · push_cast
    apply mul_right_cancel₀ (root_ne a v)
    apply mul_right_cancel₀ (root_ne a t)
    rw [← goes, Hall.Route.sol_trans, Equiv.trans_apply, action, goes]
    ring
  · exact Int.cast_injective

public lemma eps_sail (p : PathQ s t) :
    eps a s t (H.sail (p.map H.loc)) = 1 := by
  rw [eps, ite_eq_left (sail a s t p)]

public lemma root_dock (e : H.loc s = H.loc t) :
    root a t = eps a s t (H.dock e) * root a s := by
  have h : root a s = eps a s t (H.dock e) * root a t := by
    rw [← goes, Hall.dock]
    exact (DFunLike.congr_fun (Hall.sol_via (RingHom.id ℂ) (H := H) (y := H.loc t)
      (by rw [e]; intro; rfl) (mark a s)) (E a).root).symm
  rw [h]
  rcases eps_cases a s t (H.dock e) with n|n <;> simp [n]

end

private lemma action_alt {s : X → H.Mark} (hs : Continuous s)
    (u : ∀ x, Fiber a (s x))
    (hu : Continuous (fun x => u x (E a).root)) (x y)
    (r : H.Route (H.loc (s x)) (H.loc (s y))) :
    (r.sol (u x)) (E a).root = eps a (s x) (s y) r * u y (E a).root := by
  apply mul_right_cancel₀ (root_ne a (s x))
  rw [action, mul_assoc, mul_assoc,
    ← cross hu (show Continuous (fun x => root a (s x)) from (continuous_root a).comp hs)
      (fun x => root_ne a (s x)) (fun x => (sq a _ (u x)).trans (root_sq a _).symm) x y]
  ring

public lemma eps_send (f : Hom J H) (b : J.Aˣ) (e : f.ψ a.val = b.val)
    {s : X → H.Mark} {t : X → J.Mark} (hs : Continuous s) (ht : Continuous t)
    (d : ∀ x, f.pt (J.loc (t x)) = H.loc (s x))
    (x y) (r : J.Route (J.loc (t x)) (J.loc (t y))) :
    eps a _ _ (f.send (d x) (d y) r) = eps b (t x) (t y) r := by
  let ρ := (algebraMap J.A (E b).Alg).comp f.ψ
  let g := (E a).lift ρ (E b).root (by
    change (E b).root ^ (E b).n = algebraMap _ _ (f.ψ a.val)
    rw [e]; exact (E b).root_pow)
  have gr : g (E a).root = (E b).root := (E a).lift_root ..
  let u (z : X) : Fiber a (s z) :=
    ⟨(mark b (t z)).toRingHom.comp g.toRingHom, fun v => by
      change mark b (t z) (g (algebraMap _ _ v)) = _
      rw [Sol.commutes, ← d z]; exact Sol.commutes ..⟩
  have ur z : u z (E a).root = root b (t z) := by
    change mark b (t z) (g _) = _; rw [gr]; rfl
  have hu : Continuous (fun z => u z (E a).root) := by
    simp_rw [ur]; exact (continuous_root b).comp ht
  apply Int.cast_injective (α := ℂ)
  apply mul_right_cancel₀ (root_ne b (t y))
  rw [← goes b, ← ur, ← action_alt a hs u hu]
  have h := DFunLike.congr_fun (f.sol_send (d x) (d y) g.toRingHom
    (RingHom.ext g.commutes) r (u x) (mark b (t x)) rfl) (E a).root
  rw [RingHom.comp_apply, Sol.coe_toRingHom, Sol.coe_toRingHom, Sol.coe_toRingHom, gr] at h
  exact h

public lemma eps_pass (f : Pass J H) (b : J.Aˣ) (e : f.ψ a.val = b.val)
    (s t r) :
    eps a _ _ (f.sendLift s t r) = eps b s t r :=
  eps_send a f.toHom b e f.lift.continuous continuous_id (fun x => (f.loc_lift x).symm) s t r

public lemma eps_square (b : H.A) (e : b ^ 2 = a.val)
    (s t r) : eps a s t r = 1 := by
  let g₀ := (E a).lift (algebraMap H.A H.A) b e
  let g := Sol.equivAlgHom g₀
  let v (z : H.Mark) : Sol (H.loc z).toRingHom H.A := ⟨_,fun _ => rfl⟩
  let u (z : H.Mark) : Fiber a z := (v z).comp g
  have hu : Continuous (fun z => u z (E a).root) :=
    (Sol.continuous_apply (g (E a).root)).comp H.loc.continuous
  apply Int.cast_injective (α := ℂ)
  apply mul_right_cancel₀ (ne a t (u t))
  rw [Int.cast_one, one_mul, ← action_alt a (s := fun z => z) continuous_id u hu]
  change EtalePathAction.sol r ((v s).comp g) _ = (v t).comp g _
  rw [EtalePathAction.sol_comp r (v s) g, Sol.comp_apply, Sol.comp_apply]
  exact DFunLike.congr_fun (EtalePathAction.self r (v s)) _

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.Sign
