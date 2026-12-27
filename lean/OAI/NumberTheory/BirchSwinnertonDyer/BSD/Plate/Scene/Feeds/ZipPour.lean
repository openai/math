module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Spout.Spout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fuse

/-!
# Push and Zip

Compatibility of push with a single linear good Zip over field
coefficients. Refactored from the proof of Galois compatibility
in [GalImpl](GalImpl.lean).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
open Sing CategoryTheory AlgebraicGeometry Spout
open scoped Common.Analytic

/-- Passing compatibility across duality, with twists. -/
private lemma dualGal {A : Type} [Field A] (c : Aˣ) (t : ℕ)
    {Y Y' U U' V V' : Type} [AddCommGroup Y'] [Module A Y']
    (g : Y → Y') (h : U → U') (k : V → V')
    (pi : U → Y) (pi' : U' → Y')
    (up : Y → V) (up' : Y' → V')
    (P : Y → Y → A) (P' : Y' →ₗ[A] Y' →ₗ[A] A)
    (Q : V → U → A) (Q' : V' → U' → A)
    (surj : Function.Surjective g)
    (perfect : P'.IsPerfPair)
    (GP : ∀ y z, P' (g y) (g z) = (c⁻¹).val ^ 1 * P y z)
    (GQ : ∀ v x, Q' (k v) (h x) = (c⁻¹).val ^ (t+1) * Q v x)
    (adj : ∀ x y, P y (pi x) = Q (up y) x)
    (adj' : ∀ x y, P' y (pi' x) = Q' (up' y) x)
    (comm : ∀ y, k (up y) = up' (g y))
    (x : U) : g (pi x) = c.val ^ t • pi' (h x) := by
  apply perfect.2.1
  apply LinearMap.ext
  rintro z
  obtain ⟨y,rfl⟩ := surj z
  rw [LinearMap.flip_apply, LinearMap.flip_apply, map_smul, GP, adj', ← comm,
    GQ, adj, pow_one, smul_eq_mul, pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow,
    show c.val * (c⁻¹).val = 1 from c.val_inv, one_pow, one_mul]

variable {k : Type} [Field k]
variable {X E : QP k} {f : X ⟶ E} {t : ℕ}
variable {s r : k →+* ℂ} {A : Type} [Field A] {e : E.space.pt s} {e' : E.space.pt r}

public theorem zip_pour
    (h : (X.scene s).Feeds (E.scene s) t e (f.pt s))
    (h' : (X.scene r).Feeds (E.scene r) t e' (f.pt r))
    (proj : E.Proj) (z : E.space.pt (.id k))
    (hz : E.space.map s rfl z = e)
    (hz' : E.space.map r rfl z = e')
    (q : QP.Zip s r A (pure ())) (c : Aˣ)
    (good : q.Good (fun _ => (c⁻¹).val)) (lin : q.auto () = RingEquiv.refl A) :
    ∀ x, q.abs E () (h.pour A x) = c.val ^ t • h'.pour A (q.abs X () x) := by
  have dim := (E.dim_iff_cdim _ _).mpr h.target
  refine compactify (P := fun X f =>
    ∀ (h : (X.scene s).Feeds (E.scene s) t e (f.pt s))
      (h' : (X.scene r).Feeds (E.scene r) t e' (f.pt r)),
      ∀ x, q.abs E () (h.pour A x) = c.val ^ t • h'.pour A (q.abs X () x)) h proj z hz ?_ h h'
  intro K a f d fac h h'
  let : LinearOrder K.D.I := IsWellOrder.linearOrder WellOrderingRel
  refine dualGal c t (q.abs E ()) (q.abs K.U ()) (q.move K.cache ())
    (h.pour A) (h'.pour A)
    (fun y => ((tap a).pt s).B A ((E.B s A).part 1 y))
    (fun y => ((tap a).pt r).B A ((E.B r A).part 1 y))
    (fun y z => E.pd proj s A y z) (E.pd proj r A)
    (fun v x => K.pd s A v x) (fun v x => K.pd r A v x)
    (Filter.eventually_pure.mp (q.bij (.of E))).surjective (E.pd_perfect proj dim _ A)
    ?_ ?_ (pd_tap h proj hz a fac) (pd_tap h' proj hz' a fac) ?_
  · have m := Filter.eventually_pure.mp (good.pd proj dim)
    rw [lin] at m
    exact m
  · have m := Filter.eventually_pure.mp (good.cachePD K d)
    rw [lin] at m
    exact m
  · intro y
    refine (Filter.eventually_pure.mp (q.natural (tap a)) _).trans ?_
    exact congrArg (((tap a).pt r).B A) ((q.abs E ()).map_part 1 y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
