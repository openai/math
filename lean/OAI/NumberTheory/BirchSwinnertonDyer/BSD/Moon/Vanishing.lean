module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandSections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rectify
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tsen.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tsen.Cover

/-!
# Vanishing of second cohomology over fields

Use Tsen to descend primitives.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Box Plate Land

namespace Tsen

variable {K : Type} [Field K] [Countable K]

section

variable {L : Type} [Field L] [Countable L] [Algebra K L]

variable (A : Box (spec K))

variable (L) in
abbrev co := (pull (projection K L) A).sec

def act (g : Gal(L/K)) : (co L A).Hom (co L A) :=
  A.restrict (flip g) (flip_w g)

lemma restrict_same {X Y Z : Land} (I : Box X) {p : Y ⟶ X} {q : Z ⟶ X}
    {a b : Z ⟶ Y} {e : a ≫ p = q} {e' : b ≫ p = q} (h : a = b)
    (s : (pull p I).sec) :
    I.restrict a e s = I.restrict b e' s := by cases h; rfl

theorem act_act (g h : Gal(L/K)) (s) :
    act A g (act A h s) = act A (g*h) s := by
  unfold act
  rw [restrict_comp]
  apply restrict_same
  exact flip_mul g h

theorem act_res (g : Gal(L/K)) (s) :
    act A g (A.res (projection K L) s) = A.res (projection K L) s :=
  A.restrict_res _ _ s

variable [FiniteDimensional K L] [IsGalois K L]

/-- Invariant sections descend. -/
theorem descends (s : co L A) (h : ∀ g, act A g s = s) :
    ∃ t, A.res (projection K L) t = s := by
  apply A.sec_descent (et K L) (onto K L) s
  intro Z p a b ha hb
  ext z
  let y := z.asArrow
  suffices A.restrict y rfl (A.restrict a ha s) = A.restrict y rfl (A.restrict b hb s) by
    exact DFunLike.congr_fun this (center z.color)
  obtain ⟨g, e, -⟩ := turn (K := K) (y ≫ a) (y ≫ b) (by simp [ha, hb])
  nth_rw 1 [← h g]
  unfold act
  rw [restrict_comp, restrict_comp, restrict_comp]
  apply restrict_same
  exact e

/-- Equivariant labels for the free right action. -/
lemma labels : ∃ k : (spec L).Pt → Gal(L/K),
    ∀ (g : Gal(L/K)) x, g * k (flip g x) = k x := by
  choose r hr using onto K L
  choose k e u using fun x => orbit x _ (hr (projection K L x)).symm
  refine ⟨k, fun g x => u x _ ?_⟩
  dsimp only at e ⊢
  rw [← flip_mul, comp_apply, e, ← comp_apply, flip_w]

lemma slide_at {X Y Z : Land} (I : Box X) {p : Y ⟶ X} {q : Z ⟶ X}
    (a : Z ⟶ Y) (e : a ≫ p = q) (u : I.Loose p)
    (s : (pull p I).sec) (z : Z.Pt) (h : u (a z) = -s (a z)) :
    I.slide a e u z = -(I.restrict a e s z) := by cases e; exact h

/-- 1-cocycles for injectives can be split: first split with values in loose
families (free action on points), then rectify. -/
theorem split_one (inj : A.Inj) (b : Gal(L/K) → co L A)
    (deg : ∀ g, (co L A).Deg 0 (b g))
    (cocycle : ∀ g h, act A g (b h) + b g = b (g*h)) :
    ∃ u : co L A, ∀ g, act A g u - u = b g := by
  obtain ⟨r⟩ := inj.rectifier 0
  obtain ⟨k, e⟩ := labels (K := K) (L := L)
  let u : A.Loose (projection K L) := fun x => - b (k x) x
  refine ⟨r.run _ (et K L) u, fun g => ?_⟩
  have w : A.slide (flip g) (flip_w g) u - u = b g := by
    funext x
    change _ - - b (k x) x = _
    rw [slide_at A _ _ _ (b (k (flip g x))) x rfl, ← e g x, ← cocycle]
    exact neg_sub_neg _ _ |>.trans (add_sub_cancel_left _ _)
  rw [act, r.restrict_run _ _ (et K L), ← map_sub, w, r.apply_sec, (deg g).eq]

/-- Use Tsen to split 2-cocycles. -/
theorem split_two (c1 : COne K) (e : co L A ≃+ Additive Lˣ)
    (equivariance : ∀ g s, (e (act A g s)).toMul.val = g (e s).toMul.val)
    (c : Gal(L/K) → Gal(L/K) → co L A)
    (cocycle : ∀ g h i,
      act A g (c h i) + c g (h*i) = c g h + c (g*h) i) :
    ∃ u : Gal(L/K) → co L A, ∀ g h,
      act A g (u h) + u g = c g h + u (g*h) := by
  let v (s : co L A) := (e s).toMul.val
  have va (s t) : v (s+t) = v s * v t := by simp [v]
  have ve (g s) : v (act A g s) = g (v s) := equivariance g s
  have vi : Function.Injective v := fun _ _ h => e.injective
    (Additive.toMul.injective (Units.ext h))
  obtain ⟨u, eq⟩ := Tsen.split c1 (fun g h => (e (c g h)).toMul) fun g h i => by
    change g (v _) * v _ = v _ * v _
    rw [← ve, ← va, cocycle, va]
  let t g := e.symm (.ofMul (u g))
  have vt g : v (t g) = (u g).val := by simp [v, t]
  exact ⟨t, fun g h => vi (by rw [va, ve, vt, vt, va, vt, eq])⟩

/-- Descend a degree-one primitive via two splittings. -/
theorem descend (ha : A.RawSingle 0) (c1 : COne K)
    (e : co L A ≃+ Additive Lˣ)
    (equivariance : ∀ g s, (e (act A g s)).toMul.val = g (e s).toMul.val)
    (z : A.resolve.sec) (y : co L A.resolve)
    (dy : (co L A.resolve).d y = A.resolve.res (projection K L) z)
    (lift : ∀ g, ∃ b, (co L A.resolve).Deg 0 b ∧
      (co L A.resolve).d b = act A.resolve g y - y) :
    A.resolve.sec.Boundary z := by
  let D := co L A.resolve
  choose b deg db using lift
  let p := rs (rp (projection K L) A.embed)
  have equiv g t : p (act A g t) = act A.resolve g (p t) :=
    rs_restrict _ _ _ _
  -- The defect of b is a 2-cocycle valued in sections of A.
  have step g h : ∃ t, p t = act A.resolve g (b h) + b g - b (g*h) := by
    have d := (((act A.resolve g).deg₀ (deg h)).add (deg g)).sub (deg (g*h))
    obtain ⟨t, ht⟩ := ha.exists_embed_sec _ d (by
      rw [DG.Cycle, map_sub, map_add, DG.Hom.d_apply₀, db, db, db, map_sub, act_act]
      abel)
    exact ⟨t, sec.ext ht⟩
  choose c pc using step
  have pi : Function.Injective p := fun _ _ e =>
    sec.ext fun x => A.monic_embed _ (DFunLike.congr_fun e x)
  obtain ⟨w, hw⟩ := split_two A c1 e equivariance c fun g h i => by
    apply pi
    simp only [map_add, equiv, pc, map_sub, act_act, mul_assoc]
    abel
  -- Correct b.
  let b' (g : Gal(L/K)) := b g - p (w g)
  have db' (g) : D.d (b' g) = act A.resolve g y - y := by
    have h : D.Cycle (p (w g)) := sec.ext fun x => ha.cycle_embed _ _
    unfold b'
    rw [map_sub, h, sub_zero, db]
  have deg' (g) : D.Deg 0 (b' g) :=
    (deg g).sub (sec.deg_iff.mpr fun _ => ha.deg_embed _ _)
  obtain ⟨u, hu⟩ := split_one _ (inj_resolve A) b' deg' fun g h => by
    unfold b'
    rw [map_sub, sub_add_sub_comm, ← equiv, ← map_add, hw, map_add, pc]
    abel
  -- Correct y and descend.
  have inv g : act A.resolve g (y - D.d u) = y - D.d u := by
    have h := db' g
    rw [← hu, map_sub, DG.Hom.d_apply₀] at h
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, h]
  obtain ⟨t, ht⟩ := descends _ _ inv
  refine ⟨t, injective_res_of_surjective _ (onto K L) ?_⟩
  rw [← DG.Hom.d_apply₀, ht, map_sub, D.d_d, dy, sub_zero]

end

/-- Solve finitely many primitive problems after an étale cover. -/
theorem simultaneous {X : Land} (I : Box X) {J : Type} [Finite J] (s : J → I.sec)
    (b : ∀ j x, (I.stalk x).Boundary (s j x)) :
    ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧
      ∀ j, (pull f I).sec.Boundary (I.res f (s j)) := by
  classical
  have step (S : Finset J) :
      ∃ (Y : Land) (f : Y ⟶ X), Et f ∧ Function.Surjective f ∧
        ∀ j ∈ S, (pull f I).sec.Boundary (I.res f (s j)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨X, 𝟙 X, Et.id _, Function.surjective_id, by simp⟩
    | @insert j S _ ih =>
      obtain ⟨Y, f, ef, sf, h⟩ := ih
      obtain ⟨Z, g, eg, sg, e⟩ :=
        patch_primitive (s := I.res f (s j)) (fun y => b j (f y))
      refine ⟨Z, g ≫ f, eg.comp ef, sf.comp sg, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hip
      · exact e
      exact ((pull f I).res g).boundary (h k hip)
  let := Fintype.ofFinite J
  simpa only [Finset.mem_univ, forall_true_left] using step Finset.univ

/-- Two local exactness steps, over finite Galois extensions. -/
theorem arrange (A : Box (spec K)) (ha : A.RawSingle 0)
    (z : A.resolve.sec) (deg : A.resolve.sec.Deg 2 z)
    (cl : A.resolve.sec.Cycle z) :
    ∃ (L : Type) (_ : Field L) (_ : Countable L) (_ : Algebra K L),
      FiniteDimensional K L ∧ IsGalois K L ∧
      ∃ y : co L A.resolve, (co L A.resolve).d y = A.resolve.res (projection K L) z ∧
        ∀ g, ∃ b, (co L A.resolve).Deg 0 b ∧
          (co L A.resolve).d b = act A.resolve g y - y := by
  let I := A.resolve
  obtain ⟨X, p, ep, sp, b⟩ := ha.patch (by decide) deg cl
  -- A first extension to find y.
  obtain ⟨M, _, _, _, _, _, q, w⟩ := refine_cover p ep sp
  have b' := (I.restrict q w).boundary b
  rw [restrict_res] at b'
  obtain ⟨y, dy, hy⟩ := b'.lift_deg ((I.res _).deg₀ deg)
  let s (g : Gal(M/K)) := act I g y - y
  have d g : (co M I).Deg 1 (s g) := ((act I g).deg₀ dy).sub dy
  have c g : (co M I).Cycle (s g) := by
    unfold DG.Cycle s
    rw [map_sub, DG.Hom.d_apply₀, hy, act_res, sub_self]
  -- Now solve simultaneously the primitive problems g y - y.
  obtain ⟨Y, r, er, sr, h⟩ := simultaneous _ s fun g x =>
    ha.boundary (by decide) (sec.deg_iff.mp (d g) x) (sec.cycle_iff.mp (c g) x)
  obtain ⟨L, _, _, _, _, _, a, e⟩ :=
    refine_cover _ (er.comp (et K M)) ((onto K M).comp sr)
  let v := a ≫ r
  have w : v ≫ projection K M = projection K L := e
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    I.restrict v w y, ?_, fun g => ?_⟩
  · rw [DG.Hom.d_apply₀, hy, restrict_res]
  obtain ⟨g', comm, -⟩ := turn (K := K) v (flip g ≫ v)
    (by rw [Category.assoc (flip g), w, flip_w])
  have t : act I g (I.restrict v w y) = I.restrict v w (act I g' y) := by
    unfold act
    rw [restrict_comp, restrict_comp]
    apply restrict_same
    exact comm.symm
  have bb := (I.restrict a e).boundary
    (show (pull _ I).sec.Boundary (I.restrict r rfl (s g')) from h g')
  rw [restrict_comp] at bb
  rw [t, ← map_sub]
  exact bb.lift_deg ((I.restrict v w).deg₀ (d g'))

end Tsen

open Tsen

/-- Vanishing in field H² for a units sheaf. -/
public theorem Box.field_two_zero {K : Type} [Field K] [Countable K]
    {A : Box (spec K)} (ha : A.RawSingle 0)
    (units : ∀ (L : Type) [Field L] [Countable L] [Algebra K L]
      [FiniteDimensional K L] [IsGalois K L],
      let f := specMap (algebraMap K L)
      Et f → ∃ e : (pull f A).sec ≃+ Additive Lˣ,
        ∀ (g : spec L ⟶ spec L) (w : g ≫ f = f) (s : (pull f A).sec),
          (e (A.restrict g w s)).toMul.val = g.ring (e s).toMul.val)
    (k : Type) [Field k] [IsAlgClosed k] [Algebra k K]
    (le : Algebra.trdeg k K ≤ 1)
    {z : constant _ ℤ ⟶ A} (hz : Deg 2 z) : z = 0 := by
  obtain ⟨u, hu, repr⟩ := hz.exists_rep
  obtain ⟨L, _, _, _, _, _, y, dy, lift⟩ :=
    arrange A ha (atOne u) (atOne.deg₀ hu.deg) (atOne.cycle hu.cyc)
  obtain ⟨e, he⟩ := units L (et K L)
  have b := descend A ha (c_one le) e
    (fun g s => (he _ _ _).trans (flip_ring g _)) _ y dy lift
  have b' := fromInt.boundary b
  rw [fromInt_atOne] at b'
  apply (cancel_mono (dcl A.embed)).mp
  rw [← repr, dcl_zero_of_boundary b', Limits.zero_comp]

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
