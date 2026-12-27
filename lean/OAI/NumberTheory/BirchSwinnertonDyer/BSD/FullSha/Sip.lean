module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Booth

/-!
# Model-local point control
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


open AlgebraicGeometry CategoryTheory
open IsLocalRing LiftTest

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

namespace OnePole.Water

variable (W : Water R)

abbrev patchMap : W.clear ⟶ Line R := W.patch.ι ≫ W.p


instance [IsNoetherianRing R] : Etale W.patchMap.scheme.left := by
  have eq : W.patchMap.scheme.left = W.patch.ι.scheme.left ≫ W.p.scheme.left := by
    rw [patchMap, Sch.scheme_comp]; rfl
  have : Flat W.patchMap.scheme.left := by rw [eq]; infer_instance
  have : LocallyOfFinitePresentation W.patchMap.scheme.left := by rw [eq]; infer_instance
  suffices FormallyUnramified W.patchMap.scheme.left from .of_formallyUnramified_of_flat _
  rw [← infinitesimal_unramified, uniqueness_iff]
  intro A B _ _ _ _ i hi a x y e h
  apply Subtype.ext
  refine W.ext x.property e ?_
  have ker : RingHom.ker i ≤ RingHom.ker (residue A) :=
    fun _ hz => (residue_eq_zero_iff _).mpr (fun hu => (hu.map i).ne_zero hz)
  obtain ⟨j, hj⟩ : ∃ j : B →+* _, j.comp i = residue A := ⟨_, i.liftOfSurjective_comp hi.1 ⟨_, ker⟩⟩
  have g : j.comp (i.comp a) = (residue A).comp a := by rw [← RingHom.comp_assoc, hj]
  have t := congrArg (W.E.map j g) (congrArg Subtype.val h)
  exact (W.E.map_map_eq (hj := g) (hi := rfl) hj x.val).symm.trans
    (t.trans (W.E.map_map_eq (hi := rfl) hj y.val))


variable [IsDomain S] [ValuationRing S] {a : R →+* S}
variable (K : Type) [Field K] [Algebra S K] [IsFractionRing S K]

lemma fill {b : R →+* K} (e : (algebraMap S K).comp a = b) :
    LiftAt W.p _ e := by
  have h : UniversallyClosed W.p.scheme.left := by infer_instance
  rw [UniversallyClosed.eq_valuativeCriterion, ← valuative_existence] at h
  subst b
  exact (valuative.existence_iff W.p).mp h.1 _ _ _ (valPair_algebraMap _) _

include K in
lemma sip [IsAlgClosed K] [IsNoetherianRing R]
    (p : W.E.pt a) (hs : W.Safe a (W.val p))
    [IsLocalRing T] (i : S →+* T) [IsLocalHom i]
    (v : S) (e : i (W.val p) = i v) :
    ∃ p', W.val p' = v ∧ W.E.map i rfl p' = W.E.map i rfl p := by
  obtain ⟨p', eq, h⟩ := W.patchMap.val_lift K (f := a) i rfl v (W.clear.map i rfl ⟨p, hs⟩)
    (e.symm.trans (W.val_map _ i rfl).symm)
  exact ⟨_, eq, congrArg Subtype.val h⟩

end OnePole.Water

namespace Surface.Outflow.Booth

open OnePole Model

variable {X : Surface} {f : R →+* X.K} {q : Nat.Primes} {u : Above q}
variable {O : X.Outflow f} (B : O.Booth) (D : O.M.Pod u)

abbrev give (p : O.W.E.pt D.a) : X.I → Qbar := u.inc ∘ O.answer B.d p

lemma transfer (p : O.W.E.pt D.a) :
    O.answer B.d (O.W.E.map _ D.w p) = B.give D p :=
  funext (O.answer_map B.d p _ D.w)

lemma mem_local (v : u.VR) (y) :
    y ∈ B.pool.ans (u.inc v) ↔ ∃ p, O.W.val p = v ∧ B.give D p = y := by
  refine B.mem.trans ⟨?_, ?_⟩
  · rintro ⟨p, h, rfl⟩
    obtain ⟨p', e, rfl⟩ := O.W.fill Qbar D.w v p h
    exact ⟨p', e, (B.transfer D p').symm⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨_, O.W.val_map p _ D.w, B.transfer D p⟩

lemma val_local (p : O.W.E.pt D.a) :
    B.pool.val (B.give D p) = D.equiv (O.image p) := by
  rw [← B.transfer]
  exact (B.val_answer _).trans (congrArg O.M.generic (O.x.naturality _ D.w p))

lemma near_safe (v : u.VR) (hs : O.W.Safe D.a v)
    {w} (hw : u.abs (w-u.inc v) < 1) :
    ∃ w', O.W.Safe D.a w' ∧ u.inc w' = w := by
  obtain ⟨w, rfl⟩ : ∃ w', u.inc w' = w :=
    ⟨⟨w, show u.abs w ≤ 1 by simpa using u.add_le hw.le (u.inc_abs v)⟩, rfl⟩
  exact ⟨w, O.W.safe_congr ((u.residue_VR ..).mpr hw).symm hs, rfl⟩

lemma small_safe {v} (hv : u.abs v < 1) : ∃ v', O.W.Safe D.a v' ∧ u.inc v' = v :=
  near_safe D _ (O.W.start D.a) (by simpa)

lemma image_zero (p : O.W.E.pt D.a) (h : O.W.val p = 0) :
    O.image p = 0 := by
  apply (O.M.G.map_bijective_valuation D.w).1
  rw [map_zero]
  exact (O.x.naturality _ D.w p).symm.trans
    (O.flow.zero (algebraMap _ Qbar) _ ((O.W.val_map p _ D.w).trans (by rw [h, map_zero])))

variable [IsNoetherianRing R]

lemma refresh (p : O.W.E.pt D.a) (hs : O.W.Safe D.a (O.W.val p))
    [IsLocalRing T] (k : u.VR →+* T) [IsLocalHom k]
    (w) (h : k w = k (O.W.val p)) :
    ∃ p', O.W.val p' = w ∧ D.reduce k (O.image p') = D.reduce k (O.image p) := by
  obtain ⟨p', e, t⟩ := O.W.sip Qbar p hs k w h.symm
  refine ⟨p', e, (O.x.naturality k rfl p').symm.trans ?_⟩
  rw [t]
  exact O.x.naturality ..

include D in
lemma zero {v} (hv : u.abs v < 1) {y} (hy : y ∈ B.pool.ans v) :
    X.Close u (u.abs v) (B.pool.val y) 0 := by
  obtain ⟨v, hs, rfl⟩ := small_safe D hv
  obtain ⟨p, rfl, rfl⟩ := (B.mem_local D _ _).mp hy
  obtain ⟨T, _, _, k, _, h⟩ := u.exists_ball_reduction (u.abs.nonneg _) hv
  obtain ⟨p', e, t⟩ := refresh D p hs k 0 ((h _ _).mpr (by simp))
  rw [B.val_local, ← map_zero D.equiv, D.close_iff hv k h, ← t, image_zero D p' e]

lemma sol (z : O.J.pt D.a)
    {r : ℝ} (hr : r < 1) (w : Fin O.n → Qbar)
    (hw : ∀ i, u.abs (w i - u.inc (O.W.val (O.out z i))) ≤ r) :
    ∃ y : Fin O.n → X.I → Qbar, (∀ i, y i ∈ B.pool.ans (w i)) ∧
      X.Close u r (D.equiv (O.deliver.app D.a z)) (∑ i, B.pool.val (y i)) := by
  obtain ⟨T, _, _, k, _, h⟩ := u.exists_ball_reduction ((u.abs.nonneg _).trans (hw ⟨0, O.pos⟩)) hr
  choose v _ ev using fun i => near_safe D _ (O.out_safe z i) ((hw i).trans_lt hr)
  choose p hp t using fun i => refresh D _ (O.out_safe z i) k (v i)
    ((h _ _).mpr (by rw [ev]; exact hw i))
  refine ⟨fun i => B.give D (p i), fun i => ?_, ?_⟩
  · rw [← ev i, B.mem_local D]
    exact ⟨p i, hp i, rfl⟩
  · simp only [B.val_local, ← map_sum, D.close_iff hr k h, O.deliver_apply]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (t i).symm

end Surface.Outflow.Booth
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
