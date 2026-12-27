module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invariant
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusJet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusAction

/-!
# Fullness at the generic point

If the target lives (has invertible transports), raw maps from
**any** box are controlled by Galois action at the generic point.

Over a field, all boxes live.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

section Normal

variable {R K : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Countable K] [Algebra R K] [IsFractionRing R K]

variable (R) in
theorem germ_focus (p : Pin K) : Focus (germPt R K p.pt) :=
  fun x => ⟨plusJet p (Classical.ofNonempty : Branch K x)⟩

variable [IsIntegrallyClosed R] {x y : (spec R).Pt}

omit [Countable K] in
theorem Branch.transitive (u v : Branch K x) : ∃ σ, u.act σ = v := by
  obtain ⟨σ, e⟩ := Plus.transitive u.ring v.ring (u.over.trans v.over.symm)
  exact ⟨σ, Branch.ext e⟩

omit [Countable K] in
theorem JetBranch.transitive {t : Jet x y} (u v : JetBranch K t) : ∃ σ, u.act σ = v := by
  obtain ⟨σ, e⟩ := Plus.transitive u.ring v.ring (u.over.trans v.over.symm)
  exact ⟨σ, JetBranch.ext e⟩

namespace Box

open Plate

variable {A B : Box (spec R)}

theorem normal_full (p : Pin K) (b : B.Lives)
    (u : homAt A B (germPt R K p.pt))
    (h : ∀ σ α, (pull (germPt R K) B).gal p σ (u α) =
      u ((pull (germPt R K) A).gal p σ α)) :
    ∃ v : A.raw B, v (germPt R K p.pt) = u := by
  have at_x (x : (spec R).Pt) : ∃ z : homAt A B x,
      ∀ (c : Branch K x) α, B.fly (plusJet p c) (z α) = u (A.fly (plusJet p c) α) := by
    let c : Branch K x := Classical.ofNonempty
    let t := plusJet p c
    let z := DG.iHom.comp (DG.iHom.ofHom ((B.fly t).inverse (b t)))
      (DG.iHom.comp u (DG.iHom.ofHom (A.fly t)))
    have e α : B.fly t (z α) = u (A.fly t α) := (B.fly t).apply_inverse (b t) _
    refine ⟨z, fun d α => ?_⟩
    obtain ⟨σ, rfl⟩ := c.transitive d
    rw [fly_plus_act, e, h, fly_plus_act]
  choose z e using at_x
  have gl : GlMap A B z := by
    apply b.glMap
    intro x y t α
    let c : JetBranch K t := Classical.ofNonempty
    apply (b (plusJet p c.right)).1
    rw [fly_plus B p c, e, e, fly_plus A p c]
  refine ⟨raw.mk z gl ((germ_focus R p).joint b gl), ?_⟩
  rw [raw.mk_apply]
  ext α
  simpa only [fly_plus_germ] using e _ (.germ R p) α

end Box

end Normal

section Field

variable {K : Type} [Field K]

/-- Two embeddings of an algebraic closure differ by precomposition. -/
theorem ac_transitive {D : Type} [CommRing D] [IsDomain D]
    (u v : AlgebraicClosure K →+* D)
    (e : u.comp (algebraMap K _) = v.comp (algebraMap K _)) :
    ∃ σ : Gabs K, ∀ x, u (σ x) = v x := by
  obtain ⟨σ, h⟩ := Plus.transitive
    (u.comp (algebraMap (Plus K K) _))
    (v.comp (algebraMap (Plus K K) _)) e
  exact ⟨σ, fun x => DFunLike.congr_fun h ⟨x, Algebra.IsIntegral.isIntegral x⟩⟩

variable [Countable K]

theorem field_focus (x : (spec K).Pt) : Focus x :=
  fun y => ⟨(Pin.onPt y).jet (Pin.onPt x) 1⟩

namespace Box

theorem fly_field (p q : Pin K) (t : Jet p.pt q.pt) :
    ∃ σ, ∀ A : Box (spec K), A.fly t = A.fly (p.jet q σ) := by
  -- Lift the algebraic closure through the test ring, correcting to match p.
  obtain ⟨a, ha⟩ := lift_absolute t.test.splits
    (algebraMap K (AlgebraicClosure K)).injective t.ring
  obtain ⟨τ, e⟩ := ac_transitive (t.left.comp a) p.root
    (by rw [RingHom.comp_assoc, ha, t.left_ring, p.over])
  let i := a.comp τ.toRingEquiv.toRingHom
  have hi : i.comp (algebraMap K _) = t.ring :=
    RingHom.ext fun x =>
      (congrArg a (τ.commutes x)).trans (DFunLike.congr_fun ha x)
  obtain ⟨σ, d⟩ := ac_transitive q.root (t.right.comp i)
    (by rw [q.over, RingHom.comp_assoc, hi, t.right_ring])
  refine ⟨σ, fun A => A.fly_refine_ring t _ i ?_ (RingHom.ext e) (RingHom.ext d).symm⟩
  rw [Pin.jet_ring, hi]

theorem lives_field (A : Box (spec K)) : A.Lives := by
  intro x y t
  obtain ⟨p, rfl⟩ := Pin.pt_surj x
  obtain ⟨q, rfl⟩ := Pin.pt_surj y
  obtain ⟨σ, e⟩ := fly_field p q t
  rw [e]
  exact A.bijective_fly_pin ..

theorem lisse_field (A : Box (spec K)) : A.Lisse := A.lives_field.lisse

theorem field_full {A B : Box (spec K)} (p : Pin K)
    (u : homAt A B p.pt) (h : ∀ σ α, B.gal p σ (u α) = u (A.gal p σ α)) :
    ∃ v : A.raw B, v p.pt = u := by
  have h' := normal_full (A := A) p B.lives_field
  rw [show germPt K K = 𝟙 _ from specMap_id] at h'
  exact h' u h

end Box
end Field
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
