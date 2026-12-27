module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusLift

/-!
# Specialization via the absolute integral closure

Over a domain, any prolongation of a geometric point to the absolute
integral closure gives a path to the generic geometric point.
Moreover these are compatible with generization (along any lifted
jet), and with Galois actions. For example, consider a field-valued
point and a prolongation to its algebraic closure. Any two
compatible Galois elements (at the field and at the generic
field) intertwine specialization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

variable (R K : Type) [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Algebra R K]

/-- Arrow to the base from the generic point. -/
abbrev germPt [Countable K] : spec K ⟶ spec R := specMap (algebraMap _ _)

variable {R}

/-- Prolongation of x to R⁺. -/
@[ext]
structure Branch (x : (spec R).Pt) where
  ring : Plus R K →+* Ω x.color
  over : ring.comp (algebraMap R _) = x.ring

/-- Lift of a jet to R⁺. -/
@[ext]
structure JetBranch {x y : (spec R).Pt} (t : Jet x y) where
  ring : Plus R K →+* t.R
  over : ring.comp (algebraMap R _) = t.ring

variable {K} {x y : (spec R).Pt} {t : Jet x y}

namespace Branch
variable (u : Branch K x)

instance [IsFractionRing R K] : Nonempty (Branch K x) := by
  obtain ⟨_, h⟩ := Plus.lift K x.ring
  exact ⟨⟨_, h⟩⟩

/-- Right action. -/
def act (σ : Gabs K) : Branch K x where
  ring := u.ring.comp (Plus.act R σ)
  over := by rw [RingHom.comp_assoc, Plus.act_over, u.over]

@[simp] theorem act_one : u.act 1 = u := Branch.ext (by simp [act])

theorem act_mul (σ τ : Gabs K) : u.act (σ * τ) = (u.act σ).act τ :=
  Branch.ext (by simp [act, Plus.act_mul, RingHom.comp_assoc])

end Branch

namespace JetBranch
variable (u : JetBranch K t)

instance [IsFractionRing R K] : Nonempty (JetBranch K t) := by
  obtain ⟨_, h⟩ := lift_absolute t.test.splits (Plus.injective R K) t.ring
  exact ⟨⟨_, h⟩⟩

/-- Right action. -/
def act (σ : Gabs K) : JetBranch K t where
  ring := u.ring.comp (Plus.act R σ)
  over := by rw [RingHom.comp_assoc, Plus.act_over, u.over]

@[simp] theorem act_one : u.act 1 = u := JetBranch.ext (by simp [act])

theorem act_mul (σ τ : Gabs K) : u.act (σ * τ) = (u.act σ).act τ :=
  JetBranch.ext (by simp [act, Plus.act_mul, RingHom.comp_assoc])

def left : Branch K x :=
  ⟨t.left.comp u.ring, by rw [RingHom.comp_assoc, u.over, t.left_ring]⟩

def right : Branch K y :=
  ⟨t.right.comp u.ring, by rw [RingHom.comp_assoc, u.over, t.right_ring]⟩

@[simp] theorem left_act (σ : Gabs K) : (u.act σ).left = u.left.act σ := rfl

@[simp] theorem right_act (σ : Gabs K) : (u.act σ).right = u.right.act σ := rfl

end JetBranch

section

variable {L : Type} [Field L] [Countable L] (p q : Pin L) (f : spec L ⟶ spec R)
  (u : Plus R K →+* AlgebraicClosure L)

/-- Prolongation at a field-valued point. -/
def Branch.pin (h : u.comp (algebraMap R _) = (algebraMap _ _).comp f.ring) :
    Branch K (f p.pt) where
  ring := p.root.comp u
  over := by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, p.over, pt_ring_map]

/-- At a field-valued point, across a Galois element. -/
def JetBranch.pin (h : u.comp (algebraMap R _) = (algebraMap _ _).comp f.ring)
    (τ : Gabs L) : JetBranch K ((p.jet q τ).map f) where
  ring := u
  over := by rw [Jet.ring_map, Pin.jet_ring]; exact h

end

variable [Countable K]

theorem germ_ring (R K : Type) [CommRing R] [Countable R] [IsNoetherianRing R]
    [Field K] [Countable K] [Algebra R K] :
    (germPt R K).ring = algebraMap R K :=
  specMap_ring _

variable (R)

theorem plus_to_germ :
    (algebraMap (Plus R K) (AlgebraicClosure K)).comp (algebraMap R _) =
    (algebraMap _ _).comp (germPt R K).ring := by rw [germ_ring]; rfl

/-- Prolongation at the generic point. -/
def Branch.germ (p : Pin K) : Branch K ((germPt R K) p.pt) :=
  pin p _ _ (plus_to_germ R)

variable {R} [IsFractionRing R K]

/-- Specialization along a prolongation to R⁺. -/
@[instance_reducible]
def plusJet (p : Pin K) (u : Branch K x) : Jet x ((germPt R K) p.pt) :=
  Jet.ofRing { R := Hub u.ring, splits := Plus.hub_splits u.ring }
    ((Hub.i u.ring).comp (algebraMap R _))
    (Hub.out u.ring)
    (p.root.comp (Plus.gen u.ring))
    (by rw [← RingHom.comp_assoc, Hub.out_i, u.over])
    (by rw [RingHom.comp_assoc, ← RingHom.comp_assoc _ _ (Plus.gen u.ring), Plus.gen_i,
            plus_to_germ, ← RingHom.comp_assoc, p.over, pt_ring_map])
    (inferInstanceAs (IsLocalHom (Hub.out u.ring)))

theorem plusJet_ring (p : Pin K) (u : Branch K x) :
    (plusJet p u).ring = (Hub.i u.ring).comp (algebraMap R _) :=
  Jet.ring_ofRing ..

namespace JetBranch

def liftPlus (p : Pin K) (u : Branch K x) : JetBranch K (plusJet p u) :=
  ⟨Hub.i u.ring, (plusJet_ring ..).symm⟩

theorem liftPlus_left (p : Pin K) (u : Branch K x) : (liftPlus p u).left = u :=
  Branch.ext (Hub.out_i u.ring)

theorem liftPlus_right (p : Pin K) (u : Branch K x) :
    (liftPlus p u).right = Branch.germ R p :=
  Branch.ext (by
    change (p.root.comp (Plus.gen u.ring)).comp (Hub.i u.ring) = _
    rw [RingHom.comp_assoc, Plus.gen_i]
    rfl)

end JetBranch

namespace Box

open JetBranch

variable (A : Box (spec R))

private theorem chain (p : Pin K) (u : Branch K x) (s : Jet x y)
    (t : Jet y ((germPt R K) p.pt)) (v : JetBranch K s) (w : JetBranch K t)
    (e : v.left = u) (a : v.right = w.left) (b : w.right = Branch.germ R p) (r) :
    A.fly t (A.fly s r) = A.fly (plusJet p u) r := by
  subst u
  let := s.isLocal
  let := t.isLocal
  have hu z (h : v.left.ring z ≠ 0) : IsUnit (v.ring z) :=
    (isUnit_map_iff s.left _).mp (isUnit_iff_ne_zero.mpr h)
  obtain ⟨i, hi⟩ := Hub.lift _ _ hu
  have hu' z (h : v.left.ring z ≠ 0) : IsUnit (w.ring z) := by
    apply (isUnit_map_iff t.left _).mp
    change IsUnit (w.left.ring z)
    rw [← a]
    exact (hu z h).map s.right
  obtain ⟨j, hj⟩ := Hub.lift _ _ hu'
  refine DFunLike.congr_fun (A.fly_comp_ring s t _ i j ?_ ?_ ?_ ?_ ?_) r
  · rw [plusJet_ring, ← RingHom.comp_assoc, hi, v.over]
  · rw [plusJet_ring, ← RingHom.comp_assoc, hj, w.over]
  · apply Hub.ext v.left.ring
    rw [RingHom.comp_assoc, hi]
    exact congrArg Branch.ring (liftPlus_left p v.left).symm
  · apply Hub.ext v.left.ring
    rw [RingHom.comp_assoc, hi, RingHom.comp_assoc, hj]
    exact congrArg Branch.ring a
  · apply Hub.ext v.left.ring
    rw [RingHom.comp_assoc, hj]
    exact congrArg Branch.ring (b.trans (liftPlus_right p v.left).symm)

/-- Compatibility with generization along paths. -/
theorem fly_plus (p : Pin K) (v : JetBranch K t) (r) :
    A.fly (plusJet p v.right) (A.fly t r) = A.fly (plusJet p v.left) r :=
  chain A p _ _ _ v (liftPlus ..) rfl (liftPlus_left ..).symm (liftPlus_right ..) _

theorem fly_plus_germ (p : Pin K) (r) :
    A.fly (plusJet p (Branch.germ R p)) r = r := by
  let x := (germPt R K) p.pt
  let u := Branch.germ R p
  let v : JetBranch K (Jet.refl x) :=
    ⟨u.ring, u.over.trans (Jet.ring_refl _).symm⟩
  rw [← chain A p u _ _ v v rfl rfl rfl, A.fly_refl]
  rfl

theorem gal_plus (p : Pin K) (u : Branch K x) (σ : Gabs K) (r) :
    (pull (germPt R K) A).gal p σ (A.fly (plusJet p u) r) =
      A.fly (plusJet p (u.act σ⁻¹)) r := by
  rw [gal, ← fly_map]
  let w := JetBranch.pin p p _ _ (plus_to_germ R) σ
  refine chain A p _ _ _ ((liftPlus p u).act σ⁻¹) (w.act σ⁻¹) ?_ ?_ ?_ r
  · rw [left_act, liftPlus_left]
  · rw [right_act, liftPlus_right, left_act]
    rfl
  · rw [right_act]
    have : w.right = (Branch.germ R p).act σ := rfl
    rw [this, ← Branch.act_mul, mul_inv_cancel, Branch.act_one]

theorem fly_plus_act (p : Pin K) (u : Branch K x) (σ : Gabs K) (r) :
    A.fly (plusJet p (u.act σ)) r =
      (pull (germPt R K) A).gal p σ⁻¹ (A.fly (plusJet p u) r) := by
  rw [gal_plus, inv_inv]

/-- Compatibility with Galois at a field-valued point. -/
theorem plus_compare {L : Type} [Field L] [Countable L] (p : Pin K) (q : Pin L)
    (f : spec L ⟶ spec R) (u : Plus R K →+* AlgebraicClosure L)
    (h : u.comp (algebraMap R _) = (algebraMap _ _).comp f.ring)
    (σ : Gabs K) (τ : Gabs L) (e : ∀ x, τ (u x) = u (Plus.act R σ x)) (r) :
    A.fly (plusJet p (.pin q f u h)) ((pull f A).gal q τ r) =
      (pull (germPt R K) A).gal p σ (A.fly (plusJet p (.pin q f u h)) r) := by
  let v := JetBranch.pin q q f u h τ
  have ev : v.right = v.left.act σ :=
    Branch.ext (RingHom.ext fun x => congrArg q.root (e x))
  rw [gal, ← fly_map]
  change A.fly (plusJet p v.left) _ = (pull (germPt R K) A).gal p σ (A.fly (plusJet p v.left) r)
  rw [← fly_plus A p v r, gal_plus, ev, ← Branch.act_mul, mul_inv_cancel, Branch.act_one]
  rfl

theorem Lives.inertia_plus {A : Box (spec R)} (a : A.Lives)
    (p : Pin K) (u : Branch K x) (σ : Gabs K) (h : u.act σ = u) (r) :
    (Box.pull (germPt R K) A).gal p σ r = r := by
  obtain ⟨t, rfl⟩ := (a (plusJet p (u.act σ))).2 r
  rw [gal_plus, ← Branch.act_mul, mul_inv_cancel, Branch.act_one, h]

end Box

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
