module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Adjust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular.RouteCost

/-!
# Matching two caps through a low threshold
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED Cap Projector

variable {R : Type} [CommRing R]

namespace Cap

def rewind (A : Spectrum R) (γ : ℝ) (p q : Mat A.Trunc) : Mat A.Trunc :=
  q + adjust q (A.clock.matrix.cut γ (p - q))

lemma rewind_self (A : Spectrum R) (γ : ℝ) (p : Mat A.Trunc) : rewind A γ p p = p := by
  simp [rewind, adjust]

variable {A : Spectrum R} {γ : ℝ} {p q : Mat A.Trunc}

lemma cut_rewind (hγ : 0 < γ) (hpq : Same p q) :
    A.clock.matrix.cut γ (rewind A γ p q) = A.clock.matrix.cut γ p := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact A.clock.matrix.rewind hγ hpq

variable [Algebra K0 R] [Quartic] [Package]

lemma Package.Caps.rewind {x : Line A.Trunc} (hq : Caps q x) (γ : ℝ) (p : Mat A.Trunc) :
    Caps (rewind A γ p q) x :=
  hq.add_adjust _

end Cap

variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U} {a e e' : U} {b b' γ : ℝ} {p q : Mat B.Trunc}

namespace Shape.Regular

variable {X : Shape B ℝ} (h : X.Regular)
include h

lemma mat_cut_route (hp : In (X.route a e b) p) (γ : ℝ) :
    In (X.route a e b) (B.clock.matrix.cut γ p) :=
  fun i j => h.cut_mem_route (hp i j) γ

lemma one_route (he : 0 ≤ e) (hb : 0 ≤ b) : In (X.route a e b) 1 := by
  refine In.one (h.route_mono le_rfl he hb ?_)
  rw [h.route_zero]
  exact (X.sensor a 1).one_mem

lemma mul_route (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hp : In (X.route a e b) p) (hq : In (X.route a e' b') q) :
    In (X.route a (e + e') (b + b')) (p * q) :=
  hp.mul hq (fun _ _ hx hy => h.mul_mem_route hb hb' hx hy)

lemma adjust_route (he : 0 ≤ e) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hp : In (X.route a e b) p) (hq : In (X.route a e' b') q) :
    In (X.route a (e + e' + e) (b + b' + b)) (adjust p q) :=
  h.mul_route (add_nonneg hb hb') hb (h.mul_route hb hb' hp hq)
    ((h.one_route he hb).sub hp)

lemma rewind_route (he : 0 ≤ e) (hb : 0 ≤ b) (hbb : b ≤ b')
    (hp : In (X.route a e b') (B.clock.matrix.cut γ p))
    (hq : In (X.route a e b) q) :
    In (X.route a (e + e + e) (b + b' + b)) (rewind B.toSpectrum γ p q) := by
  have he3 : e ≤ e + e + e := le_add_of_nonneg_left (add_nonneg he he)
  unfold rewind
  rw [map_sub]
  exact (hq.mono (h.route_mono le_rfl he3 (by linarith))).add
    (h.adjust_route he hb (hb.trans hbb) hq (hp.sub
      ((h.mat_cut_route hq γ).mono (h.route_mono le_rfl le_rfl hbb))))

lemma mat_cut_route_of_route {Y : Shape B ℝ} (k : Y.Regular)
    (hp : In (Y.route a e b') p) (b : ℝ) :
    In (X.route a e b) (B.clock.matrix.cut b p) :=
  fun i j => h.cut_route_of_route k (hp i j) b

lemma mat_cut_ear_route (hp : In (B.ear a).toAddSubgroup p) (b : ℝ) :
    In (X.route a 0 b) (B.clock.matrix.cut b p) :=
  fun i j => h.cut_ear_route (hp i j) b

lemma mat_absorb_route {a' : U} (hp : In (X.route a e b) p) (hγ : 0 ≤ γ)
    (ha : a ≤ a') (he : γ • a + e ≤ γ • a' + e')
    (hc : In (X.route a' e' b) (B.clock.matrix.cut γ p)) :
    In (X.route a' e' b) p :=
  fun i j => h.absorb_route (hp i j) hγ ha he (hc i j)

variable [Algebra K0 R] [B.Scalar] [Quartic] [Package] {M : ℕ} [NeZero M]

lemma reference_ear {ℓ : Label B.Trunc (J M)}
    (hℓ : Color.of B.quiet ℓ ∈ B.pulse (J M) a) :
    In (B.ear a).toAddSubgroup (J.reference ℓ) :=
  (Shape.flat_regular h.costs_closed).reference_sensor hℓ

/-- Remove a fee by widening the base slope. -/
lemma release_route {ℓ : Label B.Trunc (J M)} {a' : U}
    (he : 0 ≤ e) (hb : 0 < b) (hℓ : Color.of B.quiet ℓ ∈ B.pulse (J M) a)
    (hfee : Under (X.route a e b) (J.tor M _ ℓ))
    (ha : a ≤ a') (he' : b • a + (e + e + e) ≤ b • a') :
    Under (X.route a' 0 (3 * b)) (J.tor M _ ℓ) := by
  obtain ⟨q, hq, hqi⟩ := hfee
  refine ⟨_, hq.rewind b (J.reference ℓ), ?_⟩
  have hi := h.mat_cut_ear_route (h.reference_ear hℓ) b
  have hm := h.rewind_route he hb.le le_rfl (hi.mono (h.route_mono le_rfl he le_rfl)) hqi
  rw [show 3 * b = b + b + b by ring]
  refine h.mat_absorb_route hm hb.le ha (by simpa using he') ?_
  rw [cut_rewind hb ((J.caps_reference ℓ).same hq)]
  exact hi.mono (h.route_mono ha le_rfl (by linarith))

end Shape.Regular
end OAI.NumberTheory.Langlands.BlochKato.TP
