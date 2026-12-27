module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Outflow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.House.Weigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Pool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniformComponents

/-!
# Bounded correspondence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


open CategoryTheory AlgebraicGeometry
namespace Surface

open OnePole Model Seed

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X : Surface} {f : R →+* X.K}


lemma Q_gal (f : R →+* X.K) (σ : Gal X.K) :
    σ.val.toRingHom.comp (Q f) = Q f := by rw [Q, ← RingHom.comp_assoc, Gal.commutes]

namespace Outflow

variable (O : X.Outflow f) {a : R →+* S} {b : R →+* T}

abbrev Here := O.W.E.pt (Q f)
abbrev point (p : O.Here) : X.Pt := O.M.generic (O.image p)

abbrev answer (d : ℤ) (p : O.W.E.pt a) (i : X.I) : S :=
  d * O.coords.app _ p i

lemma coords_answer {d : ℤ} (hd : d ≠ 0) (p : O.Here) :
    X.Coords (O.point p) (O.answer d p) :=
  Coords.smul (by unfold point Coords; rw [generic_image]; exact O.valid p)
    (a := (d:Qbar)) (by exact_mod_cast hd)

lemma answer_map (d) (p : O.W.E.pt a) (i : S →+* T) (e : i.comp a = b) (j) :
    O.answer d (O.W.E.map i e p) j = i (O.answer d p j) := by
  unfold answer
  rw [O.coords.naturality, map_mul, map_intCast]; rfl

abbrev fiber (v : Qbar) : Set O.Here := O.W.val ⁻¹' {v}
abbrev stock (y) := O.deliver.app (Q f) ⁻¹' {y}


structure Booth where
  d : ℤ
  ne : d ≠ 0
  C : ℝ
  one : 1 ≤ C
  size (p : O.Here) {H} : 0 ≤ H → House H (O.W.val p) →
    (∀ i, House (C*(1+H)) (O.answer d p i)) ∧ X.ht (O.point p) ≤ C*(1+H)
  cap : ℕ
  finite v : (O.fiber v).Finite
  nonempty v : (O.fiber v).Nonempty
  card v : (O.fiber v).ncard ≤ cap
  bound : ℕ
  count y : (O.stock y).Finite ∧ (O.stock y).ncard ≤ bound

attribute [local instance] Sch.Aff.scheme in
lemma exists_booth [IsDomain R] [IsNoetherianRing R] : Nonempty O.Booth := by
  obtain ⟨d, C, D, ne, h⟩ := House.on_line (Q f) O.W.poly_finite (O.coords.app _ O.W.E.gpt)
  obtain ⟨E, hE⟩ := X.ht_cmp
  obtain ⟨B, hB, cB, eB, dB⟩ : ∃ B, 1 ≤ B ∧ C ≤ B ∧ C+E ≤ B ∧ D ≤ B :=
    ⟨1 ⊔ C ⊔ (C+E) ⊔ D, by simp⟩
  have hX := Sch.fp_of_ft O.W.E
  have hY := Sch.fp_of_ft (Line R)
  obtain ⟨cap, hc⟩ := Sch.exists_bound_fiber O.W.p hX hY
  have := Krull.lqf_unramified O.deliver.scheme.left
  obtain ⟨k, hk⟩ := Sch.exists_bound_fiber O.deliver O.fp O.M.ab.fp
  have := O.flow.surjective
  refine ⟨⟨d, ne, B, hB, ?_, cap, Sch.finite_fiber_pt O.W.p hX hY (Q f),
    Sch.surjective_app_ac O.W.p (Q f), hc Qbar (Q f), k,
    fun y => ⟨Sch.finite_fiber_pt O.deliver O.fp O.M.ab.fp _ y, hk _ _ y⟩⟩⟩
  intro p H hp ha
  have hh i : House (C+D*H) (O.answer d p i) := by
    unfold answer
    rw [← Sch.map_eval_gpt p, O.coords.naturality]
    exact h hp ha _ (O.W.poly_eval _) i
  have := mul_le_mul_of_nonneg_right dB hp
  refine ⟨fun i => (hh i).mono (by linarith only [this, cB]), ?_⟩
  have g := O.coords_answer ne p
  linarith only [this, eB, House.width g.ne_zero hh, (abs_le.mp (hE _ _ g)).2]


namespace Booth

variable {O} (B : O.Booth)

abbrev ans (v : Qbar) : Finset (X.I → Qbar) :=
  ((B.finite v).image (O.answer B.d)).toFinset

lemma mem {v y} : y ∈ B.ans v ↔ ∃ p : O.Here, O.W.val p = v ∧ O.answer B.d p = y :=
  Set.Finite.mem_toFinset _

open Classical in
def val (X : Surface) (y : X.I → Qbar) : X.Pt :=
  if h : ∃ x, X.Coords x y then h.choose else 0

lemma val_answer (p : O.Here) : val X (O.answer B.d p) = O.point p := by
  have h := O.coords_answer B.ne p
  rw [val, _root_.dite_eq_left ⟨_, h⟩]
  have e : ∃ x, X.Coords x (O.answer B.d p) := ⟨_, h⟩
  exact e.choose_spec.inj h

@[instance_reducible]
def pool : X.Pool where
  count := O.n
  count_pos := O.pos
  cap := B.cap
  N := B.bound.factorial
  ne := Nat.factorial_ne_zero _
  C := B.C
  one_le := B.one
  ans := B.ans
  val := val X
  coords h := by
    obtain ⟨p, -, rfl⟩ := B.mem.mp h
    rw [B.val_answer]
    exact O.coords_answer B.ne p
  nonempty v :=
    let ⟨p, h⟩ := B.nonempty v
    ⟨_, B.mem.mpr ⟨p, h, rfl⟩⟩
  card_le v := by
    rw [ans, ← Set.ncard_eq_toFinset_card _ ((B.finite v).image (O.answer B.d))]
    exact (Set.ncard_image_le (B.finite v)).trans (B.card v)
  stable h σ := by
    obtain ⟨p, rfl, rfl⟩ := B.mem.mp h
    exact B.mem.mpr ⟨_, O.W.val_map p _ (Q_gal f σ),
      funext (O.answer_map _ p _ (Q_gal f σ))⟩
  house h _ hp hv := by
    obtain ⟨p, rfl, rfl⟩ := B.mem.mp h
    exact (B.size p hp hv).1
  height h _ hp hv := by
    obtain ⟨p, rfl, rfl⟩ := B.mem.mp h
    rw [B.val_answer]
    exact (B.size p hp hv).2

end Booth
end Outflow
end Surface
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
