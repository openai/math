module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.TinyExact
/-!
# Congruence subgroup
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.NumberTheory.Transcendence.AGp

open DualNumber

variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι)
  {s : K →+* R} {t : K →+* S}

lemma Faint.of_dvd {x : G.atPt s} {a a' : R} (h : Faint a x) (e : a' ∣ a) :
    Faint a' x := by
  intro C _ u φ hφ he
  exact h φ hφ (zero_dvd_iff.mp (he ▸ map_dvd φ e))

lemma Faint.map {x : G.atPt s} {a : R} (h : Faint a x)
    (φ : R →+* S) (e : φ.comp s = t) {a' : S} (ea : φ a = a') :
    Faint a' (G.mapPt φ e x) := by
  intro C _ u ψ hψ he
  rw [mapPt_mapPt,h]
  rw [RingHom.comp_apply, ea, he]

lemma Faint.eq_zero {x : G.atPt s} {a : R} (h : Faint a x) (ha : a = 0) : x = 0 := by
  rw [← G.mapPt_id x]
  exact h _ _ ha

lemma Faint.add {x y : G.atPt s} {a : R} (h : Faint a x) (k : Faint a y) :
    Faint a (x + y) := by
  intro C _ u φ hφ he
  rw [map_add,h φ hφ he,k φ hφ he,add_zero]

lemma Faint.neg {x : G.atPt s} {a : R} (h : Faint a x) :
    Faint a (-x) := by
  intro C _ u φ hφ he
  rw [map_neg,h φ hφ he,neg_zero]

def faintSubgroup (G : AGp (Sp K)) (s : K →+* R) (a : R) :
    AddSubgroup (G.atPt s) where
  carrier := {x | Faint a x}
  zero_mem' := faint_zero a
  add_mem' := Faint.add
  neg_mem' := Faint.neg

lemma faint_of_quot {a : R} (π : R →+* S) (e : π.comp s = t)
    (sur : Surjective π) (ker : ∀ x, π x = 0 → a ∣ x)
    {x : G.atPt s} (h : G.mapPt π e x = 0) : Faint a x := by
  intro C _ u φ hφ he
  have hs : RingHom.ker π ≤ RingHom.ker φ := fun r hr =>
    zero_dvd_iff.mp (he ▸ map_dvd φ (ker r hr))
  let ψ := π.liftOfSurjective sur ⟨φ,hs⟩
  have eq : ψ.comp π = φ :=
    RingHom.ext fun _ => by rw [RingHom.comp_apply,RingHom.liftOfSurjective_comp_apply]
  have eq' : ψ.comp t = u := by rw [← e,← RingHom.comp_assoc,eq,hφ]
  have := congrArg (G.mapPt ψ eq') h
  rw [mapPt_mapPt,map_zero] at this
  exact (DFunLike.congr_fun (G.mapPt_congr eq.symm) x).trans this

namespace TanBasis

include b

lemma faint_nsmul (p : ℕ) {a : R} (hp : (p : R) ∣ a) {x : G.atPt s} (h : Faint a x) :
    Faint (p*a : R) (p • x) := by
  intro C _ u φ hφ he
  have hs : φ a ^ 2 = 0 :=
    zero_dvd_iff.mp (by
      rw [← he,sq,← map_mul]
      exact map_dvd φ (mul_dvd_mul_right hp a))
  obtain ⟨v,hv⟩ := b.exists_tiny _ hs (h.map φ hφ rfl)
  rw [map_nsmul, ← hv, ← map_nsmul, tiny_eq_zero, ← Nat.cast_smul_eq_nsmul C,
    smul_smul, mul_comm, ← map_natCast φ, ← map_mul, he, zero_smul]

lemma faint_pow_nsmul {p : ℕ} {x : G.atPt s} (h : Faint (p : R) x) (n : ℕ) :
    Faint ((p : R) ^ (n+1)) (p^n • x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ' (p : R), pow_succ' p, mul_smul]
    exact b.faint_nsmul p (dvd_pow_self _ (by omega)) ih

lemma faint_jet (s : K →+* R) (a : R) (v : ι → R) (hv : ∀ i, a ∣ v i) :
    Faint (algebraMap R R[ε] a) (b.jet s v) := by
  intro C _ u φ hφ he
  rw [← tiny_eps,
    b.mapPt_tiny ε _ φ hφ (φ ε) (by rw [← map_pow]; simp) rfl]
  have : φ ∘ (algebraMap R R[ε] ∘ v) = 0 :=
    funext fun i => zero_dvd_iff.mp (he ▸ map_dvd φ (map_dvd _ (hv i)))
  rw [this,map_zero]

end TanBasis
end OAI.NumberTheory.Transcendence.AGp
