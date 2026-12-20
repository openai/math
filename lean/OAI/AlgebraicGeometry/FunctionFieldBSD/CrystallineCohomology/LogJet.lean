module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.HasLog
/-!
# Logarithm on infinitesimal points
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.NumberTheory.Transcendence.AGp

open OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {p : ℕ} {K R S : Type} [CommRing K] [CommRing R] [CommRing S]
  {G : AGp (Sp K)} {ι : Type} (b : G.TanBasis ι) {s : K →+* R}

namespace TanBasis

lemma hasLog_tiny (p : ℕ) (s : K →+* R) (a : R) (ha : a ^ 2 = 0) (v : ι → R)
    (h : ∀ i, (p : R) ∣ a * v i) :
    b.HasLog p (b.tiny s a ha v) (a • v) := by
  refine ⟨h,fun n => ?_⟩
  intro T _ u φ e hd
  have ha' : (φ a)^2 = 0 := by rw [← map_pow,ha,map_zero]
  have hprod : ((↑(p ^ (n+1) : ℕ) : T) * φ a)^2 = 0 := by rw [mul_pow,hd,zero_mul]
  rw [map_nsmul,b.mapPt_tiny a ha φ e _ ha' rfl,
    ← map_nsmul, ← Nat.cast_smul_eq_nsmul T]
  rw [show φ ∘ (a • v) = φ a • (φ ∘ v) by ext; simp]
  rw [b.tiny_smul _ ha' _ _ _ hprod (mul_comm ..), b.tiny_smul _ hd _ _ _ hprod rfl]

open DualNumber

lemma hasLog_jet (p : ℕ) (s : K →+* R) (v : ι → R)
    (h : ∀ i, (p : R) ∣ v i) :
    b.HasLog p (b.jet s v) (fun i => .inr (v i)) := by
  rw [← tiny_eps,show (fun i => TrivSqZeroExt.inr (v i)) =
    (ε : R[ε]) • (algebraMap R R[ε] ∘ v) by ext <;> simp]
  apply hasLog_tiny
  intro i
  rw [← map_natCast (algebraMap R R[ε])]
  exact dvd_mul_of_dvd_right (map_dvd _ (h i)) _

lemma faint_jet_iff (p : ℕ) (s : K →+* R) (v : ι → R) :
    Faint (p : R[ε]) (b.jet s v) ↔ ∀ i, (p : R) ∣ v i := by
  constructor
  · intro h i
    let I := Ideal.span {(p : R)}
    let π := Ideal.Quotient.mk I
    have he : mapCoeff π (p : R[ε]) = 0 := by
      rw [map_natCast, ← map_natCast ((algebraMap (R ⧸ I) _).comp π),
        RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self _), map_zero]
    have hx := h _ (mapCoeff_thickOver π rfl) he
    rw [b.mapCoeff_jet π rfl] at hx
    have : π ∘ v = 0 := (jet_injective ..) (by rw [hx,map_zero])
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun this i))
  · intro h
    rw [← map_natCast (algebraMap R R[ε])]
    exact faint_jet _ _ _ _ h

end TanBasis
end OAI.NumberTheory.Transcendence.AGp
