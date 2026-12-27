module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Two.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo

/-!
# Adequacy for a modular start
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Modular.Switch

namespace Two

variable {p : Nat.Primes}

lemma det_two (r : GRep Gℚ (ZMod p)) (cyclo : r.Cyclo p) (h : 2 < p.val) :
    ∃ g, (r g).det = 2 := by
  let q : Nat.Primes := ⟨2,by decide⟩
  have : q ≠ p := fun e => h.ne (congrArg Subtype.val e)
  exact ⟨Frob q, by rw [cyclo,cyc_Frob this,map_natCast]; exact Nat.cast_ofNat⟩

variable (X : Start p)

def profile : Image (ZMod p) := ofRep X.r.toMonoidHom ⟨_,X.conj⟩

lemma good (hp : p.val = 3 ∨ p.val = 5) : (profile X).Good := by
  obtain ⟨x,y,hx,hy,h⟩ := X.big
  obtain ⟨d,e⟩ := det_two X.r X.cyclo X.two_lt
  exact Image.good_small hp _ ⟨_,⟨d,rfl⟩,e⟩ ⟨_,_,⟨⟨x,rfl⟩,hx⟩,⟨⟨y,rfl⟩,hy⟩,h⟩

def lane (p : Nat.Primes) (m : ℕ) : Gℚ →* ZMod (p.val^m) :=
  (PadicInt.toZModPow m).toMonoidHom.comp ((Units.coeHom _).comp (cyc ℚ p))

lemma lane_eq_one (p : Nat.Primes) (m : ℕ) (g : Gℚ) :
    lane p m g = 1 ↔ (p.val : ℤ_[p])^m ∣ (cyc ℚ p g : ℤ_[p]) - 1 := by
  rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub,map_one,sub_eq_zero]
  rfl

lemma in_lane (m : ℕ) {x : M (ZMod p)} (h : (profile X).has x) (hx : Half x) :
    ∃ g, X.r g = x ∧ lane p m g = 1 := by
  simp only [lane_eq_one]
  induction m with
  | zero =>
    obtain ⟨g,e⟩ := h
    exact ⟨g,e,by simp⟩
  | succ m ih =>
    obtain ⟨g,e,w⟩ := ih
    obtain ⟨k,hk⟩ : ∃ k, p.val ∣ 4*k+1 := by
      rcases X.small with h|h
      · exact ⟨2,by rw [h]; decide⟩
      · exact ⟨1,by rw [h]⟩
    refine ⟨g^(4*k+1),?_,?_⟩
    · have x4 : x^4 = 1 := by rw [show 4 = 2 + 2 from rfl,pow_add,pow_two,hx.sq]; simp
      rw [map_pow,e,pow_succ,pow_mul,x4,one_pow,one_mul]
    · rw [map_pow, Units.val_pow_eq_pow_val,← geom_sum_mul,pow_succ']
      refine mul_dvd_mul ?_ w
      rw [← PadicInt.norm_lt_one_iff_dvd, ← red_eq_zero,map_sum]
      simp only [map_pow, ← X.cyclo g,e,hx.det,one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul,mul_one]
      exact (CharP.cast_eq_zero_iff _ p _).mpr hk

lemma adequate (hp : p.val = 3 ∨ p.val = 5) (m : ℕ) :
    ∃ i j, Adequate X.r.toMonoidHom (lane p m) i j := by
  obtain ⟨x,y,hx,hy,pair,he⟩ := good X hp
  obtain ⟨i,rfl,wi⟩ := in_lane X m hx pair.left
  obtain ⟨j,rfl,wj⟩ := in_lane X m hy pair.right
  refine ⟨_,_,X.two_ne,pair,wi,wj, he.imp_right ?_⟩
  rintro ⟨a,ea,g,hg⟩
  exact ⟨_,_,ea,hg⟩

theorem regular (hp : p.val = 3 ∨ p.val = 5) (m : ℕ) :
    ∃ σ : Gℚ, (p.val : ℤ_[p])^m ∣ (cyc ℚ p σ : ℤ_[p]) - 1 ∧
      (X.r σ).det = 1 ∧ (X.r.tr σ)^2 ≠ 4 := by
  obtain ⟨i,j,h⟩ := adequate X hp m
  exact ⟨_, (lane_eq_one ..).mp h.wi, h.pair.left.det,h.pair.left.reg h.ne⟩

theorem detect (hp : p.val = 3 ∨ p.val = 5) (m : ℕ) (z : Gℚ → Mat (ZMod p))
    (htr : ∀ g, (z g).trace = 0)
    (hz : ∀ g h, z (g*h) = z g + (X.r g).det • (X.r g * z h * X.r (g⁻¹))) :
    (∃ u : Mat (ZMod p), u.trace = 0 ∧
      ∀ g, z g = (X.r g).det • (X.r g * u * X.r (g⁻¹)) - u) ∨
    ∃ σ : Gℚ, (p.val : ℤ_[p])^m ∣ (cyc ℚ p σ : ℤ_[p]) - 1 ∧
      (X.r σ).det = 1 ∧ (X.r.tr σ)^2 ≠ 4 ∧ (X.r σ * z σ).trace ≠ 0 := by
  obtain ⟨i,j,h⟩ := adequate X hp m
  refine or_iff_not_imp_left.mpr fun hh => ?_
  by_contra! hone
  have : Blank X.r.toMonoidHom (lane p m) z :=
    ⟨htr,hz,fun g hg => hone g ((lane_eq_one ..).mp hg)⟩
  exact hh (this.coboundary h)

end Two

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
