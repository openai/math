module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Witness
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Using the horizontal equation for widening
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
open Common Common.Hodge Band

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

section Arrows
variable {I J T : Band}

private lemma res_resₛ (h : J ≤ I) (k : T ≤ J) (x : c.D I) :
    c.res k (c.res h x) = c.res (k.trans h) x :=
  Subtype.ext (funext fun i => B.res_res h k (x.val i))

private lemma phi_resₛ (h : J ≤ I) (k : T.shift p ≤ J) (x : c.D I) :
    c.phi k (c.res h x) = c.phi (k.trans h) x :=
  Subtype.ext (funext fun i => B.phi_res h k (x.val i))

private lemma res_phiₛ (h : J.shift p ≤ I) (k : T ≤ J) (x : c.D I) :
    c.res k (c.phi h x) = c.phi ((Band.shift_mono p k).trans h) x :=
  Subtype.ext (funext fun i => B.res_phi h k (x.val i))

private lemma phi_bijₛ (h : J.shift p = I) :
    Function.Bijective (c.phi h.le) := by
  subst I
  obtain ⟨hi,hs⟩ := B.phi_bijective p J
  refine ⟨fun x y e => Subtype.ext (funext fun i => hi ?_), ?_⟩
  · exact congrFun (congrArg Subtype.val e) i
  · intro x
    choose y hy using fun i => hs (x.val i)
    have eq := funext hy
    have m : y ∈ c.D (J.shift p) := by
      intro g hg
      have t := c.diag_phi le_rfl y g
      rw [eq, (c.mem_D _).mp x.property g hg] at t
      exact funext fun i => hi ((congrFun t.symm i).trans (hy i).symm)
    exact ⟨⟨y,m⟩,Subtype.ext eq⟩

theorem cupCY_phi_dense [IsModuleTopology ℚ_[p] V]
    (hc : c.Integral) (h : J.shift p ≤ I) : DenseRange (c.phi h) := by
  have : ⇑(c.phi h) = c.phi le_rfl ∘ c.res h :=
    funext fun x => (phi_resₛ c h le_rfl x).symm
  rw [this]
  exact (phi_bijₛ c rfl).2.denseRange.comp (CY.res_dense c hc h) (c.phi le_rfl).continuous

theorem cupCY_gal_surj (g : Gp p) :
    Function.Surjective (c.gal (J := J) g) := by
  intro x
  refine ⟨c.gal g⁻¹ x,Subtype.ext ?_⟩
  change c.diag _ (c.diag _ _) = _
  rw [← diag_mul,mul_inv_cancel,diag_one]

end Arrows

section Annuli

variable (p)

private noncomputable def r₀ : Rad :=
  ⟨Band.c.val / p.val, div_pos Band.c.property (by exact_mod_cast p.2.pos)⟩

private lemma lt_times (r : Rad) : r < Rad.times p r :=
  show _ < p.val * r.val from lt_mul_of_one_lt_left r.property (by exact_mod_cast p.2.one_lt)

private lemma shift₀ : Rad.times p (r₀ p) = Band.c :=
  Subtype.ext (mul_div_cancel₀ _ (show (p.val:ℝ) ≠ 0 by exact_mod_cast p.2.ne_zero))

private lemma lower : r₀ p < Band.c := (lt_times p _).trans_eq (shift₀ p)

private noncomputable def prior : Band := ⟨r₀ p,Band.c,(lower p).le⟩

private lemma shift_prior : (prior p).shift p = core p :=
  Band.ext (shift₀ p) rfl

private noncomputable def wider : Band :=
  ⟨r₀ p, Rad.times p (core p).hi,
    (lower p).le.trans ((core p).le.trans (Rad.le_times p _))⟩

private lemma wider_in : core p ≤ wider p := ⟨(lower p).le,Rad.le_times p _⟩

private lemma wider_pt : pt Band.c ≤ wider p := (core_lo p).trans (wider_in p)

private lemma wider_prior : prior p ≤ wider p := ⟨le_rfl,(wider_pt p).2⟩

private lemma wider_next : (core p).shift p ≤ wider p :=
  ⟨(lower p).le.trans (core p).le, le_rfl⟩

end Annuli

section Bounds
variable {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  (a b : R) (L : c.D (pt Band.c) →L[ℚ_[p]] R)
  (h : ∀ x, L (c.res (core_lo p) x) = a * L (c.phi (core_hi p) x))

include h

local notation "C" => pt Band.c
local notation "K" => ℚ_[p]

private lemma bound_left (hab : a*b=1) :
    ∃ F : c.D (pt (wider p).lo) →L[K] R,
      ∀ x, L (c.res (wider_pt p) x) = F (c.res (wider p).pt_lo x) := by
  have low : (pt (r₀ p)).shift p = C := Band.ext (shift₀ p) (shift₀ p)
  let ψ := ContinuousLinearEquiv.ofBijective (c.phi low.le)
    (LinearMap.ker_eq_bot.mpr (phi_bijₛ c low).1) (LinearMap.range_eq_top.mpr (phi_bijₛ c low).2)
  refine ⟨b • (L.comp ψ.symm.toContinuousLinearMap), fun x => ?_⟩
  obtain ⟨y,hy⟩ := (phi_bijₛ c (shift_prior p)).2 (c.res (wider_prior p) x)
  have e : c.res (wider_pt p) x = c.phi (core_hi p) y :=
    (res_resₛ c (wider_prior p) (prior p).pt_hi x).symm.trans <|
      (congrArg _ hy.symm).trans (res_phiₛ c ..)
  have d : ψ.symm (c.res (wider p).pt_lo x) = c.res (core_lo p) y := by
    apply ψ.injective
    rw [ψ.apply_symm_apply]
    refine (res_resₛ c (wider_prior p) (prior p).pt_lo x).symm.trans <|
      (congrArg _ hy.symm).trans <| (res_phiₛ c ..).trans (phi_resₛ c (core_lo p) low.le y).symm
  change _ = b * L (ψ.symm (c.res (wider p).pt_lo x))
  rw [d,h,e,← mul_assoc,mul_comm b a, hab,one_mul]

private lemma bound_right :
    ∃ F : c.D (pt (wider p).hi) →L[K] R,
      ∀ x, L (c.res (wider_pt p) x) = F (c.res (wider p).pt_hi x) := by
  let f := c.phi (le_refl ((pt Band.c).shift p))
  let g := c.phi (le_refl (((pt Band.c).shift p).shift p))
  refine ⟨a • a • (L.comp (f.comp g)), fun x => ?_⟩
  let y := c.phi (wider_next p) x
  have e : c.phi (core_hi p) (c.res (wider_in p) x) = c.res (core_lo p) y :=
    (phi_resₛ c ..).trans (res_phiₛ c ..).symm
  have d : c.phi (core_hi p) y = f (g (c.res (wider p).pt_hi x)) :=
    (phi_resₛ c (core_hi p) le_rfl y).symm.trans <|
      congrArg f ((res_phiₛ c (wider_next p) (core_hi p) x).trans
        (phi_resₛ c (wider p).pt_hi le_rfl x).symm)
  rw [← res_resₛ c (wider_in p) (core_lo p), h,e,h,d]; rfl

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

theorem cupCY_wide (hab : a*b=1) (hc : c.Integral)
    (fix : ∀ x, L (c.gal (gamma p) x) = L x)
    (t : R →L[K] K) :
    ∃ y, ∀ x, c.cupCY x y = t (L (c.res (core_lo p) x)) := by
  obtain ⟨F,hF⟩ := bound_left c a b L h hab
  obtain ⟨G,hG⟩ := bound_right c a L h
  obtain ⟨y,hy⟩ := c.cupCY_witness hc (wider_in p) (lower p) (lt_times p _)
    (t.comp (L.comp (c.res (wider_pt p))))
    (fun x => congrArg t ((congrArg L (c.res_gal (wider_pt p) x (gamma p))).trans (fix _)))
    ⟨t.comp F, fun x => congrArg t (hF x)⟩
    ⟨t.comp G, fun x => congrArg t (hG x)⟩
  refine ⟨y, fun x => (CY.res_dense c hc (wider_in p)).induction_on x ?_ ?_⟩
  · exact isClosed_eq (c.cupCY.flip y).continuous
      (t.continuous.comp (L.continuous.comp (c.res (core_lo p)).continuous))
  · intro w
    exact (hy w).trans (congrArg (t ∘ L) (res_resₛ c (wider_in p) (core_lo p) w).symm)

end Bounds

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
