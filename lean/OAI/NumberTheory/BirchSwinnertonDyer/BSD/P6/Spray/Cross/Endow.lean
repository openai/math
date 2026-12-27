module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Scint.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vial.Angle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.H1Tate

/-!
# Interface: trace of the differential
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function Filter _root_.Topology Topology
open BSD.Common BSD.Plate

namespace BSD.P6.Spray.Cross

open Sing Scint Hodge
open scoped Analytic LocalNorm

variable {p : Nat.Primes} {E : EC ℚ}
variable {Y : QP ℚ} {B : Vista ℚ}

/-- A cocycle-shaped family before imposing compatibility or a cocycle law. -/
abbrev Sheet (p : Nat.Primes) (Y : QP ℚ) (b : ℚ →+* ℂ) :=
  ∀ n : ℕ, GalAbs ℚ → Y.B b (ZMod (p.val ^ n))

variable {b : ℚ →+* ℂ}

abbrev shrink (p : Nat.Primes) (n : ℕ) :
    ZMod (p.val ^ (n+1)) →+* ZMod (p.val ^ n) :=
  ZMod.castHom (pow_dvd_pow _ (Nat.le_succ _)) _

structure Whole (u : Sheet p Y b) : Prop where
  deg (n g) : (Y.B b _).Deg 1 (u n g)
  step (n g) : bCoeff _ (shrink p n).toAddMonoidHom (u (n+1) g) = u n g

theorem exists_whole (c : ∀ n : ℕ, Scint B Y (ZMod (p.val ^ n)))
    (deg : ∀ n, (c n).deg = 2)
    (step : ∀ n, (c (n+1)).coeff (shrink p n) = c n)
    (sends : ∀ n, ∃ e, (c n).Sends e) :
    ∃ u : Sheet p Y B.emb, Whole u ∧ ∀ n, (c n).Sends (u n) := by
  obtain ⟨u, h, e⟩ := exists_sequence_inverse_fibers
    (fun n e g => bCoeff _ (shrink p n).toAddMonoidHom (e g)) _ sends
    (fun n => Set.finite_coe_iff.mpr (c n).finite_sends)
    (fun n _ h => (step n) ▸ h.coeff (shrink p n))
  exact ⟨u, ⟨fun n g => ((h n).deg g).cast (by rw [deg]; rfl),
    fun n => congrFun (e n)⟩, h⟩

/-- Feed at 0. -/
abbrev Fork (b : ℚ →+* ℂ) (f : Y ⟶ E.qp) :=
  (Y.scene b).Feeds (E.qp.scene b) 0 (0 : E.pt b) (f.pt b)

structure Dye (w : Y.space.pt b → ℤ_[p]) (n : ℕ) where
  mark : Y.B b (ZMod (p.val ^ n))
  deg : (Y.B b _).Deg 0 mark
  at_pt (x) : bAtPt x mark = PadicInt.toZModPow n (w x)

lemma Dye.step {w : Y.space.pt b → ℤ_[p]} {n} (m : Dye w n) (m' : Dye w (n+1)) :
    bCoeff _ (shrink p n).toAddMonoidHom m'.mark = m.mark := by
  refine bAtPt_ext ((bCoeff ..).graded m'.deg) m.deg fun x => ?_
  rw [bAtPt_bCoeff, m'.at_pt, m.at_pt]
  exact PadicInt.cast_toZModPow _ _ (Nat.le_succ n) (w x)

/-- A local germ e of Tate vectors has Sen reading d via Vial. -/
def Speaks (e : Gp p → Vial.Stem E p) (d : PadicAlgCl p) : Prop :=
  ∃ c : Cp p, ∀ᶠ g in 𝓝 (1 : Gp p),
    Vial.shadow E (base p) (Vial.j E _ (e g)) =
      logChi (base p) g • algebraMap (PadicAlgCl p) (Cp p) d + (g • c - c)

variable {f : Y ⟶ E.qp}

/-- Reading d from the Vial shadow of the poured edge with weight w. -/
def Decants (u : Sheet p Y b) (h : Fork b f) (w : Y.space.pt b → ℤ_[p]) (d : PadicAlgCl p) : Prop :=
  ∃ (m : ∀ n, Dye w n) (e : Gp p → Vial.Stem E p), Speaks e d ∧
    ∀ᶠ g in 𝓝 (1 : Gp p), ∀ n,
      h.pour _ (bCup _ _ (u n ((ratPlace p).loc g)) (m n).mark) =
        E.port _ _ (PadicInt.toZModPow n ∘ e g)
/-- The trace theorem needed, stated as a property of an integral functional L.

If a local poured edge has Vial shadow speaking d, then the period times d
agrees with the archimedean functional, and likewise under any archimedean
change of coefficients with the corresponding change of weights.
-/
def Endow (j : Warp p) (u : Sheet p Y b) (h : Fork b f)
    (y : E.cofShape → ℤ) (L : (Y.space.pt b → ℂ) → ℂ) : Prop :=
  ∀ w : Y.space.pt b → ℤ_[p], IsLocallyConstant w →
  (∀ α : ℂ →+* ℂ, (∀ x, α (qbarComplex x) = qbarComplex x) →
    ∀ x, w (Y.space.map α (Subsingleton.elim ..) x) = w x) →
  ∀ d, Decants u h w d →
  ∀ (σ : ℂ ≃+* ℂ) (w' : Y.space.pt b → ℂ), IsLocallyConstant w' →
    (∀ x, w' (Y.space.map σ.toRingHom (Subsingleton.elim ..) x) = σ (j.base (w x))) →
    E.readingPeriod y * σ (j.iso d) = L w'

/-! ### Phase transport -/

variable {D : ℕ} [NeZero D]

def HasPhase (δ : Y.space.pt b → (ZMod D)ˣ) : Prop :=
  ∃ f : Y.space.Func, ∀ x, Y.space.eval x f = ZMod.stdAddChar (δ x).val

variable {δ : Y.space.pt b → (ZMod D)ˣ}

lemma HasPhase.lc (h : HasPhase δ) : IsLocallyConstant δ := by
  obtain ⟨f,hf⟩ := h
  have ct : Continuous (fun x : Y.space.pt b => Y.space.eval x f) := by
    rw [Sch.continuous_iff_plotEval]
    intro Z _ x
    apply (Y.space.eval x f).continuous.congr
    intro z
    rw [comp_apply, Sch.plotEval, Sch.eval_map_apply]
    rfl
  have hf' : IsLocallyConstant (fun x => (δ x).val) :=
    lc_of_continuous_stdAddChar (ct.congr hf)
  intro S
  rw [← Set.preimage_image_eq S Units.val_injective]
  exact hf' _

lemma HasPhase.move (h : HasPhase δ) (σ : ℂ →+* ℂ) (g : GalAbs ℚ)
    (hg : ∀ x, σ (qbarComplex x) = qbarComplex (g x)) (x) :
    δ (Y.space.map σ (Subsingleton.elim ..) x) = cycMod ℚ D g * δ x := by
  obtain ⟨f,hf⟩ := h
  apply Units.ext
  apply ZMod.injective_stdAddChar
  rw [← hf, Sch.eval_map_apply, hf, Units.val_mul, stdAddChar_mul]
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) D

  obtain ⟨k, -, eq⟩ :=
    (hζ.map_of_injective qbarComplex.injective).eq_pow_of_pow_eq_one
      (stdAddChar_pow_eq_one (δ x).val)
  have ez : (ζ ^ k) ^ D = 1 := by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  erw [← eq, ← map_pow, hg, cycMod_spec _ ez, map_pow]
  rfl

/-- The conjugate of a weight ψ ∘ δ, with the inverse cyclotomic action on inputs. -/
def filterRay (j : Warp p) (δ : Y.space.pt b → (ZMod D)ˣ) (ψ : (ZMod D)ˣ → ℤ_[p])
    (σ : ℂ ≃+* ℂ) (g : GalAbs ℚ) (x : Y.space.pt b) : ℂ :=
  σ (j.base (ψ ((cycMod ℚ D g)⁻¹ * δ x)))

variable {u : Sheet p Y b} {j : Warp p} {h : Fork b f}
variable {y : E.cofShape → ℤ} {L : (Y.space.pt b → ℂ) → ℂ}
variable {ψ : (ZMod D)ˣ → ℤ_[p]}

def Chimes (j : Warp p) (δ : Y.space.pt b → (ZMod D)ˣ)
    (y : E.cofShape → ℤ) (L : (Y.space.pt b → ℂ) → ℂ)
    (ψ : (ZMod D)ˣ → ℤ_[p]) (d : PadicAlgCl p) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (g : GalAbs ℚ), (∀ x, σ (qbarComplex x) = qbarComplex (g x)) →
    E.readingPeriod y * σ (j.iso d) = L (filterRay j δ ψ σ g)

lemma Endow.chimes (law : Endow j u h y L) (ray : HasPhase δ)
    (d : PadicAlgCl p) (hd : Decants u h (ψ ∘ δ) d) :
    Chimes j δ y L ψ d := by
  intro σ g hg
  refine law (ψ ∘ δ) (ray.lc.comp _) ?_ d hd σ _
    (ray.lc.comp fun z => σ (j.base (ψ (_ * z)))) ?_
  · intro α hα x
    rw [comp_apply, ray.move α 1 hα, map_one, one_mul, comp_apply]
  · intro x
    rw [filterRay, ray.move σ.toRingHom g hg, inv_mul_cancel_left, comp_apply]

variable {O : Type} [CommRing O] [Algebra ℤ_[p] O]
variable {I : Type} [Fintype I]

lemma sum_coord_phase (B : Module.Basis I ℤ_[p] O) (i : O →+* ℂ) (ι : ℤ_[p] → ℂ)
    (hi : ∀ z, i (algebraMap _ _ z) = ι z) (x : O) :
    ∑ t, i (B t) * ι (B.coord t x) = i x := by
  simp_rw [← hi, mul_comm (i (B _)), ← map_mul, ← Algebra.smul_def, ← map_sum]
  exact congrArg i (B.sum_repr x)

section Combine
variable {L : (Y.space.pt b → ℂ) →ₗ[ℂ] ℂ}
variable {B : Module.Basis I ℤ_[p] O}
variable {χ : (ZMod D)ˣ →* O} {d : I → PadicAlgCl p}
variable (ch : ∀ t, Chimes j δ y L (B.coord t ∘ χ) (d t))

include ch

lemma sum_chimes (σ : ℂ ≃+* ℂ) (g : GalAbs ℚ)
    (hg : ∀ x, σ (qbarComplex x) = qbarComplex (g x))
    (i : O →+* ℂ) (hi : ∀ z : ℤ_[p], i (algebraMap _ _ z) = σ (j.base z)) :
    E.readingPeriod y * ∑ t, i (B t) * σ (j.iso (d t)) =
      (i (χ (cycMod ℚ D g)))⁻¹ * L (i ∘ χ ∘ δ) := by
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (E.readingPeriod y) (i (B _)), fun t => ch t σ g hg,
    ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  ext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, filterRay, comp_apply]
  rw [sum_coord_phase B i (fun z => σ (j.base z)) hi, map_mul, map_mul]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

variable (i : O →+* ℂ) (hi : ∀ z : ℤ_[p], i (algebraMap _ _ z) = j.base z)
include hi

lemma curve_chimes (σ : ℂ ≃+* ℂ) (g : GalAbs ℚ)
    (hg : ∀ x, σ (qbarComplex x) = qbarComplex (g x)) :
    E.readingPeriod y * σ (∑ t, i (B t) * j.iso (d t)) =
      (σ (i (χ (cycMod ℚ D g))))⁻¹ * L (σ ∘ i ∘ χ ∘ δ) := by
  simp only [map_sum, map_mul]
  exact sum_chimes ch σ g hg (σ.toRingHom.comp i) (fun z => congrArg σ (hi z))

lemma swing_chimes (s : Gp p) :
    E.readingPeriod y * ∑ t, i (B t) * j.iso (s (d t)) =
      (E.readingPeriod y * ∑ t, i (B t) * j.iso (d t)) *
        (i (χ (cycMod ℚ D ((ratPlace p).loc s))))⁻¹ := by
  have e := curve_chimes ch i hi (.refl ℂ) 1 (fun _ => rfl)
  simp only [RingEquiv.refl_apply, map_one, inv_one, one_mul] at e
  let σ := (j.iso.symm.trans s.toRingEquiv).trans j.iso
  have σj (x) : σ (j.iso x) = j.iso (s x) :=
    congrArg (fun t => j.iso (s t)) (j.iso.symm_apply_apply x)
  have hg (x) : σ (qbarComplex x) = qbarComplex ((ratPlace p).loc s x) := by
    rw [← j.compat, ← j.compat, σj]
    exact congrArg j.iso (GalAbs.restrict_apply (ratPlace p).prolong s x).symm
  simp_rw [e, ← σj]
  rw [mul_comm (L _)]
  refine sum_chimes ch σ ((ratPlace p).loc s) hg i (fun z => ?_)
  rw [hi]
  change j.iso _ = σ (j.iso _)
  rw [σj, s.commutes]

end Combine

end BSD.P6.Spray.Cross

end OAI.NumberTheory.BirchSwinnertonDyer
