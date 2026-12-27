module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Cross.Endow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassBK
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeronModPow

/-!
# From finite probes to the period formula

Assume the trace theorem in the Endow interface.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Function Filter _root_.Topology Topology
open BSD.Common BSD.Plate

namespace BSD.P6.Spray.Cross

open Sing Patch Scint _root_.Matrix Matrix Hodge
open scoped Analytic LocalNorm

variable {p : Nat.Primes} {E : EC ℚ}
variable {Y : QP ℚ}

/-! ### Coefficient probes -/
section Coeff
variable (p : Nat.Primes) (n : ℕ) {O : Type} [CommRing O] [Algebra ℤ_[p] O]

/-- A probe of O fine enough (for ψ mod p^n). -/
structure Focus (ψ : O →ₗ[ℤ_[p]] ℤ_[p]) (A : Type) [CommRing A] [Algebra ℤ_[p] A] where
  q : O →ₐ[ℤ_[p]] A
  cast : ZMod (p.val^n) →+* A
  get : A →+ ZMod (p.val^n)
  read (x) : get (q x) = PadicInt.toZModPow n (ψ x)

theorem exists_focus [Module.Finite ℤ_[p] O] (ψ : O →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ A : Type, ∃ _ : CommRing A, ∃ _ : Algebra ℤ_[p] A, Finite A ∧ Nonempty (Focus p n ψ A) := by
  let I : Ideal O := Ideal.span {(↑(p.val^n):O)}
  have h : (↑(p.val^n) : O ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let m := ModPow.lift p n (Ideal.Quotient.mk I).toAddMonoidHom
    (fun _ => by rw [nsmul_eq_mul, h, zero_mul])
  have surj : Surjective m :=
    Surjective.of_comp (g := ModPow.mk p n) Ideal.Quotient.mk_surjective
  let g := (PadicInt.toZModPow n).toAddMonoidHom.comp ψ.toAddMonoidHom
  have zero : I.toAddSubgroup ≤ g.ker := by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [AddMonoidHom.mem_ker, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact ⟨_,_,_,Finite.of_surjective _ surj,
    ⟨⟨Ideal.Quotient.mkₐ _ I,
      ZMod.castHom (ringChar.dvd h) _,
      QuotientAddGroup.lift _ g zero, fun _ => rfl⟩⟩⟩

namespace Focus
variable {p n} {ψ : O →ₗ[ℤ_[p]] ℤ_[p]}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable (F : Focus p n ψ A)
include F

lemma kills : (↑(p.val^n) : A) = 0 := by
  rw [← map_natCast F.cast, ZMod.natCast_self, map_zero]

lemma lc [TopologicalSpace O] [IsModuleTopology ℤ_[p] O] :
    IsLocallyConstant F.q :=
  ((IsLocallyConstant.iff_continuous _).mpr (ModPow.continuous_mk p n)).comp
    (ModPow.lift p n F.q.toRingHom.toAddMonoidHom
      (fun _ => by rw [nsmul_eq_mul, F.kills, zero_mul]))

lemma cast_reduction (a : ℤ_[p]) :
    F.cast (PadicInt.toZModPow n a) = algebraMap ℤ_[p] A a := by
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  rw [← Nat.cast_pow] at hz
  rw [sub_eq_iff_eq_add.mp hz, map_add, map_mul, map_natCast, map_natCast,
    ZMod.natCast_self, zero_mul, zero_add, map_natCast,
    map_add, map_mul, map_natCast, map_natCast, F.kills, zero_mul, zero_add]

lemma get_cast_mul (x a) : F.get (F.cast x * a) = x * F.get a := by
  obtain ⟨_,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]

lemma get_smul (x : ℤ_[p]) (a) :
    F.get (x • a) = PadicInt.toZModPow n x * F.get a := by
  rw [Algebra.smul_def, ← F.cast_reduction, F.get_cast_mul]

end Focus

variable {p n} {I : Type} [Fintype I]

/-- Naturality of untwisted action under a coefficient projection. -/
lemma project_mulVec (ψ : O →ₗ[ℤ_[p]] ℤ_[p]) (M : Matrix I I ℤ_[p])
    (x : I → O) :
    ψ ∘ (M.map (algebraMap _ _) *ᵥ x) = M *ᵥ (ψ ∘ x) := by
  ext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_apply, map_sum, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

namespace Focus
variable {ψ : O →ₗ[ℤ_[p]] ℤ_[p]}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable (F : Focus p n ψ A)

lemma get_mulVec (M : Matrix I I ℤ_[p]) (x : I → A) :
    F.get ∘ (M.map (algebraMap _ _) *ᵥ x)
      = M.map (PadicInt.toZModPow n) *ᵥ (F.get ∘ x) := by
  ext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_apply, map_sum,
    ← Algebra.smul_def, get_smul]

/-- Projection formula for weighting an edge by a character in Betti cohomology. -/
lemma get_bCup {X : Type} [TopologicalSpace X] (e : Betti X (ZMod (p.val^n))) (w : Betti X A) :
    bCoeff X F.get (bCup X A (bCoeff X F.cast.toAddMonoidHom e) w)
      = bCup X _ e (bCoeff X F.get w) := by
  let pair := AddMonoidHom.mul.comp F.cast.toAddMonoidHom
  have h := bCoeff_bCupWith pair AddMonoidHom.mul F.cast.toAddMonoidHom (.id _) (.id _)
    (fun _ _ => rfl) e w
  simp only [bCoeff_id] at h
  have h' := bCoeff_bCupWith pair AddMonoidHom.mul (.id _) F.get F.get (by intro a b; exact F.get_cast_mul a b) e w
  rw [bCoeff_id] at h'
  refine Eq.trans (congrArg (bCoeff X F.get) h.symm) h'

end Focus

end Coeff

/-! ### The local cocycle after killing the twist -/
variable {O : Type} [CommRing O] [Algebra ℤ_[p] O]
variable {ν : Γ →* O} {z : Γ → E.cofShape → O}
  (law : Law (E.gear p ν) z)
variable [TopologicalSpace O] [IsModuleTopology ℤ_[p] O]
  (cont : Continuous z)

variable {K : Port p}
  (triv : ∀ g, ν (K.res g) = 1)
variable (ψ : O →ₗ[ℤ_[p]] ℤ_[p])

omit [TopologicalSpace O] [IsModuleTopology ℤ_[p] O] in
lemma castLaw (law : Law (E.gear p ν) z) (g h) (t : ν g = 1) :
    ψ ∘ z (g * h) = ψ ∘ z g + E.cof.act p g *ᵥ (ψ ∘ z h) := by
  rw [law, act_eq, E.gear_apply, t, one_smul, ← project_mulVec]
  exact funext fun _ => map_add ψ _ _
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {ψ} (F : Focus p n ψ A)

omit [TopologicalSpace O] [IsModuleTopology ℤ_[p] O] in
lemma split_aux (g : Γ) (h : ν g = 1) (a b : E.cofShape → A)
    (e : F.q ∘ z g = a + post (E.gear p (pushC F.q.toRingHom ν)) b g) :
    PadicInt.toZModPow n ∘ (ψ ∘ z g) =
      F.get ∘ a + ((E.cof.act p g).map (PadicInt.toZModPow n) *ᵥ (F.get ∘ b) - F.get ∘ b) := by
  rw [post, act_eq, E.gear_apply, pushC_apply, h, map_one, one_smul] at e
  rw [← F.get_mulVec,
    show PadicInt.toZModPow n ∘ (ψ ∘ z g) = F.get ∘ F.q ∘ z g from funext fun _ => (F.read _).symm,
    e]
  ext
  simp

variable (ψ)

def beam : E.wire K :=
  CRep.Z1.mk (M := E.Hull K.cove)
    (fun g => Vial.j E _ (ψ ∘ z (K.res g)))
    (by
      refine continuous_pi (fun i => ?_)
      exact continuous_subtype_val.comp ((IsModuleTopology.continuous_of_linearMap ψ).comp
        ((continuous_apply i).comp (cont.comp K.res.continuous))))
    (by
      intro g h
      rw [map_mul, castLaw ψ law _ _ (triv g), map_add]
      exact congrArg (_ + ·) (Vial.j_gal E K.cove _ g))

def offset (p : Nat.Primes) {E : EC ℚ} (t : E.cofShape → ℤ_[p]) (g : Γ) :=
  E.cof.act p g *ᵥ t - t

variable (z) in
def shifted (t : E.cofShape → ℤ_[p]) (g : Gp p) : Vial.Stem E p :=
  ψ ∘ z ((ratPlace p).loc g) - offset p t ((ratPlace p).loc g)

lemma spoke (t) : Speaks (shifted z ψ t)
    (E.bdReading K (beam law cont triv ψ)) := by
  let v : (E.Hull K.cove).Z1 := beam law cont triv ψ
  obtain ⟨d, hd⟩ := Vial.shade E K.cove
    (v - (E.Hull K.cove).coboundary (Vial.j E K.cove t))
  refine ⟨d, ?_⟩
  filter_upwards [K.cove.openEmbedding_iota.isOpen_range.mem_nhds ⟨1,map_one _⟩]
  rintro _ ⟨g,rfl⟩
  specialize hd g
  rw [map_sub, CRep.H1.mk_coboundary, sub_zero, CRep.Z1.sub_apply,
    CRep.coboundary_apply, ← Vial.j_gal, ← map_sub, Vial.shadow_base] at hd
  rw [shifted, ← show K.res g = (ratPlace p).loc (K.cove.iota g) from K.res_eq g,
    map_sub, show logChi (base p) (K.cove.iota g) = logChi K.cove g by
      rw [logChi, logChi, tateChar_apply,tateChar_apply, ← K.cove.cyc_iota]]
  exact hd

/-! ### From finite probes to the Sheet classes -/

variable {f : Y ⟶ E.qp} {b : ℚ →+* ℂ}
variable {D : ℕ} [NeZero D]

variable (ν z) in
/-- What we ask of the global z: agreement up to coboundary with the poured Sheet at
every finite coefficient probe. -/
def Receives (u : Sheet p Y b) (h : Fork b f)
    (w : Y.space.pt b → O) : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Finite A]
    (q : O →ₐ[ℤ_[p]] A), IsLocallyConstant q →
    ∀ s : ZMod (p.val ^ n) →+* A,
    ∃ d : Y.B b A, (Y.B b A).Deg 0 d ∧ (∀ x, bAtPt x d = q (w x)) ∧
      Coin (E.gear p (pushC q.toRingHom ν)) (rinse q z)
        (fun g => E.fetch _ _ (h.pour _
          (bCup _ _ (bCoeff _ s.toAddMonoidHom (u n g)) d)))

variable {u : Sheet p Y b} {h : Fork b f} {w : Y.space.pt b → O}

/-- poured coordinates -/
def sip (u : Sheet p Y b) (h : Fork b f) {w} (m : Dye w n) (g : Γ) :=
  E.fetch _ _ (h.pour _ (bCup _ _ (u n g) m.mark))

lemma sip_step (hu : Whole u) (h : Fork b f) {wt} (m : Dye wt n) (m' : Dye wt (n+1)) (g : Γ) :
    shrink p n ∘ sip u h m' g = sip u h m g := by
  change (shrink p n).toAddMonoidHom ∘ _ = _
  erw [sip, ← E.fetch_bCoeff, ← h.pour_bCoeff, bCoeff_bCup]
  exact congrArg (fun x => E.fetch _ _ (h.pour _ x))
    (congrArg₂ (fun a b => bCup _ _ a b) (hu.step n g) (m.step m'))

variable [Module.Finite ℤ_[p] O]

lemma Receives.probe (rec_ : Receives ν z u h w) (n : ℕ) :
    ∃ (m : Dye (ψ ∘ w) n) (t : E.cofShape → ℤ_[p]), ∀ g, ν g = 1 →
      PadicInt.toZModPow n ∘ (ψ ∘ z g - offset p t g) = sip u h m g := by
  obtain ⟨A,_,_,_,⟨F⟩⟩ := exists_focus p n ψ
  obtain ⟨d,dd,val,x,hx⟩ := rec_ n A F.q F.lc F.cast
  let m : Dye (ψ ∘ w) n :=
    ⟨bCoeff _ F.get d, (bCoeff ..).graded dd, fun x => by rw [bAtPt_bCoeff, val, F.read]; rfl⟩
  let t : E.cofShape → ℤ_[p] := fun i => (F.get (x i)).val
  have ht : PadicInt.toZModPow n ∘ t = F.get ∘ x := by ext; simp [t]
  refine ⟨m,t,fun g hg => ?_⟩
  have e := split_aux F g hg _ _ (congrFun hx g)

  erw [← E.fetch_bCoeff, ← h.pour_bCoeff, F.get_bCup, ← ht] at e
  rw [show PadicInt.toZModPow n ∘ (ψ ∘ z g - offset p t g) =
      PadicInt.toZModPow n ∘ (ψ ∘ z g) - PadicInt.toZModPow n ∘ offset p t g from
        funext fun _ => map_sub _ _ _, e]
  have he : PadicInt.toZModPow n ∘ offset p t g =
      (E.cof.act p g).map (PadicInt.toZModPow n) *ᵥ (PadicInt.toZModPow n ∘ t) -
        PadicInt.toZModPow n ∘ t := by
    funext i
    exact (map_sub _ _ _).trans (congrArg (· - _) ((PadicInt.toZModPow n).map_mulVec _ _ i))
  rw [he, add_sub_cancel_right]
  rfl

lemma Receives.row (rec_ : Receives ν z u h w) (hu : Whole u) :
    ∃ (m : ∀ n, Dye (ψ ∘ w) n) (t : E.cofShape → ℤ_[p]), ∀ g, ν g = 1 → ∀ n,
      PadicInt.toZModPow n ∘ (ψ ∘ z g - offset p t g) = sip u h (m n) g := by
  choose m x hx using rec_.probe ψ
  let s (n : ℕ) := {t | ∀ g, ν g = 1 →
    PadicInt.toZModPow n ∘ (ψ ∘ z g - offset p t g) = sip u h (m n) g}
  have cs (n) : IsClosed (s n) := by
    have ct : Continuous (PadicInt.toZModPow n (p := p.val)) := by
      let f : ℕ → ZMod (p.val ^ n) := Nat.cast
      simpa [Function.comp_def, f] using
        (continuous_of_discreteTopology (f := f)).comp (Tate.continuous_val_toZModPow (p := p) n)
    simp only [s, _root_.Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (continuous_pi fun i => ct.comp ((continuous_apply i).comp ?_)) continuous_const
    unfold offset
    fun_prop
  have le (n) : s (n+1) ⊆ s n := by
    intro t ht g hg
    rw [← sip_step hu h (m n) (m (n+1)), ← ht g hg]
    exact funext fun _ => (PadicInt.cast_toZModPow _ _ (Nat.le_succ n) _).symm
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s le
    (fun n => ⟨_,hx n⟩) (cs 0).isCompact cs
  exact ⟨m,t,fun g hg n => Set.mem_iInter.mp ht n g hg⟩

lemma Receives.decants (rec_ : Receives ν z u h w) (hu : Whole u) :
    Decants u h (ψ ∘ w) (E.bdReading K (beam law cont triv ψ)) := by
  obtain ⟨m,t,ht⟩ := rec_.row ψ hu
  refine ⟨m, shifted z ψ t, spoke law cont triv ψ t, ?_⟩
  filter_upwards [K.cove.openEmbedding_iota.isOpen_range.mem_nhds ⟨1,map_one _⟩]
  rintro _ ⟨g,rfl⟩ n
  rw [shifted, ← show K.res g = (ratPlace p).loc (K.cove.iota g) from K.res_eq g,
    ht _ (triv g), sip, E.port_fetch]
  exact (h.deg_pour _).eq.symm

variable [Module.Free ℤ_[p] O]

include law cont

/-- Period formula for a single sheet. -/
lemma Receives.pass {δ : Y.space.pt b → (ZMod D)ˣ} (χ : (ZMod D)ˣ →* O)
    {j : Warp p} {y : E.cofShape → ℤ}
    {L : (Y.space.pt b → ℂ) →ₗ[ℂ] ℂ}
    (rec_ : Receives ν z u h (χ ∘ δ)) (hu : Whole u)
    (endow : Endow j u h y L) (ray : HasPhase δ)
    (eν : ν = χ.comp (cycMod ℚ D))
    (i : O →+* ℂ) (hi : ∀ z : ℤ_[p], i (algebraMap _ _ z) = j.base z) :
    ∃ c : ℂ, E.Pass y j (i ∘ ν) (rinse i z) (E.readingPeriod y * c) ∧
      ∀ (σ : ℂ ≃+* ℂ) (g : GalAbs ℚ), (∀ x, σ (qbarComplex x) = qbarComplex (g x)) →
        E.readingPeriod y * σ c =
          (σ (i (ν g)))⁻¹ * L (σ ∘ i ∘ χ ∘ δ) := by
  have hv : ∀ᶠ g in 𝓝 (1 : Γ), ν g = 1 :=
    (show ∀ᶠ g in 𝓝 (1 : Γ), cycMod ℚ D g = 1 from
      (cycMod_open_ker ℚ D).mem_nhds (map_one _)).mono
        fun g hg => by rw [eν, MonoidHom.comp_apply,hg,map_one]
  obtain ⟨K, triv⟩ := (Port.eventually_res p hv).exists
  let B := Module.finBasis ℤ_[p] O
  let t := fun s => beam law cont triv (B.coord s)

  let d := fun s => (E.bdReading K (t s) : PadicAlgCl p)
  have ch (s) : Chimes j δ y L (B.coord s ∘ χ) (d s) :=
    endow.chimes ray _ (rec_.decants law cont triv (B.coord s) hu)
  refine ⟨∑ s, i (B s) * j.iso (d s), ?_, ?_⟩
  · have eqn (g k) : rinse i z (K.res g) k =
        ∑ s, i (B s) * j.base (t s g k) :=
      (sum_coord_phase B i _ hi _).symm
    have split : K.Sees (i ∘ ν) := Port.sees_of_res (pushC i ν)
      fun g => by rw [pushC_apply, triv, map_one]
    refine (EC.pass_bk_iff eqn y split _).mpr fun s => ?_
    nth_rw 1 [Function.comp_apply]
    conv_rhs => rhs; rw [eν]
    exact swing_chimes (L := L) ch i hi s
  · intro σ g hg
    conv_rhs => lhs; rw [eν]
    exact curve_chimes (L := L) ch i hi σ g hg

end BSD.P6.Spray.Cross

end OAI.NumberTheory.BirchSwinnertonDyer
