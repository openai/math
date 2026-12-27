module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ExtractTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Notes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Angles
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Weights.Shear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import Mathlib.FieldTheory.Finite.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const

/-! Spectral propagation for the upper weight argument. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open Box Plate Weight.Hex CategoryTheory

variable {k L : Type} [Field k] [Field L] [Finite k] [Finite L]
variable {p : Nat.Primes} [Algebra ℚ_[p] ℂ]

/-- Occurrence of a Frobenius eigenvalue. -/
def Song (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (A : Box (spec k)) (i : ℤ) (z : ℂ) :=
  Tone (phiN p (pt k) A i) z

namespace Song

variable {A B C : Box (spec k)} {i j : ℤ} {z w : ℂ}

theorem roots_iff (h : Cofin p (A.stalk (pt k)).H) (x : (spec k).Pt) :
    z ∈ roots p x A i ↔ Song p A i z := by
  have := h.v_slice_finite i
  rw [roots_pt p x A (pt k),roots,evals.mem_spec,Song,Tone]
  exact Module.End.hasEigenvalue_iff_mem_spectrum.symm

private theorem pin {s t : Pin k} (h : Tone (phiN p s.pt A i) z) :
    Tone (phiN p t.pt A i) z := by
  have d := vfly_graded p (s.jet t 1) A
  refine h.of_injective (d.slice i) (fun x => Subtype.ext ?_)
    (d.slice_bijective i (vfly_pin_bijective ..)).1
  simp only [coe_phiN, DG.Graded.coe_slice,phi_gal,vgal_pin]

theorem iff_at (x : (spec k).Pt) :
    Song p A i z ↔ Tone (phiN p x A i) z := by
  obtain ⟨s,rfl⟩ := Pin.pt_surj x
  exact ⟨fun h => pin (s:=Pin.std k) h,fun h => pin (t:=Pin.std k) h⟩

theorem base_change (h : Song p A i z) (f : spec L ⟶ spec k)
    (n : ℕ) (hn : Nat.card L = Nat.card k ^ n) :
    Song p (pull f A) i (z ^ n) := by
  rw [iff_at (f (pt L)),Tone] at h
  rw [Song,Tone,phiN_pull p A f _ _ n hn,LinearMap.baseChange_pow]
  exact h.pow n

theorem ne_zero (h : Song p A i z) : z ≠ 0 :=
  Tone.ne_zero h (phiN_bijective ..).1

theorem active (h : Song p A i z) : ¬ (A.stalk (pt k)).H.Vanishes i := by
  obtain ⟨x,ne,-⟩ := Tone.heard h
  intro v
  have := (Vdg.vanishes p _ v).subsingleton
  exact ne (Subsingleton.elim ..)

theorem either (h : Song p B i z)
    (ha : Cofin p (A.stalk (pt k)).H)
    {f : A ⟶ B} {g : B ⟶ C} {d e} (df : Deg d f) (dg : Deg e g)
    (ex : Exact f g) :
    Song p A (i-d) z ∨ Song p C (i+e) z := by
  have := ha.v_slice_finite (i-d)
  have hf := df.vm p (pt k)
  have hg := dg.vm p (pt k)
  have t := Tone.either h (s:=phiN p (pt k) A _) (r:=phiN p (pt k) C _) _ _ 1
    (fun _ => by exact Subtype.ext (phi_vm ..))
    (fun _ => by rw [one_smul]; exact Subtype.ext (phi_vm ..))
    (hf.slice_exact hg (ex.vm p _ df ha) _ i _ (sub_add_cancel _ _) rfl)
  rw [map_one,one_mul] at t
  exact t

theorem iso (h : Song p A i z) (f : A ⟶ B) [IsIso f] (df : Deg 0 f) :
    Song p B i z :=
  Tone.of_injective h _ (fun _ => by exact Subtype.ext (phi_vm ..))
    ((df.vm_graded p _).slice_bijective i (vm_bijective ..)).1

theorem unit : Song p (U p (spec k)) 0 1 := by
  let a : (V p (pt k) (U p _)).slice 0 := ⟨vunit p _,deg_vunit ..⟩
  refine Tone.iff.mpr ⟨TensorProduct.mk ℚ_[p] ℂ _ 1 a,?_,?_⟩
  · have : phiN p (pt k) _ 0 a = a := Subtype.ext (phi_vunit ..)
    simp [this]
  · rw [Ne, (map_eq_zero_iff _ (Module.FaithfullyFlat.tensorProduct_mk_injective _))]
    exact fun e => vunit_ne_zero p _ (congrArg Subtype.val e)

omit [Algebra ℚ_[p] ℂ] in
private def melody (p : Nat.Primes) (A : Box (spec k)) :
    (V p (pt k) A).Hom (V p (pt k) A) where
  toAddMonoidHom := (phi p (pt k) A).toAddMonoidHom
  map_deg := fun i _ h => by rw [add_zero]; exact phi_graded _ _ _ h
  d_map x := by rw [Vdg.d,Vdg.d,map_zero,tw_zero]

private theorem linear (p : Nat.Primes) (A : Box (spec k)) :
    (melody p A).Linear ℚ_[p] := fun _ _ => (phi p (pt k) A).map_smul _ _

theorem total (h : Song p A i z) : Tone (phi p (pt k) A) z :=
  Note.total (hs:=linear p A) h

theorem tensor (h : Song p A i z) (g : Song p B j w)
    (ha : Cofin p (A.stalk (pt k)).H) (hb : primary p (B.stalk (pt k)).H) :
    Song p (A ⊙[p] B) (i+j) (z*w) := by
  apply Note.combine (hs:=linear p A) (ht:=linear p B) (hr:=linear p (A ⊙[p] B)) h g
    _ (vpair_bijective ha hb).1
  · intro _ _ da db
    rw [TensorProduct.lift.tmul]
    exact vpair_deg ha hb da db
  · intro _ _
    rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul]
    exact phi_vpair ha hb _ _

private theorem unscale {K M : Type} [Field K] [Algebra K ℂ]
    [AddCommGroup M] [Module K M] {s : Module.End K M}
    (r : K) (ne : r ≠ 0) (h : Tone (r • s) z) :
    Tone s ((algebraMap K ℂ r)⁻¹ * z) := by
  obtain ⟨x,hx,nx⟩ := Tone.iff.mp h
  refine Tone.iff.mpr ⟨x,?_,nx⟩
  rw [mul_smul,eq_inv_smul_iff₀ ((map_ne_zero _).mpr ne),algebraMap_smul]
  rwa [LinearMap.baseChange_smul,LinearMap.smul_apply] at hx

theorem detwist {v : (spec k).Inv p} {d}
    (h : Song p (twist v d A) i z) (ha : primary p (A.stalk (pt k)).H) :
    Song p A i ((Nat.card k : ℂ)^d * z) := by
  have e : (Nat.card k : ℂ)^d =
      (algebraMap ℚ_[p] ℂ ((Nat.card k : ℚ_[p]) ^ (-d)))⁻¹ := by
    rw [map_zpow₀,map_natCast,zpow_neg,inv_inv]
  rw [e]
  apply unscale _ (zpow_ne_zero _ (by exact_mod_cast Nat.card_pos.ne'))
  let g := LinearEquiv.ofBijective _
    ((vtwist_graded v d ha).slice_bijective i (vtwist_bijective v d ha))
  refine Tone.of_injective h g.symm.toLinearMap ?_ g.symm.injective
  intro x
  obtain ⟨x,rfl⟩ := g.surjective x
  change (_ : ℚ_[p]) • phiN _ _ _ _ (g.symm _) = g.symm _
  rw [g.symm_apply_apply, ← g.injective.eq_iff, g.apply_symm_apply, map_smul]
  exact Subtype.ext (phi_vtwist v d ha _).symm

end Song

theorem extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : spec L ⟶ spec k),
      Nat.card L = Nat.card k ^ n := by
  have := NeZero.of_pos hn
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  exact ⟨FiniteField.Extension k (ringChar k) n,inferInstance,inferInstance,
    specMap (algebraMap _ _),FiniteField.natCard_extension ..⟩

theorem size (f : spec L ⟶ spec k) :
    ∃ n : ℕ, 0 < n ∧ Nat.card L = Nat.card k ^ n := by
  let := f.ring.toAlgebra
  exact ⟨_,Module.finrank_pos,Module.natCard_eq_pow_finrank⟩

private theorem commute (x : ℝ) (i : ℤ) (n : ℕ) :
    (x^i)^n = (x^n)^i := by
  rw [← zpow_natCast,← zpow_natCast, ← zpow_mul,← zpow_mul,mul_comm]

variable {A : Box (spec k)} {i j d w : ℤ} {z : ℂ}

/-- Weight bound for one eigenvalue suffices after finite base extension. -/
theorem Song.bound_over (h : Song p A i z) (f : spec L ⟶ spec k)
    (hb : ∀ z', Song p (pull f A) i z' → ‖z'‖ ^ 2 ≤ (Nat.card L : ℝ) ^ w) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ w := by
  obtain ⟨n,pos,eq⟩ := size f
  specialize hb _ (h.base_change f n eq)
  rw [eq,Nat.cast_pow,norm_pow,← pow_right_comm,← commute] at hb
  exact le_of_pow_le_pow_left₀ pos.ne' (by positivity) hb

theorem Song.bound_twist {v : (spec k).Inv p} (h : Song p (twist v d A) i z)
    (ha : primary p (A.stalk (pt k)).H)
    (hb : ∀ z', Song p A i z' → ‖z'‖ ^ 2 ≤ (Nat.card k : ℝ) ^ (w + 2*d)) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ w := by
  have hp : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos
  specialize hb _ (h.detwist ha)
  rw [norm_mul,norm_zpow,Complex.norm_natCast,mul_pow,two_mul,
    zpow_add₀ hp.ne', zpow_add₀ hp.ne',← sq,mul_comm _ (_ ^ 2)] at hb
  exact le_of_mul_le_mul_right hb (by positivity)

/-- Estimate from power traces (no cancellation between degrees). -/
theorem Song.bound_trace (h : Song p A i z)
    (ha : Cofin p (A.stalk (pt k)).H) (hs : (A.stalk (pt k)).H.Single j)
    (c : ℝ)
    (hb : ∀ {F : Type} [Field F] [Finite F] (f : spec F ⟶ spec k),
      ‖algebraMap ℚ_[p] ℂ (chi p (𝟙 (pull f A)))‖ ^ 2 ≤ c * (Nat.card F : ℝ) ^ w) :
    ‖z‖ ^ 2 ≤ (Nat.card k : ℝ) ^ w := by
  have := ha.v_finite
  rw [← one_mul ‖z‖]
  have hp : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos
  refine sq_rate _ _ _ c zero_le_one (by positivity) (fun n hn => ?_) _
    (Module.End.hasEigenvalue_iff_mem_spectrum.mp h.total)
  obtain ⟨F,_,_,f,e⟩ := extension k n hn
  specialize hb f
  have sign (x : ℂ) : ‖tw j x‖ = ‖x‖ := by
    by_cases t : Even j <;> simp [tw,t]
  rw [chi_pull_id p (pt k) f n e,DG.supertrace_single (Vdg.single p _ hs),
    map_tw,sign,← LinearMap.trace_baseChange,LinearMap.baseChange_pow,e,Nat.cast_pow,← commute] at hb
  rw [one_pow,one_mul]; exact hb

end BSD.Moon.Weights

end

/-! Coefficient conditions in weight arguments. -/

@[expose] public noncomputable section

namespace BSD.Moon.Weights

open CategoryTheory AlgebraicGeometry
open Box Plate

variable {X Y : Land}
variable {p : Nat.Primes} {A B : Box X}
variable {k : Type} [Field k] [Finite k] {f : X ⟶ spec k}
variable {d : ℕ}

/-- Adic, concentrated in degree 0, divisible. -/
structure Score (p : Nat.Primes) (A : Box X) : Prop where
  adic : Adic p A
  single : A.Single 0
  div : ∀ x, Divisible (A.stalk x).H

structure Music (p : Nat.Primes) (A : Box X) : Prop extends Score p A where
  lisse : A.Lisse

lemma Score.pull (h : Score p A) (g : Y ⟶ X) : Score p (pull g A) :=
  ⟨h.adic.pull g,h.single.pull g,fun x => h.div (g x)⟩

lemma Music.pull (h : Music p A) (g : Y ⟶ X) : Music p (pull g A) :=
  ⟨h.toScore.pull g,h.lisse.pull g⟩

lemma Music.unit : Music p (U p X) := by
  have hl : (U p X).Lisse := (lives_constant X (Udg p)).lisse
  refine ⟨⟨⟨unit_cofin p,hl.strat⟩,(rawSingle_U p X).derived, fun x => ?_⟩,hl⟩
  let T := (U p X).stalk x
  let r : T →+ T.cycles := AddMonoidHom.mk' (fun x => ⟨x,rfl⟩) (by intros; rfl)
  exact ((isDivisible_U p X x).of_surjective (f:=r) (fun x => ⟨x.1,rfl⟩)).of_surjective
    T.surjective_classMap

lemma Music.tensor (h : Music p A) (g : Music p B) : Music p (A ⊙[p] B) :=
  have l := h.lisse.tensor p g.lisse
  have hd (x) := sd_tensor (h.adic.cofin x) (h.single x) (h.div x)
    (g.adic.primary x) (g.single x) (g.div x)
  ⟨⟨⟨fun x => (h.adic.cofin x).tensor (g.adic.cofin x),l.strat⟩,
    fun x => (hd x).1,fun x => (hd x).2⟩,l⟩

def pulse (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (A : Box X) : Signals X :=
  fun z => algebraMap ℚ_[p] ℂ (chi p (𝟙 (pull z A)))

variable [Algebra ℚ_[p] ℂ] {w : ℤ} {R : ℝ}

lemma pulse_pull (g : Y ⟶ X) (z : spec k ⟶ Y) :
    pulse p (pull g A) z = pulse p A (z ≫ g) := rfl

@[simp] lemma pulse_unit (z : spec k ⟶ X) :
    pulse p (U p X) z = 1 := by
  rw [pulse,pull_U,chi_unit_id,map_one]

lemma pulse_tensor (h : Adic p A) (l : Adic p B) (z : spec k ⟶ X) :
    pulse p (A ⊙[p] B) z = pulse p A z * pulse p B z := by
  rw [pulse,pull_tensor,chi_tensor_id ((h.pull z).cofin (pt k)) ((l.pull z).cofin _),map_mul]
  rfl

/-- Uniform pointwise bound. -/
def Pitch (p : Nat.Primes) [Algebra ℚ_[p] ℂ] (A : Box X) (w : ℤ) (R : ℝ) : Prop :=
  ∀ {F : Type} [Field F] [Finite F] (z : spec F ⟶ X),
    ‖pulse p A z‖ ^ 2 ≤ R * (Nat.card F : ℝ)^w

lemma Pitch.pull (h : Pitch p A w R) (g : Y ⟶ X) :
    Pitch p (pull g A) w R :=
  fun z => h (z ≫ g)

lemma Pitch.unit : Pitch p (U p X) 0 1 := by
  intro F _ _ z
  simp

end BSD.Moon.Weights

end
end OAI.NumberTheory.BirchSwinnertonDyer
