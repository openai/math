module
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.RingTheory.Nakayama
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Finite levels in a 2-adic algebra
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSDSpec.Recovery.Prime

variable {A : Type} [Ring A] [Algebra ℤ_[2] A]

/-- Congruence modulo 2^j A. -/
def Near (j : ℕ) (x y : A) := ∃ z, x - y = (2^j : ℤ_[2]) • z

namespace Near

variable {j : ℕ} {x y z : A}

lemma refl (j : ℕ) (x : A) : Near j x x := ⟨0,by simp⟩

lemma symm : Near j x y → Near j y x := by
  rintro ⟨w,h⟩
  exact ⟨-w,by rw [smul_neg,← h,neg_sub]⟩

lemma trans : Near j x y → Near j y z → Near j x z := by
  rintro ⟨w,h⟩ ⟨u,k⟩
  exact ⟨w+u,by rw [smul_add,← h,← k]; abel⟩

lemma mul_left (h : Near j x y) (a : A) : Near j (a*x) (a*y) := by
  obtain ⟨w,e⟩ := h
  exact ⟨a*w,by rw [← mul_sub,e,mul_smul_comm]⟩

lemma mul_right (h : Near j x y) (a : A) : Near j (x*a) (y*a) := by
  obtain ⟨w,e⟩ := h
  exact ⟨w*a,by rw [← sub_mul,e,smul_mul_assoc]⟩

end Near

variable {G : Type} [Group G] (f : G →* A)

/-- Kernel after reduction modulo 2^j A. -/
def veil (j : ℕ) : Subgroup G where
  carrier := {g | Near j (f g) 1}
  one_mem' := by change Near ..; rw [map_one]; exact .refl ..
  mul_mem' {g h} (hg : Near _ _ _) (hh : Near _ _ _) := by
    change Near ..
    simpa using (hg.mul_right (f h)).trans (hh.mul_left 1)
  inv_mem' {g} (hg : Near _ _ _) := by
    change Near ..
    simpa only [← map_mul,inv_mul_cancel,map_one,mul_one] using (hg.mul_left (f g⁻¹)).symm

instance veil_normal (j : ℕ) : (veil f j).Normal where
  conj_mem a (ha : Near _ _ _) b := by
    change Near ..
    simpa only [mul_one,← map_mul,mul_inv_cancel,map_one] using (ha.mul_left (f b)).mul_right (f b⁻¹)

lemma ker_le_veil (j : ℕ) : f.ker ≤ veil f j := by
  intro g (hg : f g = 1)
  change Near ..
  rw [hg]
  exact .refl ..

lemma near_iff {j : ℕ} {g h : G} :
    Near j (f g) (f h) ↔ (g : G ⧸ veil f j) = h := by
  rw [QuotientGroup.eq]
  constructor
  · intro hg
    change Near ..
    simpa only [← map_mul,inv_mul_cancel,map_one] using (hg.mul_left (f g⁻¹)).symm
  · intro (hg : Near _ _ _)
    simpa only [mul_one,← map_mul,mul_inv_cancel_left] using (hg.mul_left (f g)).symm

abbrev res (j : ℕ) : ℤ_[2] →+* ZMod (2^j) := PadicInt.toZModPow j

lemma res_zero (j : ℕ) (x : ℤ_[2]) :
    res j x = 0 ↔ (2^j : ℤ_[2]) ∣ x := by
  rw [res, ← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  norm_num

lemma Near.res_eq {j : ℕ} {x y : A} (h : Near j x y) (τ : A →ₗ[ℤ_[2]] ℤ_[2]) :
    res j (τ x) = res j (τ y) := by
  obtain ⟨z,e⟩ := h
  rw [← sub_eq_zero,← map_sub,res_zero,← map_sub,e,map_smul,smul_eq_mul]
  exact dvd_mul_right ..

section Finite

variable [Module.Finite ℤ_[2] A] [Module.Free ℤ_[2] A]

private lemma embedded (j : ℕ) :
    Nonempty ((G ⧸ veil f j) ↪ (Fin (Module.finrank ℤ_[2] A) → ZMod (2^j))) := by
  let e := (Module.finBasis ℤ_[2] A).equivFun
  let v (x : G ⧸ veil f j) := f x.out
  refine ⟨⟨fun x i => res j (e (v x) i), ?_⟩⟩
  intro x y h
  have r (i) : (2^j : ℤ_[2]) ∣ e (v x - v y) i := by
    rw [← res_zero,map_sub,Pi.sub_apply,map_sub,sub_eq_zero]
    exact congrFun h i
  choose z hz using r
  have : Near j (v x) (v y) := by
    refine ⟨e.symm z, e.injective ?_⟩
    rw [map_smul,e.apply_symm_apply]
    exact funext hz
  simpa using (near_iff f).mp this

instance veil_finite (j : ℕ) : Finite (G ⧸ veil f j) :=
  Finite.of_injective _ (embedded f j).some.injective

lemma veil_size (j : ℕ) :
    Nat.card (G ⧸ veil f j) ≤ (2^j) ^ Module.finrank ℤ_[2] A := by
  have := Nat.card_le_card_of_injective _ (embedded f j).some.injective
  rwa [Nat.card_fun, Nat.card_fin,Nat.card_eq_fintype_card (α := ZMod _),ZMod.card] at this

lemma exists_pow_mem_veil (j : ℕ) (g : G) :
    ∃ m : ℕ, 0 < m ∧ g^m ∈ veil f j := by
  refine ⟨Nat.card (G ⧸ veil f j),Nat.card_pos,?_⟩
  rw [← QuotientGroup.eq_one_iff,QuotientGroup.mk_pow]
  exact pow_card_eq_one'

lemma isOpen_veil [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace A] [T2Space A] [IsTopologicalAddGroup A] [ContinuousSMul ℤ_[2] A]
    (hc : Continuous f) (j : ℕ) : IsOpen (veil f j : Set G) := by
  let : CompactSpace A := Module.Finite.compactSpace ℤ_[2] _
  let s := Set.range (fun x : A => (2^j : ℤ_[2]) • x)
  have c : IsClosed s := (isCompact_range (by fun_prop)).isClosed
  let : (veil f j).FiniteIndex := ⟨Nat.card_pos.ne'⟩
  suffices IsClosed (veil f j : Set G) from Subgroup.isOpen_of_isClosed_of_finiteIndex _ this
  have e : (veil f j : Set G) = (fun g => f g - 1) ⁻¹' s := by
    ext g
    exact exists_congr (fun _ => eq_comm)
  rw [e]
  exact c.preimage (hc.sub continuous_const)

end Finite

def Woven : Prop := Submodule.span ℤ_[2] (Set.range f) = ⊤

/-- Nakayama for any submodule containing representatives of the
image modulo 2A. -/
lemma woven_fill [Module.Finite ℤ_[2] A] (hf : Woven f) (S : Submodule ℤ_[2] A)
    (h : ∀ g, ∃ y ∈ S, Near 1 (f g) y) :
    S = ⊤ := by
  apply top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top le_rfl ?_)
  apply le_trans (show (⊤ : Submodule ℤ_[2] A) ≤ Submodule.span ℤ_[2] (Set.range f) from hf.ge)
  rw [Submodule.span_le]
  rintro _ ⟨g,rfl⟩
  obtain ⟨y,hy,z,hz⟩ := h g
  refine Submodule.mem_sup.mpr ⟨y,hy,(2^1 : ℤ_[2]) • z,
    Submodule.smul_mem_smul ?_ Submodule.mem_top, by rw [← hz]; abel⟩
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

abbrev cloth := Algebra.adjoin ℤ_[2] (Set.range f)

def weave : G →* cloth f := f.codRestrict _ fun g => Algebra.subset_adjoin ⟨g,rfl⟩

lemma cloth_span : (cloth f).toSubmodule = Submodule.span ℤ_[2] (Set.range f) := by
  rw [cloth,Algebra.adjoin_eq_span,show Set.range f = ((MonoidHom.mrange f : Set A)) by rfl,
    (MonoidHom.mrange f).closure_eq]

lemma woven_weave : Woven (weave f) := by
  let R := (cloth f).toSubmodule
  apply Submodule.map_injective_of_injective R.subtype_injective
  rw [Submodule.map_subtype_top,Submodule.map_span, ← Set.range_comp]
  exact (cloth_span f).symm

lemma cloth_finite [Module.Finite ℤ_[2] A] : Module.Finite ℤ_[2] (cloth f) := by
  change Module.Finite ℤ_[2] ((cloth f).toSubmodule)
  infer_instance

lemma cloth_free [Module.Finite ℤ_[2] A] [Module.Free ℤ_[2] A] :
    Module.Free ℤ_[2] (cloth f) := by
  change Module.Free ℤ_[2] ((cloth f).toSubmodule)
  infer_instance

lemma cloth_size [Module.Finite ℤ_[2] A] :
    Module.finrank ℤ_[2] (cloth f) ≤ Module.finrank ℤ_[2] A :=
  (cloth f).toSubmodule.finrank_le

lemma weave_cont [TopologicalSpace G] [TopologicalSpace A] (hc : Continuous f) :
    Continuous (weave f) := by
  exact hc.subtype_mk _

lemma weave_ker : (weave f).ker = f.ker :=
  SetLike.ext fun _ => Subtype.ext_iff

end BSDSpec.Recovery.Prime

end

/-!
# Middle residues of a dyadic trace

A fixed rotation and repeated squaring as a substitute for access
to all near-identity scalar rotations.
-/

noncomputable section

namespace BSDSpec.Recovery.Prime

open Filter

/-- Middle half (closed), i.e., no integer lift of absolute value
strictly smaller than a quarter of the modulus. -/
@[expose] public def Middle (j : ℕ) (z : ZMod (2^j)) : Prop :=
  ∀ m : ℤ, (m : ZMod (2^j)) = z → 2^j ≤ 4 * |m|

private lemma paired (j : ℕ) (a b : ℤ_[2])
    (h : 2^j ∣ 2*(a-b)) (hn : ¬ 2^j ∣ a-b) :
    Middle j (res j a) ∨ Middle j (res j b) := by
  by_contra! s
  unfold Middle at s
  push Not at s
  obtain ⟨⟨x,hx,bx⟩,⟨y,hy,by'⟩⟩ := s
  rw [← res_zero,map_mul,map_sub,← hx,← hy,map_ofNat,← Int.cast_sub,
    ← Int.cast_ofNat,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  have e : 2*(x-y) = 0 := Int.eq_zero_of_abs_lt_dvd h
    (by rw [abs_mul]; norm_num; linarith [abs_sub x y])
  apply hn
  rw [← res_zero,map_sub,← hx,← hy,show x=y by linarith,sub_self]

variable {G A : Type} [Group G] [Ring A] [Algebra ℤ_[2] A]
    {f : G →* A} {τ : A →ₗ[ℤ_[2]] ℤ_[2]}

private lemma step_two {j : ℕ} {a : ℤ_[2]} :
    2^(j+1) ∣ 2*a ↔ 2^j ∣ a := by
  rw [pow_succ',mul_dvd_mul_iff_left (by norm_num : (2 : ℤ_[2]) ≠ 0)]

private lemma started (hf : Woven f) (L : A →ₗ[ℤ_[2]] ℤ_[2])
    (h : ∃ g, L (f g) ≠ 0) :
    ∃ g v, (∀ x, 2^v ∣ L x) ∧ ¬ 2^(v+1) ∣ L (f g) := by
  classical
  have h' : ∃ v : ℕ, ∃ g, ¬ 2^(v+1) ∣ L (f g) := by
    obtain ⟨g,hg⟩ := h
    refine ⟨(L (f g)).valuation,g,?_⟩
    simpa [Ideal.mem_span_singleton] using
      (PadicInt.mem_span_pow_iff_le_valuation _ hg _).not.mpr (Nat.not_succ_le_self _)
  let v := Nat.find h'
  obtain ⟨g,hg⟩ := Nat.find_spec h'
  refine ⟨g,v,?_,hg⟩
  have sub : Submodule.span ℤ_[2] (Set.range f) ≤
      Submodule.comap L (Ideal.span {2^v}) := by
    rw [Submodule.span_le]
    rintro _ ⟨s,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    cases e : v with
    | zero => simp
    | succ t =>
      by_contra he
      exact Nat.find_min h' (show t < v by omega) ⟨s,he⟩
  rw [show _ = _ from hf] at sub
  exact fun x => Ideal.mem_span_singleton.mp (sub (Submodule.mem_top (x := x)))

private def turn (f : G →* A) (τ : A →ₗ[ℤ_[2]] ℤ_[2]) (h : G) :
    A →ₗ[ℤ_[2]] ℤ_[2] := τ.comp (LinearMap.mulLeft ℤ_[2] (f h - 1))

private structure Spin (f : G →* A) (τ : A →ₗ[ℤ_[2]] ℤ_[2]) (h g : G) (j : ℕ) : Prop where
  base : h ∈ veil f 2
  all : ∀ x, 2^j ∣ turn f τ h x
  exact : ¬ 2^(j+1) ∣ turn f τ h (f g)

variable {h g : G} {j : ℕ}

private lemma Spin.higher (s : Spin f τ h g j) :
    Spin f τ (h^2) g (j+1) := by
  obtain ⟨z,hz⟩ := (show Near 2 (f h) 1 from s.base)
  have eqn (x : A) : turn f τ (h^2) x =
      2*(turn f τ h x + 2*turn f τ h (z*x)) := by
    have d : f (h^2) - 1 = (f h - 1) + (f h - 1) + (f h - 1) * (f h - 1) := by
      rw [map_pow, sq, sub_mul, one_mul, mul_sub, mul_one]
      abel
    unfold turn
    simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,d,add_mul,map_add]
    rw [mul_assoc,
      show (f h - 1)*((f h - 1)*x) = (2^2 : ℤ_[2]) • ((f h - 1)*(z*x)) by
        rw [hz,smul_mul_assoc _ z x,mul_smul_comm],map_smul,smul_eq_mul]
    ring
  refine ⟨(veil f 2).pow_mem s.base _,fun x => ?_,?_⟩
  · rw [eqn, step_two]
    exact dvd_add (s.all _) (dvd_mul_of_dvd_right (s.all _) _)
  · rw [eqn, step_two, dvd_add_left (step_two.mpr (s.all _))]
    exact s.exact

private lemma Spin.options (s : Spin f τ h g j) (y : G) (hy : Near 1 (f g) (f y)) :
    Middle (j+1) (res (j+1) (τ (f (h*y)))) ∨ Middle (j+1) (res (j+1) (τ (f y))) := by
  have e : τ (f (h*y)) - τ (f y) = turn f τ h (f y) := by
    change _ = τ ((f h - 1) * f y)
    rw [map_mul,sub_mul,one_mul,map_sub]
  apply paired
  · rw [step_two,e]
    apply s.all
  · rw [e]
    obtain ⟨z,hz⟩ := hy
    rw [pow_one, sub_eq_iff_eq_add] at hz
    intro d
    apply s.exact
    rw [hz,map_add,map_smul,smul_eq_mul]
    exact dvd_add (step_two.mpr (s.all _)) d

/-- A bounded collection of left translates suffices for a cover. -/
@[expose] public def Wraps (C : ℕ) (P : G → Prop) : Prop :=
  ∃ S : Finset G, S.card ≤ C ∧ ∀ y, ∃ x ∈ S, P (x*y)

private lemma Spin.wraps [Finite (G ⧸ veil f 1)] (s : Spin f τ h g j) :
    Wraps (2*Nat.card (G ⧸ veil f 1))
      (fun y => Middle (j+1) (res (j+1) (τ (f y)))) := by
  classical
  let Q := G ⧸ veil f 1
  let := Fintype.ofFinite Q
  let x (i : Bool × Q) : G := if i.1 then h*i.2.out else i.2.out
  refine ⟨Finset.univ.image x, Finset.card_image_le.trans (by simp [Q,Nat.card_eq_fintype_card]), ?_⟩
  intro y
  let z : Q := QuotientGroup.mk (g*y⁻¹)
  have hn : Near 1 (f g) (f (z.out*y)) := by
    rw [near_iff, QuotientGroup.mk_mul]
    have : (z.out : G ⧸ veil f 1) = QuotientGroup.mk (g*y⁻¹) := QuotientGroup.out_eq' z
    rw [this,← QuotientGroup.mk_mul]
    simp
  rcases s.options _ hn with e|e
  · refine ⟨x (true,z),Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    rwa [show x (true,z) = h*z.out by rfl,mul_assoc]
  · exact ⟨x (false,z),Finset.mem_image_of_mem _ (Finset.mem_univ _),e⟩

public lemma wrap_rotation [Module.Finite ℤ_[2] A] [Module.Free ℤ_[2] A]
    (hf : Woven f) (hh : h ∈ veil f 2)
    (he : ∃ y : G, τ (f (h*y)) ≠ τ (f y)) :
    ∃ C : ℕ, 0 < C ∧
      ∀ᶠ j in atTop, Wraps C (fun y => Middle j (res j (τ (f y)))) := by
  have hv : ∃ y, turn f τ h (f y) ≠ 0 := by
    obtain ⟨y,e⟩ := he
    refine ⟨y,?_⟩
    change τ ((f h - 1)*f y) ≠ 0
    rwa [sub_mul,one_mul,map_sub, ← map_mul, sub_ne_zero]
  obtain ⟨g,v,s0,s1⟩ := started hf _ hv
  have hs (k) (hk : v ≤ k) : ∃ r, Spin f τ r g k := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨h,hh,s0,s1⟩
    | succ _ _ ih => exact ⟨_,ih.choose_spec.higher⟩
  refine ⟨2*Nat.card (G ⧸ veil f 1),Nat.mul_pos (by decide) Nat.card_pos,?_⟩
  filter_upwards [eventually_gt_atTop v] with j hj
  obtain (_|j) := j
  · omega
  exact (hs j (by omega)).choose_spec.wraps

/-- Positive fraction in any finite quotient detecting the property. -/
public lemma Wraps.card {C : ℕ} {P : G → Prop} (h : Wraps C P)
    {F : Type} [Group F] [Finite F] (r : G →* F) (hr : Function.Surjective r)
    (S : Finset F) (hs : ∀ y, P y → r y ∈ S) :
    Nat.card F ≤ C * S.card := by
  classical
  obtain ⟨X,hX,h⟩ := h
  let lift (i : X × S) := (r i.1)⁻¹ * i.2
  have surj : Function.Surjective lift := by
    intro a
    obtain ⟨y,rfl⟩ := hr a
    obtain ⟨x,hx,e⟩ := h y
    refine ⟨(⟨x,hx⟩, ⟨_,hs _ e⟩),?_⟩
    simp [lift]
  refine (Nat.card_le_card_of_surjective _ surj).trans ?_
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simpa using Nat.mul_le_mul_right S.card hX

end BSDSpec.Recovery.Prime

end
end OAI.NumberTheory.BirchSwinnertonDyer
