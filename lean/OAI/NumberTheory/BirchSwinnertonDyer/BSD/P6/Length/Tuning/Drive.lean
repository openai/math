module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning.Strings

/-!
# Extracting a finite-free model

Split off the contractible pairs using a residual basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning

open Common Patch Function
open Nat (Primes)

open IsLocalRing

variable {S : Finset Primes}
    {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : RepMat Γ ι R}
    (h : Ready S ρ) {A B C : Box R}

variable {I J : Type}

def Tie.mat [Fintype J] (D : Matrix I J R) : Tie (Rows R J) (Rows R I) where
  app A := actL A D
  sq f x := (map_act f _ x).symm

omit [Tight R] in
theorem Tie.exists_mat [Fintype J] (s : Tie (Rows R J) (Rows R I)) :
    ∃ D : Matrix I J R, ∀ A x, s A x = act D x := by
  classical
  let T := Box.auto R (J → R)
  let u : J → T := fun j => Pi.single j 1
  refine ⟨.of (s T u), fun A x => ?_⟩
  let f : T →ₗ[R] A := Fintype.linearCombination R x
  have hx : (Rows R J).map f u = x := funext fun _ => lc_single ..
  exact (congrArg (s A) hx.symm).trans (s.sq f u)

/-- A choice of stabilized basis and section, exhibiting the complex
with matrix D as a finite free model.

Precisely, stabilize the two-term complex [X→Y] by adding a contractible
summand on J, writing the differential in the form

    (x,z) ↦ (d x, pick x - z).

Then d and pick together with basis vectors `brace` give a decomposition of
the target (`basis`, written with minus on the basis vectors). And the
differential takes (left z,z) to brace (D z). -/
structure Drive [Fintype J] (D : Matrix I J R) where
  pick : Tie (X h) (Rows R J)
  brace : Tie (Rows R I) ((Y h).pair (Rows R J))
  left : Tie (Rows R J) (X h)
  basis (A : Box R) : Bijective (((d h).pair pick).diff brace A)
  note (A : Box R) (z) : (d h A (left A z), pick A (left A z)) - brace A (act D z) = (0,z)

namespace Drive
variable {h} [Fintype J] {D : Matrix I J R} (w : Drive h D)

def right : Tie (Rows R I) (Y h) := (Tie.fst ..).comp w.brace

/-- The chain map, into the two-term truncation. -/
theorem chain (z : J → A) : d h A (w.left A z) = w.right A (act D z) :=
  sub_eq_zero.mp (congrArg Prod.fst (w.note A z))

/-- `left` and `pick` give mutually inverse maps on cycles. -/
theorem cycles (z : J → A) (x : X h A) :
    act D z = 0 ∧ w.left A z = x ↔ d h A x = 0 ∧ w.pick A x = z := by
  have n := w.note A z
  constructor
  · rintro ⟨hz,rfl⟩
    rw [hz,map_zero,sub_zero] at n
    exact Prod.mk.inj n
  · rintro ⟨hx,rfl⟩
    have e : (w.left A (w.pick A x), act D (w.pick A x)) = (x,0) :=
      (w.basis A).injective (n.trans (show _ = (d h A x, w.pick A x) - w.brace A 0 by
        rw [hx,map_zero,sub_zero]))
    exact (Prod.mk.inj e).symm

def klass (A : Box R) : (I → A) →ₗ[R] (roster h A).plusH 2 :=
  (hear h A).comp (w.right A)

theorem exact_klass (A : Box R) : Exact (act D) (w.klass A) := by
  intro y
  rw [klass, LinearMap.comp_apply, exact_hear]
  constructor
  · rintro ⟨x,hx⟩
    let z := w.pick A x - (w.brace A y).2
    have e : (w.left A z, act D z) = (x,y) :=
      (w.basis A).injective ((w.note A z).trans
        (Prod.ext (sub_eq_zero.mpr hx).symm rfl))
    exact ⟨_,(Prod.mk.inj e).2⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,w.chain z⟩

theorem onto_klass (A : Box R) : Surjective (w.klass A) := by
  intro c
  obtain ⟨u,rfl⟩ := hear_onto h A c
  obtain ⟨⟨x,y⟩,e⟩ := (w.basis A).surjective (u,0)
  have hu : d h A x - w.right A y = u := congrArg Prod.fst e
  refine ⟨-y,?_⟩
  rw [map_neg,← hu,map_sub,(exact_hear h A).apply_apply_eq_zero,zero_sub]; rfl

/-- Change of basis in the second term. -/
def row [Fintype I] {E : Matrix I J R} (P : Matrix I I R) (eq : D = P * E)
    (b : ∀ A : Box R, Bijective (act P : (I → A) → _)) : Drive h E where
  pick := w.pick
  left := w.left
  brace := w.brace.comp (Tie.mat P)
  basis A := (w.basis A).comp (bijective_id.prodMap (b A))
  note A z := by
    change _ - w.brace A (act P (act E z)) = _
    rw [← mul_act,← eq,w.note]

end Drive

/-! ### Lift the basis -/

variable (s : Tie (X h) (Rows R J))

private theorem drive_basis [Fintype J]
    (b : Tie (Rows R I) ((Y h).pair (Rows R J)))
    (e : ∀ A, Bijective (((d h).pair s).diff b A)) :
    ∃ (D : Matrix I J R) (w : Drive h D), w.pick = s := by
  let t := ((d h).pair s).diff b
  let a := (t.symm e).comp (Tie.inr ..)
  obtain ⟨D,H⟩ := ((Tie.snd ..).comp a).exists_mat
  refine ⟨D,⟨s,b,(Tie.fst ..).comp a,e,fun A z => ?_⟩,rfl⟩
  rw [← H]
  exact t.apply_symm_apply e (0,z)

local notation "K" => resBox R
local notation "k" => ResidueField R

private theorem residue_basis [Fintype I] {G : Form R}
    {Q : Type} [AddCommGroup Q] [Module R Q]
    (π : G K →ₗ[R] Q) (onto : Surjective π)
    (card : Nat.card Q = Nat.card K ^ Fintype.card I) :
    Nonempty ((I → K) ≃ₗ[R] Q) := by
  have tor : Module.IsTorsionBySet R Q (maximalIdeal R) := by
    intro y r
    obtain ⟨x,rfl⟩ := onto y
    have zero (a : k) : r.val • a = 0 := by
      rw [Algebra.smul_def, show algebraMap R k r.val = 0 from
        (residue_eq_zero_iff _).mpr r.property,zero_mul]
    change r.val • π x = 0
    rw [← map_smul, G.kill zero,map_zero]
  let : Module k Q := tor.module
  have : IsScalarTower R k Q := tor.isScalarTower
  have := finite_resBox R
  have : Finite Q := Nat.finite_of_card_ne_zero
    (by rw [card]; exact pow_ne_zero _ Nat.card_pos.ne')
  have e : Module.finrank k (I → k) = Module.finrank k Q := by
    rw [Module.finrank_pi]
    apply Nat.pow_right_injective (Finite.one_lt_card (α := k))
    beta_reduce
    rw [← Module.natCard_eq_pow_finrank]
    exact card.symm
  exact ⟨(LinearEquiv.ofFinrankEq _ _ e).restrictScalars R⟩

private theorem complement [Fintype I] {F G : Form R}
    (f : Clear F) (g : Clear G) (t : Tie F G)
    (inj : Injective (t K))
    (card : Nat.card (Cok (t K)) = Nat.card K ^ Fintype.card I) :
    ∃ b : Tie (Rows R I) G, ∀ A, Bijective (t.diff b A) := by
  classical
  let π := Cok.mk (t K)
  obtain ⟨e⟩ := residue_basis π (Cok.onto _) card
  choose y hy using fun i : I => Cok.onto _ (e (Pi.single i 1))
  obtain ⟨b,hb⟩ := g.lift y
  have mat : π.comp (b K) = e.toLinearMap := by
    apply LinearMap.pi_ext
    intro i x
    obtain ⟨r,rfl⟩ := residue_surjective x
    rw [show residue R r = r • (1 : k) by rw [Algebra.smul_def,mul_one]; rfl,
      Pi.single_smul,map_smul,map_smul, LinearMap.comp_apply,hb]
    exact congrArg _ (hy i)
  have bij : Bijective (π.comp (b K)) := mat.symm ▸ e.bijective
  refine ⟨b,(t.diff b).iso (f.pair clearRows) g ?_⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x,z⟩ eq
    have hx : t K x = b K z := sub_eq_zero.mp eq
    have hz := bij.injective (show (π.comp (b K)) z = (π.comp (b K)) 0 by
      rw [map_zero, LinearMap.comp_apply, ← hx]; exact Cok.zero ..)
    exact Prod.ext (inj (show t K x = t K 0 by rw [hx,hz,map_zero,map_zero])) hz
  · intro x
    obtain ⟨z,hz⟩ := bij.surjective (-π x)
    obtain ⟨a,ha⟩ := (Cok.zero_iff (t K) (x + b K z)).mp
      (show π _ = 0 by rw [map_add,show π (b K z) = -π x from hz,add_neg_cancel])
    exact ⟨(a,z),sub_eq_iff_eq_add.mpr ha⟩

/-- Detect anchored cocycles on the given module. -/
def Separates (A : Box R) : Prop :=
  Injective ((s A).comp (emit h A))

private theorem inj_pair (sep : Separates h s A) :
    Injective ((d h).pair s A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := (exact_emit h A x).mp (congrArg Prod.fst hx)
  have : z = 0 := sep (by rw [map_zero]; exact congrArg Prod.snd hx)
  rw [this,map_zero]

local notation "M" => roster h A

/-- Size of the complement, by exactness. -/
private theorem card_pair (sep : Separates h s A) :
    Nat.card (M).Pr * Nat.card (Cok ((d h).pair s A)) =
      Nat.card (J → A) * Nat.card ((M).plusH 2) := by
  let f := (s A).comp (emit h A)
  let t := (d h).pair s A
  let g := (Cok.mk t).comp (LinearMap.inr R (Y h A) (J → A))
  have ex : Exact f g := by
    intro z
    rw [show g z = Cok.mk t (0,z) from rfl, Cok.zero_iff]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨w,rfl⟩ := (exact_emit h A x).mp (congrArg Prod.fst hx)
      exact ⟨w,congrArg Prod.snd hx⟩
    · rintro ⟨w,rfl⟩
      exact ⟨emit h A w, Prod.ext ((exact_emit h A).apply_apply_eq_zero w) rfl⟩
  let l := Cok.lift t ((hear h A).comp (LinearMap.fst ..))
    (fun x => (exact_hear h A).apply_apply_eq_zero x)
  have surj : Surjective l := by
    intro c
    obtain ⟨y,rfl⟩ := hear_onto h A c
    exact ⟨Cok.mk t (y,0),rfl⟩
  have el : Exact (Cok.descended ex) l := by
    intro q
    constructor
    · obtain ⟨⟨y,z⟩,rfl⟩ := Cok.onto _ q
      intro hq
      obtain ⟨x,rfl⟩ := (exact_hear h A y).mp hq
      refine ⟨Cok.mk f (z - s A x),?_⟩
      change Cok.mk t (0, z - s A x) = _
      rw [show (0, z - s A x) = (d h A x,z) - t x from Prod.ext (sub_self _).symm rfl,
        map_sub,Cok.zero,sub_zero]
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := Cok.onto _ y
      exact map_zero (hear h A)
  rw [card_of_exact el (Cok.inject_descended ex) surj, ← mul_assoc,
    ← card_of_exact (f:=f) (fun _ => Cok.zero_iff ..) sep (Cok.onto f)]

variable {p : Primes} [Algebra ℤ_[p] R] (hp : p ∈ S)
include hp

theorem prFinite (A : Box R) [Finite A] : (roster h A).PrFinite :=
  have := Tight.t2_module R A
  (roster h A).prFinite (adm_tight hp _)

variable [Fintype J] [Fintype I] (size : Fintype.card J = Fintype.card ι + Fintype.card I)
include size

private theorem card_euler [Finite A] (sep : Separates h s A) :
    Nat.card (Cok ((d h).pair s A)) = Nat.card A ^ Fintype.card I := by
  have := (prFinite h hp A).pr
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (M).Pr from Nat.card_pos)
  rw [card_pair h s sep, (prFinite h hp A).card]
  change _ = Nat.card (ι → A) * _ * _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α:=J), size, pow_add,
    Nat.card_eq_fintype_card (α:=ι), mul_right_comm]

theorem drive (sep : Separates h s K) :
    ∃ (D : Matrix I J R) (w : Drive h D), w.pick = s := by
  have := finite_resBox R
  obtain ⟨b,hb⟩ := complement (clearX h) ((clearY h hp).pair clearRows)
    ((d h).pair s) (inj_pair h s sep) (card_euler h s hp size sep)
  exact drive_basis h s b hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning
