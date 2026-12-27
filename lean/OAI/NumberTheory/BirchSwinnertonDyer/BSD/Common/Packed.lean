module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open MarkDivision Function

namespace FrameGrid.Seat

variable {r n : ℕ}

def rowCoe : Modn n (Row r) →ₗ[ZMod n] (Fin r → ZMod n) :=
  Modn.liftₗ n (AddMonoidHom.mk' (fun y i => (y i : ZMod n)) fun _ _ => by ext; simp)

lemma rowCoe_bijective : Bijective (rowCoe (r := r) (n := n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y
    induction y with | _ y =>
      intro e
      choose z hz using fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) n).mp (congrFun e i)
      exact (Modn.mk_eq_zero ..).mpr ⟨z,funext fun i => by rw [Pi.smul_apply,hz,nsmul_eq_mul]⟩
  · intro y
    choose z hz using fun i => ZMod.intCast_surjective (y i)
    exact ⟨Modn.mk n z,funext hz⟩

lemma card_row (r n : ℕ) : Nat.card (Modn n (Row r)) = n ^ r := by
  rw [Nat.card_congr (Equiv.ofBijective rowCoe rowCoe_bijective),Nat.card_fun,Nat.card_fin,
    Nat.card_zmod]

variable {A : Type} [AddCommGroup A]

lemma bijective_row_of_basis (y : Fin r → A)
    (b : Module.Basis (Fin r) (ZMod n) (Modn n A)) (hb : ∀ i, b i = Modn.mk n (y i)) :
    Bijective (Modn.map n (dot y)) := by
  have he : (Modn.map n (dot y) : Modn n (Row r) → _) = b.equivFun.symm ∘ rowCoe := by
    funext x
    induction x with | _ x =>
      rw [Modn.map_mk,comp_apply,b.equivFun_symm_apply]
      simp_rw [dot_apply,map_sum,map_zsmul,hb]
      apply Finset.sum_congr rfl
      intro i _
      exact (Int.cast_smul_eq_zsmul (ZMod n) ..).symm
  rw [he]
  exact b.equivFun.symm.bijective.comp rowCoe_bijective

variable {K : Type} [Field K] {P : FrameGrid K A A}
variable (M : Seat P r)

/-- Division hypotheses and size, over algebraically closed fields. -/
structure Packed (n g : ℕ) : Prop where
  base : Surjective (BlochPt.base : M.J → A)
  div : Surjective (fun a : A => n • a)
  card : Nat.card (ntors A n) = n ^ (2*g)
  tame : (n : K) ≠ 0

abbrev H (n : ℕ) := ntors M.J n

def proj (n : ℕ) : M.H n →+ ntors A n := ntors.map n (BlochPt.proj _ _)

@[simp] lemma proj_val (x : M.H n) : (M.proj n x).val = x.val.base := rfl

lemma unit_div [IsAlgClosed K] (a : Kˣ) (hn : 0 < n) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a.val hn
  have : b ≠ 0 := by rintro rfl; exact a.ne_zero (hb.symm.trans (zero_pow hn.ne'))
  exact ⟨Units.mk0 b this,Units.ext hb⟩

namespace Packed

variable {M} {g : ℕ} [NeZero n] [IsAlgClosed K] (h : M.Packed n g)

include h

lemma divide {x : M.J} {a} (ha : n • a = x.base) :
    ∃ z : M.J, z.base = a ∧ n • z = x := by
  obtain ⟨y,rfl⟩ := h.base a
  obtain ⟨t,ht⟩ := BlochPt.exists_torus_add (x := n • y) (y := x) (by rw [BlochPt.nsmul_base,ha])
  choose b hb using fun i => unit_div (t i).toMul (NeZero.pos n)
  refine ⟨M.tor (fun i => .ofMul (b i)) + y, by simp [tor], ?_⟩
  rw [smul_add, ← map_nsmul,← ht]
  exact congrArg (fun s => M.tor s + _) (funext fun i => Additive.toMul.injective (hb i))

lemma surj : Surjective (fun x : M.J => n • x) := by
  intro x
  obtain ⟨a,ha⟩ := h.div x.base
  obtain ⟨z,-,he⟩ := h.divide ha
  exact ⟨z,he⟩

lemma proj_surjective : Surjective (M.proj n) := by
  intro v
  obtain ⟨z,hz,e⟩ := h.divide (x := 0) (ntors.smul_val v)
  exact ⟨⟨z,ntors.mem_iff.mpr e⟩,Subtype.ext hz⟩

lemma card_tail : Nat.card (M.proj n).ker = n ^ r := by
  let F (t : Fin r → rootsOfUnity n K) := fun i => Additive.ofMul (t i).val
  let e (t) : (M.proj n).ker :=
    ⟨⟨M.tor (F t), ntors.mem_iff.mpr (by
      rw [← map_nsmul,show n • F t = 0 from funext fun i =>
        Additive.toMul.injective ((t i).property : _ ^ n = _),map_zero])⟩,Subtype.ext rfl⟩
  have he : Bijective e := by
    constructor
    · intro x y a
      have : F x = F y := BlochPt.torus_injective _ _ congr(($a).val.val)
      exact funext fun i => Subtype.ext (congrArg Additive.toMul (congrFun this i))
    · rintro ⟨x,hx⟩
      obtain ⟨s,hs⟩ := BlochPt.exists_torus (x := x.val) (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx))
      have hz : n • s = 0 := BlochPt.torus_injective _ _ (by rw [map_nsmul,hs,ntors.smul_val,map_zero])
      exact ⟨fun i => ⟨(s i).toMul,congrArg Additive.toMul (congrFun hz i)⟩,Subtype.ext (Subtype.ext hs)⟩
  have : NeZero (n : K) := ⟨h.tame⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  rw [← Nat.card_congr (Equiv.ofBijective e he),Nat.card_fun,Nat.card_fin,hz.card_rootsOfUnity]

lemma card_H : Nat.card (M.H n) = n ^ (2*g+r) := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (M.proj n).ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ h.proj_surjective).toEquiv,
      h.card_tail,h.card,pow_add]

lemma card_W : Nat.card (M.GroupW n) = n ^ (2*g+r+r) :=
  (MarkDivision.card _ _ h.surj).trans (by rw [card_row,pow_add]; exact congrArg (· * _) h.card_H)

lemma finite_W : Finite (M.GroupW n) :=
  Nat.finite_of_card_ne_zero (by rw [h.card_W]; exact pow_ne_zero _ (NeZero.ne n))

lemma tail_detected (m : Mirror M) {t : M.H n} (ht : M.proj n t = 0)
    (h0 : ∀ w, m.pair (incl n M.u t) w = 0) : t = 0 := by
  obtain ⟨s,hs⟩ := BlochPt.exists_torus (x := t.val) (congrArg Subtype.val ht)
  have hz : s = 0 := by
    funext i
    obtain ⟨p,hp⟩ := h.surj (M.u (Pi.single i 1))
    let d : M.Raw n := ⟨_,p,hp⟩
    have eq : dot s (Pi.single i 1) = 0 := (m.pair_tail d hs.symm).symm.trans (h0 _)
    simpa using eq
  exact Subtype.ext (by rw [← hs,hz,map_zero]; rfl)

end Packed

end FrameGrid.Seat

namespace Biext

open FrameGrid

variable {R S K L : Type} [CommRing R] [CommRing S] [Field K] [Field L] {r : ℕ}

lemma seat_base {A : GS R} (P : Biext A A) {f : R →+* S} [IsLocalRing S]
    (M : (P.obj f).Seat r) : Surjective (BlochPt.base : M.J → _) := by
  intro a
  choose x hx h using fun i => P.exists_pair a (M.y i)
  exact ⟨⟨a,x,hx,h⟩,rfl⟩

lemma packed {A : GS K} [A.IsAV] (P : Biext A A) {f : K →+* L} [IsAlgClosed L]
    (M : (P.obj f).Seat r) (n : ℕ) [NeZero (n : L)] : M.Packed n A.dim :=
  ⟨P.seat_base M,A.surjective_nsmul f n,A.card_ntors f n,NeZero.ne _⟩

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
