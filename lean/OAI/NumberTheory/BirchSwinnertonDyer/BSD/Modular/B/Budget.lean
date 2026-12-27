module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.PT.PT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Adjoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Setup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchDecomp

/-!
# Budget from detecting the twisted adjoint
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


open Common Function

variable {p q : Primes} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : GRep G (ZMod p))

lemma ad_smul (g : G) (a : ZMod p) (x : sl p) :
    (ad r).ρ g (a • x) = (show sl p from a • (show sl p from (ad r).ρ g x)) :=
  Subtype.ext (by simp)

/-- Cyclotomic twist of the adjoint (det assumed cyclotomic). -/
abbrev twisted : CRep ℤ G :=
  intRep (fun g (x : sl p) => (r g).det • (show sl p from (ad r).ρ g x))
    (fun _ => by simp)
    (fun g h x => by rw [map_mul,Matrix.det_mul,map_mul,ad_smul,mul_smul];rfl)
    (fun _ _ _ => by rw [map_add,smul_add])
    (fun x => (r.continuous.matrix_det).smul
      (CRep.continuous_ρ continuous_id' continuous_const))

namespace Twisted

lemma val_ρ (g : G) (x : sl p) :
    ((twisted r).ρ g x).val = (r g).det • (r g * x.val * r (g⁻¹)) := rfl


lemma test_move (g h : G) (x : sl p) :
    Ad.test (r (g*h*g⁻¹)) ((twisted r).ρ g x) = (r g).det * Ad.test (r h) x := by
  simp only [Ad.test,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [val_ρ,mul_smul_comm,Matrix.trace_smul,mul_assoc (r g), ← mul_assoc,
    ← map_mul,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,map_mul,mul_assoc,Matrix.trace_mul_comm]
  congr 1
  simp only [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

lemma test_fixed (g : G) (x : sl p) :
    Ad.test (r g) ((twisted r).ρ g x) = (r g).det * Ad.test (r g) x := by
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using test_move r g g x

lemma pair_move (g : G) (x y : sl p) :
    Ad.pair x ((twisted r).ρ g y) = (r g).det * Ad.pair ((ad r).ρ (g⁻¹) x) y := by
  rw [Ad.pair_move,inv_inv]
  simp [Ad.pair,Ad.test]

section
variable {r : GRep Gℚ (ZMod p)} (hc : r.Cyclo p) (h2 : (2 : ZMod p) ≠ 0)

include hc h2 in
lemma recip_ge :
    Nat.card ((ad r).res (loc q)).invariants ≤ Nat.card (recip p ((twisted r).res (loc q)) (ZMod p)) := by
  let f (x : ((ad r).res (loc q)).invariants) : recip p ((twisted r).res (loc q)) (ZMod p) :=
    ⟨Ad.pair x.val, fun g y => by
      have hx : (ad r).ρ ((loc q g)⁻¹) x.val = x.val := by rw [← map_inv]; exact x.property _
      have hc' : (r (loc q g)).det = _ := hc.loc q g
      change Ad.pair x.val ((twisted r).ρ (loc q g) y) = _
      rw [pair_move,hc',hx,Algebra.smul_def];rfl⟩
  exact Nat.card_le_card_of_injective f
    (fun _ _ e => Subtype.ext ((Ad.pair_bij h2).injective (congrArg Subtype.val e)))


include hc h2 in
lemma count :
    Nat.card ((twisted r).res (loc q)).invariants * Nat.card ((ad r).res (loc q)).invariants *
      (if q=p then p.val^3 else 1) ≤ Nat.card ((twisted r).res (loc q)).H1 := by
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := (twisted r).res (loc q)))
  rw [← z_card,euler_mod ((twisted r).res (loc q)) p Ad.killed 3 Ad.card]
  calc
    _ ≤ Nat.card ((twisted r).res (loc q)).invariants * Nat.card (recip p ((twisted r).res (loc q)) (ZMod p)) *
        (if q=p then p.val^3 else 1) * p.val^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (recip_ge hc h2))) Ad.card.le
    _ = _ := by split <;> ring
end

open CategoryTheory

section
variable (X : Start p)

private def index : muRep ℚ p ≃+ ZMod p :=
  addEquivOfAddCyclicCardEq ((muRep.card ..).trans (cyclic_mod p).card.symm)

private lemma action (g : Gℚ) (x : muRep ℚ p) :
    index ((muRep ℚ _).ρ g x) = (X.r g).det * index x := by
  let P (n : ℕ) := ∀ (f : muRep ℚ n →+ ZMod p) y, f ((muRep ℚ _).ρ g y) = cyclo ℚ p g • f y
  have h : P p := (pow_one p.val) ▸ (show P (p.val^1) from fun f y => mu_action _ 1 f g y)
  rw [X.cyclo,← Algebra.smul_def]
  exact h (AddEquiv.toAddMonoidHom index) x


private abbrev D := (twisted X.r).cartier (muRep ℚ p)

private def bridge : ad X.r ⟶ D X :=
  CRep.Hom.ofAdd
    { toFun := fun x => index.symm.toAddMonoidHom.comp (Ad.pair x)
      map_zero' := by ext y; change index.symm (Ad.pair 0 y) = 0; simp
      map_add' := fun x z => by
        ext y
        change index.symm (Ad.pair (x+z) y) = index.symm _ + index.symm _
        simp }
    (fun g x => by
      ext y
      rw [CRep.cartier_ρ]
      apply index.injective
      rw [action X]
      change index (index.symm (Ad.pair _ y)) = _ * index (index.symm _)
      rw [index.apply_symm_apply,index.apply_symm_apply]
      simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, inv_mul_cancel,
        map_one,Module.End.one_apply] using
        pair_move X.r g ((ad X.r).ρ g x) ((twisted X.r).ρ (g⁻¹) y))
    continuous_of_discreteTopology

private lemma bridge_apply (x y) : bridge X x y = index.symm (Ad.pair x y) := rfl

private lemma dual : Nonempty (D X ≅ ad X.r) := by
  have : IsIso (bridge X) := by
    refine CRep.Hom.isIso_of_bijective_discrete _ ⟨fun _ _ h => (Ad.pair_bij X.two_ne).injective ?_,?_⟩
    · ext y
      apply index.symm.injective
      rw [← bridge_apply X, ← bridge_apply X, h]
    intro f
    obtain ⟨x,hx⟩ := (Ad.pair_bij X.two_ne).surjective (index.toAddMonoidHom.comp f)
    refine ⟨x,?_⟩
    ext y
    rw [bridge_apply,hx]
    exact index.symm_apply_apply _
  exact ⟨(asIso (bridge X)).symm⟩

private lemma arch : Nat.card ((twisted X.r).res PT.arch).invariants ≤ p.val^2 := by
  have ns : ¬ (X.r qbarConj).IsScalar := by
    rw [X.conj]
    rintro ⟨a,ha⟩
    have h := Matrix.ext_iff.mpr ha
    have h₀ := h 0 0
    have h₁ := h 1 1
    simp [signMat] at h₀ h₁
    exact X.two_ne (by linear_combination h₀ - h₁)
  have hh (x : ((twisted X.r).res PT.arch).invariants) : Ad.test (X.r qbarConj) x.val = 0 := by
    have he : _ = _ := x.prop ratInf.localConj
    change (twisted X.r).ρ ratInf.conj x.val = x.val at he
    rw [IPlace.ratInf_conj] at he
    have h := test_fixed X.r qbarConj x.val
    have e : (X.r qbarConj).det = -1 := by rw [X.conj]; simp [signMat,Matrix.det_fin_two]
    rw [he,e] at h
    apply (mul_eq_zero.mp (show (2 : ZMod p) * _ = 0 from ?_)).resolve_left X.two_ne
    linear_combination h
  rw [← Ad.card_test ns]
  exact Nat.card_le_card_of_injective (fun x => ⟨_,hh x⟩)
    (fun _ _ h => by have := congrArg Subtype.val h; exact Subtype.ext this)


private lemma global_inv : Nat.card (ad X.r).invariants = 1 := by
  have hz (x : (ad X.r).invariants) : x.val = 0 := by
    by_contra ne
    obtain ⟨a,b,_,_,h⟩ := X.big
    have e g := (Ad.fixed X.r g x.val).mp (x.property g)
    have c := Ad.trans X.two_ne (Ad.nonscalar X.two_ne ne) (e a).symm (e b).symm
    exact h (by rw [c.eq,sub_self,Matrix.det_zero])
  have : Subsingleton (ad X.r).invariants :=
    ⟨fun _ _ => Subtype.ext ((hz _).trans (hz _).symm)⟩
  exact Nat.card_unique

variable {S Q : Finset Primes} {m : ℕ}

lemma unram (hu : ∀ q ∉ S, X.r.UnramAt q) :
    (twisted X.r).UnramOutside S ∧ (ad X.r).UnramOutside S := by
  constructor <;> intro v hv g hg <;> refine LinearMap.ext fun x => ?_
  · have h : X.r g = 1 := (X.r.unramAt_iff _).mp (hu v.p hv) g hg
    change (X.r g).det • (show sl p from (ad X.r).ρ g x) = x
    rw [h,Matrix.det_one,one_smul]
    exact (Ad.fixed ..).mpr (by rw [h]; exact Commute.one_left _)
  · exact (Ad.fixed ..).mpr (by
      rw [(X.r.unramAt_iff _).mp (hu v.p hv) g hg]
      exact Commute.one_left _)


private lemma tw_inv (hp : p ∈ S) (tw : TW X S Q m) (hq : q ∈ Q) :
    Nat.card ((twisted X.r).res (loc q)).invariants ≤ p.val := by
  have h : q ≠ p := ne_of_mem_of_not_mem hq (Finset.disjoint_left.mp tw.disjoint hp)
  have he := (X.cyclo.Frob h).trans (tw.mod_p q hq)
  have ns : ¬ (X.r (Frob q)).IsScalar := by
    rintro ⟨x,e⟩
    apply tw.regular q hq
    rw [e] at he
    rw [GRep.tr,e]
    simp at he ⊢
    rcases he with rfl|rfl <;> ring
  refine Ad.central_le X.two_ne ns Subtype.val Subtype.val_injective (fun x => ?_)
  have hx : (X.r (Frob q)).det •
      (show sl p from (ad X.r).ρ (Frob q) x.val) = x.val :=
    x.prop (Fq q)
  rw [he,one_smul] at hx
  exact (Ad.fixed ..).mp hx

private abbrev nn (q : Primes) := Nat.card ((twisted X.r).res (loc q)).invariants

private lemma prod (hp : p ∈ S) :
    (∏ q ∈ S, nn X q) * (∏ q ∈ S, Nat.card ((ad X.r).res (loc q)).invariants) * p.val^3 ≤
      ∏ q ∈ S, Nat.card ((twisted X.r).res (loc q)).H1 := by
  rw [show p.val^3 = ∏ q ∈ S, (if q = p then p.val^3 else 1) by simp [hp]]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact _root_.Finset.prod_le_prod (fun q _ => count X.cyclo X.two_ne)


end
end Twisted

/-- Global budget of b parameters plus local frames. -/
structure Budget (X : Start p) (S Q : Finset Primes) (b : ℕ) : Prop where
  finite : Finite (PT.silent (ad X.r) (S ∪ Q) S)
  card : Nat.card (PT.silent (ad X.r) (S ∪ Q) S) *
    (∏ q ∈ S, Nat.card ((ad X.r).res (loc q)).invariants) ≤ p.val^(3*S.card+b)
  eq : Q.card = 3*S.card+b+1

namespace Twisted

private lemma cancel {s a n p k : ℕ} (un : 0 < n) (up : 0 < p)
    (h : s * (n * a * p^3) ≤ p^2 * (n * p^(k+1))) :
    s*a ≤ p^k := by
  apply le_of_mul_le_mul_right _ (show 0 < n*p^3 from by positivity)
  calc
    _ = s * (n * a * p^3) := by ring
    _ ≤ _ := h
    _ = _ := by ring

theorem budget (X : Start p) {S Q : Finset Primes} {m b : ℕ}
    (hp : p ∈ S) (hu : ∀ q ∉ S, X.r.UnramAt q)
    (tw : TW X S Q m) (size : Q.card = 3*S.card+b+1)
    (det : PT.Detect (twisted X.r) (S ∪ Q) Q) :
    Budget X S Q b := by
  have ur := unram X (S := S ∪ Q) (fun v h => hu v (mt (Finset.mem_union_left _) h))
  have hn : SupportedOn (S ∪ Q) p := .prime (Finset.mem_union_left _ hp)
  refine ⟨PT.finite ur.2 (Ad.killed.admissible hn), ?_,size⟩
  have h := PT.global hn ur.1 Ad.killed Finset.subset_union_left Finset.subset_union_right
    tw.disjoint det (dual X).some
  rw [global_inv,mul_one,Finset.prod_union tw.disjoint] at h
  have u : 0 < ∏ q ∈ S, nn X q := Finset.prod_pos (fun _ _ => Nat.card_pos)
  apply cancel u p.2.pos
  refine le_trans (Nat.mul_le_mul_left _ (prod X hp)) (h.trans ?_)
  refine Nat.mul_le_mul (arch X) (Nat.mul_le_mul_left _ ?_)
  rw [← size, ← Finset.prod_const]
  exact _root_.Finset.prod_le_prod (fun _ => tw_inv X hp tw)

end Twisted
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
