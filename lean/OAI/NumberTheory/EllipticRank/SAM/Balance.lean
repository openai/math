module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open Tally

variable {I J K : Obj.{0}} {G : Scale}

scoped instance (priority:=low) {I : Obj} [Testable I] : HFinite I := Testable.finite

-- As in OAI.NumberTheory.RankCircuits/SQ/Uniform, MW/Average.
scoped instance (priority:=low) [Nonempty I] [Nonempty J] : Nonempty (I ×ᵢ J) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩

scoped instance (priority:=low) [Nonempty J] : Nonempty (I ⟶ᵢ J) :=
  ⟨iconst _ Classical.ofNonempty⟩

example [Testable I] [Nonempty I] [Testable J] [Nonempty J]
    (f : I → J → G.R) (hf : Legal f) (b : G.R) :
    ravg (fun i => ravg fun j => b + f i j) =
      b + ravg (fun j => ravg fun i => f i j) := by
  focus_sum +swap; intro
  focus_sum; intro
  rfl

namespace Std

def Balanced {I J : Type} (f : I → J) : Prop :=
  ∃ K : Type, ∃ e : I ≃ J × K, ∀ i, (e i).1 = f i

namespace Balanced
variable {I J K : Type}

theorem of_bijective {f : I → J} (h : Function.Bijective f) : Balanced f :=
  ⟨Unit, (Equiv.ofBijective f h).trans (Equiv.prodPUnit J).symm, fun _ => rfl⟩

theorem equiv (e : I ≃ J) : Balanced e :=
  of_bijective e.bijective

theorem id : Balanced (fun i : I => i) := equiv (Equiv.refl I)

theorem fst : Balanced (Prod.fst : I × J → I) :=
  ⟨_, Equiv.refl _, fun _ => rfl⟩

theorem snd : Balanced (Prod.snd : I × J → J) :=
  ⟨_, Equiv.prodComm .., fun _ => rfl⟩

theorem comp {f : J → K} {g : I → J} (hf : Balanced f) (hg : Balanced g) :
    Balanced (fun i => f (g i)) := by
  obtain ⟨A,a,ha⟩ := hf
  obtain ⟨B,b,hb⟩ := hg
  refine ⟨A × B, b.trans ((a.prodCongr (.refl B)).trans (Equiv.prodAssoc ..)), ?_⟩
  intro i
  change (a (b i).1).1 = _
  rw [ha,hb]

theorem prod {L : Type} {f : I → J} {g : K → L} (hf : Balanced f) (hg : Balanced g) :
    Balanced (fun z : I × K => (f z.1,g z.2)) := by
  obtain ⟨A,a,ha⟩ := hf
  obtain ⟨B,b,hb⟩ := hg
  refine ⟨A × B, (a.prodCongr b).trans (Equiv.prodProdProdComm ..), ?_⟩
  intro i
  exact Prod.ext (ha _) (hb _)

theorem of_dvd [Finite I] [Finite J] (h : Nat.card J ∣ Nat.card I) :
    ∃ f : I → J, Balanced f := by
  obtain ⟨k,hk⟩ := h
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e : I ≃ J × Fin k := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using hk)
  exact ⟨fun i => (e i).1, _, e, fun _ => rfl⟩

end Balanced
end Std

@[internal] def Balanced (f : I ⟶ᵢ J) : Prop := ★(Std.Balanced f)

theorem ravg_equiv [Testable I] [Testable J] [Nonempty I] [Nonempty J]
    (e : HEquiv I J) (f : J → G.R) (hf : Legal f := by legal) :
    ravg (fun i => f (e i)) = ravg f :=
  ravg_reindex (fun i => e i) (by legal) (HEquiv.equiv e).bijective hf

namespace Balanced

theorem comp {f : J ⟶ᵢ K} {g : I ⟶ᵢ J} (hf : Balanced f) (hg : Balanced g) :
    Balanced (icomp f g) := by
  standardize with hf hg
  exact hf.comp hg

theorem witness {f : I ⟶ᵢ J} (h : Balanced f) :
    ∃ K : Obj.{0}, ∃ e : HEquiv I (J ×ᵢ K), ∀ i, ifst (e i) = f i := by
  standardize with h
  exact h

theorem test_right [Testable I] [n : Nonempty J] (e : HEquiv I (J ×ᵢ K)) :
    Testable K := by
  have i : HFinite I := inferInstance
  obtain ⟨_,le⟩ : HFinite K ∧ (hcard K : ℝˢ) ≤ hcard I := by
    revert e; standardize with n i
    intro e
    let f : K → I := fun k => e.symm (Classical.choice n,k)
    have h : Function.Injective f := by intro x y; simp [f]
    exact ⟨Finite.of_injective _ h, by exact_mod_cast Nat.card_le_card_of_injective _ h⟩
  exact (testable_iff_card _).mpr (by trop [testable_card I])

theorem reindex [Testable I] [Testable J] [Nonempty I] [Nonempty J] {p : I ⟶ᵢ J}
    (h : Balanced p) (f : J → G.R) (hf : Legal f := by legal) :
    ravg (fun i => f (p i)) = ravg f := by
  obtain ⟨K,e,r⟩ := h.witness
  have := test_right e
  have : Nonempty K := ⟨isnd (e (Classical.arbitrary I))⟩
  simp_rw [← r]
  rw [ravg_equiv e (fun z => f (ifst z)), ravg_prod (by legal)]
  simp

end Balanced

section Product

variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

theorem ravg_pair (f : (I ×ᵢ J) → G.R) (hf : Legal f := by legal) :
    ravg f = ravg fun i => ravg fun j => f (ipair i j) :=
  ravg_prod hf

theorem ravg_pair' (f : I → J → G.R) (hf : Legal f := by legal) :
    ravg (fun i => ravg (f i)) = ravg fun z : I ×ᵢ J => f (ifst z) (isnd z) := by
  rw [ravg_prod (by legal)]
  simp

theorem ravg_swap (f : I → J → G.R) (hf : Legal f := by legal) :
    ravg (fun i => ravg (f i)) = ravg fun j => ravg fun i => f i j := by
  focus_sum +swap
  intro
  rfl

variable [Testable K] [Nonempty K]

theorem Balanced.into {p : (I ×ᵢ J) ⟶ᵢ K} (h : Balanced p) (f : K → G.R)
    (hf : Legal f := by legal) :
    ravg f = ravg fun i => ravg fun j => f (p (ipair i j)) := by
  rw [← h.reindex f, ravg_pair _]

theorem Balanced.onto {p : K ⟶ᵢ (I ×ᵢ J)} (h : Balanced p) (f : I → J → G.R)
    (hf : Legal f := by legal) :
    ravg (fun i => ravg (f i)) = ravg fun k => f (ifst (p k)) (isnd (p k)) := by
  rw [ravg_pair' _, ← h.reindex _]

theorem ravg_expand (e : HEquiv (I ×ᵢ J) K)
    (f : K → G.R) (hf : Legal f := by legal) :
    ravg f = ravg fun i => ravg fun j => f (e (ipair i j)) := by
  rw [← ravg_equiv e f, ravg_pair _]

theorem ravg_contract (e : HEquiv K (I ×ᵢ J))
    (f : I → J → G.R) (hf : Legal f := by legal) :
    ravg (fun i => ravg (f i)) = ravg fun k => f (ifst (e k)) (isnd (e k)) := by
  rw [ravg_pair' _, ← ravg_equiv e _]

end Product

section Refresh

variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

/-- Refresh identity as in OAI.NumberTheory.RankCircuits/SQ/Uniform, here with an arbitrary
test (to exploit special dependence typically simplify via equations). -/
theorem ravg_refresh
    (read : I → J) (write : I → J → I)
    (undo : ∀ i j, write (write i j) (read i) = i)
    (get : ∀ i j, read (write i j) = j)
    (f : I → G.R)
    (lr : Legal read := by legal)
    (lw : Legal write := by legal)
    (lf : Legal f := by legal) :
    ravg f = ravg fun i => ravg fun j => f (write i j) := by
  let e : (I ×ᵢ J) → (I ×ᵢ J) :=
    fun p => ipair (write (ifst p) (isnd p)) (read (ifst p))
  have he : Function.Involutive e := fun p => by simp [e,undo,get]
  rw [ravg_pair' _]
  have H := ravg_reindex e (by legal) he.bijective (f := fun p => f (ifst p)) (by legal)
  simp only [e,ifst_ipair] at H
  rw [H,ravg_pair _]
  simp

end Refresh

/-! Coordinate refresh (cf. OAI.NumberTheory.RankCircuits/MW/Average). -/

open scoped Classical in
@[internal] def put (x : I ⟶ᵢ J) (i : I) (j : J) : I ⟶ᵢ J :=
  ★(Function.update x i j)

@[simp] theorem put_here (x : I ⟶ᵢ J) (i : I) (j : J) : put x i j i = j := by
  standardize; simp

@[simp] theorem put_other (x : I ⟶ᵢ J) {i k : I} (j : J) (ne : k ≠ i) :
    put x i j k = x k := by standardize with ne; simp [ne]

theorem ravg_put [Testable J] [Testable (I ⟶ᵢ J)] [Nonempty J]
    (i : I) (f : (I ⟶ᵢ J) → G.R) (lf : Legal f := by legal) :
    ravg f = ravg fun x => ravg fun j => f (put x i j) :=
  ravg_refresh (fun x : I ⟶ᵢ J => x i) (fun x j => put x i j)
    (by standardize; intros; simp) (fun x j => put_here x i j) f

abbrev Bit := fixed Bool
local notation "U" => HDist.unif Bit
/-- From OAI.NumberTheory.RankCircuits/Pas/Compression/Coin. -/
theorem ravg_bit (f : Bit → G.R) (h : Legal f := by legal) :
    ravg f = (f (std false) + f (std true)) / 2 := by
  unfold ravg
  obtain ⟨a,ha⟩ := h.approxRes
  have t := reval_approx (HDist.measure U) (by legal) ha
  have e : hexpect U (fun i => a i) = (a (std false) + a (std true)) / 2 := by
    standardize; rw [FProb.eval_uniform]
    trans ((∑ i, a i) / ↑(Fintype.card Bool))
    · unfold Fintype.card; congr!
    · simp [add_comm]
  unfold hexpect at e
  rw [e] at t
  unfold rexpect
  rtrop only [t,ha (std false), ha (std true)]

end OAI.NumberTheory.EllipticRank.SAM
