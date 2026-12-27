module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Arena
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint.Pin.Contract
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults

/-! Arithmetic action of the joint rational algebra. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P3 P3.Vol

open Delta P4 P4.Invariant Basket
open scoped TensorProduct

attribute [-simp] End.one_def End.mul_def

variable {Y : Primary} {p : Nat.Primes} {s : Setting}
variable {N : Mask} {J : Type*} [Ring J]

variable {I : Type} [Fintype I] [DecidableEq I]

open Common

open Stock

attribute [local instance] purse

namespace Slot
variable (u : Slot s)

abbrev F₀ : End u.X := End.coeEnd u.phi
abbrev actor (a : End s.Y.obj) := End.coeEnd (u.op a.coeHom)

variable (r : J →+* End s.Y.obj)

/-- Descend through the injective tower comparison. -/
private lemma transport {A D : Type*} [Ring A] [Ring D] [Algebra ℚ A] [Algebra ℚ D]
    (i : A →+* D) (hi : Function.Injective i)
    (g : Arena s.p r →ₐ[ℚ] D)
    (x : A) (m : J → A)
    (hx : i x = g (F s.p r)) (hm : ∀ a, i (m a) = g (lit s.p r a)) :
    ∃ f : Arena s.p r →ₐ[ℚ] A, f (F s.p r) = x ∧ ∀ a, f (lit s.p r a) = m a := by
  have in_range (z) : g z ∈ i.toRatAlgHom.range := by
    induction z using Stock.elim with
    | gen a n => exact ⟨m a * x ^ n,by rw [map_mul,map_pow,map_mul,map_pow,← hm,← hx]; rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | smul q _ h => rw [map_smul]; exact Subalgebra.smul_mem _ h q
  let e := AlgEquiv.ofInjective i.toRatAlgHom hi
  exact ⟨e.symm.toAlgHom.comp (g.codRestrict _ in_range),
    e.symm_apply_eq.mpr (Subtype.ext hx.symm),
    fun a => e.symm_apply_eq.mpr (Subtype.ext (hm a).symm)⟩

lemma exists_rep :
    ∃ f : Arena s.p r →ₐ[ℚ] End u.X, f (F s.p r) = u.F₀ ∧
      ∀ a, f (lit s.p r a) = u.actor (r a) := by
  let g := Module.finBasis ℚ_[s.p] s.V
  obtain ⟨n,-,h,k⟩ := u.compass g
  refine transport r (vf n)
    (n.encode_injective.comp (fun _ _ e =>
      End.coeHom_injective (s.report.map_injective (congrArg End.coeHom e))))
    ((Basket.veil s.B).toRatAlgHom.comp (table r g)) _ _ ?_ ?_
  · exact (n.reads_iff ..).mp h
  · exact fun a => (n.reads_iff ..).mp (k (r a).coeHom)

/-- Representation from the arithmetic slot. -/
def rep := (exists_rep u r).choose
lemma rep_F : u.rep r (F s.p r) = u.F₀ := (exists_rep u r).choose_spec.1
lemma rep_lit (a) : u.rep r (lit s.p r a) = u.actor (r a) :=
  (exists_rep u r).choose_spec.2 a

section

variable (g : Module.Basis I ℚ_[s.p] s.V)

/-- Comparison in any coordinates follows from comparison on generators. -/
lemma linked {X : SWallet s.B} (f : Arena s.p r →ₐ[ℚ] End X)
    (n : Needle s.p (Basket.forget X) I)
    (h : n.Reads (s.report.map (f (F s.p r)).coeHom) (LinearMap.toMatrix g g s.φ))
    (k : ∀ a, n.Reads (s.report.map (f (lit s.p r a)).coeHom)
      (LinearMap.toMatrix g g (s.ψ (r a).coeHom))) :
    Linked n f (table r g) := by
  refine Stock.ext ((vf n).toRatAlgHom.comp f)
    ((veil s.B).toRatAlgHom.comp (table r g)) ?_ ?_
  · exact (n.reads_iff ..).mp h
  · exact fun a => (n.reads_iff ..).mp (k a)

lemma link : ∃ n, Linked n (u.rep r) (table r g) := by
  obtain ⟨n,-,h,k⟩ := u.compass g
  refine ⟨n,linked r g _ _ (by rw [rep_F]; exact h) (fun a => ?_)⟩
  rw [rep_lit]
  exact k _

end

end Slot

namespace Slot

variable (u : Slot s)

def raiseDesk (d : Datum s.B) : End u.X →+* (u.pin d).desk :=
  ((turnY d).mapEndRingHom _).codRestrict _ (fun a => turnY_tame d a.coeHom)

variable (d : Datum s.B) (r : J →+* End s.Y.obj)

def observe := (u.raiseDesk d).comp (u.rep r).toRingHom

lemma observe_F : u.observe d r (F s.p r) = (u.pin d).F := by
  change u.raiseDesk d (u.rep r _) = _
  rw [rep_F]; rfl

lemma pin_kills (h : N.Fits s.Y s.p) : N.Kills (u.pin d).F := by
  rw [← observe_F _ _ (RingHom.id _)]
  exact kills _ h

/-- The coefficient action on the pin. -/
def coeff := Stock.coeff (u.observe d r)

lemma coeff_tmul (z : ℂ) (a : J) :
    u.coeff d r (z ⊗ₜ a) = z • u.raiseDesk d (u.actor (r a)) := by
  rw [coeff,Stock.coeff_tmul,← rep_lit u r a]
  rfl

lemma comm (b) : Commute (u.coeff d r b) (u.pin d).F := by
  rw [← u.observe_F d r]
  exact coeff_comm ..

/-- Joint spectral piece, given by an idempotent when b is idempotent
and N fits. -/
def piece (N : Mask) (b : ℂ ⊗[ℤ] J) (j : N.roots) : (u.pin d).desk :=
  u.coeff d r b * N.e (u.pin d).F j

lemma piece_idem (h : N.Fits s.Y s.p) {b : ℂ ⊗[ℤ] J} (hb : IsIdempotentElem b)
    (j : N.roots) :
    IsIdempotentElem (u.piece d r N b j) :=
  (hb.map _).mul_of_commute (N.commute (u.comm d r b) j) ((u.pin_kills d h).idem j)

/-- Real rank. -/
def score (N : Mask) (b : ℂ ⊗[ℤ] J) (j : N.roots) : ℝ :=
  (Ban.rk (u.piece d r N b j).val.coeHom).toReal

lemma reading (b) (j : N.roots) :
    u.score d r N b j = shade (mark (view d (u.rep r)).toRingHom b j) := by
  have m : u.piece d r N b j = mark (u.observe d r) b j := by
    rw [piece,mark,observe_F]; rfl
  let qp : Pane d u.X →ₐ[ℂ] End (u.pin d).B :=
    (FlagBan.Q ..).mapEndAlgHom ℂ _
  let i := (u.pin d).desk.val
  let g := i.toRingHom.comp (u.observe d r)
  change (Ban.rk (i (u.piece d r N b j)).coeHom).toReal =
    (Ban.rk (qp (mark (view d (u.rep r)).toRingHom b j)).coeHom).toReal
  rw [m,natural (u.observe d r) g i (fun _ => rfl),
    natural (view d (u.rep r)).toRingHom g qp (fun _ => rfl)]

lemma minimal (j : N.roots) :
    u.score d r N 1 j = u.score d (r.comp (Int.castRingHom _)) N 1 j := by
  simp [score,piece]

end Slot

section

variable {S : Probe} [S.Saturated] {T : Set Nat.Primes}
variable (A : Entries T ⥤ Pairs S) [A.Additive] (hy : Entry T Y)
variable (r : J →+* End Y.obj)

def enter : End Y.obj →+* End (⟨_,hy⟩ : Entries T) where
  toFun a := End.coeEnd (ObjectProperty.homMk (ObjectProperty.homMk a.coeHom))
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Integral operations. -/
def give : End Y.obj →+* End (A.obj ⟨_,hy⟩) :=
  (A.mapEndRingHom _).comp (enter hy)

/-- Complex coefficient operations. -/
def weft : ℂ ⊗[ℤ] J →ₐ[ℂ] End (A.obj ⟨_,hy⟩) :=
  liftCoeff ((give A hy).comp r)

lemma weft_tmul (z : ℂ) (a) :
    (weft A hy r (z ⊗ₜ a)).coeHom = z • onOp Y A hy (r a).coeHom := by
  rw [weft,liftCoeff_tmul]
  rfl

end

namespace Slot

open Limits Slide Germ Preadditive SharedCat

variable (u : Slot s) (d : Datum s.B) (r : J →+* End s.Y.obj)
variable {A : Entries s.S ⥤ Pairs s.R.P.up} [A.Additive]
variable (i : Precision.Index) (D : Disk)

/-- Readout at the slot, for all complex coefficients simultaneously. -/
lemma hears (h : (u.pin d).Reply s.p (onOp s.Y A s.hy)) :
    ∃ a : Answer ((u.pin d).d s.p i D) (diskObj i D (A.obj ⟨_,s.hy⟩)),
      (∀ b, a.Compatible (tell i (u.pin d).X D (u.coeff d r b)).coeHom
        (diskMap i D (weft A s.hy r b).coeHom)) ∧
      a.Compatible (var i (u.pin d).X D).coeHom (diskMap i D (zMap _)) := by
  obtain ⟨a,ha,hz⟩ := h i D
  refine ⟨a, fun b => ?_, hz⟩
  unfold Answer.Compatible diskMap
  induction b with
  | add x y hx hy => rw [map_add,map_add,map_add,End.coeHom_add,
      End.coeHom_add,Functor.map_add,add_comp,hx,hy,comp_add]
  | tmul z a =>
    rw [weft_tmul, coeff_tmul]
    change (O i D).map (track _ (z • _)).coeHom ≫ _ = _
    rw [map_smul]
    exact ha z _

lemma score_nonneg (N : Mask) (b) (j) : 0 ≤ u.score d r N b j :=
  ENNReal.toReal_nonneg

lemma listens (h : (u.pin d).Reply s.p (onOp s.Y A s.hy))
    (t : N.Fits s.Y s.p) (b) :
    erk (diskMap i D (weft A s.hy r b).coeHom 2) =
      ENNReal.ofReal (∑ j : N.roots, Branch.number s.p D j.val * u.score d r N b j) := by
  obtain ⟨a,hb,-⟩ := u.hears d r i D h
  rw [(u.pin d).rank _ _ _ (u.pin_kills d t) a.ses (u.comm d r b) (hb b),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (score_nonneg ..))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,score,
    ENNReal.ofReal_toReal (Ban.rk_ne_top (u.pin d).finite _)]
  rfl

end Slot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Joint
