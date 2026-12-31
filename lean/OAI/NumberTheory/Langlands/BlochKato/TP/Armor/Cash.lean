module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import Mathlib.Data.ZMod.Basic

/-!
# Scalar evaluation of Fabric operators
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Fabric

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {K L : Set D} {r s t : D} {N : ℕ}

lemma zpay (k : ℤ) (f : F.Op G K r) (h : r ≤ s) : (k • f).pay h = k • f.pay h :=
  map_zsmul (Op.payAdd h) k f

lemma zres (k : ℤ) (f : F.Op G K r) (h : G.Covers K L) :
    (k • f).restrict h = k • f.restrict h := map_zsmul (Op.restrictAdd h) k f

lemma zcomp (k : ℤ) (g : G.Op H K s) (f : F.Op G K r) :
    (k • g).comp f = k • g.comp f := map_zsmul (Op.compAdd.flip f) k g

lemma comp_z (k : ℤ) (g : G.Op H K s) (f : F.Op G K r) :
    g.comp (k • f) = k • g.comp f := map_zsmul (Op.compAdd g) k f

/-- Torsion condition needed for uniqueness in `Cash`. -/
def Clips (N : ℕ) (F : Fabric R D) : Prop :=
  ∀ d (x : (F.w d).space), N • x = 0

omit [IsOrderedAddMonoid D] in
lemma Clips.slot (h : Clips N F) (d) (x : F.slot K d) : (N:ℤ) • x = 0 := by
  obtain ⟨y,rfl⟩ := F.rf_surj _ _ x
  rw [natCast_zsmul, ← map_nsmul, h, map_zero]

lemma Clips.op (h : Clips N F) (f : G.Op F K r) : (N:ℤ) • f = 0 := by
  ext d e b x
  rw [Op.zsmul_map]
  exact h.slot _ _

lemma Clips.zsmul_eq (h : Clips N F) {i j : ℤ} (he : (i : ZMod N) = j)
    (f : G.Op F K r) : i • f = j • f := by
  obtain ⟨k,hk⟩ : (N:ℤ) ∣ i-j := (CharP.intCast_eq_zero_iff (ZMod N) N _).mp (by simp [he])
  rw [← sub_eq_zero, ← sub_smul, hk, mul_comm, mul_smul, h.op, smul_zero]

/-- Scalar realization (some representative at modulus N), with fee. -/
structure Cash (f : F.Op F K r) (z : ZMod N) : Prop where
  nn : 0 ≤ r
  lifting : ∃ k : ℤ, (k : ZMod N) = z ∧ f = k • (Op.id F K).pay nn


namespace Cash
variable {f : F.Op F K r} {x y : ZMod N}

lemma realizes (h : Cash f x) (hc : Clips N F) {k : ℤ} (hk : (k:ZMod N) = x) :
    f = k • (Op.id F K).pay h.nn := by
  obtain ⟨l,hl,e⟩ := h.lifting
  exact e.trans (hc.zsmul_eq (hl.trans hk.symm) _)

lemma unique (h : Cash f x) {g : F.Op F K r} (hg : Cash g x) (hc : Clips N F) : f = g := by
  obtain ⟨l,hl,e⟩ := h.lifting
  exact e.trans (hg.realizes hc hl).symm

lemma pay (h : Cash f x) (p : r ≤ s) : Cash (f.pay p) x := by
  obtain ⟨hn,l,hl,e⟩ := h
  exact ⟨hn.trans p, l, hl, by rw [e, zpay, Op.pay_pay]⟩

lemma restrict (h : Cash f x) (p : F.Covers K L) : Cash (f.restrict p) x := by
  obtain ⟨hn,l,hl,e⟩ := h
  exact ⟨hn, l, hl, by rw [e, zres, Op.restrict_pay, Op.restrict_id]⟩

lemma zero (hr : 0 ≤ r) : Cash (0 : F.Op F K r) (0 : ZMod N) :=
  ⟨hr, 0, by simp, by simp⟩

lemma id : Cash (Op.id F K) (1 : ZMod N) :=
  ⟨le_rfl, 1, by simp, by simp⟩


lemma add (h : Cash f x) {g : F.Op F K r} (hg : Cash g y) : Cash (f+g) (x+y) := by
  obtain ⟨hn,l,hl,e⟩ := h
  obtain ⟨hgn,k,hk,d⟩ := hg
  exact ⟨hn, l+k, by simp [hl,hk], by rw [e, d, add_smul]⟩

lemma zsmul (h : Cash f x) (z : ℤ) : Cash (z • f) ((z:ZMod N) * x) := by
  obtain ⟨hn,l,hl,e⟩ := h
  exact ⟨hn, z*l, by simp [hl], by rw [e,mul_smul]⟩

lemma comp (h : Cash f x) {g : F.Op F K s} (hg : Cash g y) : Cash (f.comp g) (x*y) := by
  obtain ⟨hn,l,hl,e⟩ := h
  obtain ⟨hgn,k,hk,d⟩ := hg
  exact ⟨add_nonneg hgn hn, l*k, by simp [hl,hk], by
    rw [e,d,zcomp,comp_z,Op.comp_pay,Op.pay_comp,Op.id_comp,
        Op.pay_pay,Op.pay_pay,mul_smul]⟩

lemma sum {ι : Type*} (hr : 0 ≤ r) (u : Finset ι)
    {a : ι → F.Op F K r} {b : ι → ZMod N} (h : ∀ i ∈ u, Cash (a i) (b i)) :
    Cash (∑ i ∈ u, a i) (∑ i ∈ u, b i) := by
  classical
  induction u using Finset.induction with
  | empty => simpa using zero hr
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))


lemma commutes (h : Cash f x) (g : F.Op F K s) :
    f.comp g = (g.comp f).pay (add_comm ..).le := by
  obtain ⟨hn,l,_,rfl⟩ := h
  rw [zcomp, comp_z, zpay, Op.comp_pay, Op.pay_comp, Op.id_comp, Op.comp_id]
  rfl

end Cash

lemma natural_scalar (z : ℤ) {r' : D} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {f : F.Op F K r} {g : G.Op G K r'} (b : F.Op G K s)
    (hf : f = z • (Op.id F K).pay hr) (hg : g = z • (Op.id G K).pay hr')
    (h₁ : r+s ≤ t) (h₂ : s+r' ≤ t) :
    (b.comp f).pay h₁ = (g.comp b).pay h₂ := by
  rw [hf, hg, zcomp, comp_z, zpay, zpay, Op.comp_pay, Op.pay_comp, Op.id_comp, Op.comp_id]
  rfl

