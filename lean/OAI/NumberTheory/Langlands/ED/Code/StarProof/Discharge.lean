module

public import OAI.NumberTheory.Langlands.ED.Code.StarProof.Table

/-!
# Discharging payments

A short sequence of tables (matrices of sections), split on each end
after paying a twice-square width, acts by a short sequence if the
sizes add.

Work on elements in a realization. Let f,g be the tables; take y in
the kernel of g. For sections s,t in a paying pencil there are table
solutions a,b of a f = s and b f = t. Want to lift y along f. The two
would-be lifts after multiplication (a y and b y) glue provided
(t a − s b) y = 0; we also want (s − f a)y = (t − f b)y = 0.
In each case it suffices that any table M with M f = 0 kills y.
But this follows by paying at g: each such M postmultiplied by a
paying section factors through g (split up to payment, and use
pointwise exactness), while the multiplications jointly detect zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

namespace StarProof

variable {n I J K : Type} [Fintype n]

open scoped Classical

variable [Fintype I] [Fintype J] [Fintype K]

private lemma pointwise {f : Matrix J I K0} {g : Matrix K J K0}
    (eqn : g * f = 0)
    (size : Fintype.card I + Fintype.card K = Fintype.card J)
    {a : Matrix I J K0} (ha : a * f = 1)
    {b : Matrix J K K0} (hb : g * b = 1)
    {L : Type} {M : Matrix L J K0} (hM : M * f = 0)
    {N : Matrix J J K0} (hN : g * N = 0) :
    M * N = 0 := by
  have fi : Function.Injective f.toLin' :=
    Function.LeftInverse.injective (g := a.toLin') (fun x => by
      rw [← LinearMap.comp_apply, ← toLin'_mul, ha, toLin'_one]; rfl)
  have gs : Function.Surjective g.toLin' := fun x => ⟨b.toLin' x, by
    rw [← LinearMap.comp_apply, ← toLin'_mul, hb, toLin'_one]; rfl⟩
  have ex : f.toLin'.range = g.toLin'.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [LinearMap.range_le_ker_iff, ← toLin'_mul, eqn, map_zero]
    · have h := g.toLin'.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr gs, finrank_top, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card] at h
      rw [LinearMap.finrank_range_of_inj fi, Module.finrank_fintype_fun_eq_card]
      omega
  apply toLin'.injective
  rw [map_zero, toLin'_mul, ← LinearMap.range_le_ker_iff]
  refine le_trans (b := g.toLin'.ker) ?_ ?_
  · rw [LinearMap.range_le_ker_iff, ← toLin'_mul, hN, map_zero]
  · rw [← ex, LinearMap.range_le_ker_iff, ← toLin'_mul, hM, map_zero]

variable [Division] [TorsionData] [TorsionLaws]

def s₀ (p : n → P) : Word n := fun x => thetaFn (p ⬝ᵥ x)^2

def t₀ (p : n → P) : Word n := fun x => thetaX (p ⬝ᵥ x)

lemma sMem (p : n → P) : s₀ p ∈ gamma (twice p) := by
  unfold s₀ twice
  rw [two_smul]
  simp only [sq]
  exact gamma_mul (gamma_theta p) (gamma_theta p)

lemma tMem (p : n → P) : t₀ p ∈ gamma (twice p) :=
  gamma_thetaX p

lemma twice_get (p : n → P) (x : n → P) :
    ∃ h ∈ gamma (twice p), h x = 1 := by
  obtain ⟨f,hf,hx⟩ : ∃ f ∈ gamma (twice p), f x ≠ 0 := by
    rcases TorsionLaws.nonvanishing (p ⬝ᵥ x) with h|h
    · exact ⟨_,sMem p,pow_ne_zero _ h⟩
    · exact ⟨_,tMem p,h⟩
  exact ⟨_, (gamma _).smul_mem (f x)⁻¹ hf, inv_mul_cancel₀ hx⟩

variable {W V U : Width n} {p q : n → P} {f : Grid n J I} {g : Grid n K J}

structure SplitSeq (W V U : Width n) (p q) (f : Grid n J I) (g : Grid n K J) : Prop where
  left : LM (V-W) (twice p) f
  right : RE (U-V) (twice q) g
  eqn (x) : g x * f x = 0
  size : Fintype.card I + Fintype.card K = Fintype.card J

lemma SplitSeq.factor (H : SplitSeq W V U p q f g)
    {L : Type} [Fintype L] {Z : Width n} {M : Grid n L J} (hm : Reg (Z-V) M)
    (hMf : ∀ x, M x * f x = 0) {s} (hs : s ∈ gamma (twice q)) :
    ∃ F : Grid n L K, Reg (Z + twice q - U) F ∧
      ∀ x, cash L s x * M x = F x * g x := by
  obtain ⟨b,hb,e⟩ := H.right.pay hs
  refine ⟨fun x => M x * b x, Reg.seq
    (V := V + twice q) (hb.to (by abel)) (hm.to (by abel)), fun x => ?_⟩
  obtain ⟨t,ht,tx⟩ := twice_get p x
  obtain ⟨t',ht',tx'⟩ := twice_get q x
  obtain ⟨a,_,ea⟩ := H.left.pay ht
  obtain ⟨b',_,eb⟩ := H.right.pay ht'
  have z : g x * (cash J s x - b x * g x) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, e]
    simp [cash]
  have h := pointwise (H.eqn x) H.size
    (a := a x) (b := b' x) (by simp [ea,cash,tx]) (by simp [eb,cash,tx']) (hMf x) z
  rw [Matrix.mul_sub, sub_eq_zero, ← Matrix.mul_assoc] at h
  simpa [cash] using h

variable {C : Ac.{0}} {T : Target C} (r : T.Realization)

def read (A : Diagram n C) (W V : Width n) (f : Grid n J I) :=
  r.j.map (run A W V f)

variable {A : Diagram n C} (ha : IsPencil T Set.univ A)
include ha

lemma read_read (hf : Reg (V-W) f) (hg : Reg (U-V) g) (x) :
    read r A V U g (read r A W V f x) = read r A W U (fun z => g z * f z) x := by
  unfold read
  rw [← Mor.seq_apply, ← r.j.map_seq, run_seq ha hf hg]

variable [PencilExtension.{0}] (hT : T.Effective)
include hT

/-- Replicated paying pencil in a realization. -/
lemma cash_short (I : Type) [Fintype I] (W) (p : n → P) :
    let V := W + twice p
    let U := V + twice p
    ShortExactA
      (bip.lift (read r A W V (cash I (s₀ p))) (read r A W V (cash I (t₀ p))))
      (bip.desc (-read r A V U (cash I (t₀ p))) (read r A V U (cash I (s₀ p)))) := by
  intro V U
  have e (Z) : arEval (Division.sqS Z p) = s₀ p := by
    rw [Division.sqS, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
      TorsionLaws.eval_id, mul_one]
    funext x; rw [TorsionLaws.eval_pull, TorsionLaws.eval_s]; rfl
  have d (Z) : arEval (Division.sqT Z p) = t₀ p := by
    rw [Division.sqT, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
      TorsionLaws.eval_id, mul_one]
    funext x; rw [TorsionLaws.eval_pull, TorsionLaws.eval_t]; rfl
  have h := ha.pencil_sq hT (Set.mem_univ W) p (Set.mem_univ _) (Set.mem_univ _)
  rw [← A.act_arEval, ← A.act_arEval (Division.sqT W _),
      ← A.act_arEval (Division.sqT V _), ← A.act_arEval (Division.sqS V _),
      e,d,e,d] at h
  have h' := (r.short_iff ..).mp (rep_short_bip hT I h)
  simp only [read, run_cash ha]
  apply h'.of_iso (.refl _) (r.j.bipIso _ _) (.refl _)
  · simp [r.j.bipIso_lift,V]
  · have neg {X Y : C} (f : Mor X Y) : repMap I (-f) = -repMap I f := (repAF I).map_neg f
    rw [← r.j.map_neg, ← neg, ← r.j.bipIso_desc]
    simp [V,U]

lemma cash_cancel (W) (p : n → P)
    {x y : El (r.j (copies I (A W)))}
    (e : read r A W (W + twice p) (cash I (s₀ p)) x =
      read r A W (W + twice p) (cash I (s₀ p)) y)
    (d : read r A W (W + twice p) (cash I (t₀ p)) x =
      read r A W (W + twice p) (cash I (t₀ p)) y) :
    x = y := (cash_short r ha hT I W p).monic (by simp [e,d])

namespace SplitSeq

variable (H : SplitSeq W V U p q f g)
include H

lemma equal {L : Type} [Fintype L] {Z : Width n}
    {y} (hy : read r A V U g y = 0)
    {M N : Grid n L J} (hm : Reg (Z-V) M) (hn : Reg (Z-V) N)
    (eqn : ∀ x, M x * f x = N x * f x) :
    read r A V Z M y = read r A V Z N y := by
  have aux (s) (hs : s ∈ gamma (twice q)) :
      read r A Z (Z + twice q) (cash L s) (read r A V Z (M-N) y) = 0 := by
    obtain ⟨F,hF,e⟩ := H.factor (hm.sub hn) (fun x => by rw [Pi.sub_apply, Matrix.sub_mul,
      eqn, sub_self]) hs
    rw [read_read r ha (hm.sub hn) ((cashReg L hs).to (by abel)), funext e,
      ← read_read r ha H.right.reg hF, hy, Mor.map_zero]
  have h : read r A V Z (M-N) y = 0 :=
    cash_cancel r ha hT Z q (by rw [aux _ (sMem _), Mor.map_zero])
      (by rw [aux _ (tMem _), Mor.map_zero])
  rw [read, run_sub ha, r.j.map_sub, Mor.sub_apply, sub_eq_zero] at h
  exact h

lemma lift {y} (hy : read r A V U g y = 0) :
    ∃ x, read r A W V f x = y := by
  obtain ⟨a,aR,ea⟩ := H.left.pay (sMem p)
  obtain ⟨b,bR,eb⟩ := H.left.pay (tMem p)
  rw [show twice p - (V-W) = W + twice p - V by abel] at aR bR
  let z := bip.pair (read r A V (W + twice p) a y) (read r A V (W + twice p) b y)
  have S (L : Type) [Fintype L] (Z) := (cashReg L (sMem p)).to
    (show Z + twice p - Z = _ by abel)
  have T' (L : Type) [Fintype L] (Z) := (cashReg L (tMem p)).to
    (show Z + twice p - Z = _ by abel)
  obtain ⟨x,hx⟩ := ((cash_short r ha hT I W p).exact z).mp (by
    rw [bip.desc_apply, bip.fst_pair, bip.snd_pair, Mor.neg_apply, neg_add_eq_zero,
      read_read r ha aR (T' _ _), read_read r ha bR (S _ _)]
    apply equal r ha hT H hy (aR.seq (T' _ _)) (bR.seq (S _ _))
    intro x
    rw [Matrix.mul_assoc,ea,Matrix.mul_assoc,eb]
    simp [cash,smul_smul,mul_comm])
  rw [bip.lift_apply] at hx
  have finish {s} (hs : s ∈ gamma (twice p)) {c : Grid n I J}
      (cR : Reg (W + twice p - V) c) (ec : ∀ t, c t * f t = cash I s t)
      (lift : read r A W (W + twice p) (cash I s) x = read r A V _ c y) :
      read r A V (V + twice p) (cash J s) (read r A W V f x) =
      read r A V _ (cash J s) y := by
    have fR : Reg (V + twice p - (W + twice p)) f := H.left.reg.to (by abel)
    have sR := (cashReg I hs).to (add_sub_cancel_left W _)
    have tR := (cashReg J hs).to (add_sub_cancel_left V _)
    rw [read_read r ha H.left.reg tR,
      show (fun t => cash J s t * f t) = (fun t => f t * cash I s t) by simp [cash],
      ← read_read r ha sR fR, lift, read_read r ha cR fR]
    apply equal r ha hT H hy (cR.seq fR) tR
    intro t
    rw [Matrix.mul_assoc, ec]
    simp [cash]
  refine ⟨x,cash_cancel r ha hT V p (finish (sMem p) aR ea ?_) (finish (tMem p) bR eb ?_)⟩
  · simpa [z] using congrArg bip.fst.act hx
  · simpa [z] using congrArg bip.snd.act hx

lemma short : T.short (run A W V f) (run A V U g) := by
  obtain ⟨r⟩ := hT.realization
  rw [r.short_iff]
  refine ⟨((H.left.paid ha).starts hT ha).monic r,
    fun y => ⟨lift r ha hT H, ?_⟩, ((H.right.paid ha).ends hT ha).epic r⟩
  rintro ⟨x,rfl⟩
  change read _ _ _ _ _ (read _ _ _ _ _ _) = _
  rw [read_read r ha H.left.reg H.right.reg,
    show (fun t => g t * f t) = 0 from funext H.eqn,
    read, run_zero ha, r.j.map_zero, Mor.zero_apply]

end SplitSeq
end StarProof

end OAI.NumberTheory.Langlands.ED.Code
