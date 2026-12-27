module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Flag


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

open Coeff Coeff.Register

open Hodge

variable {p ℓ : Nat.Primes}

namespace Fax.Packet
open Polynomial

variable {V W : CRep ℚ_[ℓ] (Gp p)} {ι : Type}

lemma Good.pull (h : Good V)
    (f : ι → W →ₗ[ℚ_[ℓ]] V)
    (he : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (K : OpenSubgroup (Gp p))
    (hc : ∀ i, ∀ g ∈ K, ∀ x, f i (W.ρ g x) = V.ρ g (f i x)) :
    Good W := by
  obtain ⟨H, ho,h⟩ := h
  refine ⟨H ⊓ K.toSubgroup, ho.inter K.isOpen, fun w hw d hd hd' => ?_⟩
  rcases h w hw.1 d hd hd' with hv|⟨⟨hv⟩⟩
  · obtain ⟨P,hP,r⟩ := hv.rational
    refine .inl ⟨fun g hg hi => LinearMap.ext fun x => he _ _ fun i => ?_,
      ⟨P,hP,LinearMap.ext fun x => he _ _ fun i => ?_⟩⟩
    · rw [hc i _ hg.2, hv.unram _ hg.1 hi]
      rfl
    · have E (Q : Polynomial ℚ_[ℓ]) (x) :
          f i (aeval (W.ρ w⁻¹) Q x) = aeval (V.ρ w⁻¹) Q (f i x) := by
        induction Q using Polynomial.induction_on generalizing x with
        | C a => rw [aeval_C, aeval_C]; exact map_smul (f i) a x
        | add _ _ h k => simp [h,k]
        | monomial n a h =>
          rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval (V.ρ _)), aeval_X, aeval_X,
            Module.End.mul_apply, Module.End.mul_apply, h, hc _ _ (K.inv_mem hw.2)]
      rw [E,r]
      simp
  · refine .inr ⟨{ hv with
      U := ⨅ i, hv.U.comap (f i)
      stable := ?_
      unram₁ := ?_
      unram₂ := ?_
      bot_act := ?_
      top_act := ?_ }⟩
    all_goals simp only [Submodule.mem_iInf, Submodule.mem_comap]
    · intro g hg x hx i
      rw [hc _ _ hg.2]
      exact hv.stable g hg.1 _ (hx i)
    · intro g hg hi x hx
      refine he _ _ (fun i => ?_)
      rw [hc _ _ hg.2]
      exact hv.unram₁ g hg.1 hi _ (hx i)
    · intro g hg hi x i
      rw [map_sub, hc _ _ hg.2]
      exact hv.unram₂ g hg.1 hi _
    · intro x hx
      refine he _ _ (fun i => ?_)
      rw [map_smul, hc _ _ (K.inv_mem hw.2)]
      exact hv.bot_act _ (hx i)
    · intro x i
      rw [map_sub, map_smul, hc _ _ (K.inv_mem hw.2)]
      exact hv.top_act _

end Fax.Packet

namespace Coeff

open Induction Fax

variable {A B C : Coeff}

lemma packet_tensorK (h : PacketAt A p ℓ) (k : B.KTrivial) :
    PacketAt (A.tensor B) p ℓ := by
  let u := (ratPlace p).loc
  let f (j : B.ι) := (Column.inj ℤ A.ι j)ᵀ
  refine Packet.Good.pull h (fun j => ((f j).castInt _).toLin') ?_
    (gaussSub.comap u.toMonoidHom u.continuous) ?_
  · intro x y hxy
    funext ⟨i,j⟩
    have e := congrFun (hxy j) i
    change ((f j).castInt _ *ᵥ x) i = ((f j).castInt _ *ᵥ y) i at e
    unfold f at e
    rwa [Matrix.castInt_transpose, Column.inj_castInt, Column.project_mulVec,
      Column.project_mulVec] at e
  · intro j g hg x
    change (f j).castInt _ *ᵥ (A.tensor B).actQ ℓ (u g) *ᵥ x =
      A.actQ ℓ (u g) *ᵥ (f j).castInt _ *ᵥ x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (Column.project_equiv A k j).p_adic ℓ (u g) hg]

/-- Residual register. -/
abbrev modInv (p ℓ : Nat.Primes) (n : ℕ) : Register :=
  (bare (ZMod (ℓ.val ^ n))).fixed
    (fun A (g : Gp p) => (A.modAct ℓ n g).toLin'.toAddMonoidHom)
    (by
      intro A B f g x
      change B.modAct ℓ n g *ᵥ f.matrix.castInt _ *ᵥ x = f.matrix.castInt _ *ᵥ A.modAct ℓ n g *ᵥ x
      rw [Matrix.mulVec_mulVec, mod_comm (f.act ℓ _), Matrix.mulVec_mulVec])


open Filter

lemma residual_lift {i : A ⟶ B} {q : B ⟶ C}
    (s : Matrix.Splitting i.matrix q.matrix) (h : A.Lucid) (p) :
    ∀ᶠ ℓ in cofinite, ∀ x, q.matrix.castInt _ *ᵥ x = 0 →
      (∀ g : Gp p, B.modAct ℓ 1 g *ᵥ x = x) → x = 0 := by
  filter_upwards [h.residual (Hodge.base p)] with ℓ r x e hx
  let y : (modInv p ℓ 1).sec B := ⟨x,hx⟩
  exact congrArg Subtype.val (show y = 0 from
    (modInv p ℓ 1).unique s (fun z => Subtype.ext (r _ _ z.property))
      (by rw [map_zero]; exact Subtype.ext e))

end Coeff


open Induction Fax Filter

variable {A B : Primary}
  {i : A.obj ⟶ B.obj} {π : B.obj ⟶ unit}
  (d : Designated i π) (r : A.obj.Lucid)
  (k : ∀ᶠ ℓ in cofinite, PacketAt A.obj p ℓ)
  (x : (slip p).sec B.obj) (h : (slip p).map π x = oneSlip p)

include r k h

include d in
private lemma ready_atom : Ready B x := by
  obtain ⟨ℓ,hne,hℓ⟩ :=
    ((eventually_cofinite_ne p).and (residual_lift d.split.some r p)).exists
  have e : HighSeed (A:=B) ⟨π⟩ p := ⟨A, ⟨i⟩, d,k⟩
  exact FormIn.Safe.atomic
    (π:=⟨π⟩) ((form B x).unitary_of_eq (by rwa [page_form]))
    ⟨ℓ,hne,hℓ⟩ (.high e)

/-- On the induced marking: deliver the diagonal lift, and descend by
trace, paying 2. The projection calculation and residual test work
directly on the diagonal pullback, whose kernel too is the **induced**
coefficient; no need for a packet with scalar-type denominator of rank
two. -/
lemma ready_high (u : Stamp i π) (a : A.obj.Sticker) :
    Ready B x := by
  let I : Primary := ⟨_, (a.tensorK kTrivial).isPrimary u.on⟩
  have s : Stamp (Induction.map i) (Induction.map π) := u.tensorK_sticker kTrivial a
  let J : Primary := ⟨_, s.isPrimary I.property⟩
  have delivered : Ready J ((slip p).map (diag _) x) := by
    obtain ⟨E,j,q,b,w,g,-,-,t,-,v⟩ := diag_pull s u.kTrivial
    rw [← t, Register.comp]
    let D : Primary := ⟨E, g.isPrimary I.property⟩
    apply Ready.post (A:=D)
    exact ready_atom (A:=I) (B:=D) g.designated
      (Lucid.detected.tensorK r kTrivial)
      (k.mono fun _ e => packet_tensorK e kTrivial)
      _ (by rw [← Register.comp, v, h])
  exact FormIn.Safe.down delivered
    ((form B x).align_of_eq _ (diag _) (by rw [page_form, page_form]))
    (codiag _) (k:=2) (by decide) (diag_codiag _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
