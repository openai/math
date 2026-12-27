module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Kelp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BergBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochGood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open P4 _root_.CategoryTheory CategoryTheory ZWeight Function
open Module hiding Finite Injective

variable {S U : Finset Nat.Primes} {p : Nat.Primes} {ι κ : Type} [Finite ι] [Finite κ]
local notation "K" => ℚ_[p]

namespace GS

section
variable (Y : GS ℚ) [Y.IsSplitSemiAV]

/-- Local exponent e at q, for a Lie basis. -/
abbrev localFee (S : Finset Nat.Primes) (b : Basis ι K (Y.LieOver K)) (q : Nat.Primes) : ℤ :=
  Y.cof.buoyFee p S (b.map (Y.cofLieChart p).symm) q

/-- Exponent from the local-index computation,
with c(q) typically a normalized count. -/
lemma localFee_eq (h : Y.cof.Small U p)
    (b : (v : Nat.Primes) → Basis ι ℚ_[v] (Y.LieOver ℚ_[v]))
    (c : Nat.Primes → ℚ)
    (hb : ∀ v, HasLocalIndex v (Y.bc (algebraMap ℚ _)) (b v) (c v))
    (hc : p ∉ S → Y.cof.crys p = c p)
    {q} (hq : q ∈ insert p S) :
    Y.localFee S (b p) q = if q ∈ S then -padicValRat p (c q) else 0 := by
  rw [localFee,Coeff.buoyFee]
  split_ifs with e a a
  · subst q
    rw [Coeff.credit, _root_.ite_eq_left a, weight_tablets Y h,
      show weight p (Y.tabletsLog p) (b p) = _ from (hb p).diag, zero_sub]
  · subst q
    rw [Coeff.credit, _root_.ite_eq_right a, weight_tablets Y h,
      show weight p (Y.tabletsLog p) (b p) = _ from (hb p).diag,
      hc a, Padic.valuation_ratCast, sub_self]
  · rw [alog_raft Y h]
    exact congrArg Neg.neg ((hb q).off p (Ne.symm e))
  · exact absurd ((Finset.mem_insert.mp hq).resolve_left e) a

end

namespace SmoothExact

section
variable {A B C : GS ℚ_[p]} [A.IsSplitSemiAV] [B.IsSplitSemiAV] [C.IsSplitSemiAV]
  {i : A ⟶ B} {j : B ⟶ C}
  (e : SmoothExact i j) (hj : Surjective j.bounded)
include e hj

lemma exact_completed (ℓ : Nat.Primes) :
    Injective (PadicCompletion.map ℓ i.bounded) ∧
    Exact (PadicCompletion.map ℓ i.bounded) (PadicCompletion.map ℓ j.bounded) ∧
    Surjective (PadicCompletion.map ℓ j.bounded) := by
  have hi : Injective i.bounded := fun _ _ h =>
    Subtype.ext (e.injective _ (congrArg Subtype.val h))
  have k := C.boundedPTorsion_bounded ℓ
  exact ⟨PadicCompletion.map_injective_of_boundedPTorsion ℓ e.bounded_exact hi k,
    PadicCompletion.map_exact ℓ e.bounded_exact hj k,
    PadicCompletion.map_surjective ℓ _ hj⟩

lemma alog_completed (ℓ : Nat.Primes) (ne : p ≠ ℓ) :
    alog ℓ (PadicCompletion ℓ B.bounded) =
      alog ℓ (PadicCompletion ℓ A.bounded) + alog ℓ (PadicCompletion ℓ C.bounded) := by
  have h : ‖(ℓ : K)‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop ℓ.prop).mpr (mt Subtype.ext ne))
  have := A.finite_bounded_completion ℓ h
  have := C.finite_bounded_completion ℓ h
  obtain ⟨a,b,c⟩ := e.exact_completed hj ℓ
  exact alog_exact ℓ b a c

lemma weight_log
    (a : Basis ι K A.Lie) (b : Basis (κ ⊕ ι) K B.Lie) (c : Basis κ K C.Lie)
    (ha : ∀ s, b (.inr s) = i.lie (a s))
    (hc : ∀ s, j.lie (b (.inl s)) = c s) :
    weight p (B.completionLog p) b =
      weight p (A.completionLog p) a + weight p (C.completionLog p) c := by
  let t := Equiv.sumComm ι κ
  let d := b ∘ Sum.inl
  have h := based (B.completionLog_invertsP p) b
  have f : b ∘ t = Sum.elim (i.lie ∘ a) d := funext fun
    | .inl s => ha s
    | .inr _ => rfl
  have g : j.lie ∘ d = c := funext hc
  obtain ⟨u,v,w⟩ := e.exact_completed hj p
  rw [← h.weight_reindex t, f, ← g]
  apply weight_exact u v w i.lie j.lie
    (i.completionLog_map p) (j.completionLog_map p)
    (based (A.completionLog_invertsP p) a)
  · rw [← f]
    exact h.reindex t
  · rw [g]
    exact based (C.completionLog_invertsP p) c

end

variable {X Y Z : GS ℚ} [X.IsSplitSemiAV] [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]

/-- Multiplicativity on a sequence with bounded surjectivity, compatible
bases, and (if correcting) multiplicative crystalline determinant. -/
lemma localFee_add {i : X ⟶ Y} {j : Y ⟶ Z} (e : SmoothExact i j)
    (hy : Y.cof.Small U p)
    (hj : ∀ q : Nat.Primes, Surjective (j.bc (algebraMap ℚ ℚ_[q])).bounded)
    (a : Basis ι K (X.LieOver K))
    (b : Basis (κ ⊕ ι) K (Y.LieOver K))
    (c : Basis κ K (Z.LieOver K))
    (ha : ∀ s, b (.inr s) = (i.bc (algebraMap ℚ K)).lie (a s))
    (hc : ∀ s, (j.bc (algebraMap ℚ K)).lie (b (.inl s)) = c s)
    (cr : p ∉ S → Y.cof.crys p = X.cof.crys p * Z.cof.crys p)
    (q : Nat.Primes) :
    Y.localFee S b q = X.localFee S a q + Z.localFee S c q := by
  obtain ⟨hx,hz⟩ := e.small_side hy
  unfold localFee Coeff.buoyFee
  split_ifs with h
  · have cred : Y.cof.credit p S = X.cof.credit p S + Z.cof.credit p S := by
      unfold Coeff.credit
      split_ifs with g
      · rw [zero_add]
      · rw [cr g]
        exact Padic.valuation_mul (Coeff.crys_ne (X.cof_noCrisFixed p)) (Coeff.crys_ne (Z.cof_noCrisFixed p))
    rw [X.weight_tablets hx,Y.weight_tablets hy,Z.weight_tablets hz,
      cred,← add_sub_add_comm]
    exact congrArg (_ - ·)
      ((e.bc (algebraMap ℚ K)).weight_log (hj p) a b c ha hc)
  · rw [X.alog_raft hx, Y.alog_raft hy, Z.alog_raft hz, ← neg_add, ← Nat.cast_add]
    exact congrArg (fun n : ℕ => -(n : ℤ))
      ((e.bc (algebraMap ℚ ℚ_[q])).alog_completed (hj q) p h)

end SmoothExact

section
variable (n : ℕ)
local notation "T" => splitTorus ℚ (Fin n)

abbrev torBasis (p : Nat.Primes) :
    Basis (Fin n) ℚ_[p] ((splitTorus ℚ (Fin n)).LieOver ℚ_[p]) :=
  splitTorus.lieBasis ..

lemma tor_crys (p : Nat.Primes) :
    (T).cof.crys p = torCountFactor n p := by
  rw [torCountFactor]
  push_cast
  exact tor_det_cris p n

lemma localFee_tor (h : (T).cof.Small U p) {q} (hq : q ∈ insert p S) :
    (T).localFee S (torBasis n p) q =
      if q ∈ S then -padicValRat p (torCountFactor n q) else 0 :=
  localFee_eq _ h _ _ (fun v => hasLocalIndex_splitTorus v n)
    (fun _ => tor_crys n p) hq

end
end GS

namespace AV
variable (A : AV ℚ)
local notation "T" => GS.splitTorus ℚ (Fin A.rank)

lemma crys_good (g : A.GoodAt (ratPlace p)) :
    A.cof.crys p = A.countFactor p := by
  have e : A.countFactor p = A.pFactor p 0 := by
    apply Rat.cast_injective (α := ℂ)
    rw [A.countFactor_eq,g.tamagawa_eq_one,Nat.cast_one,one_mul,
      A.eulerCompatible.cast_pFactor,Int.cast_zero]
  rw [e]
  exact (A.crisCompatible p g).cof_det A.eulerCompatible

lemma localFee_av (h : A.cof.Small U p)
    (gp : p ∉ S → A.GoodAt (ratPlace p))
    {b : Basis ι ℚ A.Lie} (hb : A.IsNeronBasis b) {q} (hq : q ∈ insert p S) :
    A.localFee S (A.lieBasisOver K b) q =
      if q ∈ S then -padicValRat p (A.countFactor q) else 0 :=
  letI := Fintype.ofFinite ι
  A.localFee_eq h _ _ (A.hasLocalIndex hb) (fun k => A.crys_good (gp k)) hq

variable [A.BlochSetup]

lemma crys_mul (g : A.GoodAt (ratPlace p)) :
    A.G.cof.crys p = (T).cof.crys p * A.cof.crys p :=
  G_det_cris g

lemma delta_good (g : A.GoodAt (ratPlace p)) :
    A.G.cof.crys p = A.selEuler p := by
  rw [A.crys_mul g,GS.tor_crys,A.crys_good g,selEuler,g.tamagawa_eq_one,
    Nat.cast_one,div_one,selLocal,Rat.cast_mul,mul_comm]

lemma localFee_G (h : A.G.cof.Small U p) (gp : p ∉ S → A.GoodAt (ratPlace p)) (q : Nat.Primes) :
    A.G.cof.buoyFee p S (A.selBasis p) q =
      (T).localFee S (GS.torBasis A.rank p) q +
      A.localFee S (A.lieBasisOver K A.basisAb) q := by
  refine A.smoothExact_G.localFee_add h A.surjective_bounded_projG _
    (A.basisGOver K) _ ?_ (A.projG_basisGOver_inl _)
    (fun k => A.crys_mul (gp k)) q
  intro i
  rw [basisGOver_inr]
  have ht : (GS.piι (fun _ => GS.Gm ℚ) i).bc (algebraMap ℚ K) =
      GS.piι (fun _ => GS.Gm K) i := by
    refine GS.hom_ext fun f x => ?_
    change (GS.piι (fun _ => GS.Gm ℚ) i).app _ x = _
    erw [GS.piι_app,GS.piι_app]
  erw [GS.torBasis,GS.splitTorus.lieBasis_eq,← ht]
  rfl

lemma buoyFee_g (h : A.G.cof.Small U p)
    (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) (q : Nat.Primes) (hq : q ∈ insert p S) :
    A.G.cof.buoyFee p S (A.selBasis p) q =
      if q ∈ S then -padicValRat p (A.selLocal q) else 0 := by
  obtain ⟨ht,ha⟩ := A.smoothExact_G.small_side h
  rw [A.localFee_G h (g p), GS.localFee_tor _ ht hq,
    A.localFee_av ha (g p) A.isNeronBasis_basisAb hq, selLocal,
    padicValRat.mul (A.countFactor_pos q).ne' (GS.hasLocalIndex_splitTorus q _).pos.ne']
  split_ifs <;> abel

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
