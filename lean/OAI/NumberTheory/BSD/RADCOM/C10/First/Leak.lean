module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Basic
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Pin-exit leakage

Control leakage outside a lifted Kernel term after a positive displacement.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing.Leak
open Sheet

variable {s : Kit} {I J : Type} [Fintype I] [Fintype J]
variable {P R Q : Pins I} {Q' : Pins J}

lemma square (t : PinSplit P R Q) (e : PinEmb Q Q') :
    ∃ (P' : Pins J) (t' : PinSplit P' (R.map e.anc) Q') (l : PinEmb P P') (w : t.Square t' l e),
      w.right.pin = .refl _ := by
  classical
  let left := t.left.trans e
  let right := t.right.trans e
  let S := (Set.range right.pin)ᶜ
  let v : S ↪ Q'.J := .subtype _
  let P' : Pins J := ⟨S,Q'.mat * (QMat.select v).adj⟩
  let t' : PinSplit P' (R.map e.anc) Q' := {
    left := ⟨.refl _,v,by rw [select_emb_refl, QMat.adj_one, QMat.one_mul]⟩
    right := ⟨.refl _,right.pin,by
      erw [right.compat, select_emb_refl, QMat.adj_one, QMat.one_mul,
        show right.anc = e.anc by simp [right]]; rfl⟩
    left_anc := rfl
    right_anc := rfl
    pin := ⟨fun i j h => i.2 ⟨j,h.symm⟩, fun k => by
      by_cases h : k ∈ Set.range right.pin
      · exact .inr h
      · exact .inl ⟨⟨k,h⟩,rfl⟩⟩
  }
  have hl (i : P.J) : left.pin i ∈ S := by
    rintro ⟨j,h⟩
    exact t.pin.disj i j (e.pin.injective h.symm)
  let l : PinEmb P P' := ⟨left.anc,left.pin.codRestrict S hl,by
    rw [← left.compat]
    ext i j : 1
    simp_rw [QMat.mul_adj_select_apply]
    rw [← t'.mat_left]; rfl⟩

  refine ⟨P',t',l,⟨R.mapEmb _,?_,?_,fun i => ⟨i,rfl⟩⟩,rfl⟩
  · rfl
  · exact PinEmb.ext (by simp; rfl) rfl

variable [s.Law] {Y : s.N.Ob}

open Term in
lemma ker_amp (U : Term s Q Y) (t : PinSplit P R Q) (α : R.J ↪ ℕ)
    {p : s.N.Arr} (hp : p.src = s.plate R (pinTint α)) (W : s.N.Ob) :
    (U.ker t α p).amp W = (U.amp W).ker t α p := by
  have cast {A B : s.N.Ob} (h : A = B) (U V : Term s P A) :
      (U ⊓ V).cast h = U.cast h ⊓ V.cast h := by subst B; rfl
  apply Term.demote_injective t α
  dsimp only
  rw [demote_amp, demote_ker, demote_ker, demote_amp, amp_inf (s := s),
    amp_comap (s := s) _ ?_, amp_bot, cast, cast_comap]

  · rw [Tensor.id_mul, mul_assoc p, mul_assoc p.tgt]
  · constructor <;> simp [hp, Tensor.src_mul, Tensor.tgt_mul] <;> rfl

section
omit [s.Law]
variable (R) (s)

/-- Rate factor: multiply rank drop to kernel by rate to get exit rank. -/
public def rate (X : HMat I) : ℝ :=
  (1 + X.pull R.mat)⁻¹.det ^ s.a

lemma rate_res {X : HMat I} (hx : X.PosDef) :
    rate s R X = (R.res (R.before X)).det ^ s.a := by
  rw [R.res_before_eq hx]; rfl

public lemma rate_pos {X : HMat I} (hx : X.PosDef) :
    0 < rate s R X := by
  rw [rate_res _ _ hx]
  exact pow_pos (R.res_before_pos hx).det_pos _

omit [Fintype I] in
public lemma continuous_rate {X : HMat I} (hx : X.PosDef) : ContinuousAt (rate s R) X := by
  have hp := HMat.posDef_one.of_le
    (le_add_of_nonneg_right (HMat.pull_nonneg hx.nonneg R.mat))
  have c := (HMat.continuous_pull.comp
    (continuous_id.prodMk (continuous_const (y := R.mat)))).continuousAt (x := X)
  have ci := hp.continuousAt_inv.comp (f := fun Z => 1 + HMat.pull Z R.mat)
    (continuousAt_const.add c)
  exact (HMat.continuous_det.continuousAt.comp ci).pow _

omit [Fintype J] in
lemma rate_map (e : I ↪ J) (X : HMat J) :
    rate s (R.map e) X = rate s R (X.select e) := by
  have h : X.pull ((QMat.select e).adj * R.mat) = (X.select e).pull R.mat := by
    rw [HMat.pull_mul, HMat.pull_adj]; rfl
  unfold rate
  rw [← h]
  rfl
end

lemma leak {X X' : HMat I} (hx : Q.Legal X) (hle : X ≤ X')
    (hr : rate s R X ≤ 2 * rate s R X') (U : Term s Q Y)
    (t : PinSplit P R Q) (α : R.J ↪ ℕ) (p : s.N.Arr) :
    U.rk X' - (U.ker t α p).rk X' ≤ 2 * (U.rk X - (U.ker t α p).rk X) := by
  have eq (Z) (h : Q.Legal Z) :
      rate s R Z * (U.rk Z - (U.ker t α p).rk Z) =
        (U.exit t α p.tgt p).rk (R.before Z) := by
    rw [U.rk_exit t α (t.legal_before h) (R.res_before_pos h.pos) rfl,
      R.after_before h.pos, rate_res _ _ h.pos]
  have hx' := hx.mono hle
  apply le_of_mul_le_mul_left _ (rate_pos s R hx'.pos)
  rw [← mul_assoc, mul_comm _ 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr
    (sub_nonneg.mpr (Term.rk_mono hx (U.ker_le t α p))))
  rw [eq _ hx, eq _ hx']
  exact Term.antitoneOn_rk _ (t.legal_before hx) (t.legal_before hx')
    (R.before_mono hx.pos hle)

lemma compare {X X' : HMat I} (hx : Q.Legal X) (hle : X ≤ X')
    (hr : rate s R X ≤ 2 * rate s R X')
    (t : PinSplit P R Q) (α : R.J ↪ ℕ) (p : s.N.Arr)
    (U V : Term s Q Y) (hv : V.rk X' = V.rk X) :
    U.rk X' ≤ (V.ker t α p).rk X' + 2 * Term.rdist X U (V.ker t α p) := by
  let K := V.ker t α p
  have hx' := hx.mono hle
  have h₁ : U.rk X' - (U ⊓ V).rk X' ≤ 2 * (U.rk X - (U ⊓ V).rk X) := by
    linarith [Term.rk_val hx U V, Term.rk_val hx' U V,
      (U ⊔ V).antitoneOn_rk hx hx' hle,
      Term.rk_mono hx (show U ⊓ V ≤ U from inf_le_left)]
  have h₂ := leak hx hle hr (U ⊓ V) t α p
  rw [show (U ⊓ V).ker t α p = U ⊓ K from inf_assoc ..] at h₂
  change U.rk X' ≤ K.rk X' + 2 * ((U ⊔ K).rk X - (U ⊓ K).rk X)
  linarith [Term.rk_mono hx' (show U ⊓ K ≤ K from inf_le_right),
    Term.rk_mono hx (show U ≤ U ⊔ K from le_sup_left)]

/-- Comparing rank against a lifted kernel. -/
public lemma bound (t : PinSplit P R Q) (α : R.J ↪ ℕ)
    {p : s.N.Arr} (hp : p.src = s.plate R (pinTint α)) (V : Term s Q Y)
    {e : PinEmb Q Q'} (he : e.Free) {W : s.N.Ob} (U : Term s Q' (Y * W))
    {X X' : HMat J} (hx : Q'.Legal X) (hle : X ≤ X')
    (hr : rate s R (X.select e.anc) ≤ 2 * rate s R (X'.select e.anc))
    (hv : V.rk (X'.select e.anc) = V.rk (X.select e.anc)) :
    U.rk X' ≤ (V.ker t α p).rk (X'.select e.anc) * W.rk +
      2 * Term.rdist X U (((V.ker t α p).lift e).amp W) := by
  obtain ⟨P',t',l,w,hw⟩ := square t e
  have hx' := hx.mono hle
  have eq : ((V.ker t α p).lift e).amp W = ((V.lift e).amp W).ker t' α p := by
    rw [← Term.lift_amp, ker_amp _ _ _ hp, ← Term.lift_amp]
    exact w.lift_ker (by rw [hw]; rfl) _ _
  rw [← Term.rk_lift hx' he, ← Term.rk_amp hx', eq]
  refine compare hx hle (by simpa only [rate_map]) t' α p _ _ ?_
  rw [Term.rk_amp hx', Term.rk_amp hx, Term.rk_lift hx' he, Term.rk_lift hx he, hv]

end OAI.NumberTheory.BSD.RADCOM.C10.Wing.Leak
