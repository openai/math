module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Scalar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Rich


open Function OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel LaurentPolynomial

variable {p : ℕ} [Fact p.Prime]

private def diff (p : ℕ) [Fact p.Prime] : (Bool → L p) →+ ℤ → ZMod p where
  toFun x i := (x false).coeff i - (x true).coeff (-i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; abel

private lemma diff_apply (x : Bool → L p) (i : ℤ) :
    diff p x i = (x false).coeff i - (x true).coeff (-i) := rfl

private lemma diagonal (x : Bool → L p) (h : diff p x = 0) :
    (scalar p).tails x = 0 := by
  have e (i : ℤ) : (x false).coeff i = (x true).coeff (-i) :=
    sub_eq_zero.mp (congrFun h i)
  let s := Finset.Icc (x false).order (-(x true).order)
  have fin (i : ℤ) (hn : (x false).coeff i ≠ 0) : i ∈ s :=
    Finset.mem_Icc.mpr ⟨HahnSeries.order_le_of_coeff_ne_zero hn,
      by
        rw [e] at hn; have := HahnSeries.order_le_of_coeff_ne_zero hn; omega⟩
  rw [tail_exact]
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.onFinset s _ fin), fun v => ?_⟩
  ext i
  rw [coeff_ι]
  cases v <;> simp [sgn, e]

private lemma sequences : Surjective (diff p) := by
  intro f
  let a : L p := ⟨fun i => if 0 ≤ i then f i else 0,
    Set.IsWF.isPWO <| BddBelow.isWF ⟨0,fun _ hn => by_contradiction fun h =>
      hn (ite_eq_right h)⟩⟩
  let b : L p := ⟨fun i => if 0 < i then -(f (-i)) else 0,
    Set.IsWF.isPWO <| BddBelow.isWF ⟨0,fun _ hn => le_of_lt (by_contradiction fun h =>
      hn (ite_eq_right h))⟩⟩
  refine ⟨fun v => if v then b else a, funext fun i => ?_⟩
  by_cases h : 0 ≤ i <;> simp [diff_apply,a,b,h]
  simp [not_le.mp h]

private def anti (f : ℤ → ZMod p) (i : ℤ) : ZMod p :=
  if _h : i ≠ 0 ∧ (p : ℤ) ∣ i then
    anti f (i / p) + f (i / p)
  else 0
termination_by i.natAbs
decreasing_by
  have e : p * (i / (p : ℤ)).natAbs = i.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs (Int.mul_ediv_cancel' _h.2)
  have := Nat.mul_le_mul_right (i / (p : ℤ)).natAbs (Fact.out : p.Prime).two_le
  omega

private lemma anti_spec (f : ℤ → ZMod p) (h : f 0 = 0) (i : ℤ) :
    anti f (p * i) - anti f i = f i := by
  by_cases hz : i = 0
  · simp [hz,h]
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [anti, dite_eq_left ⟨mul_ne_zero hn hz,dvd_mul_right ..⟩,
    Int.mul_ediv_cancel_left _ hn, add_sub_cancel_left]

private lemma diff_wild (x : Bool → L p) (i : ℤ) :
    diff p (fun v => (seed_end p v).C₁ (x v)) i =
      diff p x (p * i) - diff p x i := by
  have e v j : ((seed_end p v).π (x v)).coeff j = (x v).coeff (p * j) :=
    (ZMod.pow_card _).symm.trans (coeff_π_series p v _ _)
  simp only [diff_apply, Syn.PB.C₁_apply,HahnSeries.coeff_sub,e,mul_neg]
  abel

private lemma diff_exact (x : Bool → L p) (h : diff p x 0 = 0) :
    ∃ y, (wild p).compact 1 y = (scalar p).tails x := by
  obtain ⟨z,hz⟩ := sequences (anti (diff p x))
  refine ⟨(scalar p).tails z, ?_⟩
  rw [wild_tail, ← sub_eq_zero, ← map_sub]
  refine diagonal _ (funext fun i => ?_)
  rw [map_sub,Pi.sub_apply,diff_wild,hz,anti_spec _ h,sub_self]
  rfl

private lemma diff_T (x : Bool → L p) (i : ℤ) :
    diff p (fun v => ι v (T i) * x v) 0 = diff p x (-i) := by
  simp [diff_apply, ι_T, sgn,HahnSeries.coeff_single_mul]

variable [Syn.Cartier]

@[expose] public noncomputable def signal (tr : Trace p) : HC (GA p) 1 →+ Circ :=
  let e := Law.Four.pocket (wild_four p)
  (tr.comp (e.fst.C.δ (i := 2) (j := 3) rfl)).comp (e.snd.C.δ rfl)

public lemma signal_wild (tr : Trace p) (x : HC (GA p) 1) :
    signal tr ((wild p).compact 1 x) = 0 := by
  let e := Law.Four.pocket (wild_four p)
  simp only [signal, AddMonoidHom.comp_apply, Law.compact, hc]
  rw [(e.snd.C.exact_right _).apply_apply_eq_zero, map_zero,map_zero]

variable [QCEt] {tr : Trace p} (h : Rich tr)
include h

private lemma hit :
    ∃ x, signal tr x = Circ.frac p 1 := by
  let e := Law.Four.pocket (wild_four p)
  obtain ⟨x,hx,eq⟩ := h p (NeZero.ne p)
  obtain ⟨x,rfl⟩ := (e.fst.C.exact_left (i := 2) (j := 3) rfl x).mp
    (show (power p).compact 3 x = 0 from by rw [power_compact]; exact hx)
  obtain ⟨x,rfl⟩ := Cx.surj_of_exact_zero
    (e.snd.C.exact_left (i := 1) (j := 2) rfl) (ga_high (by decide)) x
  exact ⟨x,eq⟩

private lemma tone :
    ∃ f : ZMod p →+ Circ,
      (∃ a, f a = Circ.frac p 1) ∧
      ∀ x : Bool → L p, f (diff p x 0) = signal tr ((scalar p).tails x) := by
  obtain ⟨f,hf⟩ := Circ.factor
    (AddMonoidHom.mk' (fun x => diff p x 0) (fun _ _ => by simp))
    ((signal tr).comp (scalar p).tails) (by
      intro x hx
      obtain ⟨y,hy⟩ := diff_exact x hx
      rw [AddMonoidHom.comp_apply, ← hy, signal_wild])
  obtain ⟨x,hx⟩ := hit h
  obtain ⟨x,rfl⟩ := tails_surjective x
  exact ⟨f,⟨_,(DFunLike.congr_fun hf x).trans hx⟩,DFunLike.congr_fun hf⟩

public lemma signal_detect (x : HC (GA p) 1)
    (hx : ∀ z, signal tr ((scale z).compact 1 x) = 0) :
    x = 0 := by
  obtain ⟨x,rfl⟩ := tails_surjective x
  obtain ⟨f,hf,ef⟩ := tone h
  obtain ⟨u,hu⟩ := cyclic_of_primitive (Nat.card_zmod p) hf
  refine diagonal _ (funext fun i => ?_)
  have := hx (T (-i))
  rw [scale_tail, ← ef, diff_T, neg_neg, ← hu] at this
  exact u.injective (Circ.frac_injective p (by rw [this]; simp))

omit h [QCEt] [Syn.Cartier] in
private lemma extend (g : G p →+ ZMod p) :
    ∃ x : Bool → L p, ∀ z, diff p (fun v => ι v z * x v) 0 = g z := by
  obtain ⟨x,hx⟩ := sequences (fun i => g (T (-i)))
  let f := AddMonoidHom.mk' (fun z : G p => diff p (fun v => ι v z * x v) 0)
    (fun a b => by
      simp only [map_add,add_mul]
      exact congrFun (map_add (diff p) _ _) 0)
  refine ⟨x,fun z => show f z = g z from ?_⟩
  induction z using LaurentPolynomial.induction_on' with
  | add _ _ ih jh => rw [map_add,map_add,ih,jh]
  | C_mul_T i a =>
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
    have ht : f (T i) = g (T i) :=
      (diff_T x i).trans (by simpa using congrFun hx (-i))
    rw [map_intCast, ← zsmul_eq_mul, map_zsmul, map_zsmul, ht]

public lemma signal_source (χ : G p →+ Circ) :
    ∃ x, ∀ z, signal tr ((scale z).compact 1 x) = χ z := by
  obtain ⟨f,hf,ef⟩ := tone h
  obtain ⟨g,rfl⟩ := (bijective_post (Nat.card_zmod p) hf
    (fun z => by rw [nsmul_eq_mul, (seed_id p).char,zero_mul])).2 χ
  obtain ⟨x,hx⟩ := extend g
  exact ⟨(scalar p).tails x, fun z => by rw [scale_tail, ← ef, hx]; rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
