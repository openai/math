module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Smolder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Harbor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank

/-!
# A p-power Wheel with no p-torsion at the base

Trace steps and their Selmer maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Function Function
namespace BSD.P8.Wheel
open Common GS

attribute [local instance_reducible] AddMonoid.End
attribute [local instance] AV.fg

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
  {W : Wheel E n} {V : Wheel E m} (L : Step W V)
  {p : Nat.Primes}

structure Stage (_W : Wheel E n) (p : Nat.Primes) : Prop where
  order : ∃ a, n = p.val ^ a
  base : NoP (E.pts ℚ) p

lemma Stage.of_dvd (c : Stage W p) {k : ℕ} (h : k ∣ n) :
    ∃ a, k = p.val ^ a := by
  obtain ⟨a,rfl⟩ := c.order
  obtain ⟨b,-,e⟩ := (Nat.dvd_prime_pow p.property).mp h
  exact ⟨_,e⟩

include L in
lemma Stage.down (c : Stage W p) : Stage V p :=
  ⟨c.of_dvd L.dvd,c.base⟩

private def ptr (W : Wheel E n) : End W.X.toGS →+* AddMonoid.End (W.X.pts ℚ) where
  toFun f := f.onPts ℚ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma Step.pow_s_onPts_eq (x : W.X.pts ℚ) :
    (W.s ^ m).onPts ℚ x = x ↔ ∃ y, L.Δ.onPts ℚ y = x := by
  rw [← sub_eq_zero, ← L.i_d_onPts, map_eq_zero_iff _ L.i_injective]
  exact L.d_exact.exact _ x

lemma Stage.noP (c : Stage W p) : NoP (W.X.pts ℚ) p := by
  let s := ptr W W.s
  suffices h : ∀ k : ℕ, ∀ x : W.X.pts ℚ, p.val • x = 0 → ((s-1)^k) x = 0 → x = 0 by
    intro x hx
    apply h n x hx
    obtain ⟨a,rfl⟩ := c.order
    rw [Smolder.diff_pow s p.prop a x hx]
    unfold s
    rw [← map_pow, W.s_pow,map_one]
    exact sub_self _
  intro k
  induction k with
  | zero => exact fun x _ h => h
  | succ k ih =>
    intro x hx hz
    rw [pow_succ,Smolder.mul_op] at hz
    have := ih ((s-1) x) (by rw [← map_nsmul, hx, map_zero]) hz
    rw [Smolder.diff, sub_eq_zero] at this
    obtain ⟨y,rfl⟩ := (W.absolute.pow_s_onPts_eq x).mp (by rw [pow_one]; exact this)
    rw [← map_nsmul,map_eq_zero_iff _ W.absolute.Δ_onPts_injective] at hx
    rw [show y = 0 from c.base y hx,map_zero]

lemma Stage.noP_A (c : Stage W p) : NoP (L.A.pts ℚ) p :=
  c.noP.of_injective _ L.i_injective

def Step.degree (_L : Step W V) := n / m

lemma Step.degree_mul : L.degree * m = n := Nat.div_mul_cancel L.dvd

instance : NeZero L.degree := ⟨fun h => NeZero.ne n (by
  have := L.degree_mul
  rw [h,zero_mul] at this
  exact this.symm)⟩

lemma Stage.degree (c : Stage W p) : ∃ a, L.degree = p.val ^ a :=
  c.of_dvd ⟨_,L.degree_mul.symm⟩

lemma Stage.lev (c : Stage W p) : Slice.lev L.degree ≤ .pri p := by
  obtain ⟨a,e⟩ := c.degree L
  rw [e]
  exact Slice.pow_le_pri p a

/-- The primary Selmer group. -/
abbrev S (W : Wheel E n) (p : Nat.Primes) := W.X.SelPri p

abbrev Step.SA (L : Step W V) (p : Nat.Primes) := L.A.SelPri p

/-- Shift. -/
def σ (W : Wheel E n) (p : Nat.Primes) : AddMonoid.End (W.S p) :=
  W.X.selRingHom (.pri p) W.s

lemma σ_pow (W : Wheel E n) (p : Nat.Primes) : W.σ p ^ n = 1 := by
  rw [σ, ← map_pow, W.s_pow,map_one]

lemma σ_pow_eq (W : Wheel E n) (p : Nat.Primes) (a : ℕ) :
    W.σ p ^ a = (W.s ^ a).onSel (.pri p) := by rw [σ, ← map_pow]; rfl

lemma Stage.smolder (c : Stage W p) : Smolder (W.σ p - 1) := by
  obtain ⟨a,rfl⟩ := c.order
  exact Smolder.of_prime_power _ p.prop (fun x => W.X.pri_selPri x) (W.σ_pow p)

namespace Step

/-- Shift on S_A (one step). -/
def ρ (p : Nat.Primes) : AddMonoid.End (L.SA p) :=
  L.A.selRingHom (.pri p) L.sa

lemma ρ_pow (p : Nat.Primes) : L.ρ p ^ n = 1 := by
  rw [ρ, ← map_pow, L.sa_pow,map_one]

lemma ρ_pow_eq (p : Nat.Primes) (a : ℕ) :
    L.ρ p ^ a = (L.sa ^ a).onSel (.pri p) := by rw [ρ, ← map_pow]; rfl

lemma norm_zero (p : Nat.Primes) :
    ∑ k ∈ Finset.range L.degree, (L.ρ p ^ m) ^ k = 0 := by
  have := congrArg (L.A.selRingHom (.pri p)) L.sa_norm
  rw [map_zero,map_sum] at this
  simp_rw [map_pow] at this
  exact this

lemma smolder_ρ (c : Stage W p) : Smolder (L.ρ p^m - 1) := by
  obtain ⟨a,rfl⟩ := c.order
  exact Smolder.of_prime_power _ p.prop (fun x => L.A.pri_selPri x)
    (a := a) (by rw [← pow_mul,mul_comm,pow_mul,L.ρ_pow,one_pow])

/-- Inclusion. -/
def inA (p : Nat.Primes) : L.SA p →+ W.S p := L.i.onSel (.pri p)

/-- Diagonal. -/
def up (p : Nat.Primes) : V.S p →+ W.S p := L.Δ.onSel (.pri p)

/-- Trace. -/
def pushS (p : Nat.Primes) : W.S p →+ V.S p := L.tr.onSel (.pri p)

/-- Difference map. -/
def diffS (p : Nat.Primes) : W.S p →+ L.SA p := L.d.onSel (.pri p)

lemma inj_inA (c : Stage W p) : Injective (L.inA p) :=
  L.tr_exact.injective_onSel (c.down L).noP

lemma inj_up (s : L.Sound) (c : Stage W p) : Injective (L.up p) :=
  fun _ _ h => Subtype.ext ((s.pass le_rfl c.noP).1 (Subtype.ext_iff.mp h))

lemma up_push (x : W.S p) :
    L.up p (L.pushS p x) =
      (∑ k ∈ Finset.range L.degree, (W.σ p ^ m)^k) x := by
  rw [pushS,up, ← AddMonoidHom.comp_apply, ← onSel_comp, L.tr_Δ]
  change (W.X.selRingHom (.pri p) (∑ k ∈ Finset.range L.degree, (W.s^m)^k)) x = _
  rw [map_sum]
  simp_rw [map_pow]
  rfl

lemma inA_diff (x : W.S p) : L.inA p (L.diffS p x) = (W.σ p^m) x - x := by
  rw [inA,diffS, ← AddMonoidHom.comp_apply, ← onSel_comp,L.d_i,
    onSel_sub,onSel_id,σ_pow_eq]
  rfl

lemma diff_inA (x : L.SA p) : L.diffS p (L.inA p x) = (L.ρ p^m) x - x := by
  rw [inA,diffS, ← AddMonoidHom.comp_apply, ← onSel_comp,L.i_d,
    onSel_sub,onSel_id,ρ_pow_eq]
  rfl

lemma inA_pow (a : ℕ) (x : L.SA p) : L.inA p ((L.ρ p^a) x) = (W.σ p^a) (L.inA p x) := by
  rw [inA,ρ_pow_eq,σ_pow_eq]
  have := congrArg (NatHom.onSel (.pri p)) (L.pow_i a)
  rw [onSel_comp,onSel_comp] at this
  exact DFunLike.congr_fun this x

lemma up_pow (a : ℕ) (x : V.S p) : L.up p ((V.σ p^a) x) = (W.σ p^a) (L.up p x) := by
  rw [up,σ_pow_eq,σ_pow_eq]
  have := congrArg (NatHom.onSel (.pri p)) (L.pow_Δ a)
  rw [onSel_comp,onSel_comp] at this
  exact DFunLike.congr_fun this x

lemma fixed_iff (c : Stage W p) (x : W.S p) :
    (W.σ p ^ m) x = x ↔ L.diffS p x = 0 := by
  rw [← sub_eq_zero, ← inA_diff, map_eq_zero_iff _ (L.inj_inA c)]

lemma pow_up (x : V.S p) : (W.σ p ^ m) (L.up p x) = L.up p x := by
  rw [← up_pow, σ_pow]
  rfl

lemma up_absolute (x : (one E).S p) :
    L.up p (V.absolute.up p x) = W.absolute.up p x := by
  rw [up,up, ← AddMonoidHom.comp_apply, ← onSel_comp]
  change (V.diag ≫ L.Δ).onSel _ _ = _
  rw [diag_Δ]
  rfl

/-- Clear step: all Selmer comes from below. -/
def Clear (p : Nat.Primes) := Surjective (L.up p)

/-- The short descent test: the base Selmer group gives
all the fixed classes. -/
def Calm (p : Nat.Primes) :=
  ∀ x, (W.σ p ^ m) x = x → ∃ y, L.up p y = x

variable {L}

lemma Clear.calm (h : L.Clear p) : L.Calm p :=
  fun x _ => h x

lemma Clear.fixed (h : L.Clear p) (x : W.S p) : (W.σ p ^ m) x = x := by
  obtain ⟨_,rfl⟩ := h x
  exact pow_up ..

lemma Calm.fixed (h : L.Calm p) (x : W.S p) :
    (W.σ p ^ m) x = x ↔ ∃ y, L.up p y = x :=
  ⟨h x, by rintro ⟨y,rfl⟩; exact pow_up ..⟩

end Step

lemma Stage.card_bottom (c : Stage W p) (hs : NoP W.X.Sha p) :
    Nat.card (ntors (W.S p) p) = p.val ^ W.X.rank := by
  rw [W.X.card_ntors_selPri p (Slice.lev_le_pri p) c.noP,
      W.X.card_selLev_noprimary p c.noP hs]
  rfl

lemma bottom_div (hs : NoP W.X.Sha p) (x : W.S p) :
    ∃ y, p.val • y = x := by
  simpa only [pow_one] using W.X.selPri_div p hs 1 x

namespace Step

include L in
lemma rank_le : V.X.rank ≤ W.X.rank :=
  LinearMap.finrank_le_finrank_of_injective (f := (L.Δ.onPts ℚ).toIntLinearMap) L.Δ_onPts_injective

lemma clear_iff_card (s : L.Sound) (c : Stage W p) (hs : NoP V.X.Sha p) :
    L.Clear p ↔ Nat.card (W.X.SelLev p.val) = p.val ^ V.X.rank := by
  rw [Clear, pri_surj_iff p.val (L.up p) (L.inj_up s c) (bottom_div hs)
    (fun x => W.X.pri_selPri x) (by rw [(c.down L).card_bottom hs]; exact pow_pos p.prop.pos _),
    (c.down L).card_bottom hs, W.X.card_ntors_selPri p (Slice.lev_le_pri p) c.noP]

lemma clear_iff (s : L.Sound) (c : Stage W p) (hs : NoP V.X.Sha p) :
    L.Clear p ↔ W.X.rank = V.X.rank ∧ NoP W.X.Sha p :=
  (L.clear_iff_card s c hs).trans (W.X.card_selLev_min p c.noP L.rank_le)

lemma clear_degree_one (h : L.degree = 1) : L.Clear p :=
  fun x => ⟨L.pushS p x,by rw [up_push,h]; simp⟩

lemma propagate (hm : m = p.val)
    (c : Stage W p) (hs : NoP E.Sha p)
    (h : V.absolute.Clear p) (hl : L.Calm p) :
    W.absolute.Clear p := by
  apply pri_surj p.val _ (bottom_div (W := one E) hs) (fun x => W.X.pri_selPri x)
  intro x
  induction x using c.smolder.induction with
  | zero => exact fun _ => ⟨0,map_zero _⟩
  | step x ih =>
    intro hx
    obtain ⟨z,hz⟩ := ih (by rw [← map_nsmul,hx,map_zero])
    have hz2 : (W.σ p - 1) (W.absolute.up p z) = 0 := by
      rw [Smolder.diff,sub_eq_zero]
      simpa only [pow_one] using W.absolute.pow_up z
    have hx2 : ((W.σ p - 1)^(2:ℕ)) x = 0 := by rw [sq, Smolder.mul_op, ← hz]; exact hz2
    have e : ((W.σ p - 1)^m) x = (W.σ p^m) x - x := by
      simpa only [pow_one,hm] using Smolder.diff_pow (W.σ p) p.prop 1 x hx
    have ef : (W.σ p^m) x = x := by
      rw [← sub_eq_zero, ← e, ← Nat.sub_add_cancel (show 2 ≤ m from hm.symm ▸ p.prop.two_le),
        pow_add,Smolder.mul_op,hx2,map_zero]
    obtain ⟨y,rfl⟩ := hl x ef
    obtain ⟨u,rfl⟩ := h y
    exact ⟨u,(L.up_absolute u).symm⟩

/-! Ranks in a step; rigidity on torsion. -/

lemma rank_eq : W.X.rank = V.X.rank + L.A.rank := by
  let f := (L.i.onPts ℚ).toIntLinearMap
  let g := (L.tr.onPts ℚ).toIntLinearMap
  have hf : Injective f := L.i_injective
  have e : Exact f g := L.tr_exact.exact _
  have r := g.ker.finrank_quotient_add_finrank
  rw [g.quotKerEquivRange.finrank_eq,e.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hf] at r
  have r' : Module.finrank ℤ g.range = Module.finrank ℤ (V.X.pts ℚ) := by
    rw [← g.range.finrank_quotient_add_finrank]
    symm
    rw [add_eq_right,Module.finrank_eq_zero_iff]
    rintro ⟨x⟩
    refine ⟨L.degree,by exact_mod_cast NeZero.ne L.degree,?_⟩
    change g.range.mkQ ((L.degree:ℤ) • x) = 0
    rw [natCast_zsmul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨L.Δ.onPts ℚ x,congrArg (fun f : V.X.Hom V.X => f.onPts ℚ x) L.Δ_tr⟩
  rw [r'] at r
  exact r.symm

lemma stable_iff :
    W.X.rank = V.X.rank ↔ L.A.rank = 0 := by rw [L.rank_eq]; simp

/-- Rigidity against difference torsion on rational points. -/
def Firm (_L : Step W V) :=
  ∀ x, IsOfFinAddOrder ((W.s ^ m).onPts ℚ x - x) → (W.s ^ m).onPts ℚ x = x

lemma stable_of_point_eq (h : Surjective (L.Δ.onPts ℚ)) :
    W.X.rank = V.X.rank :=
  W.X.rank_congr _ (AddEquiv.ofBijective _ ⟨L.Δ_onPts_injective,h⟩).symm

variable {L}

lemma Firm.point_eq (h : L.Firm) (hr : W.X.rank = V.X.rank) :
    Surjective (L.Δ.onPts ℚ) := by
  intro x
  obtain ⟨k,hk,hx⟩ := Module.finrank_eq_zero_iff.mp
    (L.stable_iff.mp hr) (L.d.onPts ℚ x)
  rw [← L.pow_s_onPts_eq]
  refine h x (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k,hk,?_⟩)
  rw [← i_d_onPts, ← map_zsmul,hx,map_zero]

lemma Firm.free (h : L.Firm) (ht : IsAddTorsionFree (V.X.pts ℚ)) :
    IsAddTorsionFree (W.X.pts ℚ) where
  nsmul_right_injective n hn := by
    refine (injective_iff_map_eq_zero (nsmulAddMonoidHom (α := W.X.pts ℚ) n)).mpr ?_
    intro x hx
    change n • x = 0 at hx
    have t : (W.s ^ m).onPts ℚ x = x :=
      h x (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,by exact_mod_cast hn,
        by rw [natCast_zsmul,smul_sub,← map_nsmul,hx,map_zero,sub_zero]⟩)
    obtain ⟨y,rfl⟩ := (L.pow_s_onPts_eq x).mp t
    rw [← map_nsmul,map_eq_zero_iff _ L.Δ_onPts_injective] at hx
    rw [show y = 0 from nsmul_right_injective hn (hx.trans (smul_zero _).symm),map_zero]

lemma firm_one (h : L.degree = 1) : L.Firm := by
  intro x _
  have : m = n := by simpa [h] using L.degree_mul
  subst n
  rw [W.s_pow]; rfl

end Step
end BSD.P8.Wheel

end OAI.NumberTheory.BirchSwinnertonDyer
