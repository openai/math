module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Br.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction

set_option maxHeartbeats 30000

/-!
# Single symbols

Across a common algebraic closure. Extension of fields and uniform
continuity on multiplicative groups.

Strategy:

* Symbols defined via talks (cup of Kummer characters).
* Read via the symbol invariant: holding the second
  character fixed, the result depends only on the
  represented unit on the left (`via_symbol`).
  With skew by coboundary, this proves independence,
  bilinearity and perfect detection.
* Steinberg: 1 − x splits into a product indexed by
  the roots of x; Kummer character of x vanishes on
  stabilizers in this index set.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bay
open Common Filter
open scoped LocalNorm

variable {q : Nat.Primes}

structure Has (L : Bay q) (x : Ω q) : Prop where
  mem : x ∈ L
  nz : x ≠ 0

variable {L M : Bay q} {x y x' y' : Ω q} {N : ℕ} [NeZero N]

namespace Has

lemma mono (hx : L.Has x) (h : L ≤ M) : M.Has x :=
  ⟨h hx.mem,hx.nz⟩

lemma one (L : Bay q) : L.Has 1 := ⟨L.one_mem,one_ne_zero⟩

lemma mul (hx : L.Has x) (hy : L.Has y) : L.Has (x * y) :=
  ⟨L.mul_mem hx.mem hy.mem,mul_ne_zero hx.nz hy.nz⟩

lemma inv (hx : L.Has x) : L.Has x⁻¹ :=
  ⟨L.inv_mem hx.mem,inv_ne_zero hx.nz⟩

lemma div (hx : L.Has x) (hy : L.Has y) : L.Has (x / y) :=
  ⟨L.div_mem hx.mem hy.mem,div_ne_zero hx.nz hy.nz⟩

lemma pow (hx : L.Has x) (n : ℕ) : L.Has (x ^ n) :=
  ⟨pow_mem hx.mem n,pow_ne_zero _ hx.nz⟩

lemma zpow (hx : L.Has x) (n : ℤ) : L.Has (x ^ n) :=
  ⟨L.pow_mem hx.mem n,zpow_ne_zero _ hx.nz⟩

end Has

namespace μ

lemma has (w : L.μ N) : L.Has (zeta q N) :=
  ⟨w,(zeta_primitive q N).ne_zero (NeZero.ne _)⟩

end μ

/-- A Kummer coordinate in the common closure. -/
@[expose] def Note (L : Bay q) {N : ℕ} (x : Ω q) (a : GalAbs L → ZMod N) : Prop :=
  ∃ b : Ω q, b ^ N = x ∧ ∀ g, zeta q N ^ (a g).val = L.act g b / b

variable {a b : GalAbs L → ZMod N}

lemma Has.char (hx : L.Has x) {r : Ω q} (hr : r ^ N = x) :
    ∃ a : GalAbs L → ZMod N, ∀ g, zeta q N ^ (a g).val = L.act g r / r := by
  refine Classical.skolem.mp (show ∀ g, ∃ n : ZMod N, zeta q N ^ n.val = L.act g r / r from ?_)
  intro g
  have h : (L.act g r / r) ^ N = 1 := by
    rw [div_pow, ← map_pow, hr, L.act_fix g hx.mem, div_self hx.nz]
  obtain ⟨n,hn,e⟩ := (zeta_primitive q N).eq_pow_of_pow_eq_one h
  exact ⟨n,by rw [ZMod.val_natCast_of_lt hn]; exact e⟩

lemma Has.exists_note (hx : L.Has x) (N : ℕ) [NeZero N] :
    ∃ a : GalAbs L → ZMod N, L.Note x a := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x (NeZero.pos N)
  obtain ⟨a,e⟩ := hx.char hr
  exact ⟨a,r,hr,e⟩

omit [NeZero N] in
lemma Note.res (t : L.Note x a) (h : L ≤ M) :
    M.Note x (fun g => a (L.back (M.act g))) := by
  obtain ⟨r,hr,e⟩ := t
  exact ⟨r,hr,fun g => by rw [e, act_back_of_le h]⟩

private def zr (q : Nat.Primes) {N : ℕ} (i : ZMod N) : Ω q :=
  zeta q N ^ i.val

private lemma zr_add (i j : ZMod N) : zr q (i+j) = zr q i * zr q j := by
  rw [zr,zr,zr, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (zeta_primitive q N).pow_eq_one).symm

private lemma zr_inj : Function.Injective (zr q (N := N)) := by
  intro i j e
  exact ZMod.val_injective _ ((zeta_primitive q N).pow_inj (ZMod.val_lt i) (ZMod.val_lt j) e)

omit [NeZero N] in
private lemma zr_zero : zr q (0 : ZMod N) = 1 := by simp [zr]

private lemma zr_pow (i : ZMod N) : zr q i ^ N = 1 := by
  rw [zr, pow_right_comm, (zeta_primitive q N).pow_eq_one, one_pow]

omit [NeZero N] in
private lemma μ.zr_fix (w : L.μ N) (g) (i : ZMod N) :
    L.act g (zr q i) = zr q i :=
  L.act_fix _ (pow_mem (S := L) w _)

private lemma spin (t : L.Note x a) (hx : L.Has x) :
    ∃ r : Ω q, r ≠ 0 ∧ r ^ N = x ∧ ∀ g, L.act g r = zr q (a g) * r := by
  obtain ⟨r,h,e⟩ := t
  have hr : r ≠ 0 := fun H => hx.nz (by rw [← h,H, zero_pow (NeZero.ne _)])
  exact ⟨r,hr,h,fun g => (div_eq_iff hr).mp (e g).symm⟩

lemma Note.add (t : L.Note x a) (w : L.μ N) (hx : L.Has x) (g h) :
    a (g * h) = a g + a h := by
  obtain ⟨r,hr,-,e⟩ := spin t hx
  apply zr_inj (q := q)
  apply mul_right_cancel₀ hr
  rw [← e, map_mul, AlgEquiv.mul_apply, e, map_mul, w.zr_fix, e, zr_add, ← mul_assoc,
    mul_comm (zr q (a h))]

lemma Note.lc (t : L.Note x a) (_w : L.μ N) (hx : L.Has x) :
    IsLocallyConstant a := by
  clear _w
  obtain ⟨r,hr,-,e⟩ := spin t hx
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(L.act.continuous.tendsto g).eventually
    (gal_eventually_eq (L.act g) r)] with h eq
  change L.act h r = _ at eq
  rw [e,e] at eq
  exact zr_inj (mul_right_cancel₀ hr eq)

private def raw {L : Bay q} (a b : GalAbs L → ZMod N) : QModZ :=
  Br.talk L.emb N (fun g h => a g * b h)

private def jot (L : Bay q) (N : ℕ) (x : Ω q) :=
  Classical.epsilon (L.Note (N := N) x)

/-- The symbol using the orientation `zeta`. Used with `μ`, both inputs
nonzero and in the field. No smallness required to define. -/
def hail (L : Bay q) (N : ℕ) [NeZero N] (x y : Ω q) : QModZ :=
  raw (jot L N x) (jot L N y)

private lemma Has.jot (hx : L.Has x) : L.Note x (jot L N x) :=
  Classical.epsilon_spec (hx.exists_note N)

private def Has.unit (hx : L.Has x) : Lˣ :=
  Units.mk0 ⟨x,hx.mem⟩ (fun h => hx.nz (congrArg Subtype.val h))

namespace μ

variable (w : L.μ N)
include w

private def key (hx : L.Has x) (t : L.Note x a) : Br.Char L where
  hom := MonoidHom.mk' (fun g => Multiplicative.ofAdd (QModZ.ofZMod N (a g)))
    (fun g h => by rw [t.add w hx, map_add]; rfl)
  open_ker := by
    refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
    exact ((t.lc w hx).eventually_eq g).mono (fun z e =>
      show QModZ.ofZMod N (a z) = 0 by rw [e]; exact hg)

open unitsRep

set_option maxHeartbeats 80000 in
private lemma via_symbol (hx : L.Has x) (hy : L.Has y) (ta : L.Note x a) (tb : L.Note y b) :
    raw a b = -Br.bhn.inv L ((w.key hy tb).symbol hx.unit) := by
  obtain ⟨r,hr,e,g⟩ := spin ta hx
  let u := mk (L.enter r) ((map_ne_zero _).mpr hr)
  have hu : N • u = includeBase (.ofMul hx.unit) := by
    apply ext
    rw [val_nsmul,val_mk, ← map_pow, e, val_includeBase]
    exact L.enter_val ⟨_,hx.mem⟩
  rw [← Br.pulse_kummer_character _ _ N u hu (fun g => (b g).val) (fun g => by
    rw [Int.cast_natCast]
    exact (QModZ.ofZMod_val N (b g)).symm)]
  rw [raw, Br.talk_apply]
  refine congrArg _ (funext fun h => funext fun j => ext ?_)
  rw [muRep.val_toUnits, mul_comm,muRep.val_orient_mul,muRep.val_orient,
    ← enter_zeta, ← map_pow, natCast_zsmul, val_nsmul, val_sub, val_ρ,
    val_mk, ← enter_act, g, map_mul, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hr)]
  rfl

private lemma anti (hx : L.Has x) (hy : L.Has y) (ta : L.Note x a) (tb : L.Note y b) :
    raw a b = -raw b a := by
  have h := ((ta.lc w hx).mul (tb.lc w hy)).neg
  rw [raw,raw, ← map_neg]
  refine Br.talk_congr _ _ _ _ _ h (fun g k => ?_)
  simp only [Pi.neg_apply, Pi.mul_apply, ta.add w hx, tb.add w hy, w.cyc]
  ring

lemma talk (hx : L.Has x) (hy : L.Has y) (ta : L.Note x a) (tb : L.Note y b) :
    L.hail N x y = Br.talk L.emb N (fun g h => a g * b h) := by
  change raw _ _ = raw a b
  rw [w.via_symbol hx hy hx.jot hy.jot, ← w.via_symbol hx hy ta hy.jot, w.anti hx hy ta hy.jot,
    w.anti hx hy ta tb, w.via_symbol hy hx hy.jot ta, w.via_symbol hy hx tb ta]

lemma skew (hx : L.Has x) (hy : L.Has y) : L.hail N x y = -L.hail N y x :=
  w.anti hx hy hx.jot hy.jot

private lemma hail_via_symbol (hx : L.Has x) (hy : L.Has y) :
    L.hail N x y = -Br.bhn.inv L ((w.key hy hy.jot).symbol hx.unit) :=
  w.via_symbol hx hy hx.jot hy.jot

lemma mul (hx : L.Has x) (hx' : L.Has x') (hy : L.Has y) :
    L.hail N (x * x') y = L.hail N x y + L.hail N x' y := by
  rw [w.hail_via_symbol (hx.mul hx') hy,w.hail_via_symbol hx hy,w.hail_via_symbol hx' hy]
  rw [show (hx.mul hx').unit = hx.unit * hx'.unit from Units.ext rfl,
    Br.Char.symbol_mul,map_add,neg_add]

lemma div (hx : L.Has x) (hx' : L.Has x') (hy : L.Has y) :
    L.hail N (x / x') y = L.hail N x y - L.hail N x' y := by
  rw [eq_sub_iff_add_eq, ← w.mul (hx.div hx') hx' hy, div_mul_cancel₀ _ hx'.nz]

lemma zpow (hx : L.Has x) (hy : L.Has y) (n : ℤ) :
    L.hail N (x ^ n) y = n • L.hail N x y := by
  rw [w.hail_via_symbol (hx.zpow n) hy,w.hail_via_symbol hx hy]
  have e : (hx.zpow n).unit = hx.unit ^ n := by
    ext; rw [Units.val_zpow_eq_zpow_val]; rfl
  rw [e,Br.Char.symbol_zpow,map_zsmul,zsmul_neg]

omit w in
lemma kills : N • L.hail N x y = 0 :=
  Br.nsmul_talk ..

lemma pow_N (hx : L.Has x) (hy : L.Has y) :
    L.hail N (x ^ N) y = 0 := by
  simpa only [zpow_natCast,natCast_zsmul,kills] using w.zpow hx hy (N : ℤ)

end μ
namespace μ

lemma res [L.Small] [M.Small] (w : L.μ N) (h : L ≤ M)
    (hx : L.Has x) (hy : L.Has y) :
    M.hail N x y = deg h • L.hail N x y := by
  obtain ⟨a,ta⟩ := hx.exists_note N
  obtain ⟨b,tb⟩ := hy.exists_note N

  rw [(w.mono h).talk (hx.mono h) (hy.mono h) (ta.res h) (tb.res h), w.talk hx hy ta tb]
  refine talk_res h w (fun g h => a g * b h) ?_ ?_
  · exact ((ta.lc w hx).comp_continuous continuous_fst).mul
      ((tb.lc w hy).comp_continuous continuous_snd)
  · intro g h k
    rw [ta.add w hx, tb.add w hy]; ring

lemma powered (s r : Ω q) :
    (∏ i : ZMod N, (s - zeta q N ^ i.val * r)) = s ^ N - r ^ N := by
  have h := zeta_primitive q N
  rw [h.pow_sub_pow_eq_prod_sub_mul s r (NeZero.pos N)]
  refine Finset.prod_bij (fun i _ => zr q i) ?_ (fun _ _ _ _ h => zr_inj h) ?_ (fun _ _ => rfl)
  · intro i _
    rw [Polynomial.mem_nthRootsFinset (NeZero.pos _)]
    exact zr_pow _
  · intro z hz
    rw [Polynomial.mem_nthRootsFinset (NeZero.pos _)] at hz
    obtain ⟨i,hi,e⟩ := h.eq_pow_of_pow_eq_one hz
    exact ⟨i,Finset.mem_univ _,by rw [zr,ZMod.val_natCast_of_lt hi]; exact e⟩

open unitsRep

private lemma val_sum {I : Type} (u : I → unitsRep L) (s : Finset I) :
    val (∑ i ∈ s, u i) = ∏ i ∈ s, val (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; rfl
  | @insert i s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,val_add,ih]

variable (w : L.μ N)
include w

/-- If y is a product of a cycle transported by the Kummer character,
then its pairing with x is zero by the pulse formula on stabilizers. -/
private lemma orbit (hx : L.Has x) (hy : L.Has y)
    (u : ZMod N → Ω q)
    (hp : ∏ i, u i = y)
    (hu : ∀ g i, L.act g (u (i + -(jot L N x g))) = u i) :
    L.hail N x y = 0 := by
  rw [w.skew hx hy,neg_eq_zero, w.hail_via_symbol hy hx]
  let τ (g : GalAbs L) := Equiv.addRight (-(jot L N x g))
  have hn := Finset.prod_ne_zero_iff.mp (hp ▸ hy.nz : ∏ i, u i ≠ 0)
  let v (i) := mk (L.enter (u i)) ((map_ne_zero _).mpr (hn i (Finset.mem_univ i)))
  rw [← Br.pulse_cross_of_stabilizers τ _ _ _ _ 1 v _ _ (fun _ _ => 0) (fun _ _ => 0)]

  · simp only [zero_smul,Finset.sum_const_zero]
    exact map_zero _
  · simp
  · simp
  · intro g i e
    have h : jot L N x g = 0 := by simpa [τ] using e
    exact show 0 = QModZ.ofZMod N (jot L N x g) by rw [h,map_zero]
  · intro g h i
    simp only [τ, Equiv.coe_addRight, hx.jot.add w hx,neg_add,add_assoc]
  · exact fun i => (hx.jot.lc w hx).comp (fun z => i + -z)
  · simp only [one_smul]
    apply ext
    rw [val_sum]
    simp only [v,val_mk,← map_prod,hp,val_includeBase]
    exact L.enter_val hy.unit.val
  · intro g i
    rw [one_smul,sub_eq_zero]
    apply ext
    rw [val_ρ,val_mk,val_mk, ← enter_act]
    exact congrArg _ (hu g i)

lemma stein (hx : L.Has x) (hy : L.Has (1 - x)) :
    L.hail N x (1 - x) = 0 := by
  obtain ⟨r,-,e,ha⟩ := spin (N := N) hx.jot hx
  apply w.orbit hx hy (fun i => 1 - zr q i * r)
  · unfold zr
    rw [powered,one_pow,e]
  · intro g i
    rw [map_sub,map_one,map_mul,w.zr_fix,ha,← mul_assoc, ← zr_add,
      neg_add_cancel_right]

lemma detect [L.Small] (hx : L.Has x)
    (h : ∀ y, L.Has y → L.hail N y x = 0) :
    ∃ z ∈ L, z ^ N = x := by
  let χ := w.key hx hx.jot
  have z (y : Lˣ) : χ.symbol y = 0 := by
    have hy : L.Has y.val := ⟨y.val.prop, fun e => y.ne_zero (Subtype.ext e)⟩
    have t := h _ hy
    rw [w.hail_via_symbol hy hx,neg_eq_zero,show hy.unit = y from Units.ext rfl] at t
    exact (Br.bhn.bijective_local L).injective (t.trans (map_zero _).symm)
  obtain ⟨r,-,e,ha⟩ := spin (N := N) hx.jot hx
  refine ⟨r, (L.mem_iff _).mpr fun g => ?_,e⟩
  obtain ⟨y,hy⟩ := (Br.localInv_symbol_range χ (χ.val g)).mpr ⟨g,rfl⟩

  rw [z,map_zero] at hy
  have : jot L N x g = 0 := QModZ.ofZMod_injective N (hy.symm.trans (map_zero _).symm)
  rw [ha,this,zr_zero,one_mul]

end μ

open IsUltrametricDist

omit [NeZero N] in
private lemma closeSmall (q : Nat.Primes) {K : Type} [NontriviallyNormedField K]
    [LocalFld K] [NormedAlgebra ℚ_[q] K] {s : K}
    (h : ‖s - 1‖ < ‖(N : K)‖ / 2) : ∃ t, t ^ N = s := by
  have hn (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ]; exact (norm_add_le_max ..).trans (max_le ih norm_one.le)
  have hx : ‖s - 1‖ < 1 / 2 := h.trans_le (by gcongr; apply hn)
  have hnz : 0 < ‖(N : K)‖ := by linarith [norm_nonneg (s - 1)]
  have he : ‖ulog q s / N‖ < 1 / 2 := by
    rw [norm_div, ulog_norm q hx, div_lt_iff₀ hnz]
    linarith
  obtain ⟨t,ht,e⟩ := exists_ulog q he
  have k := ht.trans_lt he
  have b := k.trans (show (1:ℝ)/2 < 1 by norm_num)
  have nt : ‖t‖ ≤ 1 := by
    rw [← sub_add_cancel t 1]
    exact (norm_add_le_max ..).trans (max_le b.le norm_one.le)
  have pow (n : ℕ) : ‖t ^ n - 1‖ < 1 / 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show t^(n+1)-1 = (t^n-1)*t+(t-1) by ring]
      refine (norm_add_le_max ..).trans_lt (max_lt ?_ k)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) nt).trans_lt ih
  exact ⟨t, sub_eq_zero.mp (norm_eq_zero.mp (by
    rw [← ulog_isometry q (pow N) hx,
      ulog_pow q (isLogUnit_of_near b), e, nsmul_eq_mul,
      mul_div_cancel₀ _ (norm_pos_iff.mp hnz), sub_self, norm_zero]))⟩

open IntermediateField

private lemma Has.close (hx : L.Has x)
    (h : ‖x - 1‖ < ‖(N : Ω q)‖ / 2) : ∃ r, L.Has r ∧ r ^ N = x := by
  let K : Bay q := adjoin ℚ_[q] {x}
  have : K.Small := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[q]) x)
  have le : K ≤ L := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx.mem)
  let s : K := ⟨x,mem_adjoin_simple_self ℚ_[q] x⟩
  obtain ⟨t,e⟩ := closeSmall (s := s) (N := N) q h
  have e' : t.val ^ N = x := congrArg Subtype.val e
  exact ⟨t.val, ⟨le t.prop,fun z => hx.nz (by rw [← e', z, zero_pow (NeZero.ne _)])⟩, e'⟩

namespace μ

lemma close_left (w : L.μ N) (hx : L.Has x) (hx' : L.Has x') (hy : L.Has y)
    (e : ‖x - x'‖ < ‖(N : Ω q)‖ / 2 * ‖x'‖) :
    L.hail N x y = L.hail N x' y := by
  obtain ⟨r,hxr,hr⟩ := (hx.div hx').close (N := N) (by
    rwa [div_sub_one hx'.nz, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hx'.nz)])
  rw [← sub_eq_zero, ← w.div hx hx' hy, ← hr, w.pow_N hxr hy]

lemma close (w : L.μ N) (hx : L.Has x) (hx' : L.Has x') (hy : L.Has y) (hy' : L.Has y')
    (ex : ‖x - x'‖ < ‖(N : Ω q)‖ / 2 * ‖x'‖)
    (ey : ‖y - y'‖ < ‖(N : Ω q)‖ / 2 * ‖y'‖) :
    L.hail N x y = L.hail N x' y' := by
  rw [w.close_left hx hx' hy ex, w.skew hx' hy, w.skew hx' hy',
    w.close_left hy hy' hx' ey]

end μ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bay
