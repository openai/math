module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Dress
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Static
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Embroidery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.DropsRigid

/-!
# Single curve specialization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Noon

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
open Hodge P4 CRep Dress

variable {E : EC ℚ} {p : Primes} {S : Finset Primes}
variable {y : E.cofShape → ℤ} {j : Warp p}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "T" => (insert p S : Finset Primes)
local notation "I" => Fin 1
local notation "W" => MatRep.V (E.cof.matRep p)
variable {z : Γ → E.cofShape → ℤ_[p]} {u : ℤ_[p]}

lemma plus_basis (hy : E.Vane 1 y) : ∃ Y : Basis I ℤ E.cof.plus, (Y 0).val = y := by
  let v : E.cof.plus := ⟨y, (E.cof.mem_plus _).mpr (by simpa using hy.conj)⟩
  let f := LinearMap.toSpanSingleton ℤ _ v
  have bi : Function.Bijective f := by
    refine ⟨fun i j eq => hy.injective ℤ (congrArg Subtype.val eq), ?_⟩
    intro x
    have hx : E.cof.conj.castInt ℤ *ᵥ x.val = ((1:ℤ):ℤ) • x.val := by
      have m : E.cof.conj.castInt ℤ = E.cof.conj := by ext; simp
      simpa [m] using (E.cof.mem_plus _).mp x.property
    obtain ⟨i,hi⟩ := hy.spans (IsRegular.of_ne_zero (by norm_num : (2:ℤ) ≠ 0)) hx
    exact ⟨i,Subtype.ext hi.symm⟩
  refine ⟨(Basis.singleton I ℤ).map (.ofBijective _ bi), ?_⟩
  simp [f,v]

lemma small (h : E.Eligible p S) : E.cof.Small S p := by
  intro q hq g hg
  rw [MonoidHom.mem_ker]
  apply LinearMap.ext; intro x
  change E.cof.act p g *ᵥ x = x
  rw [h.ready.quiet q hq g hg, one_mulVec]

variable (hz : Relative S (E.cof.act p) z)

def column (_ : I) : (W).Z1 :=
  (E.cof.matRep p).inc.Z1 ⟨z,hz.continuous,hz.law⟩

lemma arch (i) : column hz i qbarConj = 0 := by
  funext k
  change algebraMap R K (z qbarConj k) = 0
  rw [hz.arch,Pi.zero_apply,map_zero]

def idx : Fin 2 ≃ (I ⊕ I) := (@finSumFinEquiv 1 1).symm

variable (Y : Basis (Fin 1) ℤ E.cof.plus)

lemma asPair :
    pairCols (E:=E) (Y 0).val z = (E.keys p Y (column hz)) ∘ idx := by
  funext i; fin_cases i
  · funext g
    change algebraMap R K ∘ (post (E.cof.act p) (fun i => ((Y 0).val i : R)) g) = E.keyPlus p (Y 0) g
    let c : E.cofShape → R := fun i => (Y 0).val i
    have hc : E.cof.inc K (Y 0).val = algebraMap R K ∘ c :=
      funext fun _ => (map_intCast _ _).symm
    rw [post,act_eq]
    erw [AV.keyPlus_apply,hc]
    funext t
    rw [Function.comp_apply,Pi.sub_apply,Pi.sub_apply,map_sub,RingHom.map_mulVec]
    rfl
  · rfl

lemma card : Nat.card (I ⊕ I) = Nat.card E.cofShape := by
  simp [Nat.card_eq_fintype_card,E.card_shape]

lemma pairMag (h : E.Eligible p S) (rig : E.cof.Rigid p) (full : E.cof.Full p)
    (li : LinearIndependent K (E.keys p Y (column hz))) :
    E.cof.Mag S p (pairCols (Y 0).val z) = E.cof.Mag S p (E.keys p Y (column hz)) := by
  rw [asPair hz,
    Coeff.Mag_eq_weight _ _ _ _ (small h),Coeff.Mag_eq_weight _ _ _ _ (small h)]
  have ba := rig.based h.mem (small h) full card
    (E.keys_strict p Y _ (arch hz)) li
  rw [ba.weight_reindex]

lemma trivial_value :
    E.twS S (fun _ => 1) = E.entireL 1 * E.euler.DS S 0 := by
  rw [E.twS_mono (Finset.empty_subset S) (by simp),Finset.sdiff_empty,E.twS_empty_one,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  simpa [one_div,Complex.cpow_neg] using (E.D_eq q 1).symm

lemma omission : ∃ c : ℚ, E.euler.DS S 0 = c := by
  refine ⟨∏ q ∈ S, E.countFactor q / E.tamagawa q, ?_⟩
  rw [Rat.cast_prod]
  exact Finset.prod_congr rfl fun q _ => by
    have n : (E.tamagawa q : ℂ) ≠ 0 := by exact_mod_cast (E.tamagawa_pos q).ne'
    rw [Rat.cast_div,Rat.cast_natCast,E.countFactor_eq,mul_div_cancel_left₀ _ n]

variable (b : Basis (Fin 1) ℚ E.Lie)

lemma light (hb : E.IsNeronBasis b) :
    ∃ c : ℚ, E.twS S (fun _ => 1) = (E.pitch b Y).det * c := by
  obtain ⟨t,ht,_⟩ := E.det_pitch_neron hb Y
  have nt := ht ▸ E.det_pitch_ne_zero b Y
  have ω : E.lieDualOver ℂ (b.coord 0) (E.perZ (Y 0).val) = t := by
    rw [GS.lieDualOver, ← GS.lieBasisBC_coord, ← ht,Matrix.det_fin_one]
    rfl
  obtain ⟨q,hq⟩ := E.twS_period _ _ (E.toBetti _).prop _ ω (Complex.conj_ofReal _) nt
  rw [E.twS_empty_one] at hq
  obtain ⟨d,hd⟩ := omission (E := E) (S := S)
  refine ⟨q*d, ?_⟩
  rw [trivial_value,hq,hd,ht,Rat.cast_mul]; ring

open scoped LocalNorm

lemma read_lie (F : Type) [Field F] [Algebra ℚ F] (x : E.Lie) :
    E.readingOver F (E.lieExtend F x) = (E.readingForm x : F) := by
  have h := E.lieDualOver_lieExtend («S» := F) (E.readingBasis.coord 0) x
  rw [GS.lieDualOver, ← GS.lieBasisBC_coord,eq_ratCast] at h
  exact h

local notation "P" => E.pitch b Y
local notation "J" => E.luff_crossZ p
local notation "G" => E.grid p (score (E.luff_crossZ p)) b

lemma read_period :
    E.readingPeriod (Y 0).val = (E.pitch b Y).det * E.readingForm (b 0) := by
  have x := ((E.lieBasisOver ℂ b).sum_repr (E.perZ (Y 0).val)).symm
  rw [EC.readingPeriod, x, Fintype.sum_unique, map_smul, GS.lieBasisOver_apply,read_lie,
    Matrix.det_fin_one]
  rfl

lemma read_grid (M : Port p) :
    algebraMap K M.cove (G (column hz) 0 0) =
      (E.readingForm (b 0) : M.cove) * E.bdReading M (restrictZ M.cove (column hz 0)) := by
  erw [grid_apply,reach_ink M.cove,reach_restrict,ink_ec,GS.lieBasisOver_apply,
    GS.lieExtendOver_lieExtend,read_lie]
  rfl

lemma read_pass {a : ℂ}
    (hp : E.Pass (Y 0).val j 1 (fun g i => j.base (z g i)) a) :
    (P).det * j.base (G (column hz) 0 0) = a := by
  obtain ⟨M⟩ : Nonempty (Port p) := inferInstance
  let r : E.wire M := restrictZ M.cove (column hz 0)
  have t : E.readingPeriod (Y 0).val * j.iso (E.bdReading M r) = a := by
    have split : M.Sees (1 : Γ → ℂ) := fun _ _ _ => rfl
    rw [EC.pass_bk_iff (t := fun _ : I => r) (c := fun _ => 1) _ _ split] at hp
    · simpa using hp 1
    · intro g i
      simp only [one_mul,Fintype.sum_unique]
      rfl
  let f : M.cove →+* ℂ := j.iso.toRingHom.comp M.val.toRingHom
  have e (x : K) : j.base x = f (algebraMap K _ x) :=
    congrArg j.iso (M.val.commutes _).symm
  rw [e,read_grid,map_mul,map_ratCast,← mul_assoc,← read_period]
  exact t

lemma det_central
    (hp : E.Pass (Y 0).val j 1 (fun g i => j.base (z g i))
      (j.base u * E.twS S (fun _ => 1)))
    (hu : u ≠ 0) (hb : E.IsNeronBasis b) :
    ∃ c : ℚ, (G (wash (column hz) u)).det = (c:K) ∧
      E.entireL 1 * E.euler.DS S 0 = (P).det * c := by
  obtain ⟨c,val⟩ := light Y b (S := S) hb
  have r := read_pass hz Y b hp
  rw [val, ← grid_wash _ _ _ hu, Matrix.smul_apply,smul_eq_mul,map_mul,mul_left_comm] at r
  rw [trivial_value] at val
  refine ⟨c,?_,val⟩
  apply j.base.injective
  rw [Matrix.det_fin_one,map_ratCast]
  exact mul_left_cancel₀ (E.det_pitch_ne_zero b Y)
    (mul_left_cancel₀ (show j.base u ≠ 0 by simpa) r)

local notation "a" => E.entireL 1

lemma price {c i m : ℚ} {mag : ℤ}
    (cen : a * E.euler.DS T 0 = (P).det * c)
    (fac : E.euler.DS S 0 = i * E.euler.DS T 0)
    (vol : E.B * E.euler.DS S 0 = (P).det * m)
    (index : ((i : K) * c).valuation = mag + padicValRat p m)
    (ne : a ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ padicValRat p q = mag ∧ a = (q : ℂ) * E.B := by
  -- The corrected coefficient d.
  let d := i * c
  have fixed : a * E.euler.DS S 0 = (P).det * d := by
    rw [fac,mul_left_comm,cen,mul_left_comm,Rat.cast_mul]
  rw [← Rat.cast_mul,Padic.valuation_ratCast] at index
  have dn := E.eulerCompatible.good.DS_ne_zero (z := 0) (by norm_num) S
  have dm : (m:ℂ) ≠ 0 :=
    right_ne_zero_of_mul (vol ▸ mul_ne_zero (by exact_mod_cast E.B_ne_zero) dn)
  have dd : (d:ℂ) ≠ 0 := right_ne_zero_of_mul (fixed ▸ mul_ne_zero ne dn)
  have nm : m ≠ 0 := by exact_mod_cast dm
  have nd : d ≠ 0 := by exact_mod_cast dd
  refine ⟨d / m,div_ne_zero nd nm,?_,?_⟩
  · rw [padicValRat.div nd nm,sub_eq_iff_eq_add]
    exact index
  apply mul_right_cancel₀ dn
  rw [fixed,mul_assoc,vol,Rat.cast_div,mul_left_comm (_ / _),div_mul_cancel₀ _ dm]

lemma corner
    (off : p ∉ S → E.GoodAt (ratPlace p)) (h : E.Eligible p T) (hy : E.Vane 1 y)
    (hz : Relative T (E.cof.act p) z) (hu : u ≠ 0)
    (hp : E.Pass y j 1 (fun g i => j.base (z g i)) (j.base u * E.twS T (fun _ => 1)))
    (rk : E.rank = 0 ∨ a ≠ 0) :
    E.rank = 0 ∧ E.cof.Full p ∧
      (LinearIndependent K (pairCols (E:=E) y z) ↔ a ≠ 0) ∧
      (a ≠ 0 → ∃ q : ℚ, q ≠ 0 ∧
        padicValRat p q = E.cof.Mag T p (pairCols (E:=E) y z) - (u.valuation : ℤ) ∧
        a = (q : ℂ) * E.B) := by
  obtain ⟨Y,rfl⟩ := plus_basis hy
  obtain ⟨b,hb⟩ := E.exists_neron_basis E.readingBasis
  obtain ⟨c,detC,cen⟩ := det_central hz Y b hp hu hb
  have ear := reaches_ec E p
  have nz : (E.grid p (score J) b (wash (column hz) u)).det ≠ 0 ↔ a ≠ 0 := by
    have dn := E.eulerCompatible.good.DS_ne_zero (z := 0) (by norm_num) T
    rw [← show (a * E.euler.DS T 0 ≠ 0) ↔ (a ≠ 0) by simp [dn], cen, detC]
    rw [mul_ne_zero_iff, and_iff_right (E.det_pitch_ne_zero b Y)]
    simp
  have rk0 := rk.elim id fun ne => ear.rank b _ (nz.mpr ne)
  have full := ear.full rk0
  have archW (i) := wash_arch _ u i (arch hz i)
  have test := (ear.det rk0 b _ Y archW).symm.trans nz
  refine ⟨rk0,full,?_,?_⟩
  · rw [asPair hz,linearIndependent_equiv,wash_li _ _ hu,test]
  · intro ne
    have li := test.mpr ne
    rw [pairMag hz Y h ear.rigid full ((wash_li _ _ hu).mpr li),
      wash_mag _ _ (arch hz) hu h.mem (small h) ear.rigid full card li,
      Fintype.card_fin,Nat.cast_one,mul_one,add_sub_cancel_right]
    obtain ⟨m,i,vol,fac,index⟩ :=
      ear.formula b _ (nz.mpr ne) Y archW hb (small h) off
    rw [detC] at index
    exact price Y b cen fac vol index ne

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Noon
