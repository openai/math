module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatRed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends

/-!
# Ramping through coefficients

Pass vanishing on strict excess products from mod-p to higher
coefficients, using a seam and sample partition. A block that
vanishes on a mod-p seam-step contact gains one step of either
the seam filtration or the p filtration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc

variable {E F G : Cut Seam} {s : Set (Pair p)} {w : NNReal}

local notation "ray" => (Atlas.rays I Seam (atlas (RefinedPole p)))

/-- At high twist the measured action lands in p (tested by arrows out). -/
def Wet (hE : E.val.Compact) (w : NNReal) (s : Set (Pair p)) (z : Bi p) : Prop :=
  ∀ᶠ t in (ray).high, ∀ {Z} (g : _ ⟶ Z), p.val • g = 0 →
    (L.echo hE w t (L.crop s z)).coeHom ≫ g = 0

variable {xy : Twins x y} (cl : CleanContact L.S p xy)

include cl in
private lemma step {hE : E.val.Compact} {hF : F.val.Compact} {hG : G.val.Compact}
    (e : E = F + G) {a b : Bi p} (wet : L.Wet hF w s a)
    (h : b ∈ L.contact hG w s) (hp : p * b ∈ L.contact hE w s) :
    b * a ∈ L.contact hE w s := by
  have := L.setting.left
  have := L.setting.right
  rw [contact,mem_relations,← _root_.map_zero (TowerEnd.slot _ (L.live hE w))]
  apply L.setting.slot_ext_high (L.regular _ _)
  filter_upwards [wet] with t ht
  rw [_root_.map_zero]
  suffices L.echo hE w t (L.crop s (b*a)) = 0 from congrArg (fun z => z.coeHom.hom) this
  let st := stripe (w := w) (x := x) (y := y) e t
  have ses := L.S.stripe_ses st (L.regular _ _) (L.regular _ _) (L.regular _ _)
    (cl.concentrated hG _ _)
  have := ses.epi
  rw [contact,mem_relations,L.hear _ (L.regular _ _)] at h hp
  specialize hp t
  rw [← nsmul_eq_mul,map_nsmul,map_nsmul] at hp
  rw [map_mul,map_mul]
  apply_fun End.coeHom
  unfold echo
  rw [End.coeHom_mul, ← ses.g_desc ((L.echo hE w t) (L.crop s b)).coeHom (by
    rw [L.S.send_listen _ _ _ _ (L.live hG w),h,End.coeHom_zero,zero_comp]),
    ← Category.assoc, ← L.S.send_listen _ _ _ _ _ (L.live hF w),Category.assoc]
  rw [ht,comp_zero,End.coeHom_zero]
  rw [← cancel_epi (L.S.send (L.regular _ _) (L.regular _ _) st.snd.step),
      Preadditive.comp_nsmul,ses.g_desc,comp_zero]
  exact hp
  exact fun _ _ e => e

include cl in
private lemma ramp {ι : Type*} (a : ι → Bi p) {hF : F.val.Compact}
    (wet : ∀ i, L.Wet hF w s (a i))
    (T₀ : Finset ι) {r k : ℕ} {hE : E.val.Compact}
    (e : E = k • F) (le : k + n ≤ r + T₀.card) :
    p ^ r * ∏ i ∈ T₀, a i ∈ L.contact hE w s := by
  classical
  induction T₀ using Finset.induction_on generalizing E r k with
  | empty =>
      rw [Finset.prod_empty,mul_one]
      rw [Finset.card_empty] at le
      exact Ideal.mem_of_dvd _ (pow_dvd_pow _ (show n ≤ r by omega)) (L.p_mem ..)
  | @insert i t hi ih =>
      cases k with
      | zero =>
          rw [zero_nsmul] at e
          subst E
          rw [contact_iff]
          intro t
          exact le_antisymm ((rk_le_len_source _).trans_eq
            ((cl.length hE _ _).trans (by simp))) (L.rank_nonneg ..)
      | succ k =>
          rw [Finset.card_insert_of_notMem hi] at le
          rw [Finset.prod_insert hi, mul_comm (a i), ← mul_assoc]
          have eq : E = F + k • F := e.trans (succ_nsmul' ..)
          refine L.step cl (hG := compact_mono (split_le eq).2 hE) eq (wet i)
            (ih rfl (by omega)) ?_
          rw [← mul_assoc, ← pow_succ']
          exact ih e (by omega)

variable {N : Type*} [Category* N] [Preadditive N]
variable {Y : Sh I (Twist I (RefinedPole p) Seam) (Obj N)}
variable {P : Obj N ⥤ D} [P.Additive] {d : ℝ} (L₁ : Layer 1 P d Y x y)

def Absorbs : Prop :=
  ∀ {E : Cut Seam} (hE : E.val.Compact) w s {z},
    z ∈ L₁.contact hE w s → L.Wet hE w s z

include cl in
theorem lift_falls (abs : 1 ≤ n → L.Absorbs L₁) (base : L₁.FallsLaw) :
    L.FallsLaw := by
  intro E hE w s m h k cov st A sk
  cases n with
  | zero =>
      refine .of_forall fun u i => ?_
      have one : (p : Bi p)^0 ∈ L.contact hE w s := L.p_mem ..
      rw [pow_zero] at one
      exact Ideal.mem_of_dvd _ (one_dvd _) one
  | succ n =>
      obtain ⟨q,pos,st⟩ := st.blocks (n+1)
      have ge : 1 ≤ (q : ℝ) := by exact_mod_cast pos
      let F : Cut Seam := ⟨(q : ℝ)⁻¹ • E.val, smul_nonneg (by positivity) E.2⟩
      have e : E = q • F := by
        apply Subtype.ext
        change E.val = q • (q : ℝ)⁻¹ • E.val
        rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
      have hF : F.val.Compact := compact_mono
        (show F.val ≤ E.val from smul_le_of_le_one_left E.2 (inv_le_one_of_one_le₀ ge)) hE
      have smaller : (h.scale (q : ℝ)⁻¹).Covers F.val s := by
        filter_upwards [cov] with z hz u g
        dsimp only [F]
        rw [Seam.density_smul,h.scale_apply (by positivity)]
        exact mul_le_mul_of_nonneg_left (hz u g) (by positivity)
      filter_upwards [Chart.partition (by omega)
        (base hF w m smaller st A (sk.scale _))] with u hu i
      obtain ⟨t,sum,good⟩ := hu
      rw [Chart.P,A.product_sum _ _ sum, ← one_mul (∏ _, _), ← pow_zero (p : Bi p)]
      exact L.ramp cl _ (fun j => abs (by omega) _ _ _ (good j i)) _ e (by simp)

open TowerEnd Adic

theorem absorbs {f : Obj M ⥤ Obj N} [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [f.Additive] (xmat : IsPMat ray X)
    (T₀ : Txn f (TMap.id _) X Y) (h : L.A.Relay L₁.A (.refl _) T₀)
    (r : Q ⟶ f ⋙ P) (red : ∀ Z, (reps M).essImage Z → IsReduction p.val (r.app Z)) :
    L.Absorbs L₁ := by
  intro E hE w s a ha
  have desc := T₀.descends (.id _) L.S.sheaf.toIsWeak L₁.S.sheaf.toIsWeak xmat.conc_high
    (L.regular E w) (L₁.regular E w) (fun _ => .rfl)
  filter_upwards [(L.setting.mat (L.regular E w)).repr_high] with t ht Z g hg
  let k := (gamma _ (L.live hE w) t (L.crop s a)).coeHom
  have zero : f.map k = 0 := by
    -- Compare with the reduced slot. Cf. OrbitReduce.reflects_idem.
    rw [← cancel_mono ((T₀.qslot desc).app t).hom]
    have eq : T₀.TowerRel (L.crop s a) (L₁.crop s a) := L.relay_crop (e := .refl _) L₁ h s a
    refine (eq (L.regular E w) (L₁.regular E w) (L.live hE w)
      (L₁.live hE w) (T₀.natRel_π desc) t).trans ?_
    rw [contact,mem_relations] at ha
    rw [ha]
    simp
  have kill : Q.map k ≫ r.app _ = 0 := by
    have z : (f ⋙ P).map k = 0 := by rw [Functor.comp_map, zero, P.map_zero]
    rw [r.naturality,z,comp_zero]
  have d := red _ ht
  have := d.epi
  let ι := (LengthInf.finite D).ι
  have hz : (p.val • 𝟙 _) ≫ ι.map g = 0 := by
    rw [Preadditive.nsmul_comp,Category.id_comp,← ι.map_nsmul,hg,ι.map_zero]
  apply ι.map_injective
  rw [ι.map_comp,ι.map_zero]
  change Q.map k ≫ _ = 0
  rw [← d.pair.g_desc _ hz,← Category.assoc,kill,zero_comp]

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
