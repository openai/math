module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Wrapper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Reed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Minted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Value

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Mirror
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Coupon.Vine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Grooved
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Groove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Tower.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Double
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark.Circle

/-!
# Unit loops and the minted lift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter _root_.Topology Topology

namespace Waterline
open Sing Esis Edge
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D] {X U : QP ℚ}
  {S : Scene (X.pt here)} {b : Book D t S}
  {fam : Family X b}

/-! Compare the singleton diagram Betti with ordinary Betti. -/

variable {d : ℤ}

def valueB : VB.K X d →ₗ[ℚ] X.B here ℚ := value

theorem valueB_pull (f : U ⟶ X) (z : VB.K X d) :
    valueB (VB.K.pull f z) = f.B here ℚ (valueB z) :=
  value_pull _ _

theorem valueB_mul {e k : ℤ} (h : d+e=k) (x : VB.K X d) (y) :
    valueB (VB.K.mul h x y) = bCup _ ℚ (valueB x) (valueB y) :=
  value_mul _ _ _

theorem valueB_loop :
    valueB (VB.K.loop VB.gm) = -(QP.gmMark here).winding ℚ := by
  have dim : (QP.gm ℚ).BQ.LE 1 := (QP.gmMark here).betti_le ℚ
  erw [valueB,val_eq,gm dim]
  exact VB.ch_gm_winding

/-! ## Ordered unit products -/

/-- Our symbol uses minus the automorphism loop to give positive winding. -/
def coins (X : QP ℚ) :
    {n : ℕ} → (Fin (n+1) → (X.space ⟶ (GS.Gm ℚ).space)) → VB.K X ((n+1:ℕ):ℤ)
  | 0, u => VB.K.pull (gmUnit X (u 0)) (-VB.K.loop VB.gm)
  | _+1, u =>
    VB.K.mul (by omega) (VB.K.pull (gmUnit X (u 0)) (-VB.K.loop VB.gm))
      (coins X fun i => u i.succ)

lemma value_coins {n : ℕ} (u : Fin (n+1) → _) :
    valueB (coins X u) = unitCup X u := by
  induction n with
  | zero =>
    erw [coins,unitCup,unitCup,bCup_bOne,valueB_pull,map_neg,valueB_loop,neg_neg]
    rfl
  | succ n ih =>
    rw [coins,unitCup,valueB_mul,ih,valueB_pull,map_neg,valueB_loop,neg_neg]
    rfl

open Coupon

lemma play_loop (f : U ⟶ X) (u) (p : Tune U)
    (h : ∀ x, p.val (overPt x) = ufn u (f.pt here x)) :
    VB.K.pull f (VB.K.pull (gmUnit X u) (-VB.K.loop VB.gm)) =
      -Tone.toK ((Tone.aces U).loop p.iso) := by
  let q := f ≫ gmUnit X u
  have e : (VB.pullIso VB.gm q).hom.value = p.iso.hom.val := by
    funext y
    obtain ⟨x,rfl⟩ := surj_all y
    exact (VB.gm_value (overPt (q.pt here x))).trans (h x).symm
  rw [Tone.toK_loop _ (VB.pullIso VB.gm q) e,←VB.K.pull_loop,VB.K.pull_pull,map_neg]

lemma play_coins {n : ℕ} (p : Fin (n+1) → Tune U)
    (f : U ⟶ X) u (h : ∀ i x, (p i).val (overPt x) = ufn (u i) (f.pt here x)) :
    VB.K.pull f (coins X u) =
      (-1:ℚ)^(n+1) • Tone.toK ((Tone.aces U).stamp (melody p)) := by
  induction n with
  | zero =>
    erw [coins,play_loop _ _ _ (h 0),pow_one,stamp_melody_one,neg_one_smul]
    rfl
  | succ n ih =>
    rw [coins,VB.K.pull_mul,
      ih (p ∘ Fin.succ) (fun i => u i.succ) (fun i => h i.succ),
      play_loop _ _ _ (h 0),stamp_melody_succ,Tone.toK_tex,pow_succ' _ (n+1),mul_smul,
      map_smul,map_neg,LinearMap.neg_apply,smul_neg,neg_one_smul]
    rfl

variable (fam)

def coin (v : Token D t) : VB.K fam.mint ((t+1:ℕ):ℤ) :=
  tilt Swirl.sign (fun g => VB.K.pull (fam.twirl g) (coins _ (fam.unit v)))

theorem value_coin (v) : valueB (coin fam v) = fam.mintCoin v := by
  simp only [coin,map_tilt,valueB_pull,value_coins]
  rfl

theorem signed_coin (v g) :
    VB.K.pull (fam.twirl g) (coin fam v) = Swirl.sign g • coin fam v :=
  acts_tilt _ (fun g => VB.K.pull (fam.twirl g)) (fun _ => map_add _)
    (fun g h x => by rw [VB.K.pull_pull,fam.twirl_mul]) g _

/-- Every coin on the mint extends to K on X. -/
def Fresh : Prop :=
  ∀ v, coin fam v ∈ (VB.K.pull fam.enter).range

variable {fam}

theorem fresh_of (R : ∀ v, fam.Groove v)
    {Y : QP ℚ} {p : X ⟶ Y} {a : Y.space.AffChart}
    (amp : Fabric.Ample p) (base : Fabric.Base p a)
    (mobile : MobileBook b p a) :
    Fresh fam := by
  intro v
  obtain ⟨z,hz⟩ := play (R v) mobile
  obtain ⟨y,hy⟩ := Bolt.resolve amp base z
  refine ⟨(-1:ℚ)^(t+1) • y,?_⟩
  rw [map_smul,hy,hz,map_tilt,←tilt_smul]
  exact tilt_congr _ fun g => (play_coins _ _ _ (tune_value (R v) g)).symm

/-! At t = 0 the mint is the whole variety. -/

variable {b₀ : Book D 0 S}

omit [NeZero D] in
lemma swirl_one (g : Swirl D 0) : g = 1 :=
  Swirl.ext (Signed.ext (Subsingleton.elim ..) (Subsingleton.elim ..)) (Subsingleton.elim ..)

theorem leaves (fam₀ : Family X b₀) :
    ∃ f, f ≫ fam₀.enter = 𝟙 X := by
  have k : ⊤ ≤ fam₀.core :=
    OpenSub.le_of_field (fun _ => (fam₀.core_contains _ _).mpr (fun g h => False.elim (by
      rw [swirl_one g,map_one] at h
      exact (by decide : (1 : ℤˣ) ≠ -1) h)))
  exact ⟨QP.intoOpen X _ _ (𝟙 X)
    (fun _ => OpenSub.contains_mono k (OpenSub.contains_top _)),rfl⟩

theorem fresh_zero (fam₀ : Family X b₀) : Fresh fam₀ := by
  obtain ⟨f,h⟩ := leaves fam₀
  have g : fam₀.enter ≫ f = 𝟙 _ := by
    rw [←cancel_mono fam₀.enter,Category.assoc,h,Category.id_comp,Category.comp_id]
  intro v
  exact ⟨VB.K.pull f (coin fam₀ v), by rw [VB.K.pull_pull,g,VB.K.pull_id]⟩

/-! ## Printing

Suppose a minted class x is exhibited by coins with coefficients c.
We produce lifts α with that exact mirrored formula over K.
These lifts have Betti value x.
-/

variable (fam)

structure Print (c : Token D t →₀ ℚ) (α : VB.K X ((t+1:ℕ):ℤ)) : Prop where
  signed (g : Swirl D t) : VB.K.pull (fam.spin g) α = Swirl.sign g • α
  enter : VB.K.pull fam.enter α = Finsupp.linearCombination ℚ (coin fam) c

def Ink (x : X.B here ℚ) (c : Token D t →₀ ℚ) : Prop :=
  fam.enter.B here ℚ x = Finsupp.linearCombination ℚ fam.mintCoin c

variable {fam}

theorem signed_comb (c : Token D t →₀ ℚ) (g) :
    VB.K.pull (fam.twirl g) (Finsupp.linearCombination ℚ (coin fam) c) =
      Swirl.sign g • Finsupp.linearCombination ℚ (coin fam) c := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,signed_coin,
    Units.smul_def]
  erw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm ..

theorem Fresh.prints (fresh : Fresh fam) (c : Token D t →₀ ℚ) :
    ∃ α, Print fam c α := by
  have span : (Finsupp.linearCombination ℚ (coin fam)).range ≤ (VB.K.pull fam.enter).range := by
    rw [Finsupp.range_linearCombination]
    exact Submodule.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact fresh v)
  obtain ⟨z,hz⟩ := span ⟨c,rfl⟩
  refine ⟨tilt Swirl.sign (fun g => VB.K.pull (fam.spin g) z),?_,?_⟩
  · exact fun g => acts_tilt _ (fun g => VB.K.pull (fam.spin g)) (fun _ => map_add _)
      (fun g h x => by rw [VB.K.pull_pull,fam.spin_mul]) g _
  · rw [map_tilt]
    refine Eq.trans ?_ (tilt_signed (G := Swirl D t) Swirl.sign _)
    exact tilt_congr _ fun g => by
      rw [VB.K.pull_pull, ←fam.twirl_enter, ←VB.K.pull_pull,hz,signed_comb]

theorem ink_exists {x} (hx : fam.Minted x) : ∃ c, Ink fam x c := by
  have span := hx.span
  rw [← Finsupp.range_linearCombination] at span
  obtain ⟨c,h⟩ := span
  exact ⟨c,h.symm⟩

theorem Print.value {x} (hx : fam.Minted x) {c} (hc : Ink fam x c)
    {α} (h : Print fam c α) :
    valueB α = x := by
  refine sub_eq_zero.mp (fam.detect _ ?_ ?_)
  · intro g
    change (fam.spin g).B here ℚ _ = _
    rw [map_sub, ←valueB_pull, h.signed, hx.signed, smul_sub,Units.smul_def,map_zsmul]
    rfl
  · change fam.enter.B here ℚ _ = _
    unfold Ink at hc
    rw [map_sub, hc, ←valueB_pull, h.enter, Finsupp.apply_linearCombination]
    rw [show valueB ∘ coin fam = fam.mintCoin from funext (value_coin fam),sub_self]

end Waterline

namespace Waterline
open Esis Garden Edge Coupon

theorem fresh_family (D t : ℕ) [Tall D] : Fresh (family D t) := by
  by_cases ht : 0 < t
  · exact fresh_of
      (fun v => ((family D t).groove ht (grooved D t) v).some)
      (tower D t).ample (vine_base D t) (vine_mobile D t)
  · obtain rfl : t=0 := by omega
    exact fresh_zero (family D 0)

theorem lifts {D t : ℕ} [Tall D] {x} (hx : (family D t).Minted x) :
    ∃ α : VB.K (vine D t) ((t+1:ℕ):ℤ), valueB α = x := by
  obtain ⟨c,hc⟩ := ink_exists hx
  obtain ⟨α,hα⟩ := (fresh_family D t).prints c
  exact ⟨α,hα.value hx hc⟩

end Waterline


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
