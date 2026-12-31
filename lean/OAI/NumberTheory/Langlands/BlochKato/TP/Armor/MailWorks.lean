module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Mail
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Armory
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Gird.Glide

/-!
# Equivariance for P movement
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor


open Studio
open Scale Filter CX Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {S : Stage K} {p : ℕ} [Fact p.Prime]
    {T : Zoom S.E} {D : Finset (Place ℚ)}


open Op
open scoped Kronecker

/-!
Check equivariance for ordinary seam operators by color detection. Do
it even for rectangular intertwiners. Then ink to the fleet-level
roll and specialize to a block matrix. Package with the packet Gambit,
using the very same brush construction in both cases.
-/

section

variable {J J' : Type}
    [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    {ρ : AbsGal ℚ → Matrix J J ℤ_[p]} {ρ' : AbsGal ℚ → Matrix J' J' ℤ_[p]}
    {π : Matrix J' J ℤ_[p]}

private lemma ordinary {R : Type} [Ring R] {F : Fabric R (Paint K)}
    {x y : ℕ} {e : Seam K} {r : Paint K} {m : ℕ}
    (sp : Spark F) (cl : Clips (p^m) F)
    (hne : x ≠ y) (he : Neat e)
    (h : Sound ρ D) (h' : Sound ρ' D)
    (hπ : ∀ g, π * ρ g = ρ' g * π)
    {f : Matrix J J (F.Op F {seam x y e} r)} (tf : Tinted m ρ f)
    {f' : Matrix J' J' (F.Op F {seam x y e} r)} (tf' : Tinted m ρ' f')
    (w : J' → J → F.Op F {seam x y e} 0)
    (cash : ∀ i j, Cash (w i j) (PadicInt.toZModPow m (π i j)))
    (i : J') (j : J) :
    (∑ k, (f' i k).comp (w k j)).pay (zero_add r).le =
    (∑ k, (w i k).comp (f k j)).pay (add_zero r).le := by
  let L := h.banner m ⊔ h'.banner m
  obtain ⟨_,_,_,hs⟩ := he.sash
  apply sp.detect hne hs L
  intro σ
  have hc := hueCover F x y hs.nonneg L σ
  obtain ⟨g,hg⟩ := L.surjective_proj σ
  have a := tf.eval h le_sup_left he hc (F.covers_subset le_rfl) hg
  have b := tf'.eval h' le_sup_right he hc (F.covers_subset le_rfl) hg
  rw [restrict_pay, restrict_pay, restrict_sum, restrict_sum]
  have nn := (tf j j).nn
  refine Cash.unique (x:=((π * ρ g).map (PadicInt.toZModPow m)) i j) ?_ ?_ cl
  · rw [hπ, Matrix.map_mul, Matrix.mul_apply]
    refine Cash.pay (Cash.sum (add_nonneg le_rfl nn) _ (fun k _ => ?_)) _
    rw [restrict_comp _ _ hc hc]
    exact (b i k).comp ((cash k j).restrict hc)
  · rw [Matrix.map_mul, Matrix.mul_apply]
    refine Cash.pay (Cash.sum (add_nonneg nn le_rfl) _ (fun k _ => ?_)) _
    rw [restrict_comp _ _ hc hc]
    exact ((cash i k).restrict hc).comp (a k j)

private lemma pigment {φ : ℤ_[p] →+* PortOp T p I} (ink : ConstantInk φ)
    (x : ℤ_[p]) :
    ∃ w, Etch T Cart.empty draw_zero (φ x) w ∧
      ∀ n i, Cash (w n i) (PadicInt.toZModPow (height p n) x) := by
  choose z hz using fun n => ZMod.intCast_surjective (PadicInt.toZModPow (height p n) x)
  refine ⟨_, ink x z hz, fun n i => ⟨le_rfl, z n, hz n, ?_⟩⟩
  simp [show Op.id _ _ = 1 from rfl]

private lemma braid (h : Gird S ρ D) (h' : Gird S ρ' D) (hπ : ∀ g, π * ρ g = ρ' g * π)
    {φ : ℤ_[p] →+* PortOp T p I} (ink : ConstantInk φ)
    {x y : ℕ} {E : HS I K} {r} (env : Envoy D x y E r) :
    mcompPay ((fly T ρ').move x y E r) (mcut (π.map φ) (Set.empty_subset _)) (zero_add r).le =
    mcompPay (mcut (π.map φ) (Set.empty_subset _)) ((fly T ρ).move x y E r) (add_zero r).le := by
  choose w etch cash using fun i j => pigment ink (π i j)
  have a := edge T ρ x y env.nonneg (draw E) (draw r)
  have b := edge T ρ' x y env.nonneg (draw E) (draw r)
  have c i j := (etch i j).cleave (cart_edge x y env.nonneg (draw E))
    (covers_subset _ (Set.empty_subset _)) (fun _ _ => covers_subset _ (Set.empty_subset _))
  apply Matrix.ext; intro i j
  have lhs := Etch.sum fun k => (b i k).comp (c k j)
  have rhs := Etch.sum fun k => (c i k).comp (a k j)
  refine lhs.pay_eq rhs (zero_add r).le (add_zero r).le ?_
  filter_upwards [h.envoy env (draw E) (draw r), h'.envoy env (draw E) (draw r)]
    with n f f' l _ _
  exact ordinary (h.fort.spark _) (clips_digits S p _ Bool) env.ne (f l).1 h.sound h'.sound
    hπ (f l).2 (f' l).2 _ (fun i j => (cash i j n l).restrict _) i j

end

variable [LocalContactSum]

private lemma mailed (fort : Fort S) (hs : Safe p D)
    {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    {ρ : AbsGal ℚ → Matrix (L×J) (L×J) ℤ_[p]} (sr : Sound ρ D) :
    Mailed (I:=I) D ρ (fly T ρ) := by
  intro J' _ _ ρ' sr'
  have h := gird fort hs sr
  have h' := gird fort hs sr'
  refine ⟨fly T ρ', h'.archive T, h'.glides T, ?_⟩
  intro φ ink π hπ
  have e : ml L (π.map φ) = (1 ⊗ₖ π).map φ := by
    apply Matrix.ext; intro i j
    by_cases t : i.1 = j.1 <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, t]
  rw [e]
  exact fun x y E r env => braid h h' hπ ink env

variable [SecondCountableTopology K] [Stabilizers K] [HasContact K]

theorem armoryPlus (rd : S.Ready) (fort : Fort S) : ArmoryPlus S := by
  intro p _ T I D hs L J _ _ _ _ R W A W' V hm sr st sv cr ct
  have a := packetA2 (I:=I) (T:=T) rd fort hs hm sr st sv cr ct
  refine ⟨_, a, mailed fort hs sr, mailed fort hs sv, ?_⟩
  intro φ ink x
  obtain ⟨_,e,_⟩ := pigment ink x
  exact a.calm e
