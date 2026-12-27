module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Delay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OrbitReduce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.OrdinaryRed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree
import Mathlib.FieldTheory.Finite.GaloisField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Residue.ResidueExtend


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker Common.Hodge
open scoped NNReal
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open FiniteField

section

variable [Algebra (ZMod p) (k0 p)] (K : IntermediateField (ZMod p) (k0 p)) [Finite K]

private def alg (σ : k0 p ≃+* k0 p) : Gal(k0 p/ZMod p) where
  __ := σ
  commutes' a := DFunLike.congr_fun (Subsingleton.elim
    (σ.toRingHom.comp (algebraMap (ZMod p) _)) (algebraMap _ _)) a

private lemma closed (σ : k0 p ≃+* k0 p) {a} (h : a ∈ K) : σ a ∈ K := by
  have e := (alg σ).restrictNormal_commutes K ⟨a,h⟩
  change (alg σ) ((algebraMap K _) ⟨a,h⟩) ∈ K
  rw [← e]
  exact ((alg σ).restrictNormal K _).property

private lemma fr_center (σ : k0 p ≃+* k0 p) :
    ∃ i : ℤ, 2*i.natAbs ≤ Module.finrank (ZMod p) K ∧
      ∀ a ∈ K, σ a = (fr p ^ i) a := by
  let f := frobeniusAlgEquivOfAlgebraic (ZMod p) K
  let d := Module.finrank (ZMod p) K
  obtain ⟨n,hn⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) K).2
    ((alg σ).restrictNormal K)
  change f ^ n.val = _ at hn
  have fd : f ^ d = 1 :=
    (show orderOf f = d from orderOf_frobeniusAlgEquivOfAlgebraic ..) ▸ pow_orderOf_eq_one f
  obtain ⟨i,hi,e⟩ : ∃ i : ℤ, 2*i.natAbs ≤ d ∧ f ^ i = f ^ n.val := by
    by_cases h : 2*n.val ≤ d
    · exact ⟨_, by simpa, zpow_natCast ..⟩
    · exact ⟨n.val - (d : ℤ),by omega,by rw [zpow_sub]; simp [fd]⟩
  refine ⟨i,hi,fun a ha => ?_⟩
  change (alg σ) ((algebraMap K _) ⟨a,ha⟩) = _
  rw [← AlgEquiv.restrictNormal_commutes,← hn,← e]
  have j := ringAut_intertwine f.toRingEquiv (fr p) (algebraMap K _) (fun x => by
    change algebraMap K (k0 p) (x ^ Fintype.card (ZMod p)) = (algebraMap K (k0 p) x)^p.val
    rw [map_pow,ZMod.card]) i ⟨a,ha⟩
  let r : Gal(K/ZMod p) →* (K ≃+* K) :=
    ⟨⟨AlgEquiv.toRingEquiv,rfl⟩,fun _ _ => rfl⟩
  have h : f.toRingEquiv ^ i = (f ^ i).toRingEquiv := (map_zpow r f i).symm
  rw [h] at j
  exact j

private lemma large (s : Finset (k0 p)) (n : ℕ) :
    ∃ K : IntermediateField (ZMod p) (k0 p),
      Finite K ∧ (∀ a ∈ s, a ∈ K) ∧ n ≤ Nat.card K := by
  let j : Fin n ↪ k0 p :=
    (Function.Embedding.mk Fin.val Fin.val_injective).trans (Infinite.natEmbedding _)
  let u := (s : Set (k0 p)) ∪ Set.range j
  have : Finite u := ((s.finite_toSet).union (Set.finite_range j)).to_subtype
  let L := IntermediateField.adjoin (ZMod p) u
  have : FiniteDimensional (ZMod p) L :=
    IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have : Finite L := Module.finite_of_finite (ZMod p)
  have le : u ⊆ (L : Set (k0 p)) := IntermediateField.subset_adjoin ..
  refine ⟨L,this,fun _ h => le (.inl h),?_⟩
  simpa using Nat.card_le_card_of_injective
    (fun x => (⟨j x,le (.inr (Set.mem_range_self x))⟩ : L))
    (fun _ _ h => j.injective (congrArg Subtype.val h))

private lemma embed (B : ℝ) (i : ℤ)
    (hi : 2*i.natAbs ≤ Module.finrank (ZMod p) K)
    (h : (128 * toll B * p.val)^2 ≤ Nat.card K) :
    Nonempty (Fin (count p B i) ↪ K) := by
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at h
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin,count,pow_succ',← mul_assoc]
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by omega)
  rw [mul_pow,← pow_mul,mul_comm _ 2,pow_two (Fintype.card K)]
  apply Nat.mul_le_mul h
  rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
  exact Nat.pow_le_pow_right p.prop.pos hi

end

private def τ (g : Gp p) (i : ℤ) : Gp p := localFrob ℚ_[p]^i * g⁻¹

private lemma enlarge (T : Finset (k0 p × k0 p)) (B : ℝ)
    (σ : k0 p ≃+* k0 p) (h : ∀ a b, (a,b) ∈ T → σ a = b) :
    ∃ U : Finset (k0 p × k0 p), (∀ a b, (a,b) ∈ U → σ a = b) ∧
      ∀ g : Gp p, ∃ i : ℤ, Align U B i g ∧ (∀ z ∈ T, τ g i • z.1 = z.2) := by
  classical
  let := ZMod.algebra (k0 p) p
  obtain ⟨K,_,hx,size⟩ := large (T.image Prod.fst) ((128 * toll B * p.val)^2)
  let := Fintype.ofFinite K
  refine ⟨Finset.univ.image (fun a : K => (a.val,σ a.val)), ?_,?_⟩
  · intro a b h
    obtain ⟨_,_,e⟩ := Finset.mem_image.mp h
    cases e; rfl
  intro g
  let e (g : Gp p) := MulSemiringAction.toRingEquiv _ (k0 p) g
  obtain ⟨i,hi,hg⟩ := fr_center K ((e g).trans σ)
  change ∀ a ∈ K, σ (g • a) = (fr p ^ i) a at hg
  obtain ⟨r⟩ := embed K B i hi size
  refine ⟨i,⟨r.trans (Function.Embedding.subtype _),?_⟩,?_⟩
  · intro u j
    have m := closed K (fr p ^ (j-i)) (r u).property
    refine Finset.mem_image.mpr ⟨⟨_,closed K (e g) m⟩,Finset.mem_univ _,Prod.ext ?_ ?_⟩
    · exact ringAut_intertwine (fr p) (fr p) (e g)
        (fun _ => map_pow (e g) _ _) (j-i) (r u).val
    · show σ (g • _) = (fr p ^ j) (r u).val
      rw [hg _ m, ← RingAut.mul_apply, ← zpow_add,add_sub_cancel]
  · rintro ⟨a,b⟩ ht
    change τ g i • a = b
    rw [τ,mul_smul,k0.smul_eq _ i (by rw [map_zpow,localDegreeMap_frob]), ← h a b ht]
    have he := hg _ (closed K (e g⁻¹) (hx a (Finset.mem_image_of_mem _ ht)))
    change σ (g • g⁻¹ • a) = _ at he
    rw [smul_inv_smul] at he
    exact he.symm

private lemma related {wx wy : PhasePlace p} {x : GQ} (h : x • wy.val = wx.val) :
    ∃ g : Gp p, x = wx.transport * (ratPlace p).loc g * wy.transport⁻¹ := by
  have h0 : x • wy = wx := Subtype.ext h
  have eq : (wx.transport⁻¹ * (x * wy.transport)) • PlaceOver.origin (.finite p) =
      PlaceOver.origin (.finite p) := by
    rw [mul_smul,mul_smul,Phase.transport_smul_origin,h0]
    exact (inv_smul_eq_iff.mpr (Phase.transport_smul_origin wx).symm)
  obtain ⟨g,hg⟩ := PlaceOver.smul_origin_eq_iff.mp eq
  refine ⟨g, ?_⟩
  change (ratPlace p).loc g = _ at hg
  rw [hg]
  group

private lemma phase {wx wy : PhasePlace p} {z : TimeAxis} {tx ty : ℝ}
    {g : Gp p} {i : ℤ}
    (hz : z.g = wx.transport * (ratPlace p).loc g * wy.transport⁻¹)
    (hd : tx + i * Phase.period p = z.t + ty) :
    Phase.of p ⟨tx,wx.transport * (ratPlace p).loc (τ g i)⁻¹⟩ =
      z • Phase.of p ⟨ty,wy.transport⟩ := by
  rw [Phase.smul_of,Phase.of_eq]
  refine ⟨WeilGroup.frob p ^ i,TimeType.ext ?_ ?_⟩
  · simpa using hd.symm
  · simp [hz,τ]
    group

variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Finite I] [LinearOrder I]
  [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A}
  [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {c : ℝ} (S : Sounder X Q c)
  {x y : I} (xy : Twins x y) {E : Cut Seam}

local notation "Op" => TowerEnd X (pairAxes p x y)
local notation "wire" => S.wire p xy.ne
variable {L H : WindowActions p (TowerEnd X (pairAxes p x y))}

private lemma orbit (f : Fused S xy L H) (hE : E.val.Compact) (s d) :
    (L.map (wire hE s d)).Orbit (H.map (wire hE s d)) (tsupport E.val) := by
  let := ZMod.algebra (k0 p) p
  obtain ⟨B,hb⟩ := exists_bounded hE
  intro t ht
  have nil : IsNilpotent (p : Op) := ⟨1,by rw [pow_one,f.kill]⟩
  have nil := nil.map (wire hE s d)
  rw [map_natCast] at nil
  obtain ⟨σ,hσ,h⟩ := Residue.exists_extend_nilpotent
    (f.joint.map (wire hE s d)).residue_comm nil t.tests _ ht
  obtain ⟨U,hU,j⟩ := enlarge t.tests B σ hσ
  let k : Pack S xy L H s B U :=
    ⟨E,hb,d,{t with tests := U},rfl,by rw [OrbitTest.map_eval]; exact h U hU⟩
  obtain ⟨z,hz,x,hx,y,hy,u,hu,v,hv,st⟩ := k.locate f
  obtain ⟨g,hg⟩ := related (st.place f)
  obtain ⟨i,hi,r⟩ := j g
  exact ⟨x,hx,y,hy,u,hu,v,hv,τ g i,r,z,hz,phase hg (st.delay f hg hi hb.pos)⟩

end BSD.P3.Adj

namespace BSD.P2.Realization

open P3 SharedCat QSlot TowerEnd

variable (R : Realization) [R.World]
variable {I : Type} [Finite I] [LinearOrder I] {i j : I}
variable (p : Nat.Primes) (n : ℕ) (B : AxBlock ℝ I)

/-- Simultaneous finite-coefficient observations hitting an edge. -/
public theorem orbit_proof (ij : Twins i j) {E : Cut Seam} (he : E.val.Compact)
    (ps : List (Cut (Twist I Pole Seam)))
    (h : Killed (QSlot ((R.framem (p.val ^ n)).mat B) ps) (seamCut i j E))
    (lx : Live ((R.framem (p.val ^ n)).mat B) [window p i 1] ps)
    (ly : Live ((R.framem (p.val ^ n)).mat B) [window p j 1] ps) :
    ((R.windowActs p n B i).map (slot ps lx)).Orbit
      ((R.windowActs p n B j).map (slot ps ly)) (tsupport E.val) := by
  refine R.orbit_reduce p B ij he (Adj.orbit _ ij ?_ he) n
    (fun le _ => R.window_red p le B) ps h lx ly
  have left := R.broadcast p 1 B i rfl
  have right := R.broadcast p 1 B j rfl
  refine Adj.fused _ ij left.laws right.laws (R.windowStamp ..) (R.windowStamp ..)
    (R.window_comm p 1 B ij.ne) fun o =>
      ⟨Adj.inkPair _ _ _ ?_ ?_ ?_ left.marker right.marker⟩
  · intro; rfl
  · intro; rfl
  · exact fun _ _ _ _ => R.fan_commute _ _ _ rfl rfl ij.ne

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
