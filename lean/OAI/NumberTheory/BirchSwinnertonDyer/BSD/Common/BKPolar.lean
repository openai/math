module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Boundary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

/-!
# Cup classes of exponentials read off from polar cocycles
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge.Polar

open _root_.CategoryTheory CategoryTheory CRep

variable {p : Nat.Primes} (K : Base p)


def act (g : GalAbs K) : BDR p →+ BDR p where
  toFun x := tateChar K p ℚ_[p] 1 g • K.iota g • x
  map_zero' := by rw [smul_zero, smul_zero]
  map_add' _ _ := by rw [smul_add, smul_add]

lemma act_def (g : GalAbs K) (x) :
    act K g x = tateChar K p ℚ_[p] 1 g • K.iota g • x := by rfl

lemma act_mul (g h : GalAbs K) (x) : act K (g*h) x = act K g (act K h x) := by
  rw [act_def, act_def, act_def, map_mul, map_mul, mul_smul, mul_smul, ← smul_comm (K.iota g)]

lemma act_family (x : BDR p) : BDR.Family (fun g => act K g x) :=
  ((BDR.Family.const x).gal K.iota.continuous).smul (tateChar K p ℚ_[p] 1).continuous

lemma act_plus (g) {x} (h : x ∈ BDR.plus p) : act K g x ∈ BDR.plus p := by
  rw [act_def, ← BDR.mem_fil_zero]
  exact (BDR.fil p 0).smul_of_tower_mem _
    ((BDR.mem_fil_zero _).mpr (BDR.smul_mem_plus _ h))

lemma act_be (g) {x} (h : x ∈ BDR.be p) : act K g x ∈ BDR.be p :=
  (BDR.be p).smul_mem (BDR.smul_mem_be _ h) _

lemma act_scalar (g) (x : ℚ_[p]) :
    act K g (algebraMap _ _ x) = algebraMap ℚ_[p] _ ((tateQ K p 1).ρ g x) := by
  rw [act_def, smul_algebraMap, Algebra.smul_def, tateQ_ρ, map_mul]


def Covers (polar : GalAbs K → BDR p) (x : (tateQ K p 1).H 2) : Prop :=
  ∃ (c : (tateQ K p 1).cochains.X 2) (hc : _)
    (b : GalAbs K → BDR p),
    (tateQ K p 1).cochains.cls 2 c hc = x ∧
    BDR.Family b ∧ (∀ g, b g ∈ BDR.be p) ∧
    (∀ g, b g + polar g ∈ BDR.plus p) ∧
    ∀ g, algebraMap ℚ_[p] (BDR p) (c g) =
      act K (g 0) (b (g 1)) - b (g 0 * g 1) + b (g 0)

variable {K} {f f' : GalAbs K → BDR p} {x y : (tateQ K p 1).H 2}

lemma Covers.move (h : Covers K f x) (a : BDR p)
    (ha : ∀ g, f g - f' g - (act K g a - a) ∈ BDR.plus p) :
    Covers K f' x := by
  obtain ⟨c,hc,b,hx,hb,hbe,hp,h⟩ := h
  obtain ⟨u,hu,hr⟩ := BDR.surj_be a
  refine ⟨c,hc,fun g => b g + (act K g u - u), hx,
    hb.add ((act_family K u).sub (BDR.Family.const u)),
    fun g => (BDR.be p).add_mem (hbe g) ((BDR.be p).sub_mem (act_be _ g hu) hu),
    fun g => ?_, fun g => ?_⟩
  · dsimp only
    convert (BDR.plus p).add_mem ((BDR.plus p).sub_mem (hp g) (ha g))
      ((BDR.plus p).sub_mem (act_plus K g hr) hr) using 1
    rw [map_sub]
    abel
  · dsimp only
    rw [h, map_add, map_sub, act_mul]
    abel

lemma Covers.unique (h : Covers K f x) (h' : Covers K f y) : x = y := by
  obtain ⟨c,hc,b,rfl,hb,hbe,hp,h⟩ := h
  obtain ⟨c',hc',b',rfl,hb',hbe',hp',h'⟩ := h'
  have e g : ∃ u : ℚ_[p], algebraMap _ _ u = b g - b' g :=
    BDR.rational_be ((BDR.be p).sub_mem (hbe g) (hbe' g)) (by
      simpa using (BDR.plus p).sub_mem (hp g) (hp' g))
  choose u hu using e
  have hc : Continuous u := (BDR.Family.padic u).mp
    ((hb.sub hb').congr fun g => (hu g).symm)
  let a : (tateQ K p 1).Cochain 1 := ⟨fun g => u (g 0), hc.comp (continuous_apply 0)⟩
  rw [← sub_eq_zero, ← CochainComplex.cls_sub, CochainComplex.cls_eq_zero_iff' _ 2 1 rfl]
  refine ⟨a,?_⟩
  erw [(tateQ K p 1).cochains_d 1]
  refine ContinuousMap.ext fun g => (CRep.d_one a g).trans ?_
  apply (algebraMap ℚ_[p] (BDR p)).injective
  change algebraMap _ _ ((tateQ K p 1).ρ _ (u (g 1)) - u (g 0 * g 1) + u (g 0)) = algebraMap _ _ (c g - c' g)
  rw [map_add, map_sub, map_sub, h, h', ← act_scalar, hu, hu, hu, map_sub]
  abel

end BSD.Common.Hodge.Polar

namespace BSD.Common.CRep.Pair
open Hodge Hodge.Polar

variable {p : Nat.Primes} (K : Base p) {V W : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    [Module.Finite ℚ_[p] W] [IsModuleTopology ℚ_[p] W]
    (P : Pair V W (tateQ K p 1))

lemma covers_cup (x : DR K V) (z : W.Z1) :
    Covers K (fun g => P.per K x.val (Periods.pure p W (z g)))
      (P.cup (bkExp K V (Tangent.mk K V x)) (H1.mk z)) := by
  obtain ⟨w,e⟩ := H1.mk_surjective (bkExp K V (Tangent.mk K V x))
  rw [← e, cup_mk]
  obtain ⟨b,hb,hf,hr⟩ := (bkExp_mk_eq_iff x w).mp e.symm
  have hbe := (Periods.mem_be K V b).mpr ⟨hb.coeff, hf⟩
  refine ⟨_,_,fun g => P.per K b (Periods.pure p W (z g)),rfl,?_,?_,?_,?_⟩
  · exact BDR.Family.linear
      (((P.per K b).restrictScalars ℚ_[p]).comp (Periods.pure p W))
      z.continuous
  · intro g
    dsimp only
    rw [per_pure_right]
    exact hbe _
  · intro g
    dsimp only
    rw [← LinearMap.add_apply, ← map_add, ← BDR.mem_fil_zero]
    exact P.per_fil K hr (Periods.pure_mem_fil p _)
  · intro g
    dsimp only
    rw [cupZ_apply, act_def, ← per_gal, Periods.gal_pure, z.mul, map_add, map_add]
    rw [sub_eq_iff_eq_add.mp (hb.coboundary (g 0)), map_add, LinearMap.add_apply,
      per_pure_left, Periods.pure_apply]
    abel

end BSD.Common.CRep.Pair

end OAI.NumberTheory.BirchSwinnertonDyer
