module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Fundamental
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ST

/-!
# A semistable extension lemma

We work over a local field K, with
  N ⊂ U ⊂ V
where U and W = V/N are crystalline. Suppose N cyclotomic,
Z = V/U trivial, and φ on D(U) does not have eigenvalue 1.
Then V is semistable. (We use map/exactness hypotheses.)

The idea is to lift z ∈ Z to a period of V. First lift to a
φ-fixed crystalline period in W. Choose its representative in V
φ-fixed with Galois-invariant principal part: for this, use de Rham
strictness (to subtract allowable principal parts) and surjectivity
in the fundamental sequence.

Now the remaining Galois defect takes values in N with coefficients
φ-fixed and regular, hence rational. Thus we're down to a cyclotomic
cocycle, which can be split in the semistable ring by Kummer theory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open Hodge CategoryTheory Function

variable {p : Nat.Primes}
local notation "Q" => ℚ_[p]

namespace Extension

section
variable {V : Type} [AddCommGroup V] [Module ℚ_[p] V]

def be (p : Nat.Primes) (V : Type) [AddCommGroup V] [Module ℚ_[p] V] :
    Submodule ℚ_[p] (Periods p V) where
  carrier := {x | (∀ l, x l ∈ BDR.cris p) ∧ Periods.phi p V x = x}
  zero_mem' := ⟨fun _ => (BDR.cris p).zero_mem,map_zero _⟩
  add_mem' := fun ⟨h,e⟩ ⟨k,d⟩ => ⟨fun l => (BDR.cris p).add_mem (h l) (k l),
    by rw [map_add,e,d]⟩
  smul_mem' := fun a _ ⟨h,e⟩ => ⟨fun l => (BDR.cris p).smul_mem (h l) a,by rw [map_smul,e]⟩

private lemma be_map {W : Type} [AddCommGroup W] [Module ℚ_[p] W]
    (f : V →ₗ[Q] W) {x : Periods p V} (hx : x ∈ be p V) :
    Periods.map p f x ∈ be p W :=
  ⟨fun _ => hx.1 _,congrArg (Periods.map p f) hx.2⟩

lemma rational [Module.Finite Q V] {x : Periods p V}
    (hx : x ∈ be p V) (hf : x ∈ Periods.fil p V 0) :
    ∃ v, Periods.pure p V v = x := by
  let b := Module.finBasis Q V
  choose c hc using fun i => BDR.fundamental_inj (hx.1 (b.coord i))
    (DFunLike.congr_fun hx.2 _) ((BDR.mem_fil_zero _).mp (hf _))
  exact ⟨b.equivFun.symm c,Periods.ext_coord b fun i => by
    rw [Periods.pure_apply]
    change algebraMap _ _ (b.equivFun _ i) = _
    rw [LinearEquiv.apply_symm_apply,hc]⟩

private lemma lift [Module.Finite Q V] (x : Periods p V) :
    ∃ y ∈ be p V, y - x ∈ Periods.fil p V 0 := by
  let b := Module.finBasis Q V
  choose c hc he hf using fun i => BDR.fundamental_surj (x (b.coord i))
  let y := ∑ i, c i • Periods.pure p V (b i)
  have v (i) : y (b.coord i) = c i := Periods.coord_sum b c i
  exact ⟨y, ⟨(Periods.coord_mem_iff b (BDR.cris p).toSubmodule _).mp
      (fun i => by rw [v]; exact hc i),
      Periods.ext_coord b (fun i => by rw [Periods.phi_apply,v,he])⟩,
      (Periods.coord_fil_iff b _ _).mp
        (fun i => by rw [Periods.sub_apply,v,BDR.mem_fil_zero]; exact hf i)⟩

end

variable {K : Base p} {U V W Z : CRep ℚ_[p] (GalAbs K)}

private lemma be_gal (g : GalAbs K) {x : Periods p V} (hx : x ∈ be p V) :
    Periods.gal K V g x ∈ be p V :=
  ⟨fun _ => BDR.smul_mem_cris _ (hx.1 _), by
    rw [← Periods.gal_phi _ _ _ _ (fun l => BDR.cris_le_st p (hx.1 l)),hx.2]⟩

private lemma family [Module.Finite Q V] [IsModuleTopology Q V]
    (x : Periods p V) (l) :
    BDR.Family (fun g => Periods.gal K V g x l) := by
  induction x using Periods.induction with
  | add a b h k =>
    exact (h.add k).congr (fun _ => by rw [map_add, Periods.add_apply])
  | term a v =>
    have h : Continuous (fun g => l (V.ρ g v)) :=
      (IsModuleTopology.continuous_of_linearMap l).comp
        (V.cont.comp (continuous_id.prodMk continuous_const))
    refine (((BDR.Family.const a).gal K.iota.continuous).mul
      ((BDR.Family.padic _).mpr h)).congr (fun g => ?_)
    rw [Periods.gal_smul,Periods.gal_pure]; rfl

/-- Correct rational Galois defect in a cyclotomic kernel. -/
private lemma correct [Module.Finite Q V] [IsModuleTopology Q V] (j : V ⟶ W)
    (cyc : ∀ g x, j x = 0 → V.ρ g x = chiQp p (K.iota g) • x)
    (y : Periods p V) (hy : ∀ l, y l ∈ BDR.st p)
    (defect : ∀ g, ∃ v, j v = 0 ∧ Periods.pure p V v = Periods.gal K V g y - y) :
    ∃ x ∈ ST.space K V, Periods.map p j.hom x = Periods.map p j.hom y := by
  let N := LinearMap.ker j.hom
  choose v hv e using defect
  let z (g) := (⟨v g,hv g⟩ : N)
  have hm (g h) : z (g*h) = z g + chiQp p (K.iota g) • z h := by
    apply Subtype.ext
    change v (g*h) = v g + _ • v h
    rw [← cyc g _ (hv h)]
    apply Periods.pure_injective p V
    rw [map_add,e,e, ← Periods.gal_pure, e,Periods.gal_mul,map_sub]
    abel
  have cont (l : N →ₗ[Q] Q) : Continuous (fun g => l (z g)) := by
    obtain ⟨L,rfl⟩ := l.exists_extend
    apply (BDR.Family.padic _).mp
    exact ((family y L).sub (BDR.Family.const (y L))).congr
      (fun g => (DFunLike.congr_fun (e g) L).symm)
  let b := Module.finBasis Q N
  choose a ha ea using fun i => chi_primitive K _ (cont (b.coord i))
    (fun _ _ => by rw [hm,map_add,map_smul]; rfl)
  let u := ∑ i, a i • Periods.pure p V (b i)
  have corr (g) : Periods.gal K V g u - u = Periods.pure p V (v g) := by
    change _ = Periods.pure p V (N.subtype (z g))
    rw [← b.sum_repr (z g)]
    unfold u
    rw [map_sum,map_sum,map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Periods.gal_smul,Periods.gal_pure,cyc g _ (b i).property,map_smul,
      smul_comm _ (chiQp p _), ← smul_assoc, ← sub_smul,ea,
      IsScalarTower.algebraMap_smul,map_smul,map_smul]
    rfl
  refine ⟨y-u,⟨fun g => ?_,fun l => (BDR.st p).sub_mem (hy l) ?_⟩,?_⟩
  · rw [map_sub,sub_eq_sub_iff_sub_eq_sub,corr,e]
  · unfold u
    rw [Periods.sum_apply]
    exact (BDR.st p).sum_mem (fun i _ => (BDR.st p).mul_mem (ha i) ((BDR.st p).algebraMap_mem _))
  · rw [map_sub,sub_eq_self]
    unfold u
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,Periods.map_pure, show j _ = 0 from (b i).property,map_zero,smul_zero]

private lemma preimage {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℚ_[p] A] [Module ℚ_[p] B] [Module ℚ_[p] C]
    {f : A →ₗ[Q] B} {g : B →ₗ[Q] C} (hs : Surjective g)
    (he : ∀ b, g b = 0 → ∃ a, f a = b) (x : Periods p B) (hz : Periods.map p g x = 0) :
    ∃ t : B →ₗ[Q] A, Periods.map p f (Periods.map p t x) = x := by
  obtain ⟨s,h⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let d := LinearMap.id - s ∘ₗ g
  have him (b) : d b ∈ LinearMap.range f := by
    refine he _ ?_
    change g (b - s (g b)) = 0
    rw [map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun h _).symm
  obtain ⟨a,ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let t := a ∘ₗ d.codRestrict _ him
  have e : f ∘ₗ t = d := LinearMap.ext fun b =>
    congrArg Subtype.val (LinearMap.congr_fun ha ((d.codRestrict _ him) b))
  refine ⟨t,?_⟩
  have m : d + s ∘ₗ g = LinearMap.id := sub_add_cancel ..
  have := Periods.map_add_left p d (s ∘ₗ g) x
  rw [m,Periods.map_id,Periods.map_comp,hz,map_zero,add_zero, ← e] at this
  exact this.symm

private lemma captured {k : Kind} (hu : IsAdm k K U) (hw : IsAdm k K W)
    (f : U ⟶ W) (g : W ⟶ Z) (hs : Surjective g)
    (he : ∀ b, g b = 0 → ∃ a, f a = b)
    (x : Hodge.D k K W) (hz : D.map k K g x = 0) :
    ∃ y, D.map k K f y = x := by
  obtain ⟨t,ht⟩ := preimage hs he x.val (congrArg D.val hz)
  exact ⟨hu.capture (Periods.map p t x.val),by
    rw [← hu.capture_map hw, ht, IsAdm.capture_val]⟩

end Extension

variable {K : Base p} {U V W Z : CRep ℚ_[p] (GalAbs K)}

structure Extension (i : U ⟶ V) (j : V ⟶ W) (k : W ⟶ Z) : Prop where
  sj : Surjective j
  sk : Surjective k
  exact (v) : k (j v) = 0 ↔ ∃ u, i u = v
  u : IsCris K U
  w : IsCris K W
  phi : Surjective (fun x => Cris.phi K U x - x)
  tr (g z) : Z.ρ g z = z
  cyc (g v) : j v = 0 → V.ρ g v = chiQp p (K.iota g) • v

namespace Extension

variable {i : U ⟶ V} {j : V ⟶ W} {k : W ⟶ Z} (s : Extension i j k)
include s

private lemma ex (w) (h : k w = 0) : ∃ u, (i ≫ j) u = w := by
  obtain ⟨v,rfl⟩ := s.sj w
  obtain ⟨u,rfl⟩ := (s.exact v).mp h
  exact ⟨u,rfl⟩

private lemma liftW (z : Z) :
    ∃ x : Cris K W, Cris.phi K W x = x ∧
      Periods.map p k.hom x.val = Periods.pure p Z z := by
  let z' : Cris K Z := ⟨Periods.pure p Z z,
    fun g => by rw [Periods.gal_pure,s.tr],
    fun _ => (BDR.cris p).algebraMap_mem _⟩
  have hz : Cris.phi K Z z' = z' := D.ext (Periods.ext fun _ => BDR.phi_padic _)
  obtain ⟨x,hx⟩ := s.w.surjective_map s.sk z'
  obtain ⟨u,hu⟩ := captured s.u s.w (i ≫ j) k s.sk s.ex
    (Cris.phi K W x - x) (by rw [map_sub]; change Cris.phi K Z (D.map _ _ _ _) - _ = _
                             rw [hx,hz,sub_self])
  obtain ⟨v,rfl⟩ := s.phi u
  refine ⟨x - Cris.map K (i ≫ j) v,?_,?_⟩
  · rw [map_sub,Cris.phi_map, sub_eq_sub_iff_sub_eq_sub, ← hu, map_sub]
  · suffices D.map .cris K k (x - D.map .cris K (i ≫ j) v) = z' from congrArg D.val this
    have zero : (i ≫ j) ≫ k = 0 := by
      ext v; exact (s.exact _).mpr ⟨v,rfl⟩
    rw [map_sub,hx, ← LinearMap.comp_apply, ← D.map_comp,zero,D.map_zero,
      LinearMap.zero_apply, sub_zero]

private lemma principal (x : DR K W) (hx : DR.map K k x ∈ DR.fil K Z 0) :
    ∃ d : DR K V, x.val - Periods.map p j.hom d.val ∈ Periods.fil p W 0 := by
  obtain ⟨w,hw,e⟩ := IsDR.lift_fil s.w.isDR s.sk hx
  obtain ⟨u,hu⟩ := captured s.u.isDR s.w.isDR (i ≫ j) k s.sk s.ex (x - w)
    (by rw [map_sub]; exact sub_eq_zero.mpr e.symm)
  refine ⟨DR.map K i u,?_⟩
  change x.val - (D.map .dr K (i ≫ j) u).val ∈ _
  rw [hu,D.val_sub,sub_sub_cancel]
  exact hw

variable [Module.Finite ℚ_[p] V]

private lemma matchPole (x : Periods p W) (hx : x ∈ be p W) (d : Periods p V)
    (hd : x - Periods.map p j.hom d ∈ Periods.fil p W 0) :
    ∃ y ∈ be p V, Periods.map p j.hom y = x ∧ y - d ∈ Periods.fil p V 0 := by
  obtain ⟨y,hy,h⟩ := lift d
  obtain ⟨t,ht⟩ := j.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s.sj)
  let e := x - Periods.map p j.hom y
  have ef : e ∈ Periods.fil p W 0 := by
    have hm := (Periods.fil p W 0).sub_mem hd (Periods.map_mem_fil j.hom h)
    rw [map_sub,sub_sub_sub_cancel_right] at hm
    exact hm
  refine ⟨Periods.map p t e + y,(be p V).add_mem
    (be_map _ ((be p W).sub_mem hx (be_map _ hy))) hy,?_,?_⟩
  · rw [map_add, ← Periods.map_comp,ht,Periods.map_id]; exact sub_add_cancel ..
  · rw [add_sub_assoc]
    exact (Periods.fil p V 0).add_mem (Periods.map_mem_fil t ef) h

variable [IsModuleTopology ℚ_[p] V]

private lemma liftZ (z : Z) :
    ∃ v ∈ ST.space K V, Periods.map p (j ≫ k).hom v = Periods.pure p Z z := by
  obtain ⟨x,xf,e⟩ := s.liftW z
  have reg : Periods.map p k.hom x.val ∈ Periods.fil p Z 0 :=
    e.symm ▸ Periods.pure_mem_fil p z
  obtain ⟨d,hd⟩ := s.principal (D.toDR .cris K W x) reg
  obtain ⟨y,hy,eq,h⟩ := s.matchPole x.val ⟨x.property.2,congrArg D.val xf⟩ d.val hd
  obtain ⟨v,hv,hvy⟩ := correct j s.cyc y (fun l => BDR.cris_le_st p (hy.1 l))
    (fun g => by
      have hf : Periods.gal K V g y - y ∈ Periods.fil p V 0 := by
        rw [← sub_sub_sub_cancel_right _ _ d.val]
        refine (Periods.fil p V 0).sub_mem ?_ h
        rw [← d.property.1 g, ← map_sub]
        exact fun _ => BDR.smul_mem_fil _ (h _)
      obtain ⟨u,hu⟩ := rational ((be p V).sub_mem (be_gal g hy) hy) hf
      refine ⟨u,Periods.pure_injective p W ?_,hu⟩
      rw [map_zero, ← Periods.map_pure,hu,map_sub, ← Periods.gal_map _ _ _ _ _ (j.comm _),
        eq,x.property.1,sub_self])
  refine ⟨v,hv,?_⟩
  change Periods.map p k.hom (Periods.map p j.hom v) = _
  rw [hvy,eq,e]

theorem isST : IsST K V := by
  refine ⟨inferInstance, fun v => ?_⟩
  obtain ⟨x,hx,h⟩ := s.liftZ ((j ≫ k) v)
  let y := Periods.pure p V v - x
  obtain ⟨t,e⟩ := preimage (g := (j ≫ k).hom) (s.sk.comp s.sj)
    (fun b => (s.exact b).mp) y (by
      dsimp only [y];rw [map_sub,h,Periods.map_pure,sub_self])
  have hm : Periods.map p t y ∈ D.span .st K U :=
    (s.u.isST.mem_span_iff _).mpr fun l => (BDR.st p).sub_mem
      ((BDR.st p).algebraMap_mem _) (hx.2 _)
  rw [← sub_add_cancel (Periods.pure p V v) x]
  exact (D.span _ _ _).add_mem (show y ∈ _ from e ▸ D.map_span i hm)
    (one_smul (BDR p) x ▸ D.smul_mem_span _ _ _ hx (show (1 : BDR p) ∈ _ from one_mem _))

theorem weights (hu : Weights K U 0 1) : Weights K V 0 1 := by
  have := s.u.finite
  refine (of_block (fun v => ?_)).2
  let f := j ≫ k
  let z : DR K Z := ⟨Periods.pure p Z (f v), fun g => by rw [Periods.gal_pure,s.tr],
    fun _ => trivial⟩
  have sf : Surjective f := s.sk.comp s.sj
  have hz : z ∈ DR.fil K Z 0 := Periods.pure_mem_fil p _
  obtain ⟨x,hx,h⟩ := IsDR.lift_fil s.isST.isDR sf hz
  let y := Periods.pure p V v - x.val
  have hy : y ∈ Periods.fil p V 0 :=
    (Periods.fil p V 0).sub_mem (Periods.pure_mem_fil p _) hx
  obtain ⟨t,e⟩ := preimage sf (fun b => (s.exact b).mp) y
    (by dsimp only [y]; rw [map_sub]; exact sub_eq_zero.mpr (congrArg D.val h.symm))
  have hm : Periods.map p t y ∈ DR.block K U 0 1 :=
    D.gen_of_pure (hu.pure_mem s.u.isDR) (fun _ _ hc => BDR.mul_mem_fil (hy _) hc)
  rw [← sub_add_cancel (Periods.pure p V v) x.val]
  refine (DR.block _ _ _ _).add_mem ?_ ?_
  · change y ∈ _
    rw [← e]
    exact D.map_gen i (fun _ => DR.map_mem_fil K i) hm
  · rw [← one_smul (BDR p) x.val]
    exact DR.mem_block ((BDR.mem_fil_zero _).mpr (one_mem _))
      (Periods.fil_anti p V (by decide) hx)

end Extension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
