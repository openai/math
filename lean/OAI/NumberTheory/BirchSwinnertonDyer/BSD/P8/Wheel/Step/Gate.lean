module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Sundermark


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

namespace Step


open CRep

/-- Difference endomorphism (= (sa)^m − 1 by `i_d`). -/
def diffA : End L.A.toGS := L.i ≫ L.d

local notation "D_" => Slice.lev L.degree
local notation "P_" => Slice.pri p

lemma tr_Δ_gal (y : V.X.galPts) :
    L.tr.onGalPts (L.Δ.onGalPts y) = L.degree • y :=
  congrArg (fun f : V.X.Hom V.X => f.onGalPts y) L.Δ_tr

lemma exists_jaw (c : Stage W p) (y : (D_).rep V.X.galPts) :
    ∃ a : (P_).rep L.A.galPts, L.i.onGalPts a.val = L.Δ.onGalPts y.val := by
  obtain ⟨a,ha⟩ := (L.tr_exact.pri_SES p).exact
    ((P_).repMap L.Δ.onGalPts (Slice.raise _ (c.lev L) y))
    |>.mp (Subtype.ext ((L.tr_Δ_gal y.val).trans y.property))
  exact ⟨a,Subtype.ext_iff.mp ha⟩

/-- Lift Y[d] to primary coefficients on A. -/
def jaw (c : Stage W p) : (D_).rep V.X.galPts ⟶ (P_).rep L.A.galPts where
  hom := (AddMonoidHom.mk' (fun y => (L.exists_jaw c y).choose) (by
    intro x y
    apply Subtype.ext
    apply L.tr_exact.boundarySES.injective
    change _ = L.i.onGalPts (_ + _)
    rw [map_add,(L.exists_jaw c _).choose_spec,
      (L.exists_jaw c _).choose_spec,(L.exists_jaw c _).choose_spec]
    exact map_add ..)).toIntLinearMap
  cont := continuous_of_discreteTopology
  comm σ y := by
    apply Subtype.ext
    apply L.tr_exact.boundarySES.injective
    refine ((L.exists_jaw c _).choose_spec).trans ?_
    change L.Δ.onGalPts (V.X.galPts.ρ σ y.val) =
      L.i.onGalPts (L.A.galPts.ρ σ (L.exists_jaw c y).choose.val)
    rw [L.Δ.onGalPts.comm,L.i.onGalPts.comm,(L.exists_jaw c _).choose_spec]

lemma jaw_eq (c : Stage W p) (y : (D_).rep V.X.galPts) :
    L.i.onGalPts (L.jaw c y).val = L.Δ.onGalPts y.val :=
  (L.exists_jaw c y).choose_spec

lemma jaw_ker (c : Stage W p) (a : L.A.galPts) :
    L.diffA.onGalPts a = 0 ↔ ∃ y, (L.jaw c y).val = a := by
  change L.d.onGalPts (L.i.onGalPts a) = 0 ↔ _
  rw [L.d_exact.boundarySES.exact]
  constructor
  · rintro ⟨y,hy⟩
    have hk : L.degree • y = 0 := by
      rw [← L.tr_Δ_gal,hy,L.tr_exact.boundarySES.exact.apply_apply_eq_zero]
    exact ⟨⟨y,hk⟩,L.tr_exact.boundarySES.injective ((L.jaw_eq c _).trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(L.jaw_eq c y).symm⟩

lemma jaw_ses (c : Stage W p) :
    LeftStrictSES (L.jaw c) ((P_).repMap L.diffA.onGalPts) := by
  have inj : Injective (L.jaw c) := by
    intro x y h
    apply Subtype.ext
    apply L.d_exact.boundarySES.injective
    rw [← L.jaw_eq c,← L.jaw_eq c,h]
  refine ⟨inj,(Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (L.jaw c).cont inj
    (fun _ _ => isOpen_discrete _)).isEmbedding.isInducing,?_,?_⟩
  · intro a
    rw [Subtype.ext_iff]
    change L.diffA.onGalPts a.val = 0 ↔ ∃ y, L.jaw c y = a
    simp_rw [L.jaw_ker c,Subtype.ext_iff]
  · intro a
    obtain ⟨x,hx⟩ := (L.d_exact.pri_SES p).surjective a
    obtain ⟨y,hy⟩ := (V.X.priSES _ (c.lev L)).surjective ((P_).repMap L.tr.onGalPts x)
    obtain ⟨b,hb⟩ := (L.tr_exact.pri_SES p).exact (x - (P_).repMap L.Δ.onGalPts y) |>.mp (by
      rw [map_sub,sub_eq_zero,← hy]
      exact Subtype.ext (L.tr_Δ_gal y.val).symm)
    refine ⟨b,?_⟩
    change (P_).repMap L.d.onGalPts ((P_).repMap L.i.onGalPts b) = _
    rw [hb,map_sub,hx,(L.d_exact.pri_SES p).exact.apply_apply_eq_zero,sub_zero]

/-- π-Selmer, in diagonal coordinates. -/
def gate (c : Stage W p) : AddSubgroup (V.X.S1 D_) :=
  (L.A.selSlice P_).comap (L.jaw c).H1.toAddMonoidHom

lemma mem_gate (c : Stage W p) (x) :
    x ∈ L.gate c ↔ L.A.coast P_ ((L.jaw c).H1 x) ∈ L.A.sha := Iff.rfl

/-- Inclusion of π-Selmer in primary Selmer. -/
def admitGate (c : Stage W p) : L.gate c →+ L.SA p :=
  ((L.jaw c).H1.toAddMonoidHom.comp (L.gate c).subtype).codRestrict (L.A.selSlice P_)
    fun x => x.property

variable {L}

/-- Kernel of the uniformizing difference (for a prime-degree step). -/
abbrev fixedA (L : Step W V) (p : Nat.Primes) := Smolder.K (L.ρ p ^ m - 1)

lemma mem_fixedA (x : L.SA p) :
    x ∈ L.fixedA p ↔ (L.ρ p ^ m) x = x := by
  rw [fixedA,Smolder.inK,Smolder.diff,sub_eq_zero]

variable (L)

lemma gate_range (c : Stage W p) (x : L.SA p) :
    x ∈ L.fixedA p ↔ ∃ y, L.admitGate c y = x := by
  rw [mem_fixedA,← sub_eq_zero,← L.diff_inA]
  have e : L.diffS p (L.inA p x) = L.diffA.onSel P_ x := by
    rw [diffA,onSel_comp]; rfl
  rw [e,Subtype.ext_iff]
  change ((P_).repMap L.diffA.onGalPts).H1 x.val = 0 ↔ _
  rw [(L.jaw_ses c).H1_exact]
  constructor
  · rintro ⟨y,hy⟩
    have : (L.jaw c).H1 y ∈ L.A.selSlice P_ := by rw [hy]; exact x.property
    exact ⟨⟨y,this⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩

/-- π-Selmer is exactly the invariants. -/
def gateEquiv (c : Stage W p) : L.gate c ≃+ L.fixedA p :=
  AddEquiv.ofBijective ((L.admitGate c).codRestrict _
    (fun y => (L.gate_range c _).mpr ⟨y,rfl⟩)) (by
      constructor
      · intro y z h
        exact Subtype.ext ((L.jaw_ses c).H1_injective (L.A.pri_invariants (c.noP_A L))
          (Subtype.ext_iff.mp (Subtype.ext_iff.mp h)))
      · rintro ⟨x,hx⟩
        obtain ⟨y,rfl⟩ := (L.gate_range c x).mp hx
        exact ⟨y,rfl⟩)

/-- π-Selmer gives level-d Selmer classes upstairs. -/
lemma gate_strand (c : Stage W p) (x : L.gate c) :
    L.Δ.s1 D_ x.val ∈ W.X.selSlice D_ := by
  rw [sel_coast,coast_s1]
  have e : (D_).incl _ ≫ L.Δ.onGalPts =
      L.jaw c ≫ (P_).incl _ ≫ L.i.onGalPts := by
    ext y
    exact (L.jaw_eq c y).symm
  change L.Δ.onGalPts.H1 (((D_).incl _).H1 x.val) ∈ _
  rw [← LinearMap.comp_apply,← Hom.H1_comp,e,Hom.H1_comp,Hom.H1_comp]
  exact L.i.maps_sha x.property

lemma gate_boundary (c : Stage W p) (y : V.X.pts ℚ) :
    L.A.coast P_ ((L.jaw c).H1 (V.X.selKummer L.degree y).val) = L.tau y := by
  obtain ⟨z,hz⟩ := H1.mk_surjective (V.X.selKummer L.degree y).val
  obtain ⟨t,ht,ht'⟩ := (V.X.selKummer_eq_mk_iff L.degree y z).mp hz.symm
  symm
  change L.tr_exact.boundary y = ((P_).incl _).H1 _
  rw [← hz, Hom.H1_mk, Hom.H1_mk, L.tr_exact.boundary_eq_mk_iff]
  refine ⟨L.Δ.onGalPts t,(L.tr_Δ_gal t).trans ht,fun σ => ?_⟩
  have r : (z σ).val = _ := DFunLike.congr_fun ht' σ
  change _ = V.X.galPts.ρ σ t - t at r
  refine (L.jaw_eq c (z σ)).trans ?_
  rw [r,map_sub,L.Δ.onGalPts.comm]

lemma gate_kummer (c : Stage W p) (y : V.X.pts ℚ) :
    (V.X.selKummer L.degree y).val ∈ L.gate c ↔ L.IsLocal y := by
  rw [mem_gate, gate_boundary,tau_mem_sha]

end Step
end BSD.P8.Wheel

end OAI.NumberTheory.BirchSwinnertonDyer
