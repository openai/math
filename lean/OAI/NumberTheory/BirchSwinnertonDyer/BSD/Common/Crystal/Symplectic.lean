module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DPhi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DTensor

/-!
# Semistability from a crystalline subspace

V symplectic with similitude χ. Suppose U crystalline subspace codimension r,
weights 0-1. Suppose the linear Frobenius on U has no fixed vector and
eigenspace for q⁻¹ of dimension ≥ r.
Then V is semistable of weights 0-1.

Indeed, descent and multiplication by t give at least r Tate vectors in U.
These are orthogonal to U by the fixed vector hypothesis. Thus they span
the orthogonal of U, V/U is trivial, and we can apply the extension lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

open Hodge CategoryTheory Module Function
open scoped BSD.ModuleTop

variable {p : Nat.Primes} (K : Base p)
local notation "Q" => ℚ_[p]
local notation "χ" => chiQp p

structure Symplectic (V : CRep Q (GalAbs K)) where
  b : V ≃ₗ[Q] Module.Dual Q V
  alt (x) : b x x = 0
  sim (g x y) : b (V.ρ g x) (V.ρ g y) = χ (K.iota g) * b x y

namespace Symplectic

variable (U : CRep ℚ_[p] (GalAbs K))

/-- The Tate vectors. -/
def tate : Submodule Q U where
  carrier := {x | ∀ g, U.ρ g x = χ (K.iota g) • x}
  zero_mem' g := by simp
  add_mem' := fun h k g => by rw [map_add,h,k,smul_add]
  smul_mem' := fun a _ h g => by rw [map_smul,h,smul_comm]

local notation "q" => Nat.card (LocalRes K)

attribute [local instance] Hodge.D.padicFinite Hodge.D.crisFinite

/-- Dimension of periods satisfying pφ=1 is given by linear Frobenius. -/
private lemma tate_descent [Module.Finite Q U] :
    finrank K.unr (LinearMap.ker (q • Cris.phiLin K U - 1)) =
      finrank Q (LinearMap.ker (p.val • Cris.phi K U - 1)) := by
  refine Hodge.Frobenius.finrank_fixed K.sigma _ ?_ _ (localDeg_pos Q K)
    K.unr_degree.symm K.sigma_pow_ne_one _ (fun x => ?_)
  · intro a v
    rw [LinearMap.smul_apply, Cris.phi_smul,smul_comm]
    rfl
  · rw [smul_pow,LinearMap.smul_apply,LinearMap.smul_apply,K.card_residue]
    rfl

private lemma t_smul (g : Gp p) : g • BDR.t p = χ g • BDR.t p := by
  simpa using BDR.smul_t_zpow g 1

lemma finrank_tate [Module.Finite Q U] (w : Weights K U 0 1) :
    finrank K.unr (LinearMap.ker (q • Cris.phiLin K U - 1)) ≤ finrank Q (tate K U) := by
  rw [tate_descent]
  let P := LinearMap.ker (p.val • Cris.phi K U - 1)
  have rational (x : P) : ∃ v : tate K U, Periods.pure p U v = BDR.t p • x.val.val := by
    have e : p.val • Cris.phi K U x.val = x.val := sub_eq_zero.mp x.property
    have hx : D.toDR .cris K U x.val ∈ DR.fil K U (-1) := by
      rw [w.1]; trivial
    have h0 : BDR.t p ∈ BDR.fil p 1 := by simpa using BDR.t_zpow_mem_fil p 1
    have h : BDR.t p • x.val.val ∈ Extension.be p U := by
      refine ⟨fun l => (BDR.cris p).mul_mem (BDR.t_mem_cris p) (x.val.property.2 l), ?_⟩
      ext l
      have : p.val • BDR.phi (x.val.val l) = x.val.val l :=
        congrArg (fun y => y.val l) e
      rw [Periods.phi_apply, Periods.smul_apply, smul_eq_mul,
        BDR.phi_mul (BDR.t_mem_st p) (BDR.cris_le_st p (x.val.property.2 l)),
        BDR.phi_t, mul_comm _ (BDR.t p),mul_assoc, ← nsmul_eq_mul, this]
    change x.val.val ∈ Periods.fil p U (-1) at hx
    have hf := Periods.smul_mem_fil h0 hx
    obtain ⟨v,hv⟩ := Extension.rational h hf
    refine ⟨⟨v,fun g => Periods.pure_injective p U ?_⟩,hv⟩
    rw [← Periods.gal_pure,map_smul,hv,Periods.gal_smul,x.val.property.1,
      t_smul,smul_assoc]
  choose f hf using rational
  let g : P →ₗ[Q] tate K U := {
    toFun := f
    map_add' x y := Subtype.ext (Periods.pure_injective p U (by
      rw [Submodule.coe_add,map_add,hf,hf,hf, ← smul_add]
      rfl))
    map_smul' a x := Subtype.ext (Periods.pure_injective p U (by
      rw [RingHom.id_apply,Submodule.coe_smul_of_tower,map_smul,hf,hf,smul_comm a]
      rfl))
  }
  refine LinearMap.finrank_le_finrank_of_injective (f := g) (fun x y e =>
    Subtype.ext (D.ext (smul_right_injective _ (BDR.t_ne_zero p) ?_)))
  change f x = f y at e
  exact (hf x).symm.trans (e ▸ hf y)

private lemma eval_phi (l : Dual Q U) (hl : ∀ g x, l (U.ρ g x) = l x) (y : Cris K U) :
    (Cris.phiLin K U y).val l = y.val l := by
  obtain ⟨a,e⟩ : ∃ a : K.unr, algebraMap _ (BDR p) a = y.val l := by
    refine Kind.fixed_frac (k := .cris) K (Kind.mem_frac (y.property.2 l)) (fun g => ?_)
    have := DFunLike.congr_fun (y.property.1 g) l
    rwa [Periods.gal_apply,show l ∘ₗ U.ρ g = l from LinearMap.ext (hl g)] at this
  have pow (n : ℕ) : ((Cris.phi K U ^ n) y).val l = algebraMap _ (BDR p) ((K.sigma ^ n) a) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact e.symm
    | succ n ih =>
      rw [pow_succ',pow_succ', Module.End.mul_apply,Cris.val_phi,Periods.phi_apply,
        ih,BDR.phi_unr]; rfl
  rw [Cris.phiLin_apply,pow,K.sigma_pow, ← e]; rfl

private lemma invariant (hu : IsCris K U)
    (hp : Surjective (fun x => Cris.phiLin K U x - x))
    (l : Dual Q U) (hl : ∀ g x, l (U.ρ g x) = l x) (x : U) :
    l x = 0 := by
  have h : Periods.pure p U x l = 0 := by
    refine D.span_induction _ (hu.spans x) ?_ ?_
    · intros; simp [*]
    · intro c _ d
      obtain ⟨y,rfl⟩ := hp d
      rw [Periods.smul_apply,D.val_sub,Periods.sub_apply,eval_phi _ _ _ hl,
        sub_self,smul_zero]
  rw [Periods.pure_apply,map_eq_zero] at h
  exact h

/-- Tate twist. -/
abbrev twist [Module.Finite Q U] [IsModuleTopology Q U] : CRep Q (GalAbs K) :=
  CRep.ofModuleTopology (M := U) {
    toFun g := χ (K.iota g) • U.ρ g
    map_one' := by simp
    map_mul' _ _ := by rw [map_mul,map_mul,map_mul,mul_smul,smul_mul_assoc,mul_smul_comm]
  } (fun x => ((continuous_chiQp p).comp K.iota.continuous).smul
      (U.cont.comp (continuous_id.prodMk continuous_const)))

variable [Module.Finite ℚ_[p] U] [IsModuleTopology ℚ_[p] U]

lemma gal_twist (g : GalAbs K) (x : Periods p U) :
    Periods.gal K (twist K U) g x = χ (K.iota g) • Periods.gal K U g x := by
  rw [Periods.gal_def,Periods.gal_def]
  change _ • Periods.map p (χ _ • U.ρ g) x = _
  rw [Periods.map_smul_left,smul_comm]

lemma gal_twist_t (g : GalAbs K) (x : Periods p U) :
    BDR.t p • Periods.gal K (twist K U) g x = Periods.gal K U g (BDR.t p • x) := by
  rw [gal_twist, Periods.gal_smul,t_smul,smul_assoc,smul_comm (BDR.t p)]

private lemma cris_twist (h : IsCris K U) : IsCris K (twist K U) := by
  refine ⟨h.finite, fun v => ?_⟩
  change Periods.pure p U v ∈ _
  refine D.span_induction _ (h.spans v) (fun _ _ => (D.span _ _ _).add_mem)
    (fun c hc x => ?_)
  let y := (BDR.t p)⁻¹ • x.val
  have e : BDR.t p • y = x.val := smul_inv_smul₀ (BDR.t_ne_zero p) _
  have hy : y ∈ Cris.space K (twist K U) := by
    refine ⟨fun g => ?_, fun l => (BDR.cris p).mul_mem (BDR.t_inv_mem_cris p)
      (x.property.2 l)⟩
    apply smul_right_injective _ (BDR.t_ne_zero p)
    simpa only [e,x.property.1] using gal_twist_t K U g y
  rw [← e, ← mul_smul]
  exact D.smul_mem_span _ _ _ hy ((BDR.cris p).mul_mem hc (BDR.t_mem_cris p))

private abbrev W := twist K U.dual

private lemma W_apply (g : GalAbs K) (l : W K U) (x : U) :
    (W K U).ρ g l (U.ρ g x) = χ (K.iota g) * l x := by
  change _ * l (U.ρ (g⁻¹) (U.ρ g x)) = _
  rw [← Module.End.mul_apply, ← map_mul,inv_mul_cancel,map_one]; rfl

private abbrev Z := CRep.ofModuleTopology
  (Representation.trivial Q (GalAbs K) (Dual Q (tate K U))) (fun _ => continuous_const)

private def kmap : W K U ⟶ Z K U :=
  CRep.Hom.ofModuleTopology (tate K U).subtype.dualMap (fun g l => LinearMap.ext fun u => by
    have := W_apply K U g l u
    rw [u.property g, map_smul, smul_eq_mul] at this
    exact mul_left_cancel₀ (chiQp_ne_zero _) this)

variable {K U} {V : CRep ℚ_[p] (GalAbs K)} (s : Symplectic K V)

lemma skew (x y) : s.b x y = -s.b y x := by
  have := s.alt (x+y)
  rw [map_add s.b,LinearMap.add_apply,map_add,map_add,s.alt,s.alt,zero_add,add_zero] at this
  exact eq_neg_of_add_eq_zero_left this

variable (i : U ⟶ V)

private def jmap [IsModuleTopology Q V] : V ⟶ W K U :=
  CRep.Hom.ofModuleTopology (i.hom.dualMap ∘ₗ s.b.toLinearMap) (fun g v => LinearMap.ext fun u => by
    obtain ⟨x,rfl⟩ : ∃ x, U.ρ g x = u :=
      ⟨U.ρ (g⁻¹) u, by rw [← Module.End.mul_apply, ← map_mul,mul_inv_cancel,map_one]; rfl⟩
    rw [W_apply]
    change s.b (V.ρ g v) (i (U.ρ g x)) = _
    rw [i.comm,s.sim]; rfl)

omit [Module.Finite Q U] [IsModuleTopology Q U] in
private lemma orthog (hu : IsCris K U) (hp : Surjective (fun x => Cris.phiLin K U x - x))
    (t : tate K U) (x) : s.b (i t) (i x) = 0 := by
  refine invariant K U hu hp ((s.b (i t)).comp i.hom) ?_ x
  intro g y
  have := s.sim g (i t) (i y)
  rw [← i.comm, ← i.comm,t.property g,map_smul,map_smul,LinearMap.smul_apply,
    smul_eq_mul] at this
  exact mul_left_cancel₀ (chiQp_ne_zero _) this

private lemma exact_of_bound {A B C : Type} [AddCommGroup A] [Module ℚ_[p] A]
    [AddCommGroup B] [Module ℚ_[p] B] [AddCommGroup C] [Module ℚ_[p] C]
    [Module.Finite ℚ_[p] B] {f : A →ₗ[Q] B} {g : B →ₗ[Q] C}
    (hi : Injective f) (hs : Surjective g)
    (bound : finrank Q B ≤ finrank Q A + finrank Q C) (hz : ∀ x, g (f x) = 0)
    (y : B) : g y = 0 ↔ ∃ x, f x = y := by
  change y ∈ LinearMap.ker g ↔ y ∈ LinearMap.range f
  have : LinearMap.range f = LinearMap.ker g :=
    Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x,rfl⟩; exact hz x) (by
      have h := g.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h
      rw [LinearMap.finrank_range_of_inj hi]
      omega)
  rw [this]

variable [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

include s

theorem semistable (hu : IsCris K U) (w : Weights K U 0 1) (hi : Injective i)
    (hφ : ∀ x, Cris.phiLin K U x = x → x = 0)
    (bound : finrank Q V ≤ finrank Q U +
      finrank K.unr (LinearMap.ker (q • Cris.phiLin K U - 1))) :
    IsST K V ∧ Weights K V 0 1 := by
  have b := bound.trans (Nat.add_le_add_left (finrank_tate K U w) _)
  have hp : Surjective (fun x => Cris.phiLin K U x - x) :=
    (LinearMap.injective_iff_surjective (f := Cris.phiLin K U - 1)).mp
      ((injective_iff_map_eq_zero _).mpr (fun x hx => hφ x (sub_eq_zero.mp hx)))
  let j := s.jmap i
  let k := kmap K U
  have sj : Surjective j := (LinearMap.dualMap_surjective_of_injective hi).comp s.b.surjective
  have sk : Surjective k := LinearMap.dualMap_surjective_of_injective (tate K U).subtype_injective
  suffices extn : Extension i j k from ⟨extn.isST,extn.weights w⟩
  refine ⟨sj, sk, ?_, hu, cris_twist K _ (IsAdm.dual_adm hu), ?_, fun _ _ => rfl, ?_⟩
  · refine exact_of_bound (g := k.hom.comp j.hom) hi (sk.comp sj) ?_ ?_
    · change finrank Q V ≤ finrank Q U + finrank Q (Dual Q (tate K U))
      rw [Subspace.dual_finrank_eq]; exact b
    · exact fun x => LinearMap.ext fun t => (s.skew _ _).trans
        (neg_eq_zero.mpr (s.orthog i hu hp t x))
  · refine (LinearMap.injective_iff_surjective (f := Cris.phi K U - 1)).mp
      ((injective_iff_map_eq_zero _).mpr (fun x hx => hφ x ?_))
    have eq : Cris.phi K U x = x := sub_eq_zero.mp hx
    rw [Cris.phiLin_apply]
    induction localDeg Q K with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply,ih,eq]
  · intro g v hv
    obtain ⟨t,rfl⟩ := (exact_of_bound (f := i.hom.comp (tate K U).subtype)
      (hi.comp (tate K U).subtype_injective) sj (by
        change finrank Q V ≤ finrank Q (tate K U) + finrank Q (Dual Q U)
        rw [Subspace.dual_finrank_eq, add_comm]; exact b)
      (fun t => LinearMap.ext (s.orthog i hu hp t)) v).mp hv
    change V.ρ g (i t) = _
    rw [← i.comm,t.property g,map_smul]; rfl

end Symplectic

namespace Symplectic

/-! ## Weight symmetry

We also need the elementary filtered duality calculation on self-paired
representations. With similitude χ, the pairing on periods is normalized
by multiplying by t.
-/

variable {K} {V : CRep ℚ_[p] (GalAbs K)} (s : Symplectic K V)
  [Module.Finite ℚ_[p] V]

private def pair (x : DR K V) : Periods p V →ₗ[BDR p] BDR p :=
  BDR.t p • Periods.extend (x.val.toLinearMap.comp s.b.toLinearMap)

private lemma pair_pure (x : DR K V) (v : V) :
    s.pair x (Periods.pure p V v) = BDR.t p * x.val (s.b v) := by
  rw [pair,LinearMap.smul_apply,Periods.extend_pure]; rfl

private lemma pair_gal (x : DR K V) (g : GalAbs K) (y : Periods p V) :
    s.pair x (Periods.gal K V g y) = K.iota g • s.pair x y := by
  induction y using Periods.induction with
  | add => simp [*,smul_add]
  | term a v =>
    have b : s.b (V.ρ g v) = χ (K.iota g) • ((s.b v).comp (V.ρ (g⁻¹))) := by
      apply LinearMap.ext
      intro u
      have := s.sim g v (V.ρ (g⁻¹) u)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel,map_one] at this
      exact this
    rw [Periods.gal_smul,Periods.gal_pure,map_smul,map_smul,pair_pure,pair_pure,
      b,map_smul, ← (Periods.gal_eq_self_iff ..).mp (x.property.1 g)]
    rw [smul_eq_mul,smul_eq_mul,smul_mul',smul_mul',t_smul,
      smul_mul_assoc (χ _),mul_smul_comm (χ _)]

private def adjoint : DR K V →ₗ[K] Dual K (DR K V) where
  toFun x := K.constant.comp (((s.pair x).restrictScalars K).comp (D.incl .dr K V))
  map_add' x y := LinearMap.ext fun z => by
    have : s.pair (x+y) = s.pair x + s.pair y := Periods.ext_map fun _ => by
      rw [LinearMap.add_apply,pair_pure,pair_pure,pair_pure,D.val_add,Periods.add_apply,mul_add]
    change K.constant (s.pair (x+y) z.val) = _
    rw [this,LinearMap.add_apply,map_add]; rfl
  map_smul' a x := LinearMap.ext fun z => by
    have : s.pair (a • x) = a • s.pair x := Periods.ext_map fun _ => by
      rw [LinearMap.smul_apply,pair_pure,pair_pure,D.val_smul,Periods.smul_apply,mul_smul_comm]
    change K.constant (s.pair (a • x) z.val) = _
    rw [this,LinearMap.smul_apply,map_smul]; rfl

private lemma pair_adj (x y : DR K V) :
    s.pair x y.val = algebraMap _ _ (s.adjoint x y) := by
  obtain ⟨a,e⟩ : ∃ a : K, algebraMap _ (BDR p) a = s.pair x y.val :=
    Kind.fixed_frac (k := .dr) K (Kind.mem_frac trivial)
      (fun g => by rw [← pair_gal,y.property.1])
  change _ = algebraMap _ _ (K.constant (s.pair x y.val))
  rw [← e,Embedded.constant_algebraMap]

private lemma inj (h : IsDR K V) : Injective s.adjoint := by
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => D.ext (Periods.ext (fun l => ?_)))
  obtain ⟨v,rfl⟩ := s.b.surjective l
  have : s.pair x (Periods.pure p V v) = 0 := by
    refine D.span_induction _ (h.spans v) ?_ ?_
    · intros; simp [*]
    · intro c _ y
      rw [map_smul,pair_adj,hx,LinearMap.zero_apply,map_zero,smul_zero]
  rw [pair_pure] at this
  exact (mul_eq_zero.mp this).resolve_left (BDR.t_ne_zero p)

attribute [local instance] Hodge.D.drFinite

private lemma fil (h : IsDR K V) (x : DR K V) :
    x ∈ DR.fil K V 0 ↔ ∀ y ∈ DR.fil K V 0, s.adjoint x y = 0 := by
  constructor
  · intro hx y hy
    apply Embedded.constant_eq_zero
    change s.pair x y.val ∈ _
    refine Periods.fil_induction _ (show y.val ∈ Periods.fil p V 0 from hy) ?_ ?_
    · intros; rw [map_add]; exact add_mem ‹_› ‹_›
    · intro c v hc
      rw [map_smul,pair_pure]
      have ht : BDR.t p ∈ BDR.fil p 1 := by simpa using BDR.t_zpow_mem_fil p 1
      exact BDR.mul_mem_fil hc (BDR.mul_mem_fil ht (hx _))
  · intro e l
    obtain ⟨v,rfl⟩ := s.b.surjective l
    have : s.pair x (Periods.pure p V v) ∈ BDR.fil p 1 := by
      obtain ⟨b,f,hf⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
      rw [← (h.comparison b).sum_repr (Periods.pure p V v),map_sum]
      refine (BDR.fil p 1).sum_mem fun i _ => ?_
      rw [map_smul,IsAdm.comparison_apply,pair_adj]
      by_cases hi : f i ≤ 0
      · rw [e _ ((hf.mem_iff i 0).mpr hi), map_zero, smul_zero]
        exact zero_mem _
      · have hc := BDR.fil_anti p (show 1 ≤ f i by omega) (hf.comparison_pure h v i)
        exact BDR.mul_mem_fil hc ((K.algebraMap_mem_fil_iff _ 0).mpr (Or.inl le_rfl))
    rw [pair_pure] at this
    change x.val (s.b v) ∈ _
    simpa [mul_div_cancel_left₀ _ (BDR.t_ne_zero p)] using
      ((BDR.div_t_mem_fil_iff _ 1 0).mpr this)

include s in
theorem finrank_tangent (h : IsDR K V) :
    2 * finrank K (Tangent K V) = finrank Q V := by
  let F := DR.fil K V 0
  let g := F.subtype.dualMap ∘ₗ s.adjoint
  have surj : Surjective g :=
    (LinearMap.dualMap_surjective_of_injective F.subtype_injective).comp
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp (s.inj h))
  have ker : LinearMap.ker g = F := by
    ext x
    constructor
    · intro hx
      exact (s.fil h x).mpr fun y hy =>
        LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨y,hy⟩
    · intro hx
      exact LinearMap.mem_ker.mpr (LinearMap.ext fun y => (s.fil h x).mp hx y y.property)
  have m := g.finrank_range_add_finrank_ker
  rw [ker,LinearMap.range_eq_top.mpr surj,finrank_top,Subspace.dual_finrank_eq] at m
  have n := (Tangent.mk K V).finrank_range_add_finrank_ker
  rw [show LinearMap.ker _ = F from Submodule.ext (Tangent.mk_eq_zero K),
    LinearMap.range_eq_top.mpr (Tangent.mk_surjective K V),finrank_top] at n
  have := isDR_iff_finrank.mp h
  omega

end Symplectic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
