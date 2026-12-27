module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Profinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cartier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Map
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree

/-!
The `h¹−h⁰` invariant in case the coefficients and roots of unity are
split by an extension of degree prime to p. Inflation-restriction by
averaging; Cartier dual turns this into an equivariant Hom calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler

open Function _root_.CategoryTheory CategoryTheory Topology CRep GAb

def lc (A : Type) := Real.log (Nat.card A)

variable {G H Q : Type} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group Q]
  {p : ℕ}

structure Extension (q : G →* Q) (i : H →ₜ* G) : Prop where
  surj : Surjective q
  openEmb : IsOpenEmbedding i
  range : i.range = q.ker

namespace Extension

variable {q : G →* Q} {i : H →ₜ* G} (e : Extension q i)
include e

lemma qi (a) : q (i a) = 1 :=
  show i a ∈ q.ker from e.range ▸ (show i a ∈ i.range from ⟨a,rfl⟩)

lemma exists_conj (g a) : ∃ b, g * i a = i b * g := by
  have : g * i a * g⁻¹ ∈ i.range := by
    rw [e.range,MonoidHom.mem_ker,map_mul,map_mul,e.qi,map_inv,mul_one,mul_inv_cancel]
  obtain ⟨b,hb⟩ := this
  exact ⟨b, (mul_inv_eq_iff_eq_mul).mp hb.symm⟩

omit e in
def Cov {M : CRep ℤ G} (b : (M.res i).Z1) : Prop :=
  ∀ (g : G) (a a'), g * i a = i a' * g → M.ρ g (b a) = b a'

section

variable {M : CRep ℤ G} (ht : q.ker ≤ M.ρ.ker)
include ht

lemma triv (a) : M.ρ (i a) = 1 := ht (e.qi a)

lemma cov_rest (z : M.Z1) : Cov (M.restZ1 i z) := by
  intro g a a' ha
  have t := congrArg z ha
  rw [z.mul,z.mul,e.triv ht,Module.End.one_apply,add_comm (z (i a'))] at t
  exact add_left_cancel t

lemma mul (b : (M.res i).Z1) (a a') : b (a * a') = b a + b a' := by
  rw [b.mul]
  change _ + M.ρ (i a) _ = _
  rw [e.triv ht,Module.End.one_apply]

variable [Fintype Q] (hc : p.Coprime (Nat.card Q)) (k : KilledBy p M)
include hc k

omit ht in
lemma mk_of_rest_zero (z : M.Z1) (hz : M.restZ1 i z = 0) :
    H1.mk z = 0 := by
  choose s hs using e.surj
  have step (g : G) (a) : z (s (q g * a)) = z g + M.ρ g (z (s a)) := by
    have hu : (g * s a)⁻¹ * s (q g * a) ∈ i.range := by
      rw [e.range, MonoidHom.mem_ker,map_mul,map_inv,map_mul,hs,hs,inv_mul_cancel]
    obtain ⟨b,hb⟩ := hu
    have h : s (q g * a) = (g * s a) * i b := (inv_mul_eq_iff_eq_mul).mp hb.symm

    rw [h,z.mul,z.mul, show z (i b) = 0 from DFunLike.congr_fun hz b,map_zero,add_zero]
  let A := ∑ a, z (s a)
  have key (g) : A = (Nat.card Q) • z g + M.ρ g A := by
    have t : A = ∑ a, z (s (q g * a)) :=
      (Equiv.sum_comp (Equiv.mulLeft (q g)) (fun b ↦ z (s b))).symm
    simpa only [step,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← map_sum] using t
  let j := p.gcdB (Nat.card Q)
  refine (H1.mk_eq_zero_iff z).mpr ⟨-(j • A),Z1.ext fun g ↦ ?_⟩
  rw [coboundary_apply,map_neg,map_zsmul,sub_neg_eq_add,neg_add_eq_sub, ← zsmul_sub]
  have t : A - M.ρ g A = (Nat.card Q) • z g := sub_eq_iff_eq_add.mpr (key g)
  rw [t]
  exact bezout_avg hc k _


variable [IsTopologicalGroup G]

lemma extend (b : (M.res i).Z1) (hb : Cov b) : ∃ z, M.restZ1 i z = b := by
  choose s hs using e.surj
  have h (g a) : ∃ t, i t = g * s a * (s (q g * a))⁻¹ := by
    change _ ∈ i.range
    rw [e.range,MonoidHom.mem_ker,map_mul,map_mul,map_inv,hs,hs,mul_inv_cancel]
  choose t ht' using h
  have step (g g' a) :
      b (t (g*g') a) = b (t g (q g' * a)) + M.ρ g (b (t g' a)) := by
    obtain ⟨u,hu⟩ := e.exists_conj g (t g' a)
    have h' : t (g*g') a = u * t g (q g' * a) := by
      apply e.openEmb.injective
      rw [map_mul,← (mul_inv_eq_iff_eq_mul).mpr hu,ht',ht',ht',map_mul]
      group
    rw [h',e.mul ht,hb _ _ _ hu,add_comm]
  let j := p.gcdB (Nat.card Q)
  let z (g) : M := j • ∑ a, b (t g a)
  have mul (g g') : z (g*g') = z g + M.ρ g (z g') := by
    have re : ∑ a, b (t g (q g' * a)) = ∑ a, b (t g a) :=
      Equiv.sum_comp (Equiv.mulLeft (q g')) (fun a ↦ b (t g a))
    simp only [z,step,Finset.sum_add_distrib,re,zsmul_add,map_zsmul,map_sum]
  have res (a) : z (i a) = b a := by
    have ta (x) : t (i a) x = a := e.openEmb.injective (by rw [ht',e.qi,one_mul,mul_inv_cancel_right])
    simp only [z,ta,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact bezout_avg hc k _
  have c : Continuous z := by
    rw [continuous_iff_continuousAt]
    intro g
    let r (a) := g * i a
    have ho : IsOpenEmbedding r :=
      (Homeomorph.mulLeft g).isOpenEmbedding.comp e.openEmb
    have e1 : r 1 = g := by simp [r]
    rw [← e1,ContinuousAt, ← ho.map_nhds_eq,Filter.tendsto_map'_iff]
    have t : Continuous (z ∘ r) := by
      have e2 : z ∘ r = fun a ↦ z g + M.ρ g (b a) := funext fun a ↦ by
        change z (g * i a) = _
        rw [mul,res]
      rw [e2]
      exact continuous_const.add (continuous_ρ continuous_const b.continuous)
    exact t.continuousAt
  exact ⟨.mk z c mul,Z1.ext res⟩

lemma card_h1 :
    Nat.card M.H1 = Nat.card {b : (M.res i).Z1 // Cov b} := by
  let f := H1.desc (M.restZ1 i) (fun x ↦ Z1.ext fun a ↦ by
    rw [restZ1_apply,coboundary_apply,e.triv ht,Module.End.one_apply,sub_self]
    rfl)
  have hf : Injective f := (injective_iff_map_eq_zero _).mpr (by
    intro c
    cases c with | mk z => exact e.mk_of_rest_zero hc k z)
  have t (c : M.H1) : Cov (f c) := by
    cases c with | mk z => exact e.cov_rest ht z
  refine Nat.card_congr (Equiv.ofBijective (fun c ↦ ⟨f c,t c⟩)
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h),fun b ↦ ?_⟩)
  obtain ⟨z,hz⟩ := e.extend ht hc k _ b.prop
  exact ⟨H1.mk z,Subtype.ext hz⟩

end

variable [IsTopologicalGroup G]

omit e in
lemma ker_cartier {M Y : CRep ℤ G} [Finite M] [DiscreteTopology M] [DiscreteTopology Y]
    (tm : q.ker ≤ M.ρ.ker) (ty : q.ker ≤ Y.ρ.ker) :
    q.ker ≤ (M.cartier Y).ρ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext fun f ↦ cartier_ext fun x ↦ ?_
  have t := cartier_ρ_apply_ρ g f x
  rwa [MonoidHom.mem_ker.mp (tm hg),MonoidHom.mem_ker.mp (ty hg)] at t


section

variable {N Y : CRep ℤ G} [Finite N] [DiscreteTopology N] [DiscreteTopology Y]
    (tn : q.ker ≤ N.ρ.ker) (ty : q.ker ≤ Y.ρ.ker)
include tn ty

private lemma curry :
    ∃ E : ((N.cartier Y).res i).Z1 ≃ (N →+ (Y.res i).Z1),
      ∀ z x a, E z x a = z a x := by
  let eval (z : ((N.cartier Y).res i).Z1) (x : N) : (Y.res i).Z1 :=
    .mk (fun a ↦ z a x)
      ((continuous_of_discreteTopology (f := fun f : N.cartier Y ↦ f x)).comp z.continuous)
      (fun a b ↦ by
        change z (a*b) x = _ + Y.ρ (i a) _
        rw [e.mul (ker_cartier tn ty),e.triv ty,Module.End.one_apply]
        rfl)
  let f (z : ((N.cartier Y).res i).Z1) : N →+ (Y.res i).Z1 := {
    toFun := eval z
    map_zero' := Z1.ext fun a ↦ map_zero (z a)
    map_add' x y := Z1.ext fun a ↦ map_add (z a) x y
  }
  have inj : Injective f := fun _ _ h ↦ Z1.ext fun a ↦ cartier_ext fun x ↦
    DFunLike.congr_fun (DFunLike.congr_fun h x) a
  have sur : Surjective f := by
    intro B
    let g (a : H) : N.cartier Y := (N.cartierEquiv Y).symm
      ((Z1.eval (M := Y.res i) a).toAddMonoidHom.comp B)

    have c : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro a
      have h : ∀ᶠ b in 𝓝 a, ∀ x, B x b = B x a := by
        rw [Filter.eventually_all]
        intro x
        exact (B x).continuous.continuousAt ((isOpen_discrete {B x a}).mem_nhds rfl)
      exact continuousAt_const (y := g a) |>.congr (h.mono fun _ hb ↦ (cartier_ext hb).symm)
    refine ⟨.mk g c (fun a b ↦ ?_),rfl⟩
    change g (a*b) = _ + (N.cartier Y).ρ (i a) _
    rw [e.triv (ker_cartier tn ty),Module.End.one_apply]
    exact cartier_ext fun x ↦ e.mul ty (B x) a b
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩,fun _ _ _ ↦ rfl⟩

lemma card_cov {W : GAb Q} (κ : W ≃+ (Y.res i).Z1)
    (hκ : ∀ g a b, g * i a = i b * g → ∀ w, κ (W.act (q g) w) b = Y.ρ g (κ w a)) :
    Nat.card {z : ((N.cartier Y).res i).Z1 // Cov z} =
      Nat.card (internal (factor q e.surj N tn) W).fixed := by
  obtain ⟨E,hE⟩ := e.curry tn ty
  let post : (N →+ (Y.res i).Z1) ≃ (N →+ W) := {
    toFun := κ.symm.toAddMonoidHom.comp
    invFun := κ.toAddMonoidHom.comp
    left_inv _ := AddMonoidHom.ext fun _ ↦ κ.apply_symm_apply _
    right_inv _ := AddMonoidHom.ext fun _ ↦ κ.symm_apply_apply _
  }
  let F := E.trans post
  have h (z x a) : κ (F z x) a = z a x :=
    (DFunLike.congr_fun (κ.apply_symm_apply _) a).trans (hE z x a)
  refine Nat.card_congr (F.subtypeEquiv fun z ↦ ?_)
  rw [mem_fixed_internal]
  constructor
  · intro hz s x
    obtain ⟨g,rfl⟩ := e.surj s
    rw [factor_act]
    refine κ.injective (Z1.ext fun b ↦ ?_)
    obtain ⟨a,ha⟩ := e.exists_conj g⁻¹ b
    have hb : g * i a = i b * g := by
      rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← ha,mul_inv_cancel_left]
    rw [hκ g a b hb,h,h,← hz g a b hb,cartier_ρ_apply_ρ]
  · intro hz g a b hb
    refine cartier_ext fun x ↦ ?_
    rw [cartier_ρ, ← h, ← hκ g a b hb, ← hz, factor_act, h]
    simp

lemma card_inv :
    Nat.card (N.cartier Y).invariants =
      Nat.card (internal (factor q e.surj N tn) (factor q e.surj Y ty)).fixed := by
  refine Nat.card_congr ((N.cartierEquiv Y).toEquiv.subtypeEquiv fun f ↦ ?_)
  rw [mem_cartier_invariants,mem_fixed_internal]
  constructor
  · intro hf s x
    obtain ⟨g,rfl⟩ := e.surj s
    rw [factor_act,factor_act]
    exact hf g x
  · intro hf g x
    specialize hf (q g) x
    rw [factor_act,factor_act] at hf
    exact hf

end

end Extension

structure IsKummer (p : ℕ) (q : G →* Q) (i : H →ₜ* G)
    (Y : CRep ℤ G) (X : GAb Q) : Prop where
  tors : ∃ f : Y →+ X, Injective f ∧ Function.Exact f (X.mulMap p) ∧
    ∀ g y, f (Y.ρ g y) = X.act (q g) (f y)
  kummer : ∃ κ : X →+ (Y.res i).Z1, Surjective κ ∧ Function.Exact (X.mulMap p) κ ∧
    ∀ g a b, g * i a = i b * g → ∀ x, κ (X.act (q g) x) b = Y.ρ g (κ x a)
  finite : Finite (Y.res i).Z1

def homLog (N X : GAb Q) := lc (internal N X).fixed

lemma homLog_additive [Fact p.Prime] [Finite Q] (hc : p.Coprime (Nat.card Q))
    {N : GAb Q} (hn : Good p N) :
    GAb.IsAdditive p (homLog N) := homLog_isAdditive hc hn

namespace IsKummer

variable {q : G →* Q} {i : H →ₜ* G}
    {Y : CRep ℤ G} {X : GAb Q} (h : IsKummer p q i Y X)
include h

lemma equiv :
    ∃ κ : X.red p ≃+ (Y.res i).Z1, ∀ g a b, g * i a = i b * g →
      ∀ x, κ ((X.red p).act (q g) x) b = Y.ρ g (κ x a) := by
  obtain ⟨κ,hκ,he,ht⟩ := h.kummer
  let f : X.red p →+ (Y.res i).Z1 :=
    QuotientAddGroup.lift _ κ (fun x hx ↦ (he x).mpr hx)

  have hf : Bijective f := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
    · intro x
      obtain ⟨x,rfl⟩ := X.π_surj p x
      exact fun hx ↦ (π_eq_zero p x).mpr ((he x).mp hx)
    · intro z
      obtain ⟨x,rfl⟩ := hκ z
      exact ⟨X.π p x,rfl⟩
  refine ⟨AddEquiv.ofBijective f hf,fun g a b e x ↦ ?_⟩
  obtain ⟨x,rfl⟩ := X.π_surj p x
  exact ht g a b e x

variable (e : Extension q i) [Finite Y] (ty : q.ker ≤ Y.ρ.ker)
include ty

lemma model : RedModel p X (factor q e.surj Y ty) (X.red p) := by
  obtain ⟨κ,_⟩ := h.equiv
  have := h.finite
  obtain ⟨f,hf,he,ht⟩ := h.tors
  let g : factor q e.surj Y ty →ₐ₊ X := ⟨f,fun s y ↦ by
    obtain ⟨g,rfl⟩ := e.surj s
    rw [factor_act,ht]⟩
  exact ⟨⟨g,hf,he⟩,⟨X.π p,X.π_surj p,(X.mulMap p).exact_proj⟩,
    inferInstance,Finite.of_injective _ κ.injective⟩

variable [IsTopologicalGroup G] [DiscreteTopology Y] [Fact p.Prime] [Finite Q]

lemma low (hc : p.Coprime (Nat.card Q)) (hy : CyclicOf p Y)
    {M : CRep ℤ G} [Finite M] [DiscreteTopology M] (k : KilledBy p M)
    (tm : q.ker ≤ M.ρ.ker) :
    lc (M.H 1) - lc (M.H 0) =
      reduced p (homLog (factor q e.surj (M.cartier Y) (Extension.ker_cartier tm ty))) X := by
  let N := M.cartier Y
  have kn : KilledBy p N := M.killed_cartier Y k
  have tn := Extension.ker_cartier tm ty
  have gn : Good p (factor q e.surj N tn) := ⟨inferInstance,kn⟩
  rw [(h.model e ty).reduced_eq (homLog_additive hc gn)]
  let := Fintype.ofFinite Q
  let s : M ≅ N.cartier Y := M.cartierEvalIso Y hy k
  obtain ⟨κ,hκ⟩ := h.equiv
  unfold homLog lc
  rw [Nat.card_congr M.h1Equiv.toEquiv,Nat.card_congr M.h0Equiv.toEquiv,
    Nat.card_congr (h1Congr s).toEquiv,Nat.card_congr (invCongr s).toEquiv,
    e.card_h1 (Extension.ker_cartier tn ty) hc (N.killed_cartier Y kn),
    e.card_cov tn ty κ hκ,e.card_inv tn ty]

end IsKummer

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
