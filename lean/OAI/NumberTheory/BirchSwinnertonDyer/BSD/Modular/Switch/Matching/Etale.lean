module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Matching geometric points on nearby fibers of a finite étale group scheme

A compactness argument via ultralimits of coordinates and separability.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common Filter Topology

namespace BSD.Modular.Switch

namespace Matching

variable {R S I : Type} [CommRing R] [CommRing S]
variable {L : Type} [NormedField L]
variable (u : Ultrafilter I)

private theorem small_mul (f g : I → L) (h : Tendsto (fun i => f i * g i) u (𝓝 0)) :
    Tendsto f u (𝓝 0) ∨ Tendsto g u (𝓝 0) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  simp only [dist_zero_right]
  by_contra! hn
  obtain ⟨⟨a, ha, hf⟩,⟨b,hb,hg⟩⟩ := hn
  obtain ⟨i,hi,f',g'⟩ := ((Metric.tendsto_nhds.mp h (a*b) (mul_pos ha hb)).and
    (hf.and hg)).exists
  rw [dist_zero_right,norm_mul] at hi
  exact hi.not_ge (mul_le_mul f' g' hb.le (norm_nonneg _))

private theorem small_prod (x : I → L) (s : Multiset L)
    (h : Tendsto (fun i => (s.map (fun a => x i - a)).prod) u (𝓝 0)) :
    ∃ a, Tendsto x u (𝓝 a) := by
  induction s using Multiset.induction with
  | empty =>
    simp at h
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at h
    rcases small_mul u _ _ h with ha|hs
    · exact ⟨a, by simpa using ha.add_const a⟩
    · exact ih hs

variable {f : I → R →+* L} {g : R →+* L}

open Polynomial in
theorem converges_root [IsAlgClosed L] (hf : ∀ r, Tendsto (fun i => f i r) u (𝓝 (g r)))
    {p : R[X]} (hp : p.Monic) (x : I → L)
    (hx : ∀ i, p.eval₂ (f i) (x i) = 0) :
    ∃ a, Tendsto x u (𝓝 a) := by
  have hc : Tendsto (fun i => (p.map (f i)).cauchyBound) u (𝓝 (p.map g).cauchyBound) := by
    simp only [cauchyBound,hp.natDegree_map, coeff_map, (hp.map _).leadingCoeff, nnnorm_one,
      div_one]
    refine Tendsto.add_const 1 (Tendsto.finset_sup_nhds_apply (fun j _ => (hf _).nnnorm))
  obtain ⟨C,hC⟩ : ∃ C, ∀ᶠ i in u, ‖x i‖ ≤ C := by
    obtain ⟨c,hc'⟩ := exists_gt (p.map g).cauchyBound
    refine ⟨c, ?_⟩
    filter_upwards [hc (gt_mem_nhds hc')] with i hi
    have e : (p.map (f i)).IsRoot (x i) := by rw [IsRoot,eval_map,hx]
    exact (e.norm_lt_cauchyBound (hp.map _).ne_zero).trans_le hi.le |>.le

  have term (r : R) (n : ℕ) :
      Tendsto (fun i => (g r - f i r) * (x i)^n) u (𝓝 0) := by
    have h := ((hf r).const_sub (g r)).norm.mul_const (C^n)
    simp only [sub_self,norm_zero,zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hC] with i hi
    rw [norm_mul,norm_pow]
    gcongr
  have h : Tendsto (fun i => (p.map g).eval (x i)) u (𝓝 0) := by
    have t := tendsto_finsetSum (Finset.range (p.natDegree+1)) (fun n _ => term (p.coeff n) n)
    simp only [sub_mul, Finset.sum_sub_distrib, ← eval₂_eq_sum_range, hx,
      sub_zero, Finset.sum_const_zero] at t
    simpa only [eval_map]
  simp only [(IsAlgClosed.splits _).eval_eq_prod_roots, (hp.map g).leadingCoeff, one_mul] at h
  exact small_prod u _ _ h

variable (X : Sch R)

def Arrives (x : ∀ i, X.pt (f i)) (y : X.pt g) : Prop :=
  ∀ a, Tendsto (fun i => X.eval (x i) a) u (𝓝 (X.eval y a))

variable [X.Aff]

theorem arrives [IsAlgClosed L] [Module.Finite R X.Func]
    (hf : ∀ r, Tendsto (fun i => f i r) u (𝓝 (g r))) (x : ∀ i, X.pt (f i)) :
    ∃ y : X.pt g, Arrives u X x y := by
  have aux (a : X.Func) : ∃ b, Tendsto (fun i => X.eval (x i) a) u (𝓝 b) := by
    obtain ⟨p,hp,e⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    refine converges_root u hf hp _ (fun i => ?_)
    have := p.hom_eval₂ (algebraMap R X.Func) (X.eval (x i)) a
    rw [e,map_zero,Sch.eval_over] at this
    exact this.symm
  choose v t using aux
  let k : X.Func →+* L := {
    toFun := v
    map_zero' := tendsto_nhds_unique (t 0) (by simp)
    map_one' := tendsto_nhds_unique (t 1) (by simp)
    map_add' a b := tendsto_nhds_unique (t _) (by simpa using (t a).add (t b))
    map_mul' a b := tendsto_nhds_unique (t _) (by simpa using (t a).mul (t b)) }
  have h : k.comp (algebraMap R X.Func) = g := by
    ext r
    exact tendsto_nhds_unique (t _) (by simpa using hf r)
  obtain ⟨y,hy⟩ := Sch.eval_surj h
  exact ⟨y,fun a => by rw [hy]; exact t _⟩

open scoped TensorProduct

lemma eval_tensor (x y : X.pt g) (a b : X.Func) :
    (X.prod X).eval (x,y) ((X.prodFuncEquiv X).symm (a ⊗ₜ[R] b)) =
    X.eval x a * X.eval y b := by
  rw [Sch.prodFuncEquiv_symm_tmul,map_mul, Sch.eval_pullFun, Sch.eval_pullFun]
  rfl

lemma eval_diagonal (x : X.pt g) (t : X.Func ⊗[R] X.Func) :
    (X.prod X).eval (x,x) ((X.prodFuncEquiv X).symm t) =
    X.eval x (Algebra.TensorProduct.lmul' R t) := by
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    rw [eval_tensor]
    exact (map_mul _ _ _).symm
  | add s t hs ht => simp [hs,ht]

variable {u X}
variable {x y : ∀ i, X.pt (f i)} {x' y' : X.pt g}

lemma Arrives.prod (hx : Arrives u X x x') (hy : Arrives u X y y') :
    Arrives u (X.prod X) (fun i => (x i,y i)) (x',y') := by
  intro t
  obtain ⟨t,rfl⟩ := (X.prodFuncEquiv X).symm.surjective t
  induction t using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    simp only [eval_tensor]
    exact (hx _).mul (hy _)
  | add s t hs ht =>
    simp only [map_add]
    exact hs.add ht

lemma Arrives.agree [Module.Finite R X.Func] [Algebra.FormallyUnramified R X.Func]
    (hx : Arrives u X x x') (hy : Arrives u X y x') :
    ∀ᶠ i in u, x i = y i := by
  obtain ⟨t,ann,h⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
    (inferInstance : Algebra.FormallyUnramified R X.Func)
  have ht := hx.prod hy ((X.prodFuncEquiv X).symm t)
  rw [eval_diagonal,h,map_one] at ht
  filter_upwards [ht.eventually_ne one_ne_zero] with i hi
  apply Sch.eval_injective
  ext a
  have e := congrArg (fun z => (X.prod X).eval (x i,y i) ((X.prodFuncEquiv X).symm z)) (ann a)
  simp only [map_mul,map_zero,map_sub,eval_tensor,map_one,one_mul,mul_one] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hi)).symm

private theorem eventually_pick {β : I → Type} [∀ i, Nonempty (β i)] {p : ∀ i, β i → Prop}
    (h : ∀ᶠ i in u, ∃ b, p i b) :
    ∃ z : ∀ i, β i, ∀ᶠ i in u, p i (z i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

lemma Arrives.symmetry [Module.Finite R X.Func] [Algebra.FormallyUnramified R X.Func]
    (hx : Arrives u X x x') (hy : Arrives u X y y') :
    ∀ᶠ i in u, ∀ (σ : L →+* L), Isometry σ →
      ∀ (hg : σ.comp g = g) (hf : σ.comp (f i) = f i),
        X.map σ hg x' = y' → X.map σ hf (x i) = y i := by
  by_contra! h
  let : ∀ i, Nonempty (X.pt (f i)) := fun i => ⟨x i⟩
  have : ∀ᶠ i in u, ∃ z : X.pt (f i), z ≠ y i ∧ ∀ a,
      dist (X.eval z a) (X.eval y' a) = dist (X.eval (x i) a) (X.eval x' a) := by
    filter_upwards [h] with i hi
    obtain ⟨σ,e,hg,hf,rfl,n⟩ := hi
    exact ⟨_,n,fun a => by simp [e.dist_eq]⟩
  obtain ⟨z,hz⟩ := eventually_pick this
  have a : Arrives u X z y' := by
    intro b
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hz,Metric.tendsto_nhds.mp (hx b) ε hε] with i hi ht
    rwa [hi.2 b]
  obtain ⟨i,hi,e⟩ := (hz.and (a.agree hy)).exists
  exact hi.1 e

variable (X u)

theorem arrivals [IsAlgClosed L]
    [Module.Finite R X.Func] [Algebra.FormallyUnramified R X.Func]
    [Finite (X.pt g)]
    (hf : ∀ r, Tendsto (fun i => f i r) u (𝓝 (g r))) (s : ∀ i, X.pt g ≃ X.pt (f i)) :
    ∃ t : ∀ i, X.pt g ≃ X.pt (f i), ∀ p, Arrives u X (fun i => t i p) p := by
  choose y hy using fun p => arrives u X hf (fun i => s i p)
  have inj : Function.Injective y := by
    intro p q e
    have : Arrives u X (fun i => s i q) (y p) := e.symm ▸ hy q
    obtain ⟨i,hi⟩ := ((hy p).agree this).exists
    exact (s i).injective hi
  let w : X.pt g ≃ X.pt g := Equiv.ofBijective y ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨fun i => w.symm.trans (s i), fun p => ?_⟩
  have a : Arrives u X (fun i => s i (w.symm p)) (w (w.symm p)) := hy _
  rwa [w.apply_symm_apply] at a

open CategoryTheory in
theorem match_pts (G : GS R) [G.Aff] [IsAlgClosed L]
    [Module.Finite R G.space.Func] [Algebra.FormallyUnramified R G.space.Func]
    [Finite (G.pt g)]
    (hf : ∀ r, Tendsto (fun i => f i r) u (𝓝 (g r))) (s : ∀ i, G.pt g ≃ G.pt (f i)) :
    ∀ᶠ i in u, ∃ t : G.pt g ≃+ G.pt (f i),
      ∀ (σ : L →+* L), Isometry σ →
        ∀ (hg : σ.comp g = g) (hf : σ.comp (f i) = f i) p,
          G.map σ hf (t p) = t (G.map σ hg p) := by
  let : Finite (G.space.pt g) := inferInstanceAs (Finite (G.pt g))
  obtain ⟨t,ht⟩ := arrivals u G.space hf s
  change ∀ i, G.pt g ≃ G.pt (f i) at t
  let m : (G.space.prod G.space) ⟶ G.space := {
    app := fun k p => (fun x y : G.pt k => x + y) p.1 p.2
    naturality := fun i h p => ((G.map i h).map_add' p.1 p.2).symm }
  have : ∀ᶠ i in u, ∀ p q, t i (p + q) = t i p + t i q := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => (ht (p+q)).agree ?_
    intro a
    have h := (ht p).prod (ht q) (m.pullFun a)
    simp only [Sch.eval_pullFun] at h
    exact h
  filter_upwards [this, eventually_all.2 fun p => eventually_all.2 fun q =>
    (ht p).symmetry (ht q)] with i hi h
  exact ⟨{ t i with map_add' := hi }, fun σ e g' f' p => h p _ σ e g' f' rfl⟩


open AlgebraicGeometry

/-- For nearby parameter values in a finite étale family over the parameter ring,
there is an isomorphism on geometric points equivariant for isometries. "Nearby"
is a limit along any ultrafilter; in our application we argue by contradiction
against successively smaller radii. We are given that fiber cardinalities agree. -/
theorem transport [IsAlgClosed L]
    (G : GS R) [IsFinite G.space.scheme.hom] [Etale G.space.scheme.hom]
    (H : GS S) (K : I → GS S)
    {a : R →+* S} {b : I → R →+* S} (hH : G.bc a = H) (hK : ∀ i, G.bc (b i) = K i)
    (k : S →+* L) (hk : ∀ r, Tendsto (fun i => k (b i r)) u (𝓝 (k (a r))))
    [Finite (H.pt k)]
    (s : ∀ i, H.pt k ≃ (K i).pt k) :
    ∀ᶠ i in u, ∃ t : H.pt k ≃+ (K i).pt k, ∀ σ : L →+* L, Isometry σ →
      ∀ (e : σ.comp k = k) p, (K i).map σ e (t p) = t (H.map σ e p) := by
  have : (fun i => G.bc (b i)) = K := funext hK
  subst K H
  let : G.space.Aff := ⟨isAffine_of_isAffineHom G.space.scheme.hom⟩
  let : Module.Finite R G.space.Func :=
    ((G.space.prop_func @IsFinite).trans
      ((IsFinite.SpecMap_iff _).trans RingHom.finite_algebraMap)).mp inferInstance
  let : Algebra.Etale R G.space.Func :=
    ((G.space.prop_func @Etale).trans
      (HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap)).mp inferInstance
  let : Finite (G.pt (k.comp a)) := inferInstanceAs (Finite ((G.bc a).pt k))
  filter_upwards [match_pts (f := fun i => k.comp (b i)) (g := k.comp a) u G hk s] with i hi
  obtain ⟨t,ht⟩ := hi
  exact ⟨t,fun σ hσ e p => ht σ hσ
    (by rw [← RingHom.comp_assoc,e]) (by rw [← RingHom.comp_assoc,e]) p⟩

end Matching

end BSD.Modular.Switch

end OAI.NumberTheory.BirchSwinnertonDyer
