module
public import OAI.NumberTheory.BSD.AG.VB.Detect
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Gluing subbundle and quotient bundle from local data

Also existence of cokernels of embeddings and kernels of surjections,
via local splitting.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.VB

open Filter Topology

variable {X : Space} {E F G : VB X} {p : Point X}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section

open LinearMap

variable {R A B : Type} [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

private theorem pre_equiv {f g : A →ₗ[R] B}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : range f = range g) :
    ∃ e : A ≃ₗ[R] A, f ∘ₗ e = g := by
  refine ⟨(LinearEquiv.ofInjective g hg).trans
    ((LinearEquiv.ofEq _ _ h.symm).trans (LinearEquiv.ofInjective f hf).symm), ?_⟩
  apply LinearMap.ext
  intro x
  simp

private theorem post_equiv {f g : A →ₗ[R] B}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ker f = ker g) :
    ∃ e : B ≃ₗ[R] B, e.symm.toLinearMap ∘ₗ f = g := by
  have : ∃ a : (A ⧸ ker g) ≃ₗ[R] B, ∀ x, a (Submodule.Quotient.mk x) = f x := by
    rw [← h]
    exact ⟨f.quotKerEquivOfSurjective hf, fun _ => rfl⟩
  obtain ⟨a,ha⟩ := this
  refine ⟨(g.quotKerEquivOfSurjective hg).symm.trans a, ?_⟩
  apply LinearMap.ext
  intro x
  change g.quotKerEquivOfSurjective hg (a.symm (f x)) = g x
  rw [← ha, LinearEquiv.symm_apply_apply]
  rfl

end

private abbrev RawAut (E : VB X) :=
  ∀ p, E.Fiber p ≃ₗ[p.R] E.Fiber p

private def RawAut.base (u : RawAut E) : E.RawLin E :=
  fun p => (u p).toLinearMap

private def RawAut.rev (u : RawAut E) : E.RawLin E :=
  fun p => (u p).symm.toLinearMap

private theorem RawAut.mul_rev (u : RawAut E) (p) :
    (u.base p).comp (u.rev p) = LinearMap.id :=
  LinearMap.ext fun _ => (u p).apply_symm_apply _

private theorem RawAut.rev_mul (u : RawAut E) (p) :
    (u.rev p).comp (u.base p) = LinearMap.id :=
  LinearMap.ext fun _ => (u p).symm_apply_apply _

private def RawAut.mat (u : RawAut E) : (Matrix E.ι E.ι (Val X))ˣ where
  val := matrix u.base
  inv := matrix u.rev
  val_inv := by rw [← matrix_comp]; simp only [u.mul_rev, matrix_id]
  inv_val := by rw [← matrix_comp]; simp only [u.rev_mul, matrix_id]

private theorem ev_aut {P : ∀ p, (E.Fiber p ≃ₗ[p.R] E.Fiber p) → Prop}
    (h : ∀ᶠ q in 𝓝 p, ∃ e, P q e) :
    ∃ u : RawAut E, ∀ᶠ q in 𝓝 p, P q (u q) := by
  classical
  refine ⟨fun q => if hq : ∃ e, P q e then hq.choose else .refl _ _, ?_⟩
  filter_upwards [h] with q hq
  rw [dite_eq_left hq]
  exact hq.choose_spec

private theorem ev_pre {f g : E.RawLin F}
    (h : ∀ᶠ q in 𝓝 p, Function.Injective (f q) ∧ Function.Injective (g q) ∧
      LinearMap.range (f q) = LinearMap.range (g q)) :
    ∃ u : RawAut E, ∀ᶠ q in 𝓝 p, (f q).comp (u.base q) = g q := by
  apply ev_aut (P := fun q e => (f q).comp e.toLinearMap = g q)
  filter_upwards [h] with q hq using pre_equiv hq.1 hq.2.1 hq.2.2

private theorem ev_post {f g : E.RawLin F}
    (h : ∀ᶠ q in 𝓝 p, Function.Surjective (f q) ∧ Function.Surjective (g q) ∧
      LinearMap.ker (f q) = LinearMap.ker (g q)) :
    ∃ u : RawAut F, ∀ᶠ q in 𝓝 p, (u.rev q).comp (f q) = g q := by
  apply ev_aut (P := fun q e => e.symm.toLinearMap.comp (f q) = g q)
  filter_upwards [h] with q hq using post_equiv hq.1 hq.2.1 hq.2.2

local notation "T" => triv X ι

private theorem mat_comp (g : F.RawLin G) (f : E.RawLin F) :
    matrix (rawComp g f) = matrix g * matrix f := matrix_comp ..

private def Compat (u : Point X → RawAut T) :=
  ∀ p, ∀ᶠ q in 𝓝 p,
    HomAt q (rawComp (u q).rev (u p).base) ∧
    HomAt q (rawComp (u p).rev (u q).base)

private def make {u : Point X → RawAut T} (h : Compat u) : VB X where
  ι := (triv X ι).ι
  frame p := (u p).mat
  coherence p := by
    filter_upwards [h p] with q hq
    simp only [HomAt, IsMatAt, mat_comp, triv_frame, inv_one, Units.val_one,
      Matrix.one_mul, Matrix.mul_one] at hq
    exact hq

private theorem make_pre {u : Point X → RawAut T} (h : Compat u) {f : (triv X ι).RawLin E}
    (hf : ∀ p, HomAt p (rawComp f (u p).base)) :
    IsMat (make h) E (matrix (E := T) f) := by
  intro p
  have := hf p
  rw [HomAt, IsMatAt, mat_comp, triv_frame, Units.val_one,
    Matrix.mul_one, ← Matrix.mul_assoc] at this
  exact this

private theorem make_post {u : Point X → RawAut T} (h : Compat u) {f : E.RawLin T}
    (hf : ∀ p, HomAt p (rawComp (u p).rev f)) :
    IsMat E (make h) (matrix (F := T) f) := by
  intro p
  have := hf p
  rw [HomAt, IsMatAt, mat_comp, triv_frame, inv_one, Units.val_one, Matrix.one_mul] at this
  exact this

private theorem trans_pre {u v : RawAut F} {f : F.RawLin E}
    (hf : SplitInj (f p))
    (hu : HomAt p (rawComp f u.base))
    (hv : HomAt p (rawComp f v.base)) :
    HomAt p (rawComp u.rev v.base) := by
  have : SplitInj ((f p).comp (u.base p)) := hf.comp ⟨_,u.rev_mul p⟩
  apply hu.of_splitInj_comp this
  apply hv.congr
  filter_upwards with q
  simp only [rawComp, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ _ (u.base q), u.mul_rev, LinearMap.id_comp]

private theorem trans_post {u v : RawAut F} {f : E.RawLin F}
    (hf : Function.Surjective (f p))
    (hu : HomAt p (rawComp u.rev f))
    (hv : HomAt p (rawComp v.rev f)) :
    HomAt p (rawComp u.rev v.base) := by
  apply hv.of_comp_surjective ((v p).symm.surjective.comp hf)
  apply hu.congr
  filter_upwards with q
  simp only [rawComp, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc _ _ (v.base q), v.mul_rev, LinearMap.id_comp]

/-- Submodules locally given as images of split injections from a
trivial bundle form a subbundle. -/
public theorem glue_range (S : ∀ p, Submodule p.R (E.Fiber p))
    (h : ∀ p, ∃ a : (triv X ι).RawLin E, HomAt p a ∧ SplitInj (a p) ∧
      ∀ᶠ q in 𝓝 p, LinearMap.range (a q) = S q) :
    ∃ (K : VB X) (i : K ⟶ᵥ E), K.rank = Fintype.card ι ∧ i.Inj ∧
      ∀ p, LinearMap.range (i.fiber p) = S p := by
  choose a ha hs hr using h
  let f : (triv X ι).RawLin E := fun p => a p p
  have hr' (p) : LinearMap.range (f p) = S p := (hr p).self_of_nhds
  have hi (p) : Function.Injective (f p) := (hs p).injective
  have loc (p) : ∃ u : RawAut T, HomAt p (rawComp f u.base) := by
    obtain ⟨u, hu⟩ := ev_pre (p := p) (f := f) (g := a p) (by
      filter_upwards [hr p, (ha p).eventually_splitInj (hs p)] with q hrq hsq
      exact ⟨hi q, hsq.injective, (hr' q).trans hrq.symm⟩)
    exact ⟨u, (ha p).congr (hu.mono fun _ e => e.symm)⟩
  choose u hu using loc
  have compat : Compat u := by
    intro p
    filter_upwards [(hu p).eventually] with q hq
    exact ⟨trans_pre (f := f) (hs q) (hu q) hq, trans_pre (f := f) (hs q) hq (hu q)⟩
  exact ⟨make compat, ⟨f, make_pre compat hu⟩, rfl, hi, hr'⟩

/-- Submodules locally given as kernels of surjections to a trivial
bundle define a quotient bundle. -/
public theorem glue_ker (S : ∀ p, Submodule p.R (E.Fiber p))
    (h : ∀ p, ∃ a : E.RawLin T, HomAt p a ∧ Function.Surjective (a p) ∧
      ∀ᶠ q in 𝓝 p, LinearMap.ker (a q) = S q) :
    ∃ (K : VB X) (i : E ⟶ᵥ K), K.rank = Fintype.card ι ∧ i.Surj ∧
      ∀ p, LinearMap.ker (i.fiber p) = S p := by
  choose a ha hs hr using h
  let f : E.RawLin T := fun p => a p p
  have hr' (p) : LinearMap.ker (f p) = S p := (hr p).self_of_nhds
  have loc (p) : ∃ u : RawAut T, HomAt p (rawComp u.rev f) := by
    obtain ⟨u, hu⟩ := ev_post (p := p) (f := f) (g := a p) (by
      filter_upwards [hr p, (ha p).eventually_surjective (hs p)] with q hrq hsq
      exact ⟨hs q, hsq, (hr' q).trans hrq.symm⟩)
    exact ⟨u, (ha p).congr (hu.mono fun _ e => e.symm)⟩
  choose u hu using loc
  have compat : Compat u := by
    intro p
    filter_upwards [(hu p).eventually] with q hq
    exact ⟨trans_post (f := f) (hs q) (hu q) hq, trans_post (f := f) (hs q) hq (hu q)⟩
  exact ⟨make compat, ⟨f, make_post compat hu⟩, rfl, hs, hr'⟩

/-! ### Local complement via stalks -/

open Module LinearMap

private theorem ker_free {R A B C : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [Free R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B] [Free R B] [Module.Finite R B]
    [AddCommGroup C] [Module R C] [Free R C] [Module.Finite R C]
    {f : A →ₗ[R] B} {r : B →ₗ[R] A}
    (h : r ∘ₗ f = LinearMap.id)
    (hn : finrank R C = finrank R B - finrank R A) :
    ∃ (g : B →ₗ[R] C) (k : C →ₗ[R] B),
      g ∘ₗ k = LinearMap.id ∧ r ∘ₗ k = 0 ∧ g ∘ₗ f = 0 := by
  have hr (a) : r (f a) = a := DFunLike.congr_fun h a
  let i := (ker r).subtype
  let π : B →ₗ[R] ker r := (LinearMap.id - f ∘ₗ r).codRestrict _ (by intro; simp [hr])
  have hp : π ∘ₗ i = LinearMap.id := by
    ext x
    change x.val - f (r x.val) = x.val
    rw [mem_ker.mp x.property, map_zero, sub_zero]
  have : Flat R (ker r) := Flat.of_retract i π hp
  have : Module.Finite R (ker r) :=
    .of_surjective π (LinearMap.surjective_of_comp_eq_id _ _ hp)
  have : Free R (ker r) := free_of_flat_of_isLocalRing
  have hx : LinSES i r := by
    refine ⟨(ker r).subtype_injective, ?_, LinearMap.surjective_of_comp_eq_id _ _ h⟩
    intro b
    exact ⟨fun hb => ⟨⟨b,hb⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  rw [hx.finrank_eq, Nat.add_sub_cancel] at hn
  let e := LinearEquiv.ofFinrankEq C (ker r) hn
  refine ⟨e.symm.toLinearMap ∘ₗ π, i ∘ₗ e.toLinearMap, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ i π, hp, LinearMap.id_comp]
    exact LinearMap.ext e.symm_apply_apply
  · exact LinearMap.ext fun x => (e x).property
  · refine LinearMap.ext fun x => ?_
    have : π (f x) = 0 := Subtype.ext (by
      change f x - f (r (f x)) = 0
      rw [hr, sub_self])
    rw [LinearMap.comp_apply, LinearMap.comp_apply, this, map_zero]
    rfl

private theorem stalk_id_iff {f : E.RawLin F} {r : F.RawLin E}
    (hf : HomAt p f) (hr : HomAt p r) :
    (stalkRaw p r).comp (stalkRaw p f) = LinearMap.id ↔
    ∀ᶠ q in 𝓝 p, (r q).comp (f q) = LinearMap.id := by
  rw [← stalkRaw_comp hr hf, ← stalkRaw_id,
    stalkRaw_eq (hr.comp hf) (E.id.atFiber p)]
  rfl

private theorem stalk_zero_iff {f : E.RawLin F} {g : F.RawLin G}
    (hf : HomAt p f) (hg : HomAt p g) :
    (stalkRaw p g).comp (stalkRaw p f) = 0 ↔
    ∀ᶠ q in 𝓝 p, (g q).comp (f q) = 0 := by
  have h : stalkRaw p (0 : E ⟶ᵥ G).fiber = 0 := Hom.zero_stalk
  rw [← stalkRaw_comp hg hf, ← h,
    stalkRaw_eq (hg.comp hf) ((0 : E ⟶ᵥ G).atFiber p)]
  rfl

public theorem HomAt.local_complement {f : E.RawLin F} {r : F.RawLin E}
    (hf : HomAt p f) (hr : HomAt p r)
    (h : ∀ᶠ q in 𝓝 p, (r q).comp (f q) = LinearMap.id)
    (hn : G.rank = F.rank - E.rank) :
    ∃ (g : F.RawLin G) (k : G.RawLin F),
      HomAt p g ∧ HomAt p k ∧ ∀ᶠ q in 𝓝 p,
      (g q).comp (k q) = LinearMap.id ∧
      LinSES (f q) (g q) ∧ LinSES (k q) (r q) := by
  have hns (V : VB X) : finrank (Germ p) (V.Stalk p) = V.rank := by
    exact Module.finrank_pi ..
  obtain ⟨g', k', hgk, hrk, hgf⟩ :=
    ker_free (C := G.Stalk p) ((stalk_id_iff hf hr).mpr h)
      (by rw [hns, hns, hns, hn])
  obtain ⟨g, hg, rfl⟩ := stalkRaw_surj g'
  obtain ⟨k, hk, rfl⟩ := stalkRaw_surj k'
  refine ⟨g, k, hg, hk, ?_⟩
  filter_upwards [h, (stalk_id_iff hk hg).mp hgk,
    (stalk_zero_iff hk hr).mp hrk, (stalk_zero_iff hf hg).mp hgf]
    with q h₁ h₂ h₃ h₄
  have rank (V : VB X) : finrank q.R (V.Fiber q) = V.rank := Module.finrank_pi ..
  refine ⟨h₂, LinSES.of_finrank_le h₄ ⟨_,h₁⟩
      (LinearMap.surjective_of_comp_eq_id _ _ h₂) ?_,
    LinSES.of_finrank_le h₃ ⟨_,h₂⟩
      (LinearMap.surjective_of_comp_eq_id _ _ h₁) ?_⟩
  all_goals rw [rank, rank, rank, hn]; omega

/-- Embeddings admit cokernels. -/
public theorem Hom.Inj.coker {f : E ⟶ᵥ F} (hf : f.Inj) :
    ∃ (G : VB X) (g : F ⟶ᵥ G), SES f g := by
  have hn : (triv X (Fin (F.rank - E.rank))).rank = F.rank - E.rank := by simp
  obtain ⟨G, g, -, hg, hk⟩ :=
    glue_ker (ι := Fin (F.rank - E.rank)) (fun p => LinearMap.range (f.fiber p)) (by
      intro p
      obtain ⟨r, hr, h⟩ := (f.atFiber p).local_left (hf.split p)
      obtain ⟨g, k, hg, -, hs⟩ := (f.atFiber p).local_complement hr h hn
      refine ⟨g, hg, hs.self_of_nhds.2.1.surj, ?_⟩
      filter_upwards [hs] with q hq using hq.2.1.exact.linearMap_ker_eq)
  exact ⟨G, g, hf, fun p => LinearMap.exact_iff.mpr (hk p), hg⟩

/-- Surjections admit kernels. -/
public theorem Hom.Surj.ker {g : F ⟶ᵥ G} (hg : g.Surj) :
    ∃ (E : VB X) (f : E ⟶ᵥ F), SES f g := by
  have hn : (triv X (Fin (F.rank - G.rank))).rank = F.rank - G.rank := by simp
  obtain ⟨E, f, -, hf, hk⟩ :=
    glue_range (ι := Fin (F.rank - G.rank)) (fun p => LinearMap.ker (g.fiber p)) (by
      intro p
      obtain ⟨s, hs, h⟩ := (g.atFiber p).local_right (hg p)
      obtain ⟨r, f, -, hf, hs'⟩ := hs.local_complement (g.atFiber p) h hn
      refine ⟨f, hf, ⟨_, hs'.self_of_nhds.1⟩, ?_⟩
      filter_upwards [hs'] with q hq using hq.2.2.exact.linearMap_ker_eq.symm)
  exact ⟨E, f, hf, fun p => LinearMap.exact_iff.mpr (hk p).symm, hg⟩

end OAI.NumberTheory.BSD.AG.VB
