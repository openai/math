module

public import OAI.NumberTheory.BSD.Cat.Env.ChartSeed
public import OAI.NumberTheory.BSD.Cat.Env.Balance
public import OAI.NumberTheory.BSD.Cat.Env.Gate
public import OAI.NumberTheory.BSD.Cat.Gen.API
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.Gen.Sliver
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
import OAI.NumberTheory.BSD.Cat.ExactCriteria

/-!
# The filled case of envelope existence

Suppose every regular cut on the chart is realized. Then:

* The integral-arrow seed has the `Balance` property; thus is a
  regular seed, with cover condition given by tight epis.
* Suppose `M` is an envelope for this regular seed (Henkin).
  This is our candidate stage for the *arithmetic* category.
  Chart isomorphisms, SatMono, StrictEpi still test isomorphisms,
  kernel diagrams (along with exactness on fibers),
  and epimorphisms on images under `M`.
* Thus we can extend the generic fiber model to an exact functor.
* We verify `Gate`: this now yields an arithmetic category
  realizing all the degrees, with every bundle represented.
* In the tensor case, exactness comparisons between `M` and the
  generic model give a joint exactness criterion for tensoring against
  a chart expression. The general extension machinery now gives us
  tensor structure on the envelope, with the original generators
  flat; we finish the AC properties by using the mass formula and
  flatness on generators.

This file is parameterized over `M` (we apply the Henkin existence
theorem only at the end).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj Function Envelope
open scoped ShaFiniteness.AddSeed

/-! ## A convenient criterion for getting exact extensions -/

namespace Envelope

universe u v

variable {S : AddSeed.{u,v}} {C G : Stage} (M : S.Model C) (N : S.Model G)

structure ExactTest : Prop where
  kernels : M.CommonKernels N
  epis {x y} (p : S.Hom x y) (h : Surjective (M.map p)) : Surjective (N.map p)

namespace ExactTest

variable {M N} [GenAPI.{u,v}] (h : ExactTest M N)
include h

theorem preserves (faith : M.Faithful) (full : M.Full) (covers : M.Covers) :
    M.PreservesRExact N := by
  refine M.preservesRExact_of N full covers ?_ ?_
  · intro x y f hf
    rw [faith (hf.trans M.map_zero.symm), N.map_zero]
  · intro x y p hp
    obtain ⟨k, i, hi, hi'⟩ := h.kernels p
    exact ⟨k, i, ⟨hi, hp⟩, hi', h.epis p hp⟩

theorem extend (faith : M.Faithful) (full : M.Full) (covers : M.Covers) :
    ∃ E : M.Extension N, E.F.Exact := by
  obtain ⟨E, _⟩ := M.extend_rexact N full covers (h.preserves faith full covers)
  exact ⟨E, E.exact_of full covers h.kernels⟩

end ExactTest
end Envelope

namespace Chart

variable {G C : Stage} [G.Full] {P : Palette G} (D : Chart P)

/-- Every regular cut can be realized. -/
def Filled : Prop :=
  ∀ (y : P.Expr) (U), (D.d y).reg U →
    ∃ x z i p, D.SatMono x y i ∧ D.StrictEpi y z p ∧ i.range = U ∧ p.ker = U

variable [Nonempty P.Expr] {x y z : P.Expr}

/-! ## Tightness and balance -/

theorem tightMono {i : D.seed.Hom x y} (hi : D.SatMono x y (D.model.map i)) :
    TightMono D.model i where
  injective := hi.injective
  lift {z} f hf := by
    let q := (D.model.map i).range.proj
    have hs : (D.model.map i).LExact q := ⟨hi.injective, (Cut.ker_proj _).symm⟩
    let g := hs.lift (D.model.map f) (Hom.range_le_ker.mp (hf.trans hs.exact.range.le))
    have he : D.model.map i ∘ₒ g = D.model.map f := hs.comp_lift _ _
    have hg : D.Integral z x g := hi.integral_comp.mp (he.symm ▸ D.integral_map f)
    exact ⟨hg.arrow, D.model_faithful he⟩

theorem tightEpi {p : D.seed.Hom y z} (hp : D.StrictEpi y z (D.model.map p)) :
    TightEpi D.model p where
  surjective := hp.surjective
  desc {x} f hf := by
    let k := (D.model.map p).ker.incl
    have hs : k.RExact (D.model.map p) := ⟨Cut.range_incl _, hp.surjective⟩
    let g := hs.desc (D.model.map f) (Hom.range_le_ker.mp (hs.exact.range.le.trans hf))
    have he : g ∘ₒ D.model.map p = D.model.map f := hs.desc_comp _ _
    have hg : D.Integral z x g := hp.integral_comp.mp (he.symm ▸ D.integral_map f)
    exact ⟨hg.arrow, D.model_faithful he⟩

namespace Filled

variable {D} (h : D.Filled)
include h

theorem balance : Balance D.model (fun x => (D.d x).d ⊤) where
  faithful := D.model_faithful
  add := D.d_pair_top
  le {x y} f hf :=
    Integral.top_le (e := ⟨D.model.map f, hf⟩) (D.integral_map f)
  iso {x y} f hf he := by
    have hi := Integral.isom_of_le (e := ⟨D.model.map f, hf⟩) (D.integral_map f) he
    exact ⟨_, hi.iso.inv_hom⟩
  realize {x y} f := by
    obtain ⟨k, q, i, p, hi, hp, ei, ep⟩ := h x _ (D.integral_map f).reg_ker
    refine ⟨k, q, hi.integral.arrow, hp.integral.arrow, D.tightMono hi,
      D.tightEpi hp, ei, ep, ?_⟩
    rw [hi.d_eq, ei, ← ep]
    exact hp.d_eq.symm

abbrev regular : D.seed.Regular := h.balance.regular

theorem tightMono_iff (i : D.seed.Hom x y) :
    TightMono D.model i ↔ D.SatMono x y (D.model.map i) := by
  refine ⟨fun hi => (D.integral_map i).satMono_of_le hi.injective ?_, D.tightMono⟩
  obtain ⟨k, q, j, p, hj, hp, ej, ep⟩ := h y _ (D.integral_map i).reg_range
  rw [← ej, ← hj.d_eq]
  apply h.balance.kernel_le (i := hj.integral.arrow) (j := i) (f := hp.integral.arrow)
  · exact (h.balance.kernel_iff ..).mpr ⟨D.tightMono hj, ej.trans ep.symm⟩
  · exact (h.balance.kernel_iff ..).mpr ⟨hi, ep.symm⟩

theorem tightEpi_iff (p : D.seed.Hom y z) :
    TightEpi D.model p ↔ D.StrictEpi y z (D.model.map p) := by
  refine ⟨fun hp => (D.integral_map p).strictEpi_of_le hp.surjective ?_, D.tightEpi⟩
  obtain ⟨k, _, i, _, hi, -, ei, -⟩ := h y _ (D.integral_map p).reg_ker
  rw [← ei, ← hi.d_eq]
  have hk := (h.balance.kernel_iff hi.integral.arrow p).mpr ⟨D.tightMono hi, ei⟩
  exact (h.balance.eq hk hp).ge

/-! ## The abelian envelope -/

variable (M : h.regular.Envelope C)

theorem lexact_iff (i : D.seed.Hom x y) (f : D.seed.Hom y z) :
    (M.map i).LExact (M.map f) ↔
      D.SatMono x y (D.model.map i) ∧ (D.model.map i).Exact (D.model.map f) := by
  rw [h.balance.lexact_iff M, h.tightMono_iff, Hom.Exact]

theorem surjective_iff (p : D.seed.Hom y z) :
    Surjective (M.map p) ↔ D.StrictEpi y z (D.model.map p) :=
  (h.balance.surjective_iff M p).trans (h.tightEpi_iff p)

/-- Every regular cut is witnessed by a short exact sequence in the envelope. -/
theorem short {U} (hu : (D.d y).reg U) :
    ∃ (x z : P.Expr) (i : D.seed.Hom x y) (p : D.seed.Hom y z),
      (M.map i).Short (M.map p) ∧
      (D.model.map i).range = U ∧ (D.d y).d U = (D.d x).d ⊤ := by
  obtain ⟨x, z, i, p, hi, hp, ei, ep⟩ := h y U hu
  have he := (h.lexact_iff M hi.integral.arrow hp.integral.arrow).mpr ⟨hi, ei.trans ep.symm⟩
  exact ⟨x, z, _, _, ⟨he.injective, he.exact, (h.surjective_iff M _).mpr hp⟩,
    ei, ei ▸ hi.d_eq.symm⟩

theorem exactTest : ExactTest M.toModel D.model where
  kernels f := by
    obtain ⟨_, _, k⟩ := h.balance.exists_kernel f
    exact ⟨_, _, M.kernel k, ((h.balance.kernel_iff ..).mp k).2⟩
  epis _ := h.balance.surjective M

/-- Exact extension to the envelope. -/
theorem extend [Generators] :
    ∃ E : M.toModel.Extension D.model, E.F.Exact :=
  (h.exactTest M).extend M.faithful M.full M.covers

/-- For this stage, model and functor, it remains to verify the
recognition criterion. -/
theorem gate (hc : D.Closed) (E : M.toModel.Extension D.model) :
    Gate D E.F M.obj E.link where
  closed := hc
  cover := M.covers
  subobject U := by
    obtain ⟨_, f, hf, he⟩ := M.cut U
    exact ⟨_, ⟨(M.map f).subIso (M.mono hf) he⟩⟩
  vol := M.vol
  faithful := by
    intro i j f g e
    obtain ⟨f, rfl⟩ := M.full f
    obtain ⟨g, rfl⟩ := M.full g
    exact congrArg M.map (D.model_faithful ((E.rel f).symm.trans (e.trans (E.rel g))))
  integral i j g := by
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨f, rfl⟩ := M.full f
      exact (E.rel f).symm ▸ D.integral_map f
    · exact fun hg => ⟨_, E.rel hg.arrow⟩
  additive {_ _ _ f g} hs := by
    obtain ⟨_, rfl⟩ := M.full f
    obtain ⟨_, rfl⟩ := M.full g
    exact h.balance.d_short M hs
  range {i j f} hf := by
    obtain ⟨f, rfl⟩ := M.full f
    have e : (E.link i).map (E.link j) (M.map f) = _ := E.rel f
    rw [e]
    exact (D.integral_map f).le_range ((h.balance.injective_iff M f).mp hf)
  surj {i j f} hf hg he := by
    obtain ⟨f, rfl⟩ := M.full f
    have e : (E.link i).map (E.link j) (M.map f) = _ := E.rel f
    rw [e] at hg
    have hb : Bijective (D.model.map f) := ⟨(h.balance.injective_iff M f).mp hf, hg⟩
    have hi := Integral.isom_of_le (e := ⟨_, hb⟩) (D.integral_map f) he
    exact (h.surjective_iff M f).mpr hi.strictEpi
  realizable {j U} hu := by
    obtain ⟨i, k, f, p, hs, e, ed⟩ := h.short M hu
    have ef : (E.link i).map (E.link j) (M.map f) = _ := E.rel f
    exact ⟨i, k, _, _, hs, (congrArg Hom.range ef).trans e, ed⟩

end Filled
end Chart

/-! ## Tensors -/

namespace Palette.TensorData

variable {G : Stage} [G.Full] [G.Tensor] {P : Palette G} (T : P.TensorData)

/-- What we need from a tensor structure on a filled chart:
legality, a mass formula and preservation of saturated monos
and strict epis on tensoring. -/
structure Reliable (D : Chart P) : Prop extends T.Legal D where
  mass (x y) : (D.d (T.mul.obj x y)).d ⊤ =
    (D.d x).d ⊤ * (P.obj y).vol + (P.obj x).vol * (D.d y).d ⊤
  satMono {x x' f} : D.SatMono x x' f → ∀ y,
    D.SatMono _ _ (T.mul.map x y x' y f (P.obj y).id)
  strictEpi {x x' f} : D.StrictEpi x x' f → ∀ y,
    D.StrictEpi _ _ (T.mul.map x y x' y f (P.obj y).id)

end Palette.TensorData

namespace Chart.Filled

variable {G C : Stage} [G.Full] [G.Tensor] [G.TensorFlat]
  {P : Palette G} [Nonempty P.Expr] {D : Chart P} (h : D.Filled)
  (M : h.regular.Envelope C)
  {T : P.TensorData} (ht : T.Reliable D)

theorem testRight (y : D.seed.Obj) :
    letI := ht.toLegal.tensor
    ExactTest M.toModel (M.toModel.pre (D.seed.tensRight y)) := by
  let := ht.toLegal.tensor
  let e := ht.toLegal.induce
  let R := D.seed.tensRight y
  have sq {x z} (f : D.seed.Hom x z) :
      Sq (D.model.map (R.map f)) (D.model.map f ⊗ₕ (P.obj y).id)
        (T.mul.iso x y).hom (T.mul.iso z y).hom :=
    (e.sq f (D.seed.id y)).flip
  refine ⟨?_, ?_⟩
  · intro x z f
    obtain ⟨k, i, hi⟩ := h.balance.exists_kernel f
    have hm := (h.balance.lexact_iff_kernel M i f).mpr hi
    obtain ⟨hs, he⟩ := (h.lexact_iff M i f).mp hm
    have hg : (D.model.map i).LExact (D.model.map f) := ⟨hs.injective, he⟩
    have hg' := hg.tens_id (P.obj y).flat
    have he' := ((sq i).hinv.lexact (sq f).hinv hg').exact
    have hm' := (h.lexact_iff M (R.map i) (R.map f)).mpr ⟨ht.satMono hs y, he'⟩
    exact ⟨k, i, hm.exact, hm'.exact⟩
  · intro x z f hf
    exact (h.surjective_iff M (R.map f)).mpr
      (ht.strictEpi ((h.surjective_iff M f).mp hf) y)

end Chart.Filled

namespace Envelope.Realization

variable {A : AC} [A.C.Tensor] [A.G.Tensor] [A.G.TensorFlat] [A.G.TensorVol] [A.η.Monoidal]
  {P : Palette A.G} {D : Chart P} (R : Realization A D)

/-- It remains to verify the tensor upgrade to an AC, once we have the
tensor and comparisons on the envelope. Flatness for generators is an
input; general tensor properties follow using the generation property. -/
theorem finishTensor
    (inj : ∀ n : ℕ, Injective ((n+1) • A.G.unit.id))
    (gen : ∀ {X}, TF X → ∃ x, Nonempty (X ≅ₒ R.obj x))
    (flat : ∀ x, (R.obj x).Flat)
    {T : P.TensorData} (ht : T.Reliable D)
    (u : R.obj T.unit ≅ₒ A.C.unit)
    (hu : (R.link T.unit).relIso A.η.unitLink u T.unitIso)
    (t : ∀ x y, R.obj (T.mul.obj x y) ≅ₒ R.obj x ⊗ₒ R.obj y)
    (htens : ∀ x y, (R.link _).relIso ((R.link x).tens (R.link y)) (t x y) (T.mul.iso x y)) :
    ∃ U : A.TensorOver, letI := U.toTensor; R.Tensor T := by
  have fu := (R.free T.unit).of_injective u.symm.hom u.symm.injective
  have ft {X Y : A.C.Obj} (hx : TF X) (hy : TF Y) : TF (X ⊗ₒ Y) := by
    obtain ⟨x, ⟨e⟩⟩ := gen hx
    obtain ⟨y, ⟨f⟩⟩ := gen hy
    let g := (e.tens f).trans (t x y).symm
    exact (R.free _).of_injective g.hom g.injective

  have fl {X : A.C.Obj} (hx : TF X) : X.Flat := by
    obtain ⟨x, ⟨e⟩⟩ := gen hx
    exact (flat x).of_iso e.symm
  have vol x : (R.obj x).vol = (P.obj x).vol :=
    (R.bundle x).vol_obj
  have d {X Y : A.C.Obj} (hx : TF X) (hy : TF Y) :
      A.degree (X ⊗ₒ Y) = A.degree X * Y.vol + X.vol * A.degree Y := by
    obtain ⟨x, ⟨e⟩⟩ := gen hx
    obtain ⟨y, ⟨f⟩⟩ := gen hy
    let g := (e.tens f).trans (t x y).symm
    rw [A.degree_iso g, A.degree_iso e, A.degree_iso f,
      e.vol_eq, f.vol_eq, vol, vol, R.degree, R.degree, R.degree]
    exact ht.mass x y
  have da {X : A.C.Obj} (hx : TF X) (Y : A.C.Obj) :
      A.degree (X ⊗ₒ Y) = A.degree X * Y.vol + X.vol * A.degree Y := by
    obtain ⟨Z, hz, p, hp⟩ := A.exists_cover Y
    have hs : p.ker.incl.Short p := ⟨p.ker.incl_injective, p.ker.range_incl, hp⟩
    have e := A.degree_short (hs.id_tens (fl hx))
    rw [d hx (hz.sub _), d hx hz, hs.vol, ← A.degree_short hs,
      mul_add, mul_add, add_add_add_comm] at e
    exact add_left_cancel e

  let U : A.TensorOver :=
    { tf_unit := fu
      tf_tens := ft
      flat := fl
      degree_tens := da
      unit_injective := inj }
  let := U.toTensor
  exact ⟨U, ⟨⟨u, _, hu⟩, rfl⟩, fun x y => ⟨⟨t x y, _, htens x y⟩, rfl⟩⟩

end Envelope.Realization

namespace Chart.Filled

variable [Generators] {G C : Stage} [G.Full] [G.Bounded] [C.Bounded]
  {P : Palette G} [Nonempty P.Expr] {D : Chart P} (h : D.Filled)
  (M : h.regular.Envelope C)

include M

/-- Passage from the regular abelian envelope to an arithmetic
category, realizing even the tensors. -/
theorem build (hc : D.Closed) :
    ∃ (A : AC.Over G) (R : Realization A.toAC D),
      (∀ B : A.toAC.Bundle, ∃ x, Nonempty (B ≅ᵦ R.bundle x)) ∧
      ∀ [G.Tensor] [G.TensorFlat] [G.TensorVol]
        (_ : ∀ n : ℕ, Injective ((n+1) • G.unit.id))
        (T : P.TensorData), T.Reliable D →
          ∃ U : A.Tensor, letI := U.toTensor; R.Tensor T := by
  obtain ⟨E, _⟩ := h.extend M
  have a := h.gate M hc E
  refine ⟨a.over, a.realization, fun B => ?_, ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := a.all_tf B.free
    exact ⟨x, ⟨B.ofIso _ e⟩⟩
  intro _ _ _ inj T ht
  let := ht.toLegal.tensor
  let := ht.toLegal.monoidal
  obtain ⟨_, ⟨_⟩⟩ := M.toModel.tensor_exists M.full M.covers
    (fun y => (h.testRight M ht y).preserves M.faithful M.full M.covers)
  obtain ⟨_, t⟩ := E.monoidal_exists (.inl M.covers) (.inl ⟨M.full, M.covers⟩)

  have flat (y : D.seed.Obj) : (M.obj y).Flat :=
    M.toModel.flat_of_right y M.full M.covers (h.testRight M ht y).kernels
  exact a.realization.finishTensor inj (fun hX => a.all_tf hX) flat ht
    M.toModel.unitIso t.unit M.toModel.tensIso t.tens

end Chart.Filled
end OAI.NumberTheory.BSD
