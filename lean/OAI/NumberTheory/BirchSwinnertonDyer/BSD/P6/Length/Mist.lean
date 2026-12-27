module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Fog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Local degree two, compact coefficients over a tight ring

Extend the finite order formula (`card_H2_local`) to an actual isomorphism
with the maximal cyclotomic quotient. For cyclotomic modules push out a
generator with coefficients in R.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common CRep Patch Function _root_.CategoryTheory CategoryTheory IsLocalRing
open Nat (Primes)

variable {R F : Type} [CommRing R] [NontriviallyNormedField F] [LocalFld F]
    {M N : CRep R (GalAbs F)}

theorem local_limit [CompactSpace M] (s : M.Spool) (i : ℤ) :
    IsTowerLimit (fun n => (s.t n).H i) (fun n => (s.f n).H i) :=
  have := s.disc
  have := s.finite
  s.hLimit i (fun n => (s.obj n).finite_H_local _)

omit [LocalFld F] in
private theorem top_comp {L : CRep R (GalAbs F)}
    (f : L ⟶ M) (g : M ⟶ N) (x : L.H 2) :
    (f ≫ g).H 2 x = g.H 2 (f.H 2 x) := by
  rw [CRep.Hom.H_comp]; rfl

section
variable [TopologicalSpace R] [Tight R]
    [Module.Finite R M] [IsModuleTopology R M]

theorem local_high (i : ℤ) (hi : 2 < i) : Subsingleton (M.H i) :=
  have := Tight.compact_module R M
  let s := M.layerSpool
  have := s.disc
  have := s.finite
  ⟨fun _ _ => (local_limit s i).ext fun n => ((s.obj n).subsingleton_H_local i hi).allEq ..⟩

theorem local_onto [Module.Finite R N] [IsModuleTopology R N] (f : M ⟶ N) (hf : Surjective f) :
    Surjective (f.H 2) :=
  have := kerTopology f
  have := local_high (M:=f.ker) (2+1) (by decide)
  fun x => (((CRep.Hom.tight_ker hf).exact₃ 2).ex x).mp (Subsingleton.elim ..)
end

variable (p : Primes) [Algebra ℤ_[p] R]

/-- The action is cyclotomic. -/
def Mist (M : CRep R (GalAbs F)) :=
  ∀ g x, M.ρ g x = algebraMap ℤ_[p] R (cyc F p g) • x

namespace Mist

theorem card [Finite M] [DiscreteTopology M] (h : Mist p M) :
    Nat.card (M.H 2) = Nat.card M := by
  have hb : M.fog p = ⊥ := bot_unique (M.fog_le p fun g x => sub_eq_zero.mpr (h g x))
  exact (M.card_H2_local p).trans (Nat.card_congr (Submodule.quotEquivOfEqBot _ hb).toEquiv)

omit [LocalFld F] in
theorem of_surj (h : Mist p M) {f : M ⟶ N} (hf : Surjective f) : Mist p N := by
  intro g y
  obtain ⟨x,rfl⟩ := hf y
  rw [← f.comm, h, map_smul]

omit [LocalFld F] in
private theorem stable (h : Mist p M) (S : Submodule R M) : M.Stable S :=
  fun g _ hx => by rw [Submodule.mem_comap,h]; exact S.smul_mem _ hx


private theorem card_check {X Y : Type} [Finite X] [Finite Y] {f : X → Y}
    (h : Nat.card X = Nat.card Y) : Function.Injective f ↔ Surjective f := by
  obtain ⟨e⟩ := Finite.card_eq.mp h
  exact Finite.injective_iff_surjective_of_equiv e

private theorem inject [Finite M] [DiscreteTopology M] [Finite N] [DiscreteTopology N]
    (h : Mist p M) (h' : Mist p N) (f : M ⟶ N) (i : Function.Injective f) :
    Function.Injective (f.H 2) := by
  have := M.finite_H_local 2
  have := N.finite_H_local 2
  have ses := f.strictSES_coker i
  have : Finite f.coker := Finite.of_surjective _ ses.surjective
  have : DiscreteTopology f.coker := by
    change DiscreteTopology (N ⧸ f.hom.range)
    refine ⟨bot_unique (fun s _ => ?_)⟩
    exact isOpen_discrete (f.hom.range.mkQ ⁻¹' s)
  let g := f.cokerπ
  let A := (f.H 2).hom
  have ex : Exact A (g.H 2) := (ses.exact₂ 2).ex
  have ex' : Exact A.range.subtype (g.H 2).hom :=
    fun x => (ex x).trans ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩
  have e := card_of_exact ex' A.range.subtype_injective
    (surjective_H_local_two g ses.surjective)
  rw [h'.card p, (h'.of_surj p ses.surjective).card p,
    card_of_exact f.exact_cokerπ i ses.surjective, ← h.card p] at e
  have j := (card_check (Nat.eq_of_mul_eq_mul_right Nat.card_pos e)).mpr
    (LinearMap.surjective_rangeRestrict A)
  exact fun _ _ k => j (Subtype.ext k)

section
variable [TopologicalSpace R] [Tight R]

variable (R F) in
private abbrev source : CRep R (GalAbs F) :=
  .of (W:=R)
    { toFun := fun g => LinearMap.lsmul R R (algebraMap ℤ_[p] R (cyc F p g))
      map_one' := by simp; exact LinearMap.ext (one_smul _)
      map_mul' := by intro a b; simp; exact LinearMap.ext (mul_smul _ _) }
    (((Tight.continuous (algebraMap ℤ_[p] R)).comp
      (Units.continuous_val.comp ((cyc_continuous F p).comp continuous_fst))).mul continuous_snd)

local notation "C" => source R F p

omit [LocalFld F] in private theorem lit : Mist p C := fun _ _ => rfl

private abbrev reduce := mkQ (X:=C) (maximalIdeal R) ((lit (R:=R) (F:=F) p).stable p _)


private theorem bright : ∃ w : (C).H 2, (reduce p).H 2 w ≠ 0 := by
  let Q := (C).quotient _ ((lit (R:=R) (F:=F) p).stable p (maximalIdeal R))
  let f : C ⟶ Q := reduce p
  have s : Surjective f := surjective_mkQ _ _
  have : Finite Q := by
    change Finite (R ⧸ maximalIdeal R)
    simpa using Tight.finite_level R 1
  have : Nontrivial Q := (inferInstance : Nontrivial (ResidueField R))
  have := Tight.t2_module R Q
  have := Q.finite_H_local 2
  have : Nontrivial (Q.H 2) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [((lit p).of_surj p s).card p]; exact Finite.one_lt_card)
  obtain ⟨y,hy⟩ := exists_ne (0:Q.H 2)
  obtain ⟨w,rfl⟩ := local_onto f s y
  exact ⟨w,hy⟩

variable [IsModuleTopology R M]

private def line (h : Mist p M) (x : M) : C ⟶ M where
  hom := LinearMap.toSpanSingleton R M x
  comm g r := by rw [lit p,h,map_smul]
  cont := IsModuleTopology.continuous_of_linearMap _

private def ray (h : Mist p M) (w : (C).H 2) : M →ₗ[R] M.H 2 where
  toFun x := (line p h x).H 2 w
  map_add' x y := by
    have e : line p h (x+y) = line p h x + line p h y := hom_ext fun r => smul_add (r:R) x y
    rw [e,Hom.H_add]; rfl
  map_smul' a x := by
    have e : line p h (a • x) = a • line p h x := hom_ext fun r => smul_comm (r:R) a x
    rw [e,Hom.H_smul]; rfl

omit [LocalFld F] in
private theorem natural [IsModuleTopology R N]
    (h : Mist p M) (h' : Mist p N) (w : (C).H 2)
    (f : M ⟶ N) (x : M) :
    f.H 2 (ray p h w x) = ray p h' w (f x) := by
  have e : line p h x ≫ f = line p h' (f x) := hom_ext fun r => map_smul f.hom (r:R) x
  exact (top_comp _ f w).symm.trans (by rw [e]; rfl)

private theorem ray_finite [Finite M] (h : Mist p M)
    {w : (C).H 2} (hw : (reduce p).H 2 w ≠ 0) :
    Bijective (ray p h w) := by
  have := Tight.t2_module R M
  have := M.finite_H_local 2
  suffices hi : Function.Injective (ray p h w) from
    ⟨hi,(card_check (h.card p).symm).mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  let f := line p h x
  let S := LinearMap.ker f.hom
  let Q := (C).quotient S ((lit p).stable p _)
  let i : Q ⟶ M := liftQ _ _ f le_rfl
  let g : C ⟶ Q := mkQ _ _
  have s : Surjective g := surjective_mkQ _ _
  have j : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    intro y
    obtain ⟨r,rfl⟩ := s y
    exact (fun h => (Submodule.Quotient.mk_eq_zero S).mpr h)
  have : Finite Q := Finite.of_injective i j
  have := Tight.t2_module R Q
  have h0 : g.H 2 w = 0 := by
    apply inject p ((lit p).of_surj p s) h i j
    rw [map_zero, ← top_comp, show g ≫ i = f from hom_ext fun _ => rfl]
    exact hx
  by_contra ne
  have hS : S ≤ LinearMap.ker (reduce p).hom := by
    intro r hr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact fun u => ne (u.smul_eq_zero.mp hr)
  let a : Q ⟶ _ := liftQ _ _ (reduce p) hS
  apply hw
  rw [← show g ≫ a = reduce p from hom_ext fun _ => rfl, top_comp,h0,map_zero]

theorem equiv [Module.Finite R M] (h : Mist p M) : Nonempty (M ≃ₗ[R] M.H 2) := by
  obtain ⟨w,hw⟩ := bright (F:=F) (R:=R) p
  have := Tight.compact_module R M
  let s := M.layerSpool
  have := s.finite
  have := s.disc
  have := fun n => Tight.isModuleTopology_finite R (s.obj n)
  have mn (n) := h.of_surj p (s.onto n)
  have b (n) := ray_finite p (mn n) hw
  have sq (n) := natural p h (mn n) w (s.f n)
  have lim := local_limit s 2
  refine ⟨LinearEquiv.ofBijective (ray p h w) ⟨?_,?_⟩⟩
  · intro x y e
    exact s.sep fun n => (b n).1 (by rw [← sq, ← sq, e])
  · intro z
    choose x hx using fun n => (b n).2 ((s.f n).H 2 z)
    obtain ⟨y,hy⟩ := s.limit.exists_lift x (fun n => (b n).1 (by
      rw [← natural p (mn (n+1)) (mn n), hx,hx,lim.comm]))
    exact ⟨y,lim.ext fun n => by rw [sq,hy,hx]⟩

end

omit [LocalFld F] in
theorem fog_stable (M : CRep R (GalAbs F)) : M.Stable (M.fog p) := by
  intro g x hx
  rw [Submodule.mem_comap, ← sub_add_cancel (M.ρ g x) _]
  exact (M.fog p).add_mem (M.mem_fog p g x) ((M.fog p).smul_mem _ hx)

/-- Maximal cyclotomic quotient. -/
abbrev target (M : CRep R (GalAbs F)) := M.quotient _ (fog_stable p M)
abbrev π (M : CRep R (GalAbs F)) : M ⟶ target p M := mkQ _ _

omit [LocalFld F] in
theorem target_lit : Mist p (target p M) := by
  intro g y
  obtain ⟨x,rfl⟩ := (show Surjective (π p M) from surjective_mkQ _ _) y
  rw [← (π p M).comm, ← map_smul, ← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (M.mem_fog p g x)

variable [TopologicalSpace R] [Tight R]
    [Module.Finite R M] [IsModuleTopology R M]

private theorem target_finite [Finite M] :
    Function.Injective ((π p M).H 2) := by
  have := Tight.t2_module R M
  have s : Surjective (π p M) := surjective_mkQ _ _
  have := Finite.of_surjective _ s
  have := Tight.t2_module R (target p M)
  have := M.finite_H_local 2
  have := (target p M).finite_H_local 2
  exact (card_check ((M.card_H2_local p).trans ((target_lit p).card p).symm)).mpr
    (local_onto _ s)

theorem target_bij : Bijective ((π p M).H 2) := by
  refine ⟨fun x y e => ?_, local_onto _ (surjective_mkQ _ _)⟩
  have := Tight.compact_module R M
  let s := M.layerSpool
  have := s.disc
  have := s.finite
  apply (local_limit s 2).ext
  intro n
  let f := s.f n
  have := Tight.isModuleTopology_finite R (s.obj n)
  let g : target p M ⟶ target p (s.obj n) :=
    liftQ _ _ (f ≫ π p _) (fun x hx =>
      (Submodule.Quotient.mk_eq_zero _).mpr (show f x ∈ (s.obj n).fog p by
        rw [← M.map_fog p (s.f n) (s.onto n)]
        exact ⟨x,hx,rfl⟩))
  apply target_finite p
  rw [← top_comp, ← top_comp, show s.f n ≫ π p _ = π p M ≫ g from hom_ext fun _ => rfl,
    top_comp, top_comp, e]

end Mist

variable [TopologicalSpace R] [Tight R]
    (M) [Module.Finite R M] [IsModuleTopology R M]

theorem local_fog : Nonempty ((M.H 2) ≃ₗ[R] (M ⧸ M.fog p)) := by
  obtain ⟨e⟩ := (Mist.target_lit (M:=M) p).equiv p
  exact ⟨(LinearEquiv.ofBijective ((Mist.π p M).H 2).hom (Mist.target_bij p)).trans e.symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
