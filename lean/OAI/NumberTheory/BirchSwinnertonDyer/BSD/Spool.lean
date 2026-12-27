module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Milnor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Mag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice

/-!
# Compact passage in continuous and arch-relative cohomology

Passage to the limit over finite quotients of coefficients.
We also record exact sequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.CRep

open Common P6.Patch _root_.CategoryTheory CategoryTheory _root_.HomologicalComplex HomologicalComplex Function
open Nat (Primes)

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]


/-- A separating tower of finite continuous quotients. -/
structure Spool (X : CRep R G) where
  obj : ℕ → CRep R G
  finite (n) : Finite (obj n)
  disc (n) : DiscreteTopology (obj n)
  f (n) : X ⟶ obj n
  onto (n) : Surjective (f n)
  sep {x y} : (∀ n, f n x = f n y) → x = y
  t (n) : obj (n+1) ⟶ obj n
  step (n) (x : X) : t n (f (n+1) x) = f n x

namespace Spool
variable {X : CRep R G} (s : X.Spool)

/-- Restrict action. -/
abbrev res {H : Type} [Group H] [TopologicalSpace H]
    (u : H →ₜ* G) : (X.res u).Spool where
  obj n := (s.obj n).res u
  finite n := s.finite n
  disc n := s.disc n
  f n := (s.f n).res u
  onto n := s.onto n
  sep := s.sep
  t n := (s.t n).res u
  step n := s.step n

theorem surj_t (n) : Surjective (s.t n) := by
  intro y
  obtain ⟨x,rfl⟩ := s.onto n y
  exact ⟨_,s.step n x⟩

variable [IsTopologicalGroup G]

theorem surj_cochains (n) (i : ℤ) : Surjective ((s.t n).cochains.f i) := by
  have := s.disc
  exact ((s.t n).strictSES_ker (s.surj_t n)).cochains.f i |>.surj

variable [CompactSpace X]

omit [IsTopologicalGroup G] in
theorem limit : IsTowerLimit (fun n => s.t n) (fun n => s.f n) :=
  have := s.disc
  .of_compact s.step s.sep s.onto (fun n => (s.f n).cont)

private theorem neg (X : CRep R G) (j : ℕ) :
    Subsingleton (X.cochains.X (.negSucc j)) :=
  ModuleCat.isZero_iff_subsingleton.mp (cochains_isZero_neg (by omega))

theorem cochainLimit (i : ℤ) : IsTowerLimit
    (fun n => (s.t n).cochains.f i)
    (fun n => (s.f n).cochains.f i) := by
  cases i with
  | ofNat j =>
    have := s.disc
    exact s.limit.continuousMap (B := Fin j → G) (fun n => (s.f n).cont)
      (fun n => (s.t n).cont)
  | negSucc j =>
    have := neg X j
    have := fun n => neg (s.obj n) j
    exact .of_subsingleton

theorem hLimit (i : ℤ) (hf : ∀ n, Finite ((s.obj n).H (i-1))) :
    IsTowerLimit (fun n => (s.t n).H i) (fun n => (s.f n).H i) :=
  @tower_homology _ _ _ _ _ _ s.cochainLimit s.surj_cochains _ hf

end Spool

theorem stable_smul (X : CRep R G) (I : Ideal R) :
    X.Stable (I • ⊤) := fun g => by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

variable [TopologicalSpace R] [Tight R]

/-- Tower from maximal-ideal filtration. -/
def layerSpool (X : CRep R G) [Module.Finite R X] [IsModuleTopology R X] :
    X.Spool where
  obj n := X.quotient (Tight.layer R X n) (X.stable_smul _)
  finite := Tight.finite_layer R X
  disc := Tight.discrete_layer R X
  f _ := mkQ _ _
  onto _ := surjective_mkQ _ _
  sep h := (Tight.layer_embedding R X).injective (funext h)
  t n := liftQ _ _ (mkQ _ _) (fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr
    (Tight.layer_antitone R X (Nat.le_succ n) hx))
  step _ _ := rfl

variable {X Y Z : CRep R G}
    [Module.Finite R X] [IsModuleTopology R X]
    [Module.Finite R Y] [IsModuleTopology R Y]
    [Module.Finite R Z] [IsModuleTopology R Z]

theorem StrictSES.of_tight {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Injective f) (hex : Function.Exact f g) (hg : Surjective g) :
    StrictSES f g := by
  have := Tight.compact_module R X
  have := Tight.compact_module R Y
  have := Tight.t2_module R Y
  have := Tight.t2_module R Z
  have e := (Tight.layer_embedding R Y).isEmbedding
  have := Tight.finite_layer R Y
  have := Tight.discrete_layer R Y
  have := e.secondCountableTopology
  have : TotallyDisconnectedSpace Y :=
    ⟨(e.isTotallyDisconnected_image).mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  exact ⟨hf, hex, (f.cont.isClosedEmbedding hf).isInducing,
    exists_profinite_section g.cont (IsModuleTopology.isOpenMap_of_surjective hg) hg⟩

omit [Module.Finite R Y] [IsModuleTopology R Y] in
theorem kerTopology (f : X ⟶ Y) : IsModuleTopology R f.ker :=
  have := Tight.t2_module R X
  Tight.isModuleTopology R (LinearMap.ker f.hom)

theorem Hom.tight_ker {f : X ⟶ Y} (hf : Surjective f) : StrictSES f.kerι f :=
  have := kerTopology f
  .of_tight Subtype.val_injective f.exact_kerι hf

end BSD.Common.CRep

namespace BSD.P6.Length
open Common Patch _root_.CategoryTheory CategoryTheory Function
open Nat (Primes)

variable {S : Finset Primes}
    {R : Type} [CommRing R]
    {X Y Z : CRep R (GalS ℚ S)}

/-- Action on plus H². -/
abbrev plusTwo (f : X ⟶ Y) := (f.plusH 2).hom

open _root_.CochainComplex CochainComplex CochainComplex.mappingFiber in
theorem plusCochainLimit (s : X.Spool) [CompactSpace X] (j : ℤ) :
    IsTowerLimit (fun n => (s.t n).plusComplex.f j) (fun n => (s.f n).plusComplex.f j) := by
  let α := GalS.loc S (Ref.canon ℚ) (Place.infinite ratInf)
  have h : j-1+1=j := sub_add_cancel _ _
  refine ((s.cochainLimit j).prod ((s.res α).cochainLimit (j-1))).of_equiv
    (termEquiv X.toLeft _ _ h).toEquiv
    (fun n => (termEquiv (s.obj n).toLeft _ _ h).toEquiv) ?_ ?_
  · intro n b
    have k := (CRep.leftRes R S).naturality (s.f n)
    exact Prod.ext (fst_map_f (h:=k) ..) (snd_map_f (h:=k) ..)
  · intro n b
    have k := (CRep.leftRes R S).naturality (s.t n)
    exact Prod.ext (fst_map_f (h:=k) ..) (snd_map_f (h:=k) ..)

private theorem plusLimit' (s : X.Spool) [CompactSpace X]
    (i : ℤ) (hf : ∀ n, Finite ((s.obj n).plusH (i-1))) :
    IsTowerLimit (fun n => (s.t n).plusH i) (fun n => (s.f n).plusH i) := by
  refine @tower_homology R _ (fun n => (s.obj n).plusComplex)
    (fun n => (s.t n).plusComplex) X.plusComplex (fun n => (s.f n).plusComplex)
    (plusCochainLimit s) ?_ i hf
  intro n j
  have := s.disc
  exact (((s.t n).strictSES_ker (s.surj_t n)).plusComplex.f j).surj

variable {p : Primes} [TopologicalSpace R] [Tight R] [Algebra ℤ_[p] R]
    (hp : p ∈ S)

include hp

theorem adm_tight (X : CRep R (GalS ℚ S)) [Finite X] : Admissible S X := by
  obtain ⟨n,hn⟩ := Tight.torsion R X p.val
  exact KilledBy.admissible
    (fun x => by rw [← Nat.cast_smul_eq_nsmul R,Nat.cast_pow]; exact Module.mem_annihilator.mp hn x)
    ((SupportedOn.prime hp).pow n)

theorem spoolPrFinite (s : X.Spool) (n) : (s.obj n).PrFinite :=
  have := s.finite
  have := s.disc
  (s.obj n).prFinite (adm_tight hp _)

variable [Module.Finite R X] [IsModuleTopology R X]

theorem plusLimit (s : X.Spool) (i : ℤ) :
    IsTowerLimit (fun n => (s.t n).plusH i) (fun n => (s.f n).plusH i) :=
  have := Tight.compact_module R X
  plusLimit' s i (fun n => (spoolPrFinite hp s n).finite _)

variable (X) in
theorem plusAmp (i : ℤ) (h₁ : i ≠ 1) (h₂ : i ≠ 2) :
    Subsingleton (X.plusH i) :=
  ⟨fun _ _ => (plusLimit hp X.layerSpool i).ext (fun n =>
    ((spoolPrFinite hp X.layerSpool n).amp i h₁ h₂).allEq ..)⟩

variable [Module.Finite R Y] [IsModuleTopology R Y]

theorem plusTwo_onto (f : X ⟶ Y) (hf : Surjective f) :
    Surjective (plusTwo f) :=
  have := CRep.kerTopology f
  have := plusAmp f.ker hp (2+1) (by decide) (by decide)
  fun y => (((CRep.Hom.tight_ker hf).plusComplex.exact₃ 2).ex y).mp (Subsingleton.elim ..)

end BSD.P6.Length

end OAI.NumberTheory.BirchSwinnertonDyer
