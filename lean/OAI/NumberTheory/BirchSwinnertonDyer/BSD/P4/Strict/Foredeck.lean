module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Plumb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.LatticeLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Clip

/-!
# Ordinary Selmer complexes

General setup over modules. Given a Plumb with local conditions
(submodules of H¹ defining Clips), we use:

* K: the strict complex, with finite conditions but none (strict)
  at infinity. Thus an extension of finite Clip by compact C.
* N: the non-strict complex, with both those and real conditions;
  an extension of real Clip by K.

Via Socket pullback, H¹ in either case is computed as the expected
submodule (in D¹ and G¹ respectively). This holds over the
integral lattice **and also** applies at reduced coefficients.

Also: termwise short exact sequences when the conditions pull
back on the left and push forward on the right.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Function

abbrev PMod (p : Nat.Primes) := ModuleCat.{0} ℤ_[p]
abbrev FG {p : Nat.Primes} (X : PMod p) := Module.Finite ℤ_[p] X

variable {p : Nat.Primes} {ι : Type} [Finite ι]
local notation "R" => ℤ_[p]

namespace Plumb
variable (X : Plumb ι (PMod p))

abbrev Gh (i : ℤ) := X.G.homology i
abbrev Bh (i : ℤ) := X.B.homology i
abbrev Ph (i : ℤ) := X.P.homology i
abbrev Ch (i : ℤ) := X.C.homology i
abbrev Dh (i : ℤ) := X.D.homology i

abbrev gb (i : ℤ) : X.Gh i →ₗ[R] X.Bh i :=
  (homologyMap X.arch i).hom

abbrev gp (i : ℤ) : X.Gh i →ₗ[R] X.Ph i :=
  (homologyMap X.tot.fin i).hom

abbrev dg (i : ℤ) : X.Dh i →ₗ[R] X.Gh i :=
  (homologyMap (mappingFiber.π X.arch) i).hom

abbrev cd (i : ℤ) : X.Ch i →ₗ[R] X.Dh i :=
  (X.tot.CD i).hom

abbrev dp (i : ℤ) : X.Dh i →ₗ[R] X.Ph i :=
  (X.tot.DP i).hom

abbrev bd (i : ℤ) : X.Bh i →ₗ[R] X.Dh (i+1) :=
  (X.tot.BD i _ rfl).hom

abbrev pc (i : ℤ) : X.Ph i →ₗ[R] X.Ch (i+1) :=
  (X.tot.PC i _ rfl).hom

lemma exact_bd_dg (i : ℤ) : Exact (X.bd i) (X.dg (i+1)) :=
  (mappingFiber.exact₁ X.arch i).ex

omit [Finite ι] in
lemma exact_dg_gb (i : ℤ) : Exact (X.dg i) (X.gb i) :=
  (mappingFiber.exact₂ X.arch i).ex

lemma exact_gb_bd (i : ℤ) : Exact (X.gb i) (X.bd i) :=
  (mappingFiber.exact₃ X.arch i).ex

lemma exact_pc_cd (i : ℤ) : Exact (X.pc i) (X.cd (i+1)) :=
  (mappingFiber.exact₁ X.tot.loc i).ex

lemma exact_cd_dp (i : ℤ) : Exact (X.cd i) (X.dp i) :=
  (mappingFiber.exact₂ X.tot.loc i).ex

lemma exact_dp_pc (i : ℤ) : Exact (X.dp i) (X.pc i) :=
  (mappingFiber.exact₃ X.tot.loc i).ex

lemma gp_dg (i : ℤ) (x : X.Dh i) :
    X.gp i (X.dg i x) = X.dp i x :=
  ConcreteCategory.congr_hom (homologyMap_comp (mappingFiber.π X.arch) X.tot.fin i).symm x

end Plumb

namespace Clip

variable {W : PMod p}

abbrev sub (U : Submodule R W) : ModuleCat.of R U ⟶ W := ModuleCat.ofHom U.subtype

instance (U : Submodule R W) : Mono (sub U) :=
  (ModuleCat.mono_iff_injective _).mpr U.subtype_injective

variable {P D : CochainComplex (PMod p) ℤ}
  (U : Submodule ℤ_[p] (P.homology 1))

abbrev leg : Clip (sub U) ⟶ P := Clip.ι _

abbrev isoOne : ((Clip (sub U)).homology 1) ≃ₗ[R] U :=
  (isoH (sub U)).toLinearEquiv

lemma leg_apply (x) : homologyMap (leg U) 1 x = (isoOne U x).val :=
  ConcreteCategory.congr_hom (isoH_hom_r (sub U)).symm x

lemma bij_leg (i : ℤ) (hi : i < 1) : Bijective (homologyMap (leg U) i) :=
  (ConcreteCategory.isIso_iff_bijective _).mp (isIsoH _ i hi)

lemma above_one (i : ℤ) (hi : 1 < i) :
    Subsingleton ((Clip (sub U)).homology i) :=
  ModuleCat.isZero_iff_subsingleton.mp ((Clip (sub U)).isZero_of_isLE 1 i hi)

variable (d : D ⟶ P)

/-- Adding one set of conditions. -/
abbrev pocket : Socket (PMod p) := ⟨_, _, _, d, leg U⟩

private lemma pb (i : ℤ) (hi : i ≤ 1) :
    IsPullback (homologyMap (pocket U d).kd i) (homologyMap (pocket U d).kf i)
      (homologyMap d i) (homologyMap (leg U) i) :=
  (pocket U d).isPullback (i-1) i (by omega)
    (letI := isIsoH (sub U) (i-1) (by omega); inferInstance)

lemma inj :
    Injective (homologyMap (pocket U d).kd 1) :=
  (ModuleCat.mono_iff_injective _).mp ((pb U d 1 le_rfl).mono_fst_of_mono inferInstance)

lemma bij (i : ℤ) (hi : i < 1) :
    Bijective (homologyMap (pocket U d).kd i) :=
  (ConcreteCategory.isIso_iff_bijective _).mp
    ((pb U d i hi.le).isIso_fst_of_isIso (isIsoH _ i hi))

private lemma aux {A B C X : PMod p} {a : A ⟶ X} {b : B ⟶ X} {u : C ⟶ A} {v : C ⟶ B}
    (h : IsPullback u v a b) (x : A) (y : B) (e : a x = b y) :
    ∃ c, u c = x := by
  let f : ModuleCat.of R R ⟶ A := ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ x)
  let g : ModuleCat.of R R ⟶ B := ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ y)
  have eq : f ≫ a = g ≫ b := by
    ext
    change a ((1 : R) • x) = b ((1 : R) • y)
    simpa using e
  exact ⟨_, (ConcreteCategory.congr_hom (h.lift_fst f g eq) (1 : R)).trans (one_smul R x)⟩

lemma image (x) :
    (∃ k, homologyMap (pocket U d).kd 1 k = x) ↔ homologyMap d 1 x ∈ U := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [← ModuleCat.comp_apply, (pb U d 1 le_rfl).w, ModuleCat.comp_apply, leg_apply]
    exact Subtype.prop _
  · intro h
    apply aux (pb U d 1 le_rfl) x ((isoOne U).symm ⟨_, h⟩)
    rw [leg_apply, LinearEquiv.apply_symm_apply]

end Clip

structure Foredeck (p : Nat.Primes) (ι : Type) [Finite ι] where
  X : Plumb ι (PMod p)
  F : Submodule ℤ_[p] (X.Ph 1)
  L : Submodule ℤ_[p] (X.Bh 1)

namespace Foredeck

variable (s : Foredeck p ι)

/-- Localization with finite conditions, strict at infinity. -/
abbrev strict := Clip.pocket s.F s.X.tot.loc
abbrev K := s.strict.K

/-- Localization at infinity alone, with conditions. -/
abbrev real := Clip.pocket s.L s.X.arch

/-- Both sets of conditions. The source leg is `real` localized via the global complex. -/
abbrev both := Clip.pocket s.F (s.real.kd ≫ s.X.tot.fin)
abbrev N := s.both.K

abbrev Kh (i : ℤ) := s.K.homology i
abbrev Nh (i : ℤ) := s.N.homology i

abbrev fill : s.strict.Hom s.both :=
  ⟨s.real.ck, 𝟙 _, 𝟙 _, by
    rw [Category.comp_id]
    exact s.real.ck_kd_assoc _, by simp⟩

lemma ses : IsSES s.fill.K (s.both.kd ≫ s.real.kf) :=
  s.fill.ses_kd s.real.ses (inferInstanceAs (IsIso (𝟙 _))) inferInstance

abbrev globalProj : s.N ⟶ s.X.G := s.both.kd ≫ s.real.kd

lemma fill_globalProj : s.fill.K ≫ s.globalProj =
    s.strict.kd ≫ mappingFiber.π s.X.arch := by
  rw [globalProj, ← Category.assoc, s.fill.kd, Category.assoc]
  rw [show s.fill.D = s.real.ck from rfl, s.real.ck_kd]

abbrev kd (i : ℤ) : s.Kh i →ₗ[R] s.X.Dh i :=
  (homologyMap s.strict.kd i).hom

abbrev kn (i : ℤ) : s.Kh i →ₗ[R] s.Nh i :=
  (homologyMap s.fill.K i).hom

abbrev ng (i : ℤ) : s.Nh i →ₗ[R] s.X.Gh i :=
  (homologyMap s.globalProj i).hom

lemma ng_kn (i : ℤ) (x) : s.ng i (s.kn i x) = s.X.dg i (s.kd i x) :=
  ConcreteCategory.congr_hom (homologyMap_square s.fill_globalProj i) x

lemma kd_inj : Injective (s.kd 1) := Clip.inj ..
lemma kd_bij {i : ℤ} (hi : i < 1) : Bijective (s.kd i) := Clip.bij _ _ i hi
lemma kd_image (x) : (∃ k, s.kd 1 k = x) ↔ s.X.dp 1 x ∈ s.F := Clip.image ..

lemma ng_inj : Injective (s.ng 1) := by
  rw [ng, globalProj, homologyMap_comp]
  exact (Clip.inj ..).comp (Clip.inj ..)

lemma ng_bij {i : ℤ} (hi : i < 1) : Bijective (s.ng i) := by
  rw [ng, globalProj, homologyMap_comp]
  exact (Clip.bij _ _ i hi).comp (Clip.bij _ _ i hi)

lemma ng_image (x) :
    (∃ n, s.ng 1 n = x) ↔ s.X.gp 1 x ∈ s.F ∧ s.X.gb 1 x ∈ s.L := by
  have h (y) := Clip.image s.F (s.real.kd ≫ s.X.tot.fin) y
  rw [homologyMap_comp s.real.kd] at h
  rw [← show _ ↔ s.X.gb 1 x ∈ s.L from Clip.image s.L s.X.arch x, ng, globalProj, homologyMap_comp]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨(h _).mp ⟨n, rfl⟩, _, rfl⟩
  · rintro ⟨hx, y, rfl⟩
    obtain ⟨n, rfl⟩ := (h y).mpr hx
    exact ⟨n, rfl⟩

/-- Boundary into the strict group from H⁰ of the real condition.
With our fiber convention this represents a split mark. -/
abbrev bk : s.real.F.homology 0 →ₗ[R] s.Kh 1 :=
  (s.ses.δ' 0 1 rfl).hom

lemma kd_bk (x) :
    s.kd 1 (s.bk x) = -(s.X.bd 0 (homologyMap s.real.f 0 x)) := by
  have h := s.ses.δ'_natural s.real.ses _ _ (𝟙 _) s.fill.kd.symm
    (Category.comp_id _).symm 0 1 rfl
  rw [homologyMap_id, Category.id_comp, Socket.ses_δ'] at h
  exact ConcreteCategory.congr_hom h.symm x

end Foredeck

namespace Clip

variable {P Q E : CochainComplex (PMod p) ℤ}
  {U : Submodule ℤ_[p] (P.homology 1)}
  {V : Submodule ℤ_[p] (Q.homology 1)}
  {W : Submodule ℤ_[p] (E.homology 1)}
  {f : P ⟶ Q} {g : Q ⟶ E}

def Holds (U : Submodule R (P.homology 1)) (V : Submodule R (Q.homology 1))
    (f : P ⟶ Q) : Prop :=
  U ≤ V.comap (homologyMap f 1).hom

namespace Holds
variable (h : Holds U V f)

abbrev restrict : ModuleCat.of R U ⟶ ModuleCat.of R V :=
  ModuleCat.ofHom ((homologyMap f 1).hom.restrict h)

def cut : Clip (sub U) ⟶ Clip (sub V) :=
  lift (sub V) (leg U ≫ f) ((isoH (sub U)).hom ≫ h.restrict) (by
    rw [Category.assoc,
      show h.restrict ≫ sub V = sub U ≫ homologyMap f 1 from rfl,
      isoH_hom_r_assoc, homologyMap_comp])

lemma cut_leg : h.cut ≫ leg V = leg U ≫ f := lift_ι ..

lemma nsmul {b : P ⟶ P} (t : Holds U U b) (n : ℕ)
    (he : b = n • 𝟙 _) : t.cut = n • 𝟙 _ := by
  rw [← cancel_mono (leg U), cut_leg, he]
  simp

end Holds

structure Fit (U : Submodule R (P.homology 1)) (V : Submodule R (Q.homology 1))
    (W : Submodule R (E.homology 1)) (f : P ⟶ Q) (g : Q ⟶ E) : Prop where
  seq : IsSES f g
  pull : V.comap (homologyMap f 1).hom = U
  push : V.map (homologyMap g 1).hom = W

namespace Fit
variable (h : Fit U V W f g)
include h

lemma left : Holds U V f := h.pull.ge
lemma right : Holds V W g := Submodule.map_le_iff_le_comap.mp h.push.le

lemma ses_cut : IsSES h.left.cut h.right.cut := by
  refine ses h.left.cut_leg h.right.cut_leg
    (f := h.left.restrict) (g := h.right.restrict) ?_ rfl ?_ h.seq
  · refine .mk' rfl (fun _ _ _ _ e => (cancel_mono _).mp e) ?_
    intro T a b w
    refine ⟨ModuleCat.ofHom (b.hom.codRestrict U fun x => h.pull.le ?_), ?_, rfl⟩
    · change (b ≫ homologyMap f 1) x ∈ V
      rw [← w]
      exact (a x).prop
    · rw [← cancel_mono (sub V)]
      exact w.symm
  · refine (ModuleCat.epi_iff_surjective _).mpr (fun y => ?_)
    obtain ⟨x, hx, e⟩ := h.push.ge y.prop
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩

end Fit
end Clip

namespace Foredeck

structure Holds (s t : Foredeck p ι) (u : s.X ⟶ t.X) : Prop where
  arch : Clip.Holds s.L t.L u.B
  fin : Clip.Holds s.F t.F u.P

variable {s t z : Foredeck p ι} {u : s.X ⟶ t.X}

namespace Holds
variable (h : Holds s t u)

abbrev strict : s.strict.Hom t.strict :=
  ⟨u.D, u.P, h.fin.cut, u.loc, h.fin.cut_leg⟩

abbrev real : s.real.Hom t.real :=
  ⟨u.G, u.B, h.arch.cut, u.arch, h.arch.cut_leg⟩

abbrev both : s.both.Hom t.both :=
  ⟨h.real.K, u.P, h.fin.cut, by
    change h.real.K ≫ t.real.kd ≫ t.X.tot.fin = (s.real.kd ≫ s.X.tot.fin) ≫ u.P
    rw [← Category.assoc, h.real.kd, Category.assoc, Category.assoc s.real.kd s.X.tot.fin,
      ← u.fin_tot], h.fin.cut_leg⟩

abbrev K : s.K ⟶ t.K := h.strict.K
abbrev N : s.N ⟶ t.N := h.both.K

lemma globalProj : h.N ≫ t.globalProj = s.globalProj ≫ u.G := by
  rw [Foredeck.globalProj, N, ← Category.assoc, h.both.kd, Category.assoc,
    show h.both.D = h.real.K from rfl, h.real.kd, ← Category.assoc]

lemma ng (i : ℤ) (x) :
    t.ng i (homologyMap h.N i x) = homologyMap u.G i (s.ng i x) :=
  ConcreteCategory.congr_hom (homologyMap_square h.globalProj i) x

lemma scalars {w : s.X ⟶ s.X} (k : Holds s s w) (n : ℕ)
    (e : ∀ j, (Plumb.port _ j).map w = n • 𝟙 _) :
    k.K = n • 𝟙 _ ∧ k.N = n • 𝟙 _ :=
  let a := k.fin.nsmul n (e .P)
  let b := k.arch.nsmul n (e .B)
  let c := k.real.K_nsmul_id n (e .G) (e .B) b
  ⟨k.strict.K_nsmul_id n (e .D) (e .P) a, k.both.K_nsmul_id n c (e .P) a⟩

end Holds

structure Fit (s t z : Foredeck p ι) (u : s.X ⟶ t.X) (v : t.X ⟶ z.X) : Prop where
  seq : IsSES u.G v.G
  arch : Clip.Fit s.L t.L z.L u.B v.B
  fin : Clip.Fit s.F t.F z.F u.P v.P

namespace Fit
variable {v : t.X ⟶ z.X} (h : Fit s t z u v)
include h

lemma left : Holds s t u := ⟨h.arch.left, h.fin.left⟩
lemma right : Holds t z v := ⟨h.arch.right, h.fin.right⟩

lemma ses_K : IsSES h.left.K h.right.K :=
  h.left.strict.ses h.right.strict
    (mappingFiber.isSES_map h.seq h.arch.seq (h := u.arch) (h' := v.arch))
    h.fin.seq h.fin.ses_cut

lemma ses_N : IsSES h.left.N h.right.N :=
  h.left.both.ses h.right.both (h.left.real.ses h.right.real h.seq h.arch.seq h.arch.ses_cut)
    h.fin.seq h.fin.ses_cut

end Fit
end Foredeck
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
