module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Extend
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Projectivity criterion on affine charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X : QP ℚ} {F : Fabric X} {x : X.space.All} {c d : X.space.AffChart}

def Sect.restrict (e : d ≤ c) (s : F.Sect c) : F.Sect d :=
  cut d (fun _ hx ↦ s.valid (AffChart.region_mono e hx))

theorem Sect.val_restrict (e : d ≤ c) (s : F.Sect c) (hx : x ∈ d.region) :
    (s.restrict e).val x = s.val x :=
  cut_val _ hx

def restriction (F : Fabric X) (e : d ≤ c) :
    F.Sect c →ₛₗ[AffChart.res e] F.Sect d where
  toFun := Sect.restrict e
  map_add' _ _ := Sect.ext fun _ hx ↦ by simp [Sect.val_restrict _ _ hx]
  map_smul' _ _ := Sect.ext fun _ hx ↦ by simp [Sect.val_restrict _ _ hx,c.value_res e _ hx]

private theorem free_away (h : F.Quasi) (a : c.S) :
    Module.Free (Localization.Away a) (LocalizedModule.Away a (F.Sect c)) ↔
    Module.Free (c.away a).S (F.Sect (c.away a)) := by
  let d := c.away a
  let R := Localization.Away a
  let k : d ≤ c := c.away_le a
  let : Module R (F.Sect d) := inferInstanceAs (Module d.S (F.Sect d))
  let := Module.compHom (F.Sect d) (algebraMap c.S R)
  have : IsScalarTower c.S R (F.Sect d) := .of_algebraMap_smul (fun _ _ ↦ rfl)
  let f : F.Sect c →ₗ[c.S] F.Sect d := {
    toFun := F.restriction k
    map_add' := map_add _
    map_smul' := fun b s ↦ by
      rw [LinearMap.map_smulₛₗ, DFunLike.congr_fun (c.res_away a) b]
      rfl
  }
  let S := Submonoid.powers a
  have : IsLocalizedModule S f := by
    constructor
    · intro z
      rw [Module.End.isUnit_iff]
      exact (IsLocalization.map_units R z).smul_bijective (β := F.Sect d)
    · intro y
      obtain ⟨n,hn⟩ := (h c a y.val y.on).exists
      refine ⟨⟨cut c hn,⟨a^n,n,rfl⟩⟩,?_⟩
      change (algebraMap c.S R (a^n)) • y = Sect.restrict k (cut c hn)
      refine Sect.ext (fun x hx ↦ ?_)
      rw [Sect.val_restrict k _ hx,cut_val _ (AffChart.region_mono k hx),
        Sect.val_smul,Pi.smul_apply',Pi.smul_apply',c.value_away _ _ hx]
    · intro s t e
      refine ⟨⟨a,1,pow_one _⟩, ?_⟩
      change a • s = a • t
      refine Sect.ext fun x _ ↦ ?_
      rw [Sect.val_smul,Sect.val_smul,Pi.smul_apply',Pi.smul_apply']
      by_cases hx : c.value a x = 0
      · simp [hx]
      · have hd : x ∈ d.region := (c.mem_region_away _ _).mpr hx
        change s.restrict k = t.restrict k at e
        rw [←s.val_restrict k hd,←t.val_restrict k hd,e]
  change Module.Free R (LocalizedModule S (F.Sect c)) ↔ Module.Free R (F.Sect d)
  let e := (IsLocalizedModule.iso S f).extendScalarsOfIsLocalization S R
  exact ⟨fun _ ↦ Module.Free.of_equiv e, fun _ ↦ Module.Free.of_equiv e.symm⟩

variable {ι : Type} [Fintype ι] {s : ι → F.Sect c}

theorem independent_of_frame
    (h : ∀ x ∈ c.region, F.FrameAt (fun i ↦ (s i).val) x) :
    LinearIndependent c.S s := by
  rw [Fintype.linearIndependent_iff]
  intro a e i
  apply c.eq_of_value
  rw [c.value_zero]
  intro y hy
  refine ((h y hy).independent (fun j ↦ c.value (a j)) (fun _ ↦ c.algAt hy _) ?_ i).self_of_nhds
  exact .of_forall fun z ↦ by simpa using congrArg (fun t ↦ t.val z) e

def frameBasis (h : ∀ x ∈ c.region, F.FrameAt (fun i ↦ (s i).val) x) :
    Module.Basis ι c.S (F.Sect c) :=
  Module.Basis.mk (independent_of_frame h)
    (span_of_generates (fun y hy ↦ (h y hy).toGeneratesAt)).ge

private theorem denom_many (hx : x ∈ c.region) {f : ι → X.space.All → ℂ}
    (hf : ∀ i, AlgAt (f i) x) {P : X.space.All → Prop} (e : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (a : c.S) (b : ι → c.S), c.value a x ≠ 0 ∧ (∀ y, c.value a y ≠ 0 → P y) ∧
      ∀ i, c.value a * f i = c.value (b i) := by
  obtain ⟨t,ht,H⟩ := bump hx e
  choose u v hu huv using fun i ↦ denom hx (hf i)
  let w := ∏ i, u i
  choose r hr using show ∀ i, u i ∣ w from fun i ↦ Finset.dvd_prod_of_mem u (Finset.mem_univ i)
  refine ⟨t*w, fun i ↦ t * r i * v i, ?_,?_,?_⟩
  · rw [c.value_mul,Pi.mul_apply]
    refine mul_ne_zero ht ?_
    unfold w
    rw [c.value_eq hx,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by rw [← c.value_eq hx]; exact hu i
  · rw [c.value_mul]
    exact fun y hy ↦ H y (left_ne_zero_of_mul hy)
  · intro i
    rw [hr i,mul_comm (u i),←mul_assoc,c.value_mul,mul_assoc,huv, ←c.value_mul]

theorem frame_of_basis (h : F.Quasi) (b : Module.Basis ι c.S (F.Sect c))
    (hx : x ∈ c.region) : F.FrameAt (fun i ↦ (b i).val) x := by
  refine ⟨h.generates b.span_eq hx,?_⟩
  intro a ha e i
  obtain ⟨t,r,ht,H,k⟩ := denom_many hx ha e
  have z : ∑ j, r j • b j = 0 := by
    refine Sect.ext fun y _ ↦ ?_
    simp only [Sect.val_sum,Sect.val_smul,Sect.val_zero,Finset.sum_apply,Pi.smul_apply',
      ←k,mul_smul,←Finset.smul_sum,Pi.zero_apply]
    by_cases hy : c.value t y = 0
    · rw [hy,zero_smul]
    · rw [H y hy,smul_zero]
  have hr := Fintype.linearIndependent_iff.mp b.linearIndependent r z i
  filter_upwards [(c.algAt hx _).eventually_ne ht] with y hy
  apply (mul_eq_zero.mp _).resolve_left hy
  rw [←Pi.mul_apply,k,hr,c.value_zero]; rfl

theorem free_of_frame {s : ι → F.Raw} (h : ∀ x ∈ c.region, F.FrameAt s x) :
    Module.Free c.S (F.Sect c) := by
  let t i := cut c (v := s i) (fun x hx ↦ (h x hx).valid i)
  apply Module.Free.of_basis (frameBasis (s := t) _)
  exact fun x hx ↦ (h x hx).congr fun i ↦ (c.region_mem hx).mono fun _ k ↦ (cut_val _ k).symm

theorem Pack.projective (h : F.Pack) (c : X.space.AffChart) :
    Module.Projective c.S (F.Sect c) := by
  have := noeth X c
  have := c.goodBase
  have := h.co.finite c
  have := Module.finitePresentation_of_finite c.S (F.Sect c)
  rw [←Module.freeLocus_eq_univ_iff,Set.eq_univ_iff_forall]
  intro p
  obtain ⟨i,e⟩ := GoodBase.exists_ker p.asIdeal
  obtain ⟨_,_,s,hs⟩ := h (c.allPoint i)
  obtain ⟨a,ha,k⟩ := c.exists_away_region (c.allPoint_mem i) hs
  have := (free_away h.co.quasi a).mpr (free_of_frame k)
  refine (Module.basicOpen_subset_freeLocus_iff (f := a)).mpr (by infer_instance) ?_
  change a ∉ p.asIdeal
  rw [←e,RingHom.mem_ker, ←c.value_allPoint]
  exact (c.mem_region_away _ _).mp ha

theorem Co.pack (h : F.Co)
    (k : ∀ x, ∃ c : X.space.AffChart, x ∈ c.region ∧ Module.Projective c.S (F.Sect c)) :
    F.Pack := by
  intro x
  obtain ⟨c,hx,hp⟩ := k x
  have := noeth X c
  have := h.finite c
  have := Module.finitePresentation_of_finite c.S (F.Sect c)
  let p : PrimeSpectrum c.S := ⟨RingHom.ker (c.lift hx),RingHom.ker_isPrime _⟩
  have := p.isPrime
  rw [←Module.freeLocus_eq_univ_iff,Set.eq_univ_iff_forall] at hp
  have : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (F.Sect c)) := hp p
  obtain ⟨a,ha,fr,_⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (F.Sect c))
    (Localization.AtPrime p.asIdeal)
  let d := c.away a
  have : Module.Free d.S (F.Sect d) := (free_away h.quasi a).mp fr
  have := h.finite d
  let b := Module.Free.chooseBasis d.S (F.Sect d)
  have hd : x ∈ d.region := (c.mem_region_away _ _).mpr (by rw [c.value_eq hx]; exact ha)
  have : Nontrivial d.S := (d.lift hd).domain_nontrivial
  exact ⟨_,_,_,(d.region_mem hd).mono fun _ ↦ frame_of_basis h.quasi b⟩

namespace SES

variable {R : Type} [CommRing R] {A B C M : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C}

theorem cancel (s : SES f g) (a : A) : g (f a) = 0 := (s.exact _).mpr ⟨a,rfl⟩

theorem lift (s : SES f g) (u : M →ₗ[R] B) (h : ∀ x, g (u x) = 0) :
    ∃ r : M →ₗ[R] A, ∀ x, f (r x) = u x := by
  let e := LinearEquiv.ofInjective f s.inj
  let v := u.codRestrict (LinearMap.range f) (fun x ↦ (s.exact _).mp (h x))
  exact ⟨e.symm.toLinearMap ∘ₗ v,fun x ↦ congrArg Subtype.val (e.apply_symm_apply (v x))⟩

theorem splitting (s : SES f g) [Module.Projective R C] :
    ∃ (r : B →ₗ[R] A) (u : C →ₗ[R] B),
      (∀ a, r (f a) = a) ∧ (∀ c, g (u c) = c) ∧ (∀ b, f (r b) + u (g b) = b) := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property g LinearMap.id s.surj
  have e c : g (u c) = c := DFunLike.congr_fun hu c
  obtain ⟨r,hr⟩ := s.lift (LinearMap.id - u ∘ₗ g) (fun b ↦ by simp [e])
  exact ⟨r,u,fun a ↦ s.inj (by simp [hr,s.cancel]),e,
    fun b ↦ by simp [hr]⟩

theorem projective (s : SES f g) [Module.Projective R B] [Module.Projective R C] :
    Module.Projective R A :=
  have ⟨r,_,e,_⟩ := s.splitting
  Module.Projective.of_split f r (LinearMap.ext e)

variable {D : Type} [AddCommGroup D] [Module R D]
  {i : D →ₗ[R] M} {j : M →ₗ[R] C}

theorem schanuel (s : SES f g) (t : SES i j)
    [Module.Projective R B] [Module.Projective R D] [Module.Projective R M] :
    Module.Projective R A := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property j g t.surj
  obtain ⟨v,hv⟩ := Module.projective_lifting_property g j s.surj
  have h₁ b : j (u b) = g b := DFunLike.congr_fun hu b
  have h₂ m : g (v m) = j m := DFunLike.congr_fun hv m
  obtain ⟨r,hr⟩ := s.lift (LinearMap.id - v ∘ₗ u) (by simp [h₁,h₂])
  obtain ⟨a,ha⟩ := t.lift (u ∘ₗ f) (by simp [h₁,s.cancel])
  obtain ⟨d,hd⟩ := s.lift (v ∘ₗ i) (by simp [h₂,t.cancel])
  refine Module.Projective.of_split (f.prod a) (r.coprod d) (LinearMap.ext fun x ↦ s.inj ?_)
  change f (r (f x) + d (a x)) = f x
  simp [hr,hd,ha]

end SES

theorem Co.pack_all (h : F.Co)
    (k : ∀ c : X.space.AffChart, Module.Projective c.S (F.Sect c)) :
    F.Pack := by
  refine h.pack fun x ↦ ?_
  obtain ⟨c,hx,_⟩ := AffChart.exists_region (x := x) (P := fun _ ↦ True) (by simp)
  exact ⟨c,hx,k c⟩

variable {G H A B : Fabric X} {f : F ⟶ G} {g : G ⟶ H} {i : A ⟶ B} {j : B ⟶ H}

theorem Short.co (s : Short f g) (h : G.Co) : F.Co :=
  s.clean_intoKer.co.mpr (h.ker g)

theorem Short.pack (s : Short f g) (h : G.Pack) (k : H.Pack) : F.Pack := by
  refine (s.co h.co).pack_all fun c ↦ ?_
  have := h.projective c
  have := k.projective c
  exact (s.sect h.co.quasi c).projective

theorem Short.syne (s : Short f g) (t : Short i j)
    (h : G.Pack) (k : A.Pack) (l : B.Pack) : F.Pack := by
  refine (s.co h.co).pack_all fun c ↦ ?_
  have := h.projective c
  have := k.projective c
  have := l.projective c
  exact (s.sect h.co.quasi c).schanuel (t.sect l.co.quasi c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
