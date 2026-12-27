module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Invoice

/-!
# Reading divisor widths by specialization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Module
variable {R S : Type} [CommRing R] [CommRing S]
  (p : Nat.Primes) {K : Type} [NormedField K]


open Pay

structure Cut (x : R) (σ : R →+* S) : Prop where
  surj : Surjective σ
  ne : x ≠ 0
  ker (r) : σ r = 0 ↔ x ∣ r

namespace Cut

variable {x : R} {σ : R →+* S} {A B C E : Type}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module S C] [AddCommGroup E] [Module S E]
  (h : Cut x σ)
include h

lemma vanish : σ x = 0 := (h.ker _).mpr dvd_rfl

lemma divides {ι : Type} [Fintype ι]
    {a : Basis ι R A} {b : Basis ι S C}
    {f : A →ₛₗ[σ] C} (hf : InTune a b f) (z : A) (hz : f z = 0) :
    ∃ y, x • y = z := by
  have e (i) : x ∣ a.repr z i :=
    (h.ker _).mp (by rw [← hf.repr_apply,hz,map_zero]; rfl)
  choose r hr using e
  exact ⟨a.equivFun.symm r, a.equivFun.injective (by
    rw [map_smul,a.equivFun.apply_symm_apply]; exact funext fun i => (hr i).symm)⟩

lemma length_same (f : A →ₛₗ[σ] C) (hf : Bijective f) :
    length R A = length S C := by
  let := σ.toAlgebra
  let := Module.compHom C σ
  let : IsScalarTower R S C := ⟨fun r s z => mul_smul (σ r) s z⟩
  let g : A →ₗ[R] C := { f with map_smul' := f.map_smulₛₗ }
  exact (LinearEquiv.ofBijective g hf).length_eq.trans (length_eq_of_surjective h.surj)

/-- For a column injection `f` and its specialization `g`,
the kernel after specialization identifies with torsion in the cokernel.
Needn't assume the target specializes fully. -/
lemma kernel_torsion
    {f : A →ₗ[R] B} (hf : Injective f) (g : C →ₗ[S] E)
    (a : A →ₛₗ[σ] C) (b : B →ₛₗ[σ] E)
    (square : ∀ y, g (a y) = b (f y))
    (hs : Surjective a)
    (ha : ∀ y, a y = 0 → ∃ z, x • z = y)
    (hb : ∀ y, b y = 0 → ∃ z, x • z = y)
    (hi : Injective (fun y : B => x • y)) :
    length R (Submodule.torsionBy R (B ⧸ f.range) x) = length S (LinearMap.ker g) := by
  let T := Submodule.torsionBy R (B ⧸ f.range) x
  let q := f.range.mkQ
  have ex (t : T) : ∃ y z, q y = t.val ∧ f z = x • y := by
    obtain ⟨y,hy⟩ := f.range.mkQ_surjective t.val
    have hx : q (x • y) = 0 := by
      rw [map_smul, show q y = t.val from hy]
      exact t.2
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    exact ⟨_,_,hy,hz⟩
  choose y z hy hz using ex
  have val (t : T) (u v) (hu : q u = t.val) (hv : f v = x • u) : a (z t) = a v := by
    obtain ⟨w,hw⟩ : y t - u ∈ f.range :=
      (Submodule.Quotient.mk_eq_zero _).mp (show q _ = 0 by rw [map_sub,hy,hu,sub_self])
    have he : z t - v = x • w := hf (by rw [map_sub, hz,hv,map_smul,hw,smul_sub])
    rw [← sub_eq_zero, ← map_sub, he, LinearMap.map_smulₛₗ, h.vanish, zero_smul]
  let e : T →ₛₗ[σ] LinearMap.ker g := {
    toFun := fun t => ⟨a (z t), by
      rw [LinearMap.mem_ker,square,hz,LinearMap.map_smulₛₗ,h.vanish,zero_smul]⟩
    map_add' := fun t u => Subtype.ext
      ((val _ (y t+y u) (z t+z u)
        (by rw [map_add,hy,hy];rfl) (by rw [map_add,hz,hz,smul_add])).trans (map_add a _ _))
    map_smul' := fun r t => Subtype.ext
      ((val _ (r • y t) (r • z t)
        (by rw [map_smul,hy];rfl) (by rw [map_smul,hz,smul_comm])).trans (a.map_smulₛₗ r _))
  }
  refine h.length_same e ⟨?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨u,hu⟩ := ha (z t) (congrArg Subtype.val ht)
    have he : f u = y t := hi (show x • f u = _ by rw [← map_smul,hu,hz])
    exact Subtype.ext ((hy t).symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr ⟨_,he⟩))
  · rintro ⟨z,hz⟩
    obtain ⟨v,rfl⟩ := hs z
    rw [LinearMap.mem_ker,square] at hz
    obtain ⟨u,hu⟩ := hb _ hz
    have ht : q u ∈ T := by
      change x • q u = 0
      rw [← map_smul,hu]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    exact ⟨⟨q u,ht⟩,Subtype.ext (val _ u v rfl hu.symm)⟩

lemma kernel_free [IsDomain R]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : A →ₗ[R] B} (hf : Injective f) (g : C →ₗ[S] E)
    {a : A →ₛₗ[σ] C} {b : B →ₛₗ[σ] E}
    {a₀ : Basis ι R A} {a₁ : Basis ι S C}
    {b₀ : Basis κ R B} {b₁ : Basis κ S E}
    (ha : InTune a₀ a₁ a) (hb : InTune b₀ b₁ b)
    (square : ∀ y, g (a y) = b (f y)) :
    length R (Submodule.torsionBy R (B ⧸ f.range) x) = length S (LinearMap.ker g) := by
  have := Module.Free.of_basis b₀
  refine h.kernel_torsion hf g a b square (ha.surjective h.surj)
    (h.divides ha) (h.divides hb) ?_
  intro u v he
  rw [← sub_eq_zero]
  exact (smul_eq_zero.mp ((smul_sub x u v).trans (sub_eq_zero.mpr he))).resolve_left h.ne

end Cut

lemma Pay.width_torsion [IsDomain R] [IsPrincipalIdealRing R]
    {X : Type} [AddCommGroup X] [Module R X] {q : R} (hq : Prime q) (h : Quiet R X) :
    ∀ᶠ n : ℕ in Filter.atTop,
      width q X = length R (Submodule.torsionBy R X (q ^ n)) := by
  obtain ⟨m,r,hr,hk⟩ := h.split hq
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  unfold width
  suffices layer q X = Submodule.torsionBy R X (q ^ n) by rw [this]
  ext x
  rw [mem_layer]
  refine ⟨?_, fun h => ⟨n,h⟩⟩
  rintro ⟨k,hx⟩
  obtain ⟨a,b,hab⟩ := hr.pow_left (m := k)
  have hz : q ^ m • x = 0 := by
    calc
      _ = (a * q ^ k + b * r) • (q ^ m • x) := by rw [hab,one_smul]
      _ = 0 := by rw [add_smul,mul_smul,mul_smul,smul_comm (q ^ k),hx,smul_comm r,
        ← mul_smul (q ^ m) r,hk]; simp
  change q ^ n • x = 0
  rw [← Nat.sub_add_cancel hn,pow_add,mul_smul,hz,smul_zero]

namespace Music.Map

variable {x : R} {σ : R →+* S} {I : Tracks}
    {M : Music R I} {N : Music S I}
    (f : Map σ M N) (h : Cut x σ)
include h

lemma h2_surjective : Surjective f.m.h2 :=
  Trio.Map.h2_surjective (f.b2.surjective h.surj)

lemma h2_divides (z) (hz : f.m.h2 z = 0) : ∃ y, x • y = z := by
  obtain ⟨z,rfl⟩ := M.C.q2_surjective z
  rw [Trio.Map.h2_q2,N.C.q2_eq_zero] at hz
  obtain ⟨b,hb⟩ := hz
  obtain ⟨b,rfl⟩ := f.b1.surjective h.surj b
  obtain ⟨y,hy⟩ := h.divides f.b2 (z - M.C.d1 b)
    (by rw [map_sub, ← f.m.comm1,hb,sub_self])
  exact ⟨M.C.q2 y, by rw [← map_smul,hy,map_sub,M.C.q2_d1,sub_zero]⟩

variable [IsDomain R]

lemma h1_divides (z) (hz : f.m.h1 z = 0) : ∃ y, x • y = z := by
  have := M.free2
  obtain ⟨z,rfl⟩ := M.C.q1_surjective z
  rw [Trio.Map.h1_q1,N.C.q1_eq_zero,Trio.Map.z_val] at hz
  obtain ⟨b,hb⟩ := hz
  obtain ⟨b,rfl⟩ := f.b0.surjective h.surj b
  obtain ⟨y,hy⟩ := h.divides f.b1 (z - M.C.d0 b)
    (by rw [map_sub, ← f.m.comm0,hb,sub_self])
  have hs : x • M.C.d1 y = 0 := by
    rw [← map_smul,hy,map_sub,M.C.sq,sub_zero]; exact z.2
  let y' : M.C.Z := ⟨y,(smul_eq_zero.mp hs).resolve_left h.ne⟩
  have he : x • y' = z - M.C.d0' b := Subtype.ext hy
  exact ⟨M.C.q1 y', by rw [← map_smul,he,map_sub,M.C.q1_d0',sub_zero]⟩

include f in
lemma h1_smul_injective (hn : Subsingleton N.C.H0) :
    Injective (fun z : M.C.H1 => x • z) := by
  suffices ∀ z : M.C.H1, x • z = 0 → z = 0 by
    exact fun _ _ he => sub_eq_zero.mp (this _ ((smul_sub ..).trans (sub_eq_zero.mpr he)))
  have := M.free1
  intro z hz
  obtain ⟨z,rfl⟩ := M.C.q1_surjective z
  rw [← map_smul,M.C.q1_eq_zero] at hz
  obtain ⟨a,ha : M.C.d0 _ = x • z.val⟩ := hz
  have hf : f.m.f0 a = 0 := (N.C.h0_subsingleton_iff.mp hn) (by
    rw [f.m.comm0,ha,LinearMap.map_smulₛₗ,h.vanish,zero_smul,map_zero])
  obtain ⟨b,rfl⟩ := h.divides f.b0 a hf
  have he : x • (M.C.d0 b - z.val) = 0 := by rw [smul_sub, ← map_smul,ha,sub_self]
  exact M.C.q1_eq_zero.mpr ⟨b,sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left h.ne)⟩

lemma kernel_length
    {ι : Type} [Fintype ι] (z : ι → M.C.H1) (y : ι → N.C.H1)
    (hy : ∀ i, f.m.h1 (z i) = y i)
    (hi : Injective (band R z)) (hn : Subsingleton N.C.H0) :
    length R (Submodule.torsionBy R (Rest R z) x) =
      length S (LinearMap.ker (band S y)) := by
  classical
  let a : (ι → R) →ₛₗ[σ] (ι → S) := {
    toFun := fun r => σ ∘ r
    map_add' := fun _ _ => funext fun _ => map_add σ _ _
    map_smul' := fun _ _ => funext fun _ => map_mul σ _ _ }
  have ha : InTune (Pi.basisFun R ι) (Pi.basisFun S ι) a := by
    intro i; ext; simp [a,Pi.single_apply]
  exact h.kernel_torsion hi (band S y) a f.m.h1
    (fun r => (map_bandₛ z _ y hy r).symm)
    (ha.surjective h.surj) (h.divides ha) (f.h1_divides h) (f.h1_smul_injective h hn)

end Music.Map

namespace Music.Invoice

variable [IsDomain R] [IsPrincipalIdealRing R]
    {I : Tracks} {M : Music R I}
    {ι : Type} [Fintype ι] {z : ι → M.C.H1}

lemma read (r : M.Invoice z) {q : R} (hq : Prime q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {S : Type} [CommRing S] {σ : R →+* S}, Cut (q^n) σ →
      ∀ {N : Music S I} (f : Map σ M N) (y : ι → N.C.H1),
      (∀ i, f.m.h1 (z i) = y i) → Subsingleton N.C.H0 →
      emultiplicity q r.num = length S (LinearMap.ker (band S y)) ∧
      emultiplicity q r.den = length S N.C.H2 := by
  obtain ⟨m,hm⟩ := exists_width_depth.{0,0,0} hq r.den_pays.short.quiet
  filter_upwards [Filter.eventually_ge_atTop m,
    Pay.width_torsion hq r.num_pays.short.quiet] with n hn ht
  intro S _ σ h N f y hy hk
  rw [← r.num_pays.width_eq hq, ← r.den_pays.width_eq hq, ht]
  exact ⟨f.kernel_length h z y hy r.indep hk,
    hm n hn σ h.surj h.vanish f.m.h2 (f.h2_surjective h) (f.h2_divides h)⟩

end Music.Invoice

lemma Pay.read_endomorphism [IsDomain R] [IsPrincipalIdealRing R]
    {A : Type} [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    (f : A →ₗ[R] A) (hf : LinearMap.det f ≠ 0)
    {q : R} (hq : Prime q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ {S : Type} [CommRing S] {σ : R →+* S}, Cut (q^n) σ →
      ∀ {B : Type} [AddCommGroup B] [Module S B]
        (g : B →ₗ[S] B) (a : A →ₛₗ[σ] B)
        {ι : Type} [Fintype ι] {u : Basis ι R A} {v : Basis ι S B},
      InTune u v a → (∀ y, g (a y) = a (f y)) →
      emultiplicity q (LinearMap.det f) = length S (LinearMap.ker g) := by
  have hp := pays_det f hf
  rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,LinearMap.ker_eq_bot] at hf
  filter_upwards [Pay.width_torsion hq hp.short.quiet] with n ht
  intro S _ σ h B _ _ g a ι _ u v ha he
  rw [← hp.width_eq hq, ht]
  exact h.kernel_free hf g ha ha he

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
