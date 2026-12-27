module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Thin

/-! # Cocycles and local conditions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

structure Trail (ρ : RepMat G ι R) (z : G → ι → M) : Prop where
  law : Law ρ z
  thin : ∀ i, Thin R (fun g => z g i)

structure Peace (S : Finset Tape) (ρ : RepMat G ι R) (z : G → ι → M) : Prop
    extends Trail ρ z where
  quiet : QuietOn S z 0

def Spur (ρ : RepMat G ι R) (z : G → ι → M) (q : Tape) (v : ι → M) : Prop :=
  ∀ g, DecAt q g → z g = post ρ v g

structure Primal (S : Finset Tape) (ρ : RepMat G ι R) (z : G → ι → M) : Prop
    extends Peace S ρ z where
  arch : z mirror = 0

structure North (p : Primes) (S : Finset Tape) (ρ : RepMat G ι R) (z : G → ι → M) : Prop
    extends Peace S ρ z where
  spur : Spur ρ z (tape p) 0

variable {p : Primes} {S S' : Finset Tape} {q : Tape}
variable {ρ : RepMat G ι R} {z y : G → ι → M} {v w : ι → M}

theorem spur_zero_iff : Spur ρ z q 0 ↔ ∀ g, DecAt q g → z g = 0 := by
  simp [Spur, post]

theorem North.north (h : North p S ρ z) : ∀ g, DecAt (tape p) g → z g = 0 :=
  spur_zero_iff.mp h.spur

theorem Peace.mono (h : Peace S ρ z) (e : S ⊆ S') : Peace S' ρ z :=
  ⟨h.toTrail,h.quiet.mono e⟩

theorem Primal.mono (h : Primal S ρ z) (e : S ⊆ S') : Primal S' ρ z :=
  ⟨h.toPeace.mono e,h.arch⟩

theorem North.mono (h : North p S ρ z) (e : S ⊆ S') : North p S' ρ z :=
  ⟨h.toPeace.mono e,h.spur⟩

variable {A : Type} [CommRing A] {V : Type} [AddCommGroup V] [Module A V]
    {φ : R →+* A}

/-! ### Mapping -/

theorem Trail.mapₛₗ (h : Trail ρ z) (f : M →ₛₗ[φ] V) :
    Trail (pushM φ ρ) (fun g => f ∘ z g) :=
  ⟨h.law.mapₛₗ f, fun i => (h.thin i).mapₛₗ f⟩

theorem Peace.mapₛₗ (h : Peace S ρ z) (f : M →ₛₗ[φ] V) :
    Peace S (pushM φ ρ) (fun g => f ∘ z g) :=
  ⟨h.toTrail.mapₛₗ f, fun q hq g hg => by
    rw [h.quiet q hq g hg]
    exact funext fun _ => map_zero f⟩

theorem map_postₛₗ {H : Type*} [Group H] (f : M →ₛₗ[φ] V) (σ : RepMat H ι R)
    (v : ι → M) (g : H) :
    f ∘ post σ v g = post (pushM φ σ) (f ∘ v) g := by
  rw [post, post, pushM_apply, ← map_actₛₗ]
  exact funext fun _ => map_sub f _ _

theorem Spur.mapₛₗ (h : Spur ρ z q v) (f : M →ₛₗ[φ] V) :
    Spur (pushM φ ρ) (fun g => f ∘ z g) q (f ∘ v) := by
  intro g hg
  dsimp only
  rw [h g hg, map_postₛₗ]

theorem Primal.mapₛₗ (h : Primal S ρ z) (f : M →ₛₗ[φ] V) :
    Primal S (pushM φ ρ) (fun g => f ∘ z g) :=
  ⟨h.toPeace.mapₛₗ f, by rw [h.arch]; exact funext fun _ => map_zero f⟩

theorem North.mapₛₗ (h : North p S ρ z) (f : M →ₛₗ[φ] V) :
    North p S (pushM φ ρ) (fun g => f ∘ z g) :=
  ⟨h.toPeace.mapₛₗ f, spur_zero_iff.mpr fun g hg => by
    rw [h.north g hg]
    exact funext fun _ => map_zero f⟩

variable {N : Type} [AddCommGroup N] [Module R N]

theorem map_post {H : Type*} [Group H] (f : M →ₗ[R] N) (σ : RepMat H ι R)
    (v : ι → M) (g : H) :
    f ∘ post σ v g = post σ (f ∘ v) g :=
  map_postₛₗ f σ v g

theorem Trail.map (h : Trail ρ z) (f : M →ₗ[R] N) :
    Trail ρ (fun g => f ∘ z g) :=
  h.mapₛₗ f

theorem Peace.map (h : Peace S ρ z) (f : M →ₗ[R] N) :
    Peace S ρ (fun g => f ∘ z g) :=
  h.mapₛₗ f

theorem Spur.map (h : Spur ρ z q v) (f : M →ₗ[R] N) :
    Spur ρ (fun g => f ∘ z g) q (f ∘ v) :=
  h.mapₛₗ f

theorem Primal.map (h : Primal S ρ z) (f : M →ₗ[R] N) :
    Primal S ρ (fun g => f ∘ z g) :=
  h.mapₛₗ f

theorem North.map (h : North p S ρ z) (f : M →ₗ[R] N) :
    North p S ρ (fun g => f ∘ z g) :=
  h.mapₛₗ f

/-! ### Restricting and reflecting -/

section
variable {f : M →ₗ[R] N}

theorem Spur.of_map (hf : Function.Injective f)
    (h : Spur ρ (fun g => f ∘ z g) q (f ∘ v)) : Spur ρ z q v := by
  intro g hg
  have hh := h g hg
  rw [← map_post] at hh
  exact funext fun i => hf (congrFun hh i)

theorem Trail.of_map (hf : Function.Injective f)
    (h : Trail ρ (fun g => f ∘ z g))
    (ht : ∀ i, Thin R (fun g => z g i)) :
    Trail ρ z := by
  refine ⟨fun g k => ?_, ht⟩
  have he := h.law g k
  rw [← map_act] at he
  exact funext fun i => hf ((congrFun he i).trans (map_add f _ _).symm)

theorem Trail.of_map_finite [Finite M] [Finite N] (hf : Function.Injective f)
    (h : Trail ρ (fun g => f ∘ z g)) : Trail ρ z :=
  .of_map hf h fun i => (SmallThin.of_comp hf (h.thin i).smallThin).thin

theorem Peace.of_map (hf : Function.Injective f)
    (h : Peace S ρ (fun g => f ∘ z g)) (ht : Trail ρ z) :
    Peace S ρ z :=
  ⟨ht, fun q hq g hg => funext fun i => hf
    ((congrFun (h.quiet q hq g hg) i).trans (map_zero f).symm)⟩

theorem Primal.of_map (hf : Function.Injective f)
    (h : Primal S ρ (fun g => f ∘ z g)) (ht : Peace S ρ z) :
    Primal S ρ z :=
  ⟨ht, funext fun i => hf ((congrFun h.arch i).trans (map_zero f).symm)⟩

theorem North.of_map (hf : Function.Injective f)
    (h : North p S ρ (fun g => f ∘ z g)) (ht : Peace S ρ z) :
    North p S ρ z :=
  ⟨ht, spur_zero_iff.mpr fun g hg => funext fun i => hf
    ((congrFun (h.north g hg) i).trans (map_zero f).symm)⟩

end

theorem Trail.stage (h : Trail ρ z) {Z : Set M} (hZ : Z.Finite) :
    ∃ D : Submodule R M, D.FG ∧ Z ⊆ D ∧
      ∃ x : G → ι → D, Trail ρ x ∧ (fun g => D.subtype ∘ x g) = z := by
  obtain ⟨D,hD,hs,x,ht,e⟩ := Thin.stage h.thin hZ
  have eq : (fun g => D.subtype ∘ (fun i => x i g)) = z :=
    funext fun g => funext fun i => congrFun (e i) g
  exact ⟨D,hD,hs,_,.of_map D.subtype_injective (eq.symm ▸ h) ht, eq⟩

theorem Peace.stage (h : Peace S ρ z) {Z : Set M} (hZ : Z.Finite) :
    ∃ D : Submodule R M, D.FG ∧ Z ⊆ D ∧
      ∃ x : G → ι → D, Peace S ρ x ∧ (fun g => D.subtype ∘ x g) = z := by
  obtain ⟨D,hD,hs,x,ht,rfl⟩ := h.toTrail.stage hZ
  exact ⟨D,hD,hs,x,.of_map D.subtype_injective h ht,rfl⟩

theorem Primal.stage (h : Primal S ρ z) {Z : Set M} (hZ : Z.Finite) :
    ∃ D : Submodule R M, D.FG ∧ Z ⊆ D ∧
      ∃ x : G → ι → D, Primal S ρ x ∧ (fun g => D.subtype ∘ x g) = z := by
  obtain ⟨D,hD,hs,x,ht,rfl⟩ := h.toPeace.stage hZ
  exact ⟨D,hD,hs,x,.of_map D.subtype_injective h ht,rfl⟩

theorem North.stage (h : North p S ρ z) {Z : Set M} (hZ : Z.Finite) :
    ∃ D : Submodule R M, D.FG ∧ Z ⊆ D ∧
      ∃ x : G → ι → D, North p S ρ x ∧ (fun g => D.subtype ∘ x g) = z := by
  obtain ⟨D,hD,hs,x,ht,rfl⟩ := h.toPeace.stage hZ
  exact ⟨D,hD,hs,x,.of_map D.subtype_injective h ht,rfl⟩

/-! ### Changing ring -/

theorem spur_compHom (φ : R →+* A) (x : G → ι → V) (a : ι → V) :
    letI := Module.compHom V φ
    Spur ρ x q a ↔ Spur (pushM φ ρ) x q a :=
  Iff.rfl

theorem trail_compHom (hs : Function.Surjective φ) (x : G → ι → V) :
    letI := Module.compHom V φ
    Trail ρ x ↔ Trail (pushM φ ρ) x := by
  let := Module.compHom V φ
  exact ⟨fun h => ⟨h.law, fun i => (Thin.compHom hs _).mp (h.thin i)⟩,
    fun h => ⟨h.law, fun i => (Thin.compHom hs _).mpr (h.thin i)⟩⟩

theorem peace_compHom (hs : Function.Surjective φ) (x : G → ι → V) :
    letI := Module.compHom V φ
    Peace S ρ x ↔ Peace S (pushM φ ρ) x := by
  let := Module.compHom V φ
  exact ⟨fun h => ⟨(trail_compHom hs _).mp h.toTrail, h.quiet⟩,
    fun h => ⟨(trail_compHom hs _).mpr h.toTrail, h.quiet⟩⟩

theorem primal_compHom (hs : Function.Surjective φ) (x : G → ι → V) :
    letI := Module.compHom V φ
    Primal S ρ x ↔ Primal S (pushM φ ρ) x := by
  let := Module.compHom V φ
  exact ⟨fun h => ⟨(peace_compHom hs _).mp h.toPeace, h.arch⟩,
    fun h => ⟨(peace_compHom hs _).mpr h.toPeace, h.arch⟩⟩

theorem north_compHom (hs : Function.Surjective φ) (x : G → ι → V) :
    letI := Module.compHom V φ
    North p S ρ x ↔ North p S (pushM φ ρ) x := by
  let := Module.compHom V φ
  exact ⟨fun h => ⟨(peace_compHom hs _).mp h.toPeace, h.spur⟩,
    fun h => ⟨(peace_compHom hs _).mpr h.toPeace, h.spur⟩⟩

/-! ### Linear operations -/

theorem Spur.zero : Spur ρ (0 : G → ι → M) q 0 := spur_zero_iff.mpr fun _ _ => rfl

theorem Trail.zero : Trail ρ (0 : G → ι → M) := ⟨Law.zero, fun _ => Thin.const 0⟩

theorem Peace.zero : Peace S ρ (0 : G → ι → M) := ⟨.zero, fun _ _ _ _ => rfl⟩

theorem Primal.zero : Primal S ρ (0 : G → ι → M) := ⟨.zero,rfl⟩

theorem North.zero : North p S ρ (0 : G → ι → M) := ⟨.zero,.zero⟩

theorem Spur.add (h : Spur ρ z q v) (k : Spur ρ y q w) :
    Spur ρ (z + y) q (v + w) := by
  intro g hg
  rw [Pi.add_apply, h g hg, k g hg, post, post, post, act_add]
  abel

theorem Trail.add (h : Trail ρ z) (k : Trail ρ y) : Trail ρ (z + y) :=
  ⟨h.law.add k.law, fun i => (h.thin i).add (k.thin i)⟩

theorem Peace.add (h : Peace S ρ z) (k : Peace S ρ y) : Peace S ρ (z + y) :=
  ⟨h.toTrail.add k.toTrail, fun q hq g hg => by
    rw [Pi.add_apply,h.quiet q hq g hg,k.quiet q hq g hg,add_zero]⟩

theorem Primal.add (h : Primal S ρ z) (k : Primal S ρ y) : Primal S ρ (z + y) :=
  ⟨h.toPeace.add k.toPeace, by rw [Pi.add_apply,h.arch,k.arch,add_zero]⟩

theorem North.add (h : North p S ρ z) (k : North p S ρ y) : North p S ρ (z + y) :=
  ⟨h.toPeace.add k.toPeace, by simpa using h.spur.add k.spur⟩

section
variable {T : Type*} [Semiring T] [Module T M] [SMulCommClass R T M]

theorem Trail.smul (h : Trail ρ z) (a : T) : Trail ρ (a • z) :=
  h.map (a • (LinearMap.id : M →ₗ[R] M))

theorem Peace.smul (h : Peace S ρ z) (a : T) : Peace S ρ (a • z) :=
  h.map (a • (LinearMap.id : M →ₗ[R] M))

theorem Spur.smul (h : Spur ρ z q v) (a : T) : Spur ρ (a • z) q (a • v) :=
  h.map (a • (LinearMap.id : M →ₗ[R] M))

theorem Primal.smul (h : Primal S ρ z) (a : T) : Primal S ρ (a • z) :=
  h.map (a • (LinearMap.id : M →ₗ[R] M))

theorem North.smul (h : North p S ρ z) (a : T) : North p S ρ (a • z) :=
  h.map (a • (LinearMap.id : M →ₗ[R] M))

end

theorem Trail.neg (h : Trail ρ z) : Trail ρ (-z) :=
  h.map (-LinearMap.id)

theorem Trail.sub (h : Trail ρ z) (k : Trail ρ y) :
    Trail ρ (z - y) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem Peace.neg (h : Peace S ρ z) : Peace S ρ (-z) :=
  h.map (-LinearMap.id)

theorem Peace.sub (h : Peace S ρ z) (k : Peace S ρ y) :
    Peace S ρ (z - y) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem Spur.neg (h : Spur ρ z q v) : Spur ρ (-z) q (-v) :=
  h.map (-LinearMap.id)

theorem Spur.sub (h : Spur ρ z q v) (k : Spur ρ y q w) :
    Spur ρ (z - y) q (v - w) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem Primal.neg (h : Primal S ρ z) : Primal S ρ (-z) :=
  h.map (-LinearMap.id)

theorem Primal.sub (h : Primal S ρ z) (k : Primal S ρ y) :
    Primal S ρ (z - y) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem North.neg (h : North p S ρ z) : North p S ρ (-z) :=
  h.map (-LinearMap.id)

theorem North.sub (h : North p S ρ z) (k : North p S ρ y) :
    North p S ρ (z - y) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem Trail.post (ht : ∀ i j, Thin R (fun g => ρ g i j)) (v : ι → M) :
    Trail ρ (post ρ v) :=
  ⟨.post _ _, fun i =>
    (Thin.sum (x := fun j g => ρ g i j • v j) (s := Finset.univ)
      (fun _ _ => (ht _ _).smul (.const _))).sub (.const _)⟩

theorem Spur.eq_zero (h : Spur ρ z q v) {g} (hg : DecAt q g) (he : ρ g = 1) : z g = 0 := by
  rw [h g hg, post, he, one_act, sub_self]

/-! ### Transfer -/

theorem Trail.smallThin [Finite M] (h : Trail ρ z) : SmallThin z :=
  SmallThin.pi fun i => (h.thin i).smallThin

namespace Tracks

variable {σ : ℕ → RepMat Γ ι R} {x : ℕ → Γ → ι → M}

theorem law_iff (h : Tracks ρ (fun n => σ n)) (hz : Tracks z x) :
    Law ρ z ↔ ∀ᶠ n in haze, Law (σ n) (x n) := by
  refine transfer_forall fun g => transfer_forall fun r => transfer_of_eventually ?_
  filter_upwards [h g, hz g, hz r, hz (g*r)] with n h0 h1 h2 h3
  rw [h0,h1,h2,← h3]
  rfl

theorem spur_iff (h : Tracks ρ (fun n => σ n)) (hz : Tracks z x) :
    Spur ρ z q v ↔ ∀ᶠ n in haze, ∀ g ∈ (ratPlace (q n)).decomp, x n g = post (σ n) v g :=
  (h.prodMk hz).decAt_iff q fun a => a.2 = act a.1 v - v

theorem smallThin_iff {X : Type*} {a : G → X} {b : ℕ → Γ → X} (h : Tracks a b) :
    SmallThin a ↔ ∀ᶠ n in haze, IsLocallyConstant (b n) := by
  refine ⟨?_, h.smallThin⟩
  rintro ⟨w,hw,hc⟩
  exact ((hw.eq_iff h).mp rfl).mono fun n hn => hn ▸ hc n

theorem trail_iff [Finite M] (h : Tracks ρ (fun n => σ n)) (hz : Tracks z x) :
    Trail ρ z ↔ ∀ᶠ n in haze, Law (σ n) (x n) ∧ IsLocallyConstant (x n) := by
  rw [eventually_and, ← h.law_iff hz, ← hz.smallThin_iff]
  exact ⟨fun k => ⟨k.law,k.smallThin⟩, fun k => ⟨k.1,Thin.pi_iff.mp k.2.thin⟩⟩

end Tracks

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
