module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.Count

/-! # Transfers and constant tours -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

open IsLocalRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

variable {p : Primes} {S S' : Finset Tape} {q : Tape}
variable {ρ : RepMat G ι R} {z y : G → ι → M} {v w : ι → M}

namespace Tracks

variable {σ : ℕ → RepMat Γ ι R} {x : ℕ → Γ → ι → M} (h : Tracks ρ (fun n => σ n))
include h

theorem peace_iff [Finite M] (hz : Tracks z x) :
    Peace S ρ z ↔ ∀ᶠ n in haze, GW.Plain (slice S n) (σ n) (x n) := by
  simp only [GW.Plain, ← and_assoc]
  rw [eventually_and, ← h.trail_iff hz, ← hz.quietOn_iff]
  exact ⟨fun h => ⟨h.toTrail,h.quiet⟩, fun h => ⟨h.1,h.2⟩⟩

theorem primal_iff [Finite M] (hz : Tracks z x) :
    Primal S ρ z ↔
      ∀ᶠ n in haze, GW.Plain (slice S n) (σ n) (x n) ∧ x n qbarConj = 0 := by
  rw [eventually_and, ← h.peace_iff hz]
  exact ⟨fun h => ⟨h.toPeace, (hz.eq mirror _).mp h.arch⟩,
    fun h => ⟨h.1, (hz.eq mirror _).mpr h.2⟩⟩

theorem witness_iff (hz : Tracks z x) :
    Spur ρ z q v ↔ ∀ᶠ n in haze, GW.Witness (σ n) (x n) (q n) v :=
  h.spur_iff hz

theorem north_iff [Finite M] (hz : Tracks z x) :
    North p S ρ z ↔
      ∀ᶠ n in haze, GW.Plain (slice S n) (σ n) (x n) ∧ GW.Witness (σ n) (x n) p 0 := by
  rw [eventually_and, ← h.peace_iff hz]
  exact ⟨fun h' => ⟨h'.toPeace, (h.witness_iff hz).mp h'.spur⟩,
    fun h' => ⟨h'.1,(h.witness_iff hz).mpr h'.2⟩⟩

theorem twin (p : Primes) [Algebra ℤ_[p.val] R] [Finite R] :
    Tracks (twin p ρ) (fun n => GW.twin p (σ n)) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hc := Tracks.blur ((IsLocallyConstant.iff_continuous _).mpr
    (GW.continuous_cycR (R := R) p))
  intro g
  filter_upwards [hc g, h (g⁻¹)] with n h1 h2
  exact congrArg₂ (fun a m => a • m.transpose) h1 h2

end Tracks

/-- For finite modules, reduce coefficient ring to a finite tight quotient.
The given module instance can be replaced (by `subst`) with a
`Module.compHom` instance. -/
theorem finite_base (p : Primes) (R M : Type) [CommRing R] [TopologicalSpace R] [Tight R]
    [Algebra ℤ_[p.val] R] [AddCommGroup M] [m : Module R M] [Finite M] :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : Tight A) (_ : Finite A)
      (_ : Algebra ℤ_[p.val] A) (_ : Module A M)
      (φ : R →+* A), Function.Surjective φ ∧ m = Module.compHom M φ := by
  obtain ⟨n,hn⟩ := Tight.finite_test R M
  let I := maximalIdeal R ^ (n+1)
  have hi : Module.IsTorsionBySet R M (I : Set R) := fun x a =>
    @hn x ⟨a.1, Ideal.pow_le_pow_right n.le_succ a.2⟩
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      (Ideal.pow_le_self (Nat.succ_ne_zero n)))
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Finite (R ⧸ I) := Tight.finite_level R _
  have : DiscreteTopology (R ⧸ I) := Tight.discrete_level R _
  exact ⟨R ⧸ I, inferInstance, inferInstance, Tight.of_discrete _, inferInstance,
    inferInstance, hi.module, Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, Module.ext rfl⟩

variable {s : Finset Primes} {σ : RepMat Γ ι R}

/-- An ordinary small cocycle gives a patch one on a constant grid. -/
theorem peace_blur [Finite M] {x : Γ → ι → M} (h : GW.Plain s σ x) :
    Peace (grid s) (blurM σ) (x ∘ blur) where
  law g k := by rw [Function.comp_apply,map_mul,h.1]; rfl
  thin := Thin.pi_iff.mp (SmallThin.blur h.2.1).thin
  quiet := h.2.2.blur

theorem primal_blur [Finite M] {x : Γ → ι → M} (h : SmallRel s σ x) :
    Primal (grid s) (blurM σ) (x ∘ blur) := by
  obtain ⟨h,e⟩ := (GW.smallRel_iff_plain x).mp h
  exact ⟨peace_blur h, by simpa using e⟩

section
variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p.val] R]

theorem Ready.finite_plain (h : Ready s σ) (hp : p ∈ s)
    (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    Set.Finite {x : Γ → ι → M | GW.Plain s σ x} := by
  obtain ⟨A,_,_,_,_,_,_,φ,hφ,rfl⟩ := finite_base p R M
  exact GW.finite_plain p hp (h.push (Tight.continuous φ)) M

/-- Constant-grid criterion for peace: ordinary cocycles exhaust the patch ones. -/
theorem Ready.peace_iff [Finite M] (h : Ready s σ) (hp : p ∈ s) :
    Peace (grid s) (blurM σ) z ↔ ∃ x, GW.Plain s σ x ∧ z = x ∘ blur := by
  refine ⟨?_, by rintro ⟨_,hx,rfl⟩; exact peace_blur hx⟩
  intro hz
  obtain ⟨w,hw,_⟩ := hz.toTrail.smallThin
  suffices hh : ∀ᶠ n in haze, GW.Plain s σ (w n) by
    obtain ⟨x,hx,e⟩ := haze_finite_set (h.finite_plain hp M) hh
    exact ⟨x,hx,(hw.eq_iff (.blur hx.2.1)).mpr e⟩
  obtain ⟨A,_,_,_,_,_,_,φ,hφ,rfl⟩ := finite_base p R M
  have ha : Peace (grid s) (blurM (pushM φ σ)) z := (peace_compHom hφ z).mp hz
  have ht : Tracks (blurM (pushM φ σ)) (fun _ => pushM φ σ) :=
    .blur ((IsLocallyConstant.iff_continuous _).mpr (h.push (Tight.continuous φ)).continuous)
  have hh := (ht.peace_iff hw).mp ha
  simp only [slice_grid] at hh
  exact hh

theorem Ready.primal_iff [Finite M] (h : Ready s σ) (hp : p ∈ s) :
    Primal (grid s) (blurM σ) z ↔ ∃ x, SmallRel s σ x ∧ z = x ∘ blur := by
  refine ⟨?_, by rintro ⟨_,hx,rfl⟩; exact primal_blur hx⟩
  intro hz
  obtain ⟨x,hx,rfl⟩ := (h.peace_iff hp).mp hz.toPeace
  exact ⟨x,(GW.smallRel_iff_plain _).mpr ⟨hx,by simpa using hz.arch⟩,rfl⟩

theorem Ready.finite_peace (h : Ready s σ) (hp : p ∈ s)
    (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    Set.Finite {z : G → ι → M | Peace (grid s) (blurM σ) z} :=
  ((h.finite_plain hp M).image (· ∘ blur)).subset fun _ hz => by
    obtain ⟨x,hx,rfl⟩ := (h.peace_iff hp).mp hz
    exact ⟨x,hx,rfl⟩

end

/-! ### Cardinalities -/

private theorem transfer_pairs
    {A B : Type} [Finite A] [Finite B]
    (P : (G → A) × B → Prop)
    (Q : ℕ → (Γ → A) × B → Prop)
    (hf : Finite {x // P x})
    (hs : ∀ x, P x → SmallThin x.1)
    (hn : ∀ n, ∃ x, Q n x)
    (ht : ∀ z x b, Tracks z x → (P (z,b) ↔ ∀ᶠ n in haze, Q n (x n,b))) :
    ∀ᶠ n in haze, Nat.card {z // P z} = Nat.card {x // Q n x} := by
  have (n : ℕ) : Nonempty {x // Q n x} := (hn n).elim fun x h => ⟨⟨x,h⟩⟩
  apply transfer_card (fun z y => Tracks z.val.1 (fun n => (y n).val.1) ∧
      ∀ᶠ n in haze, (y n).val.2 = z.val.2)
  · rintro ⟨⟨z,b⟩,hz⟩
    obtain ⟨x,hx,_⟩ := hs _ hz
    have he : ∀ᶠ n in haze, ∃ a : {x // Q n x}, a.val = (x n,b) :=
      ((ht z x b hx).mp hz).mono fun _ h => ⟨⟨_,h⟩,rfl⟩
    obtain ⟨y,hy⟩ := haze_exists.mp he
    exact ⟨y,hx.congr (hy.mono fun _ h => congrArg Prod.fst h.symm),
      hy.mono fun _ h => congrArg Prod.snd h⟩
  · intro y
    obtain ⟨z,hz⟩ := exists_tracks fun n => (y n).val.1
    obtain ⟨b,hb⟩ := haze_finite fun n => (y n).val.2
    refine ⟨⟨(z,b), (ht z _ b hz).mpr ?_⟩,hz,hb⟩
    exact hb.mono fun n h => h ▸ (y n).prop
  · rintro z z' y y' ⟨h,hb⟩ ⟨h',hb'⟩
    simp only [Subtype.ext_iff, Prod.ext_iff, eventually_and]
    refine and_congr (h.eq_iff h') (transfer_of_eventually ?_)
    filter_upwards [hb,hb'] with n e e'
    rw [e,e']

theorem Tracks.card_witness [Finite M] {σ : ℕ → RepMat Γ ι R}
    (h : Tracks ρ (fun n => σ n))
    (B : Finset Tape)
    (hi : ∀ᶠ n in haze, Set.InjOn (fun q : Tape => q n) B)
    (P : (G → ι → M) → Prop) (Q : ℕ → (Γ → ι → M) → Prop)
    (hf : Finite {z // P z})
    (hs : ∀ z, P z → SmallThin z)
    (hn : ∀ n, Q n 0)
    (ht : ∀ z x, Tracks z x → (P z ↔ ∀ᶠ n in haze, Q n (x n))) :
    ∀ᶠ n in haze,
      Nat.card {a : (G → ι → M) × (B → ι → M) //
        P a.1 ∧ ∀ q : B, Spur ρ a.1 q (a.2 q)} =
      Nat.card {a : (Γ → ι → M) × (slice B n → ι → M) //
        Q n a.1 ∧ ∀ q : slice B n, GW.Witness (σ n) a.1 q (a.2 q)} := by
  let L (a : (G → ι → M) × (B → ι → M)) :=
    P a.1 ∧ ∀ q : B, Spur ρ a.1 q (a.2 q)
  let W (n : ℕ) (a : (Γ → ι → M) × (B → ι → M)) :=
    Q n a.1 ∧ ∀ q : B, GW.Witness (σ n) a.1 (q.val n) (a.2 q)
  have hl : Finite {a // L a} := Finite.of_injective
    (fun a => ((⟨_,a.prop.1⟩ : {z // P z}), a.val.2))
    fun _ _ e => Subtype.ext (congrArg (fun b => (b.1.val,b.2)) e)
  have hw n : ∃ a, W n a := ⟨(0,0),hn n, by simp [GW.Witness,post]⟩
  have htr z x b (hx : Tracks z x) : L (z,b) ↔ ∀ᶠ n in haze, W n (x n,b) := by
    simp only [L,W,eventually_and,eventually_all]
    exact and_congr (ht _ _ hx) (forall_congr' fun _ => h.witness_iff hx)
  filter_upwards [hi, transfer_pairs L W hl (fun _ ha => hs _ ha.1) hw htr] with n hn he
  let e : B ≃ slice B n := Equiv.ofBijective
    (fun q => ⟨q.val n, apply_mem_slice q.prop n⟩) ⟨
      fun a b he => Subtype.ext (hn a.prop b.prop (congrArg Subtype.val he)),
      fun q => by
        obtain ⟨a,ha,hq⟩ := mem_slice.mp q.prop
        exact ⟨⟨a,ha⟩,Subtype.ext hq⟩⟩
  refine he.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.prodCongr
    (Equiv.refl _) (Equiv.arrowCongr e.symm (Equiv.refl _))) ?_)).symm
  intro a
  exact and_congr Iff.rfl e.surjective.forall


theorem Qualified.slice_notMem {B : Finset Tape} (h : Qualified p S B) (hv : Valid p S) :
    ∀ᶠ n in haze, p ∉ slice B n :=
  hv.away hv.mem h.sub h.notMem

theorem Qualified.slice_opposite {B : Finset Tape} (h : Qualified p S B) (hv : Valid p S) :
    ∀ᶠ n in haze, slice (Patch.opposite p S B) n = slice S n \ insert p (slice B n) := by
  filter_upwards [hv.inj] with n hn
  have e : insert p (slice B n) = slice (insert (tape p) B) n := by simp
  rw [e]
  ext a
  rw [Finset.mem_sdiff, mem_slice]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp hq
    refine ⟨apply_mem_slice hs _, fun ha => ?_⟩
    obtain ⟨r,hr,hqr⟩ := mem_slice.mp ha
    exact he ((hn (Finset.insert_subset hv.mem h.sub hr) hs hqr) ▸ hr)
  · rintro ⟨hq,he⟩
    obtain ⟨q,hs,rfl⟩ := mem_slice.mp hq
    exact ⟨q,Finset.mem_sdiff.mpr ⟨hs,fun hb => he (apply_mem_slice hb _)⟩,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
