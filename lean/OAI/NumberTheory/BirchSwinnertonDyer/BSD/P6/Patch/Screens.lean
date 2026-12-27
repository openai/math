module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Problems
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ThinLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.Count
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Problem.Counts.Tests

/-!
# Screens for primal and dual problems

* Local detection and residual constancy imply finiteness of cocycle
  solution sets for finite coefficients.
* With this finiteness in hand we can transfer the Greenberg–Wiles count.
* Hence, by the finite testing theorem, our problems are realized by
  screens with the appropriate size; and transposing any realization
  of the primal problem (of that size) realizes the paired dual problem.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Topology Filter Common

open IsLocalRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

variable {p : Primes} {S S' : Finset Tape} {q : Tape}
variable {ρ : RepMat G ι R} {z y : G → ι → M} {v w : ι → M}

/-! ### Finiteness -/

private theorem finite_diff {A B : Type} [AddGroup A] {X Y : Set A}
    (f : A → B) (hf : (f '' X).Finite) (hY : Y.Finite)
    (hd : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x - y ∈ Y) :
    X.Finite := by
  apply Set.Finite.of_finite_fibers f hf
  rintro _ ⟨y,hy,rfl⟩
  exact (hY.image (· + y)).subset fun x hx =>
    ⟨_, hd x hx.1 y hy hx.2, sub_add_cancel x y⟩

theorem Peace.of_map_finite {N : Type} [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    [Finite M] [Finite N] (hf : Function.Injective f)
    (h : Peace S ρ (fun g => f ∘ z g)) :
    Peace S ρ z :=
  .of_map hf h (.of_map_finite hf h.toTrail)

theorem finite_peace_extension [Finite M] (L : Submodule R M)
    (hL : Set.Finite {z : G → ι → L | Peace S ρ z})
    (hQ : Set.Finite {z : G → ι → M ⧸ L | Peace S ρ z}) :
    Set.Finite {z : G → ι → M | Peace S ρ z} := by
  apply finite_diff (fun z g => L.mkQ ∘ z g) _
    (hL.image (fun z g => L.subtype ∘ z g))
  · intro x hx y hy e
    have hk (g : G) (i : ι) : x g i - y g i ∈ L :=
      (Submodule.Quotient.eq L).mp (congrFun (congrFun e g) i)
    exact ⟨(fun g i => ⟨_, hk g i⟩),
      Peace.of_map_finite L.subtype_injective (Peace.sub hx hy), rfl⟩
  · exact hQ.subset (Set.image_subset_iff.mpr fun _ hx => Peace.map hx _)

private theorem grid_cover (p : Primes) (S : Finset Tape) :
    ∃ s, p ∈ s ∧ ∀ q ∈ S, Away q (grid s) → Moving q := by
  have (q : Tape) : ∃ a, Moving q ∨ q =ᶠ[haze] tape a := by
    rcases moving_or q with h|⟨a,h⟩
    · exact ⟨p,.inl h⟩
    · exact ⟨_,.inr h⟩
  choose f hf using this
  exact ⟨insert p (S.image f),Finset.mem_insert_self .., fun q hq ha =>
    (hf q).resolve_right (apart_iff.mp (ha.apart (tape_mem_grid.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)))))⟩

variable [TopologicalSpace R] [Tight R] [Algebra ℤ_[p.val] R]

theorem Tour.finite_peace_blur [Finite M] {σ : RepMat Γ ι R}
    (h : Tour p S (blurM σ)) (hc : Continuous σ) :
    Set.Finite {z : G → ι → M | Peace S (blurM σ) z} := by
  obtain ⟨s,hp,hs⟩ := grid_cover p S
  have hq : QuietOn (grid s) (blurM σ) 1 :=
    h.quiet.of_forall fun q hq ha _ hg => by
      rw [blurM_apply,hg.blur_eq_one (hs q hq ha),map_one]
  have hr : Ready s σ := ⟨hc, fun q hq' g hg => by
    simpa [blurM_apply] using hq.still q hq' g hg⟩
  apply finite_diff (fun z (q : S) => z (tau p q)) (Set.toFinite _) (hr.finite_peace hp M)
  intro x hx y hy e
  have hd := Peace.sub hx hy
  refine ⟨hd.toTrail, hd.quiet.of_forall fun q hq ha g hg => ?_⟩
  exact hd.toTrail.zero_of_tau h.light (hs q hq ha) (sub_eq_zero.mpr (congrFun e ⟨q,hq⟩)) hg

theorem Tour.finite_peace (h : Tour p S ρ)
    (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    Set.Finite {z : G → ι → M | Peace S ρ z} := by
  induction e : Nat.card M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    cases subsingleton_or_nontrivial M
    · exact Set.toFinite _
    let L := maximalIdeal R • (⊤ : Submodule R M)
    apply finite_peace_extension L
    · have hl : ⊤ ≠ L :=
        Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
          ((jacobson_eq_maximalIdeal _ bot_ne_top).ge.trans (Ideal.jacobson_mono bot_le))
      have hc : Nat.card L < n := by
        change Nat.card (L : Set M) < _
        rw [Nat.card_coe_set_eq, ← e]
        exact Set.ncard_lt_card fun he => hl (SetLike.coe_injective he.symm)
      exact ih _ hc _ rfl
    · let : TopologicalSpace (ResidueField R) := ⊥
      have : DiscreteTopology (ResidueField R) := ⟨rfl⟩
      have := Tight.of_discrete (ResidueField R)
      obtain ⟨σ,hσ,e⟩ := h.light.residual
      let : Module (ResidueField R) (M ⧸ L) :=
        (inferInstance : Module (R ⧸ maximalIdeal R) (M ⧸ L))
      have : Finite (M ⧸ L) := Finite.of_surjective _ L.mkQ_surjective
      have hf : Set.Finite {z : G → ι → M ⧸ L | Peace S (pushM (residue R) ρ) z} := by
        rw [e]
        exact Tour.finite_peace_blur (e ▸ h.push (residue R)) hσ.continuous
      exact hf.subset fun z hz => (peace_compHom residue_surjective z).mp hz

/-! ### Testability -/

variable {B : Finset Tape} (h : Tour p S ρ)
include h

theorem Tour.finite_primal (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    Finite {z : G → ι → M // Primal S ρ z} :=
  (h.finite_peace M).subset (fun _ hz => Primal.toPeace hz)

theorem Tour.finite_north (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    Finite {z : G → ι → M // North p S ρ z} :=
  (h.finite_peace M).subset (fun _ hz => North.toPeace hz)

theorem Tour.testable_flatP : (flatP S ρ).Testable where
  zero := Primal.zero
  add := fun hx hy => Primal.add hx hy
  map f hx := Primal.map hx f
  reflect _ hf hx := Primal.of_map hf hx (.of_map_finite hf (Primal.toPeace hx))
  finite M _ _ _ := by
    have := h.finite_primal M
    exact Finite.of_injective
      (fun x => (⟨_, x.2⟩ : {z : G → ι → M // Primal S ρ z}))
      fun _ _ e => Subtype.ext (congrArg Function.uncurry (congrArg Subtype.val e))

private theorem marks_finite [Finite M] {P : Problem R (Marks B ι)}
    (hp : ∀ x : Marks B ι → M, P.Good x → Peace S ρ (path x)) :
    Finite (P.Solutions M) := by
  have : Finite {z : G → ι → M // Peace S ρ z} := h.finite_peace M
  exact Finite.of_injective
    (fun x => ((⟨_, hp x.val x.2⟩ : {z // Peace S ρ z}), token x.val))
    fun _ _ e => Subtype.ext (marks_ext (congrArg (fun a => a.1.val) e) (congrArg Prod.snd e))

theorem Tour.testable_markP : (markP S ρ B).Testable where
  zero := ⟨.zero,fun _ => .zero⟩
  add hx hy := ⟨hx.1.add hy.1,fun q => (hx.2 q).add (hy.2 q)⟩
  map f hx := ⟨hx.1.map f,fun q => (hx.2 q).map f⟩
  reflect _ hf hx :=
    ⟨.of_map hf hx.1 (.of_map_finite hf hx.1.toPeace),fun q => .of_map hf (hx.2 q)⟩
  finite _ := marks_finite h fun _ hx => hx.1.toPeace

theorem Tour.testable_markQ : (markQ p S ρ B).Testable where
  zero := ⟨.zero,fun _ => .zero⟩
  add hx hy := ⟨hx.1.add hy.1,fun q => (hx.2 q).add (hy.2 q)⟩
  map f hx := ⟨hx.1.map f,fun q => (hx.2 q).map f⟩
  reflect _ hf hx :=
    ⟨.of_map hf hx.1 (.of_map_finite hf hx.1.toPeace),fun q => .of_map hf (hx.2 q)⟩
  finite _ := marks_finite h fun _ hx => hx.1.toPeace

/-! ### Counts -/

section
variable (hB : Qualified p S B)
  {σ : ℕ → RepMat Γ ι R} (ht : Tracks ρ (fun n => σ n))
include ht hB

private theorem Tour.card_markP (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    ∀ᶠ n in haze, Nat.card ((markP S ρ B).Solutions M) =
      Nat.card (GW.Pr (slice S n) (σ n) (slice B n) M) := by
  have e := ht.card_witness B (h.valid.inj.mono fun _ hn => hn.mono hB.sub)
    (Primal S ρ) (fun n x => GW.Plain (slice S n) (σ n) x ∧ x qbarConj = 0)
    (h.finite_primal M) (fun _ hz => hz.toTrail.smallThin)
    (fun _ => ⟨⟨.zero,.const _,fun _ _ _ _ => rfl⟩,rfl⟩)
    (fun _ _ => ht.primal_iff)
  filter_upwards [e] with n he
  simp only [GW.Pr, ← and_assoc]
  rw [← he]
  exact Nat.card_congr (pathsEquiv.subtypeEquiv (fun _ => Iff.rfl))

private theorem Tour.card_markQ (M : Type) [AddCommGroup M] [Module R M] [Finite M] :
    ∀ᶠ n in haze, Nat.card ((markQ p S ρ B).Solutions M) =
      Nat.card (GW.Du p (slice S n) (σ n) (slice B n) M) := by
  have e := ht.card_witness B (h.valid.inj.mono fun _ hn => hn.mono hB.sub)
    (North p S ρ) (fun n x => GW.Plain (slice S n) (σ n) x ∧ GW.Witness (σ n) x p 0)
    (h.finite_north M) (fun _ hz => hz.toTrail.smallThin)
    (fun _ => ⟨⟨.zero,.const _,fun _ _ _ _ => rfl⟩,by simp [GW.Witness,Patch.post]⟩)
    (fun _ _ => ht.north_iff)
  filter_upwards [e] with n he
  simp only [GW.Du, ← and_assoc]
  rw [← he]
  exact Nat.card_congr (pathsEquiv.subtypeEquiv (fun _ => Iff.rfl))

end

private theorem Tour.counts_finite [Finite R] (hB : Qualified p S B) :
    (markP S ρ B).Counts (markQ p S (Patch.twin p ρ) (opposite p S B)) (Fintype.card ι) := by
  intro M _ _ _
  obtain ⟨σ,ht,_⟩ := h.light.exists_tracks
  obtain ⟨n,h1,h2,h3,h4,h5⟩ :=
    ((h.card_markP hB ht (CharacterModule M)).and
      ((h.twin.card_markQ (Qualified.opposite (B := B)) (ht.twin p) M).and
        ((hB.slice_opposite h.valid).and
          ((hB.slice_notMem h.valid).and (h.tracks_ready ht))))).exists
  rw [h1,h2,h3, ← Nat.card_eq_fintype_card]
  exact GW.count p (mem_slice_of_tape h.valid.mem n) h5 M (slice_mono hB.sub n) h4

theorem Tour.counts_markP (hB : Qualified p S B) :
    (markP S ρ B).Counts (markQ p S (Patch.twin p ρ) (opposite p S B)) (Fintype.card ι) := by
  intro M _ _ _
  obtain ⟨A,_,_,_,_,_,_,φ,hφ,rfl⟩ := finite_base p R M
  have e := (h.push φ).counts_finite hB M
  rw [← pushM_twin] at e
  refine Eq.trans ?_ (e.trans (congrArg (_ * ·) (Nat.card_congr
    (Equiv.subtypeEquivRight (markQ_compHom hφ))).symm))
  exact Nat.card_congr (Equiv.subtypeEquivRight (markP_compHom hφ))

theorem Tour.counts_flatP :
    (flatP S ρ).Counts (markQ p S (Patch.twin p ρ) (opposite p S ∅)) (Fintype.card ι) := by
  intro M _ _ _
  rw [← h.counts_markP Qualified.empty]
  exact Nat.card_congr {
    toFun x := ⟨marks (Function.curry x.val) 0,x.2,fun q => isEmptyElim q⟩
    invFun x := ⟨Function.uncurry (path x.val),x.2.1⟩
    left_inv _ := rfl
    right_inv _ := Subtype.ext (marks_ext rfl (funext (fun q => isEmptyElim q)))
  }

/-! ### Screen results -/

theorem Tour.exists_flatP :
    ∃ D : Screen R _, D.Size (Fintype.card ι) ∧ D.Realizes (flatP S ρ) :=
  h.counts_flatP.exists_screen h.testable_flatP h.twin.testable_markQ rises_flatP

theorem Tour.transpose_flatP
    {D : Screen R (G × ι)}
    (hs : D.Size (Fintype.card ι)) (hr : D.Realizes (flatP S ρ)) :
    ∃ F hF, (D.transpose F hF).Realizes (markQ p S (Patch.twin p ρ) (opposite p S ∅)) :=
  h.counts_flatP.transpose h.twin.testable_markQ rises_markQ hs hr

theorem Tour.exists_markP (hB : Qualified p S B) :
    ∃ D : Screen R _, D.Size (Fintype.card ι) ∧ D.Realizes (markP S ρ B) :=
  (h.counts_markP hB).exists_screen h.testable_markP h.twin.testable_markQ rises_markP

theorem Tour.transpose_markP (hB : Qualified p S B)
    {D : Screen R (Marks B ι)}
    (hs : D.Size (Fintype.card ι)) (hr : D.Realizes (markP S ρ B)) :
    ∃ F hF, (D.transpose F hF).Realizes (markQ p S (Patch.twin p ρ) (opposite p S B)) :=
  (h.counts_markP hB).transpose h.twin.testable_markQ rises_markQ hs hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
