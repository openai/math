module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Tuning.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction

/-!
# Every patch model can be tuned

A patch model describes H¹ on finite coefficients. We show
its matrix always underlies a finite-free model for C⁺.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Length

open Patch Common Function
open Nat (Primes)

variable {S : Finset Primes} {R : Type} [CommRing R]

variable (M : CRep R (GalS ℚ S))

local notation "π" => GalS.proj ℚ S

theorem proj_quiet : Quiet S π 1 := by
  intro q hq g hg
  change g ∈ (GalRam.proj ℚ (S : Set Primes)).ker
  rw [GalRam.proj_ker]
  exact GalRam.inertia_le_subgroup (ratPlace q) hq hg

theorem descend [T2Space M] (y : Γ → M)
    (cont : Continuous y)
    (law : ∀ g g', y (g * g') = y g + M.ρ (π g) (y g'))
    (quiet : Quiet S y 0) (arch : y qbarConj = 0) :
    ∃ z : M.Pr, ∀ g, z.val (π g) = y g := by
  let Y : (M.res π).Z1 := .mk y cont law
  have ker : (GalRam.proj ℚ (S : Set Primes)).ker ≤ Y.ker := by
    rw [GalRam.proj_ker]
    apply GalRam.subgroup_le Y.isClosed_ker
    rintro (q : Primes) hq g hg
    refine (Y.mem_ker _).mpr ⟨?_, quiet q hq g hg⟩
    change M.ρ (π g) = 1
    rw [proj_quiet q hq g hg, map_one]
  obtain ⟨z,hz⟩ := (M.mem_range_restZ1 π (GalRam.isQuotientMap_proj ..) Y).mpr
    (fun g hg => ((Y.mem_ker _).mp (ker hg)).2)
  have eq : ∀ g, z (π g) = y g := DFunLike.congr_fun hz
  exact ⟨⟨z,z.2, (eq _).trans arch⟩,eq⟩

end BSD.P6.Length

namespace BSD.P6.Length.Tuning

open Common Patch Function
open Nat (Primes)

variable {S : Finset Primes}
    {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : RepMat Γ ι R}
    (h : Ready S ρ) {A B C : Box R}

variable {I J : Type}

private theorem adjust {k V : Type} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (p q : Module.End k V) :
    ∃ c, IsUnit (p - c * (1 - q * p)) := by
  obtain ⟨s,hs⟩ := (LinearMap.range p).exists_isCompl
  obtain ⟨t,ht⟩ := (LinearMap.ker p).exists_isCompl
  let e := LinearEquiv.ofFinrankEq _ _ (Nat.add_left_cancel
    (p.finrank_range_add_finrank_ker.trans (Submodule.finrank_add_eq_of_isCompl hs).symm))
  let f := Submodule.projectionOnto _ _ ht
  refine ⟨s.subtype.comp (e.toLinearMap.comp f), (Module.End.isUnit_iff _).mpr ?_⟩
  refine (fun a => ⟨a,LinearMap.surjective_of_injective a⟩) ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  have pe : p x = (e (f (x - q (p x)))).val := sub_eq_zero.mp hx
  have px : p x = 0 :=
    Submodule.disjoint_def.mp hs.disjoint (p x) ⟨x,rfl⟩ (pe.symm ▸ (e _).property)
  rw [px,map_zero,sub_zero] at pe
  have fx : f x = 0 := e.injective (by rw [map_zero]; exact Subtype.ext pe.symm)
  exact congrArg Subtype.val
    ((Submodule.projectionOnto_apply_left ht ⟨x,px⟩).symm.trans fx)

open IsLocalRing

private theorem adjust_matrix [Fintype I] [DecidableEq I]
    (P Q : Matrix I I R) :
    ∃ C, IsUnit (P - C * (1 - Q * P)) := by
  let r : Matrix I I R →+* Matrix I I (ResidueField R) := (residue R).mapMatrix
  let e := Matrix.toLinAlgEquiv' (n:=I) (R:=ResidueField R)
  have onto : Surjective r := by
    intro y
    choose c hc using fun i j => residue_surjective (y i j)
    exact ⟨.of c, Matrix.ext hc⟩
  obtain ⟨c,hc⟩ := adjust (e (r P)) (e (r Q))
  obtain ⟨C,rfl⟩ := (e.surjective.comp onto) c
  refine ⟨C, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (residue R),
    (residue R).map_det, ← Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff e]
  change IsUnit (e (r _))
  simp only [map_mul,map_one,map_sub]; exact hc

private theorem adjust_drive [Fintype I] [Fintype J] {D : Matrix I J R}
    (w : Drive h D) (E : Matrix I J R)
    (eq : ∀ (A : Box R) z, act D z = 0 ↔ act E (z : J → A) = 0) :
    ∃ v : Drive h E, v.pick = w.pick := by
  classical
  obtain ⟨P,p⟩ := issue_factor E D ((eq (Box.auto R _) _).mpr (issue_law E))
  obtain ⟨Q,q⟩ := issue_factor D E ((eq (Box.auto R _) _).mp (issue_law D))
  obtain ⟨C,u,hu⟩ := adjust_matrix P Q
  have de : D = u.val * E := by
    rw [hu, Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, ← p, ← q, sub_self, Matrix.mul_zero, sub_zero]
  refine ⟨w.row _ de (fun A => bijective_iff_has_inverse.mpr ⟨act u.inv,?_,?_⟩),rfl⟩
  · intro x; rw [← mul_act,u.inv_val,one_act]
  · intro x; rw [← mul_act,u.val_inv,one_act]

-- Recover by span induction as in [Screen.Basic](../Patch/ScreenBasic.lean).
section
variable {U : Type}
omit [Tight R]

private theorem recover_one (D : Screen R U) (r : D.Col → R) :
    ∃ t : Tie (Rows R U) (Rows R Unit),
      ∀ A z, act D.D z = 0 → t A (act D.read z) () = bill r z := by
  have hr := D.detect.span r
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨j|i,rfl⟩ := hr
    · exact ⟨⟨fun _ => LinearMap.pi fun _ => LinearMap.proj j, fun _ _ => rfl⟩,
        fun _ _ _ => rfl⟩
    · exact ⟨⟨fun _ => 0, fun _ _ => (map_zero _).symm⟩,
        fun _ _ hz => (congrFun hz i).symm⟩
  | zero =>
    exact ⟨⟨fun _ => 0, fun _ _ => (map_zero _).symm⟩, fun _ _ _ => (zero_bill _).symm⟩
  | add _ _ _ _ hr hr' =>
    obtain ⟨t,u⟩ := hr
    obtain ⟨t',u'⟩ := hr'
    refine ⟨⟨fun A => t A + t' A, fun _ _ => ?_⟩, fun A z hz => ?_⟩
    · rw [LinearMap.add_apply,LinearMap.add_apply,map_add,t.sq,t'.sq]
    · rw [add_bill,← u _ _ hz,← u' _ _ hz]; rfl
  | smul c r _ hr =>
    obtain ⟨t,u⟩ := hr
    refine ⟨⟨fun A => c • t A, fun _ _ => ?_⟩, fun A z hz => ?_⟩
    · rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,t.sq]
    · rw [smul_bill,← u _ _ hz]; rfl

private theorem recover (D : Screen R U) :
    ∃ t : Tie (Rows R U) (Rows R D.Col), ∀ A z, act D.D z = 0 →
      t A (act D.read z) = z := by
  classical
  choose t ht using fun j => recover_one D (Pi.single j 1)
  refine ⟨⟨fun A => LinearMap.pi fun j => (LinearMap.proj ()).comp (t j A), ?_⟩,
    fun A z hz => funext fun j => ?_⟩
  · exact fun _ _ => funext fun j => congrFun ((t j).sq ..) ()
  · exact (ht j _ z hz).trans (by rw [single_bill,one_smul])

end

theorem relative_iff (A : Box R) (u : Γ → ι → A) :
    Relative S ρ u ↔ ∃ x, d h A x = 0 ∧ view h A x = uncurry u := by
  constructor
  · intro hu
    have := Tight.t2_module R A
    obtain ⟨z,hz⟩ := descend (roster h A) u hu.continuous hu.law hu.quiet hu.arch
    exact ⟨emit h A z,(exact_emit h A).apply_apply_eq_zero z,
      funext fun _ => congrFun (hz _) _⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨z,rfl⟩ := (exact_emit h A x).mp hx
    obtain rfl : u = z.val ∘ (GalS.proj ℚ S) := congrArg curry e.symm
    obtain ⟨⟨c,l⟩,a⟩ := z.property
    refine ⟨fun g g' => ?_,c.comp (GalS.proj ℚ S).continuous,fun q hq g hg => ?_,a⟩
    · rw [comp_apply,map_mul,l]; rfl
    · rw [comp_apply,proj_quiet q hq g hg]
      exact CRep.Z1.one (M := roster h A) ⟨_,z.property.1⟩

/-- Tune the matrix to C⁺. The drive exhibits the chain map
to the two-term truncation, also for any specialization to finite-type
coefficients. `reads` identifies the map on first cohomology. -/
structure Tune (D : Screen R (Γ × ι)) extends Drive h D.D where
  reads (A : Box R) (z) : act D.D z = 0 → view h A (left A z) = act D.read z

section
variable {D : Screen R (Γ × ι)}

/-- A pick reading precisely the kernel vectors of D. -/
private theorem pick (m : Model S ρ D) :
    ∃ s : Tie (X h) (Rows R D.Col),
      (∀ A x, d h A x = 0 →
        act D.D (s A x) = 0 ∧ view h A x = act D.read (s A x)) ∧
      ∀ A z, act D.D z = 0 → ∃ x, d h A x = 0 ∧ s A x = z := by
  obtain ⟨t,r⟩ := recover D
  have eq (A : Box R) (u) : D.Accepts u ↔ ∃ x, d h A x = 0 ∧ view h A x = u :=
    (m.rel (curry u)).trans (relative_iff h A _)
  refine ⟨t.comp (view h),fun A x hx => ?_, fun A z hz => ?_⟩
  · obtain ⟨z,hz,e⟩ := (eq A _).mpr ⟨x,hx,rfl⟩
    change act D.D (t A (view h A x)) = _ ∧ _ = act D.read (t A (view h A x))
    rw [← e,r A z hz]
    exact ⟨hz,rfl⟩
  · obtain ⟨x,hx,e⟩ := (eq A _).mp ⟨z,hz,rfl⟩
    exact ⟨x,hx,(congrArg (t A) e).trans (r A z hz)⟩

variable {p : Primes} [Algebra ℤ_[p] R]

/-- Every model is a restriction (recording just degree one)
of a full model. -/
theorem tune (hp : p ∈ S) (m : Model S ρ D) : Nonempty (Tune h D) := by
  obtain ⟨s,f,g⟩ := pick h m
  have sep (A) : Separates h s A := by
    intro a b e
    have v (a) := (f A _ ((exact_emit h A).apply_apply_eq_zero a)).2
    apply emit_injective h A
    apply view_injective h A
    rw [v,v]
    exact congrArg _ e
  obtain ⟨E,w,rfl⟩ := drive h s hp m.size (sep _)
  have eq (A : Box R) (z : D.Col → A) : act E z = 0 ↔ act D.D z = 0 := by
    constructor
    · intro hz
      obtain ⟨hx,e⟩ := (w.cycles z _).mp ⟨hz,rfl⟩
      rw [← e]; exact (f A _ hx).1
    · intro hz
      obtain ⟨x,hx⟩ := g A z hz
      exact ((w.cycles z x).mpr hx).1
  obtain ⟨v,hv⟩ := adjust_drive h w D.D eq
  refine ⟨v, fun A z hz => ?_⟩
  obtain ⟨hx,e⟩ := (v.cycles z _).mp ⟨hz,rfl⟩
  rw [(f A _ hx).2,← hv,e]

end

variable {p : Primes} [Algebra ℤ_[p] R]

private theorem residual (hp : p ∈ S) (A : Box R) [Finite A] :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J),
      Fintype.card J = Fintype.card ι + Fintype.card I ∧
      ∃ s : Tie (X h) (Rows R J), Separates h s A := by
  let Z := (roster h A).Pr
  let f := view h
  let I := {v : Z × Z // v.1 ≠ v.2}
  have sep (v : I) : ∃ b,
      f A (emit h A v.val.1) b ≠ f A (emit h A v.val.2) b := by
    by_contra! e
    exact v.2 (emit_injective h A (view_injective h A (funext e)))
  choose b hb using sep
  have := (prFinite h hp A).pr
  let := Fintype.ofFinite I
  refine ⟨I, ι ⊕ I, inferInstance, inferInstance, Fintype.card_sum,
    ⟨fun A => LinearMap.pi (Sum.elim (fun _ => 0)
      (fun i => (LinearMap.proj (b i)).comp (f A))), ?_⟩, ?_⟩
  · intro B C g x
    refine funext ?_
    rintro (i|i)
    · exact (map_zero g).symm
    · exact congrFun (f.sq g x) (b i)
  · intro y z e
    by_contra ne
    exact hb ⟨(y,z),ne⟩ (congrFun e (.inr ⟨(y,z),ne⟩))

omit [Tight R] [Algebra ℤ_[p] R] in
private theorem detects [Fintype J] {U : Type} (E : Matrix I J R) (V : Matrix U J R)
    (test : ∀ (A : Box R) (z : J → A), act E z = 0 → act V z = 0 → z = 0) :
    Detects E V := by
  classical
  let G := Matrix.fromRows E V
  have zero := test (Box.auto R _) (issue G)
    (funext fun i => congrFun (issue_law G) (.inl i))
    (funext fun i => congrFun (issue_law G) (.inr i))
  intro M _ _ z e v
  have g : act G z = 0 := by
    refine funext ?_
    rintro (i|j)
    · exact congrFun e i
    · exact congrFun v j
  refine funext fun j => ?_
  have row : Pi.single j 1 ∈ rowMod G :=
    (issue_zero ..).mp (zero.symm ▸ bill_zero _)
  have := (mem_rowMod_iff G _).mp row z g
  rw [single_bill, one_smul] at this; exact this

omit [Algebra ℤ_[p] R] in
theorem Tune.model {h : Ready S ρ} {D : Screen R (Γ × ι)} (w : Tune h D)
    (size : D.Size (Fintype.card ι)) : Model S ρ D := by
  have rel (A : Box R) (u : Γ → ι → A) : D.Accepts (uncurry u) ↔ Relative S ρ u := by
    rw [relative_iff h A]
    constructor
    · rintro ⟨z,hz,e⟩
      exact ⟨_, ((w.cycles z _).mp ⟨hz,rfl⟩).1, (w.reads A z hz).trans e⟩
    · rintro ⟨x,hx,e⟩
      obtain ⟨hz,he⟩ := (w.cycles _ x).mpr ⟨hx,rfl⟩
      exact ⟨_,hz, by rw [← w.reads _ _ hz,he,e]⟩
  refine ⟨size,?_⟩
  intro M _ _ _ u
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have := Tight.isModuleTopology_finite R M
  exact rel (box R M) u

include h in
theorem existence (hp : p ∈ S) : ∃ D, Model S ρ D := by
  have := finite_resBox R
  obtain ⟨I,J,_,_,size,s,sep⟩ := residual h hp (resBox R)
  obtain ⟨E,w,-⟩ := drive h s hp size sep
  obtain ⟨V,e⟩ := ((view h).comp w.left).exists_mat
  have det : Detects E V := by
    apply detects
    intro A z hz v
    have lz : w.left A z = 0 := view_injective h A (by rw [map_zero]; exact (e A z).trans v)
    obtain ⟨-,eq⟩ := (w.cycles _ _).mp ⟨hz,lz⟩
    exact eq.symm.trans (map_zero _)
  let D : Screen R (Γ × ι) := ⟨I,J,E,V,det⟩
  exact ⟨D,Tune.model (h:=h) ⟨w,fun A z _ => e A z⟩ size⟩

end BSD.P6.Length.Tuning

end OAI.NumberTheory.BirchSwinnertonDyer
