module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Belfry

/-!
# Limits on high sheets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

variable {K L : Set D} {a b c d : D} {s t : ℝ}

open Studio.Fabric
namespace Local

section

variable (p : ℕ) (M : Coef)

structure Crack where
  L : Coef
  R : Coef
  incl : L →+ M
  proj : M →+ R
  inj : Injective incl
  sj : Surjective proj
  ex : Exact incl proj
  mod : Exact (p • AddMonoidHom.id M) proj

theorem crack : Nonempty (Crack p M) := by
  let H := (p • AddMonoidHom.id M).range
  exact ⟨{
    L := .of H
    R := .of (M ⧸ H)
    incl := H.subtype
    proj := QuotientAddGroup.mk' H
    inj := Subtype.val_injective
    sj := QuotientAddGroup.mk'_surjective H
    ex := fun x => (QuotientAddGroup.eq_zero_iff x).trans
      ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩
    mod := fun x => QuotientAddGroup.eq_zero_iff x
  }⟩

variable {p M}

theorem Crack.kill (q : Crack p M) (x : q.R) : p • x = 0 := by
  obtain ⟨x,rfl⟩ := q.sj x
  rw [← map_nsmul]
  exact q.mod.apply_apply_eq_zero x

theorem Crack.down (q : Crack p M) {n : ℕ} (h : ∀ x : M, p^(n+1) • x = 0)
    (x : q.L) : p^n • x = 0 := by
  obtain ⟨y,e⟩ := (q.mod _).mp (q.ex.apply_apply_eq_zero x)
  change p • y = q.incl x at e
  apply q.inj
  rw [map_nsmul,map_zero, ← e, ← mul_smul, ← pow_succ,h]

theorem crack_induction (P : Coef → Prop)
    (base : ∀ M : Coef, (∀ x : M, p • x = 0) → P M)
    (step : ∀ M (q : Crack p M),
      PPrimary p M → PPrimary p q.L → PPrimary p q.R →
      P q.L → P q.R → P M)
    (h : PPrimary p M) : P M := by
  obtain ⟨n,h⟩ := h
  induction n generalizing M with
  | zero =>
    simp only [pow_zero,one_smul] at h
    exact base M (fun _ => h _)
  | succ n ih =>
    obtain ⟨q⟩ := crack p M
    exact step M q ⟨_,h⟩ ⟨_,q.down h⟩ (primary_of_kill q.kill)
      (ih (q.down h)) (base _ q.kill)

end

variable {B : Spools E.R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}
variable {M N : Coef} {p : ℕ} [Fact p.Prime]

universe u

/-- Bundle one high position (at one prime). -/
structure Peal (B : Spools E.R D) (p : ℕ) [Fact p.Prime] where
  n : ℕ → Pin →+o D
  G : ℕ → Globe
  C : Carillon B n G
  good : ℕ → D → Prop
  H : Belfry C good
  i : ℕ
  S : Stalks.{u} p
  t : ℝ
  ht : 0 ≤ t
  d : D
  hd : good i d

namespace Peal

variable (v : Peal B p)

abbrev depth : Stalks.Depth := ⟨v.t,v.ht⟩
abbrev pin := v.n v.i
abbrev A (M) := v.C.act v.i M
lemma cl (M) : Clear (B.F M) v.pin := v.C.clear v.i M
abbrev time := timer p v.pin
abbrev walls : Set D := {v.time v.t}
abbrev band (M) := ↥(sheet (B.F M) v.walls v.d)
abbrev deep (M) : ℝ → Submodule E.R (v.band M) := dusk (B.F M) v.time v.ht v.d
abbrev word (M) : ScriptWord p →+* Module.End E.R (v.band M) :=
  (v.A M).octave (v.cl M) (Focus.timed v.ht) v.d
abbrev coeff (f : M →+ N) : v.band M →ₗ[E.R] v.band N := B.sMap f v.walls v.d

theorem horizon (M) : Horizon (B.F M) v.time (v.good v.i) :=
  v.H.horizon v.i M p ⊤

theorem stretch (M) : Stretch v.t (v.deep M) :=
  (v.horizon M).stretch (v.A M) (v.cl M) (v.H.works v.i) v.hd v.ht
theorem firm (M) : E.Firm (v.band M) := (v.stretch M).stone.firm

theorem word_natural (f : M →+ N) (a x) :
    v.coeff f (v.word M a x) = v.word N a (v.coeff f x) := by
  have t : (B.F M).Carries (B.F N) (B.map f) 0 :=
    fun d => by rw [add_zero]; exact B.goes f d
  exact Subtype.ext ((v.A M).tune_natural (v.cl M) (Focus.timed v.ht) (v.A N)
    (v.cl N) (Focus.timed v.ht) (fun _ _ => v.C.natural v.i f _) t (add_zero v.d).le a x.val)

theorem air (M) : Stalks.Air (v.word M) := (v.A M).octave_air ..

theorem residue (q : Crack p M) : Point.ModSpace p (v.coeff q.proj) := by
  have all := Belfry.sheets v.H.vertical v.horizon v.hd v.ht
  refine ⟨all.surjective q.proj q.sj,?_⟩
  have e : Exact (v.coeff (p • AddMonoidHom.id M)) (v.coeff q.proj) :=
    all.exact (fun _ _ => B.sMap_comp ..) _ _ q.mod
  have eq : v.coeff (p • AddMonoidHom.id M) = (p : Module.End E.R (v.band M)) := by
    apply LinearMap.ext
    intro x
    rw [coeff,B.sMap_nat,Module.End.natCast_apply]
  rw [← eq]
  exact Submodule.ext (fun _ => (e _).symm)

theorem reduced (q : Crack p M) (a) : (v.residue q).red (v.word M a) = v.word q.R a := by
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := (v.residue q).surj x
  rw [Point.ModSpace.red_apply,v.word_natural]

theorem flash_exists (hp : PPrimary p M) :
    ∃ τ, v.S.Flash v.depth (v.word M) τ := by
  obtain ⟨q⟩ := crack p M
  obtain ⟨k,kill⟩ := hp
  refine v.S.calibrateRank v.depth (v.stretch M).toSolidRank (v.stretch q.R).toSolidRank
    (v.residue q) _ (v.air M) (fun a => ?_) k (B.sKill _ _ kill)
  rw [v.reduced]
  exact (v.A q.R).visible v.ht (v.cl q.R) (v.H.works v.i)
    (fun U => (v.H.horizon v.i q.R p U).solid v.hd)
    (fun _ => B.sKill _ _ q.kill) a

@[no_expose] def beam (hp : PPrimary p M) : Light p →+* Module.End E.R (v.band M) :=
  (v.flash_exists hp).choose

theorem flash (hp : PPrimary p M) : v.S.Flash v.depth (v.word M) (v.beam hp) :=
  (v.flash_exists hp).choose_spec

theorem natural (hm : PPrimary p M) (hn : PPrimary p N) (f : M →+ N) (z x) :
    v.coeff f (v.beam hm z x) = v.beam hn z (v.coeff f x) :=
  (v.flash hm).inter (v.flash hn) (v.firm N) _ (v.word_natural f) z x

theorem comm (hm : PPrimary p M) (a z) : Commute (v.word M a) (v.beam hm z) :=
  (v.flash hm).comm (v.firm M) (v.air M) a z

open Filter

private theorem closed {X : Type} [AddCommGroup X] [Module E.R X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → X} {x : X}
    {A : Submodule E.R X}
    (s : E.Stone X) (a : E.Compact (A : Set X))
    (h : E.Rides l u x) (m : ∀ i, u i ∈ A) : x ∈ A := by
  suffices A.mkQ x = 0 by simpa using this
  apply (s.module_quotient a).firm.unique (h.map A.mkQ)
  exact (E.rides_const _).congr (Eventually.of_forall (fun i => by symm; simp [m]))

theorem word_deep (a) {x} (hx : x ∈ v.deep M s) :
    v.word M a x ∈ v.deep M s :=
  (v.A M).octave_head v.ht ⊤ (v.cl M) a hx

theorem keep (hm : PPrimary p M) (z) {x} (hx : x ∈ v.deep M s) :
    v.beam hm z x ∈ v.deep M s :=
  closed (v.stretch M).stone ((v.stretch M).compact _)
    ((v.flash hm).tends z x) (fun _ => v.word_deep _ hx)

theorem row (q : Crack p M) (s) :
    TailRow (v.deep q.L s) (v.deep M s) (v.deep q.R s) (v.coeff q.incl) (v.coeff q.proj) :=
  Belfry.row v.H.vertical v.horizon v.hd v.ht _ _ q.inj q.ex q.sj s
