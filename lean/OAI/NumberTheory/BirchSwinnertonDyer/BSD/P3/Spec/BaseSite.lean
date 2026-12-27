module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.LabelDefs

/-!
# Test sites and saturated probes

This is the entropy site underlying both the scope and
the analytic determinant (`P4.Spec`). For the alphabet
see `GenericAlphabet`.

`ScopeSite` uses this site to certify the wiring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open _root_.CategoryTheory CategoryTheory Limits
open Probe
open BSDSpec Laurent

/-! ## Site -/

variable {P : Probe.{0}} [P.Saturated] (B : P.Stone)

abbrev site : TestSite where
  T := P.C
  category := P.cat
  nonempty_hom := P.k.nonempty_hom
  term := P.k.term
  term_unique := P.k.term_unique
  prod := P.k.prod
  fst := P.k.fst
  snd := P.k.snd
  pair := P.k.pair
  pair_fst := P.k.pair_fst
  pair_snd := P.k.pair_snd
  prod_ext := P.k.prod_ext
  silent := P.k.silent
  silent_pre := P.k.silent_pre
  silent_post := P.k.silent_post
  silent_pair := P.k.silent_pair
  silent_term := P.k.silent_term
  fiber := P.k.fiber
  ι := P.k.ι
  mono_ι := P.k.mono_ι
  silent_fiber := P.k.silent_fiber
  lift_exists := P.k.lift_exists
  quiet_unitFiber := P.k.quiet_unitFiber
  loss := P.loss
  loss_iso := P.loss_iso
  loss_comp := P.loss_comp
  loss_pair := P.loss_pair
  tails := Saturated.tails
  cone := Saturated.cone
  J := P.top
  cover S := by
    rw [mem_top]
    constructor
    · intro h
      exact ⟨@h.silent, fun _ f => (h.res f).cost_zero⟩
    · rintro ⟨sil, zero⟩
      refine ⟨fun {_} => sil _, fun f => nonpos_iff_eq_zero.mp ?_⟩
      calc
        _ ≤ cost (fun g => S (g ≫ f)) :=
          cost_mono (fun _ h _ a => S.downward_closed h a)
        _ = 0 := zero _ f
  X := B.X
  fwd := B.fwd
  fwd_id := B.fwd_id
  fwd_comp := B.fwd_comp

theorem site_entropy (Y : P.RAb) :
    (site B).entropy (P.toSheaf.obj Y) = Y.entropy := by
  unfold TestSite.entropy RAb.entropy h
  exact iSup_congr (fun U => iSup_congr fun x =>
    (iSup_const (ι := True) (a := (⊥ : Y.Part).cost x)).symm)

omit [P.Saturated] in
theorem loc_sieve {U : P.C} (p : {V : P.C} → (V ⟶ U) → Prop) (h : Loc p) :
    ∃ s ∈ P.top U, ∀ V (a : V ⟶ U), s a → p a := by
  refine ⟨⟨fun _ a => Persistent p a, fun e b => e.res b⟩, h.persistent,
    fun _ _ e => Persistent.now e⟩

/-! ### All TestSites in scope -/

section
variable (S : TestSite)

private abbrev probe : Probe where
  C := S.T
  cat := S.category
  k := {
    nonempty_hom := S.nonempty_hom
    term := S.term
    term_unique := S.term_unique
    prod := S.prod
    fst := S.fst
    snd := S.snd
    pair := S.pair
    pair_fst := S.pair_fst
    pair_snd := S.pair_snd
    prod_ext := S.prod_ext
    silent := S.silent
    silent_pre := S.silent_pre
    silent_post := S.silent_post
    silent_pair := S.silent_pair
    silent_term := S.silent_term
    fiber := S.fiber
    ι := S.ι
    mono_ι := S.mono_ι
    silent_fiber := S.silent_fiber
    lift_exists := S.lift_exists
    quiet_unitFiber := S.quiet_unitFiber
  }
  loss := S.loss
  loss_iso := S.loss_iso
  loss_comp := S.loss_comp
  loss_pair := S.loss_pair

private abbrev stone : (probe S).Stone where
  X := S.X
  fwd := S.fwd
  fwd_id := S.fwd_id
  fwd_comp := S.fwd_comp

theorem fromSite :
    ∃ (P : Probe) (_ : P.Saturated) (B : P.Stone), site B = S := by
  have : (probe S).Saturated := ⟨S.tails, S.cone⟩
  have hj : ((site (stone S)).J : GrothendieckTopology S.T) = S.J := by
    ext U R
    exact ((site (stone S)).cover R).trans (S.cover R).symm
  refine ⟨probe S, this, stone S, ?_⟩
  cases S
  unfold site
  congr

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
