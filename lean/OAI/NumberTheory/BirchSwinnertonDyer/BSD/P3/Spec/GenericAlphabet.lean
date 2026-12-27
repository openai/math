module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.BaseSite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic

/-!
# Alphabet for an entropy site

Over the test site of `BaseSite`. See `SiteAlphabet` for a Context.

`ScopeSite` uses this alphabet to certify the wiring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open _root_.CategoryTheory CategoryTheory Limits
open Probe
open BSDSpec Laurent SAC

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}

def signal : B.Privacy ≃ (site B).Signal where
  toFun p := ⟨p.bit, p.saturated, p.bit_pull, p.bit_quiet, p.bit_close⟩
  invFun p := ⟨p.bit, p.full, p.pull, p.quiet, p.closed⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem signal_info (p q : B.Privacy) (Z : Type) :
    (signal p).info (signal q) Z = p.info q Z := by
  unfold TestSite.Signal.info Stone.Privacy.info Stone.Privacy.amount
  rw [iSup_sigma]
  simp_rw [iSup_subtype]
  rfl


theorem signal_intersect (p q r : B.Privacy) :
    (signal p).Intersect (signal q) (signal r) ↔ r = p ⊓ q := by
  constructor
  · intro h
    apply Stone.Privacy.ext
    intro U x
    rw [Stone.Privacy.bit_iff, Stone.Privacy.bit_iff, Stone.Privacy.read_inf]
    exact h _ _ _
  · rintro rfl _ _ _
    exact Stone.Privacy.read_inf ..

abbrev gPlaza (P : Probe.{0}) : Plaza where
  Δ := P.RAb
  inside := SharedCat.Pro.const ⋙ Ind.yoneda
  inside_eq := rfl
  out := SharedCat.Pro.const
  out_eq := rfl

variable (q : B.Privacy)

abbrev gAlphabet : Alphabet (gPlaza P) where
  S := site B
  F := P.toSheaf
  full := inferInstanceAs P.toSheaf.Full
  faithful := inferInstanceAs P.toSheaf.Faithful
  reduced Y _ h := Y.reduced h
  onto G h := ⟨RAb.ofSheaf G (fun {_} => h _), ⟨Iso.refl _⟩⟩
  lim := inferInstanceAs (PreservesLimits P.toSheaf)
  colim := inferInstanceAs (PreservesColimits P.toSheaf)
  entropy_zero Y := by rw [site_entropy]; exact RAb.entropy_eq_zero
  entropy_iso e := by rw [site_entropy, site_entropy]; exact RAb.entropy_iso e
  entropy_exact E h := by
    rw [site_entropy, site_entropy, site_entropy]
    exact RAb.entropy_exact h
  q := signal q
  ambient := forget₂ _ _ ⋙ q.coeff
  cls _ := q.cls
  kernel M _ x := q.cls_eq_zero x
  coeff g _ x := q.push_cls g.hom.toAddMonoidHom x
  pull M _ _ a x := q.res_cls a x
  locally M _ y := loc_sieve _ (q.loc_cls y)
  group p M := (signal.symm p).group q M
  readable p hp M _ x :=
    ((Stone.Privacy.cls_group_iff (S := signal.symm p) (q := q) hp x).symm.trans
      (Subobject.part_apply ..))
  entropy_group p hp M := by
    rw [site_entropy]
    obtain ⟨p,rfl⟩ := signal.surjective p
    rw [signal_info]
    exact p.esize_group ..
  meet {p p' r} hp hp' h M := by
    obtain ⟨p,rfl⟩ := signal.surjective p
    obtain ⟨p',rfl⟩ := signal.surjective p'
    obtain ⟨r,rfl⟩ := signal.surjective r
    rw [(signal_intersect ..).mp h]
    exact Stone.Privacy.group_inf (show q ≤ p' from hp')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
