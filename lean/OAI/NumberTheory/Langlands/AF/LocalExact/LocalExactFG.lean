module

public import OAI.NumberTheory.Langlands.AF.LocalExact
public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.FG.GenericLoc
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.FG.GenericExact

/-!
# Local passage on generic fibers

* Without length preservation, still get a monotone map `h.gcut` on generic cuts.
* With length preservation (`k : F.Scales 1`), get a functor `h.fg k`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF.LocalExact

open CategoryTheory.Langlands
open scoped Ac

universe u

variable [GenericSeed.{u}]
variable {C D : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
variable {F : AF C D} (h : F.LocalExact) (k : F.Scales 1)
variable {A B : FB C}

def gcut (S : Sb (gen C A)) : Sb (gen D (h.fb A)) :=
  let l : CutLift S := Classical.ofNonempty
  ((gen D).map (h.fb.map l.incl)).range

theorem genRed_gcut (S : Sb (gen C A)) (d : ℝ) :
    genRed d (h.gcut S) = F.sub (genRed d S) := by
  let l : CutLift S := Classical.ofNonempty
  change genRed d ((gen D).map (h.fb.map l.incl)).range =
    F.sub (((win d).map l.incl).range)
  exact (genRed_range (h.strictMono l.mono) d).trans (h.exact.sub_range _).symm

theorem gcut_mono : Monotone (h.gcut (A := A)) := by
  intro S T e
  apply (genRed_le_iff _ _).mp
  intro d
  rw [genRed_gcut,genRed_gcut]
  exact F.sub_mono (genRed_mono _ e)

theorem gcut_range {i : Mor A B} (hi : i.StrictMono) :
    h.gcut ((gen C).map i).range = ((gen D).map (h.fb.map i)).range := by
  apply (genRedIso _).injective
  apply Subtype.ext
  funext d
  rw [genRedIso_apply,genRedIso_apply,genRed_gcut,genRed_range hi,
    genRed_range (h.strictMono hi)]
  exact h.exact.sub_range _

theorem gcut_ker {p : Mor A B} (hp : p.StrictEpi) :
    h.gcut ((gen C).map p).ker = ((gen D).map (h.fb.map p)).ker := by
  rw [← hp.short.gen.exact.range,
    h.gcut_range hp.short.mono,(h.strictShort hp.short).gen.exact.range]

@[simp] theorem gcut_top : h.gcut (A := A) ⊤ = ⊤ := by
  simpa using h.gcut_range (Mor.IsIso.aid A).strictMono

@[simp] theorem gcut_bot : h.gcut (A := A) ⊥ = ⊥ := by
  simpa using h.gcut_ker (Mor.IsIso.aid A).strictEpi

theorem gcut_sends {S : Sb (gen C A)} {T : Sb (gen C B)} {f : Mor A B}
    (m : ((gen C).map f).Sends S T) :
    ((gen D).map (h.fb.map f)).Sends (h.gcut S) (h.gcut T) := by
  rw [gen_sends_iff] at m ⊢
  intro d
  rw [genRed_gcut,genRed_gcut]
  exact F.map_sends (m d)

theorem gcut_push {i : Mor A B} (hi : i.StrictMono) (S : Sb (gen C A)) :
    h.gcut (((gen C).map i).push S) = ((gen D).map (h.fb.map i)).push (h.gcut S) := by
  obtain ⟨_,_,_,_,s,rfl⟩ := gen_lift_cut S
  simpa only [map_seq,Mor.range_seq,h.gcut_range s.mono] using
    h.gcut_range (s.mono.seq hi)

theorem gcut_pull {p : Mor A B} (hp : p.StrictEpi) (T : Sb (gen C B)) :
    h.gcut (((gen C).map p).pull T) = ((gen D).map (h.fb.map p)).pull (h.gcut T) := by
  obtain ⟨_,_,_,_,s,rfl⟩ := gen_lift_cut T
  rw [s.gen.exact.range]
  simpa only [map_seq,Mor.ker_seq,h.gcut_ker s.epi] using
    h.gcut_ker (hp.seq s.epi)

include k in
theorem gen_len (A : FB C) :
    len (FG D) (gen D (h.fb A)) = len (FG C) (gen C A) := by
  rw [len_gen,len_gen]
  exact k.len_eq _

include k in
theorem gen_rk (f : Mor A B) :
    (len (FG D)).rk ((gen D).map (h.fb.map f)) = (len (FG C)).rk ((gen C).map f) := by
  refine tendsto_nhds_unique (tendsto_gen_rank _) ?_
  refine (tendsto_gen_rank f).congr (fun d ↦ ?_)
  exact congrArg (· / d) (k.rk_eq ((win d).map f)).symm

include k in
theorem fg_inverts : (h.fb.seq (gen D)).Inverts FG.Denom := by
  intro A B f hd
  change ((gen C).map f).IsIso at hd
  change ((gen D).map (h.fb.map f)).IsIso
  rw [(len_faithful (FG C)).isIso_iff] at hd
  rw [(len_faithful (FG D)).isIso_iff]
  rw [h.gen_rk k,h.gen_len k,h.gen_len k]
  exact hd

@[instance_reducible] def fg : AF (FG C) (FG D) :=
  (FG.loc C).desc _ (h.fg_inverts k)

theorem fg_gen (f : Mor A B) :
    (h.fg k).map ((gen C).map f) = (gen D).map (h.fb.map f) :=
  (FG.loc C).desc_map _ (h.fg_inverts k) f

theorem fg_exact : (h.fg k).Exact := by
  apply FG.exact
  intro _ _ _ _ _ s
  rw [fg_gen,fg_gen]
  exact (h.strictShort s).gen

theorem fg_scales : (h.fg k).Scales 1 :=
  scales_one_iff.mpr ⟨h.fg_exact k,fun X ↦ h.gen_len k (FG.rep X)⟩

theorem fg_sub (S : Sb (gen C A)) : (h.fg k).sub S = h.gcut S := by
  obtain ⟨_,_,_,_,s,rfl⟩ := gen_lift_cut S
  rw [(h.fg_exact k).sub_range,fg_gen,gcut_range h s.mono]

end OAI.NumberTheory.Langlands.AF.LocalExact
