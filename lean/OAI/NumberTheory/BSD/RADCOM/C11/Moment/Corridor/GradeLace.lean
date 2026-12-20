module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Action
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Split

/-!
# Grading relations

Incidence with prescribed cuts on ambient frames passes along
filtrations. More precisely we can also compute the kernel and range
of the graded relation in terms of its action on the filtration steps.
This supplies the anchors for modification.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR
namespace Lace
variable {C : Sheet} {γ : Type} [Finite γ] {f g : C.Fil γ} {U : C.Cut}

abbrev grade (f g : C.Fil γ) (U : C.Cut) : C.Cut :=
  (f ⊞ g).cut U

section geometry
variable [C.Length] [LinearOrder γ] {I : C.Cut}
  (hf : f.Chain) (hg : g.Chain)
include hf hg

theorem Pos.grade_cut (h : Pos f.base g.base I U) (hi : I ≤ f.base.full) :
    Pos f.gr g.gr (f.cut I) (grade f g U) where
  host := Fil.cut_le ..
  map := (hf.over_fst hg.toValid).map_cut_le h.map
  len := ((hf.plus hg).len_cut h.host).trans (h.len.trans (hf.len_cut hi).symm)

theorem Neg.grade_cut (h : Neg f.base g.base I U) (hi : I ≤ f.base.full) :
    Neg f.gr g.gr (f.cut I) (grade f g U) where
  host := Fil.cut_le ..
  map := (hf.over_inl hg.toValid).map_cut_le h.map
  len := ((hf.plus hg).len_cut h.host).trans (by rw [h.len, hf.len_cut hi, hg.rk_gr])

end geometry

theorem Link.grade_cut {c c' : C.Arr} {f' : C.Fil γ} {V : C.Cut}
    (h : Link g.base c U V) (hg : g.Valid) (hc : f.Over f' c c') :
    Link g.gr c' (grade f g U) (grade f' g V) :=
  (hc.plus hg.over_id).map_cut_le h

variable (hf : f.Valid) (hg : g.Valid)
include hf hg

theorem ker_split :
    g.stack.Split (ker f.gr g.gr (grade f g U)) :=
  (hf.over_inr hg).split_comap ((f ⊞ g).split_cut U)

theorem ran_split :
    g.stack.Split (ran f.gr g.gr (grade f g U)) :=
  (hf.over_snd hg).split_map ((f ⊞ g).split_cut U)

omit hf hg in
private theorem meet_band {lo hi z : C.Cut} (hl : lo ≤ z) (hh : z ≤ hi) :
    ((U ⊓ hi) ⊔ lo) ⊓ z = (U ⊓ z) ⊔ lo := by
  rw [inf_comm _ z, ← inf_sup_assoc_of_le _ hl,
    inf_comm z, inf_assoc, inf_eq_right.mpr hh]

theorem pull_act {z} (hz : f.stack.Split z) (i : γ) :
    g.pull i (act f.gr g.gr (grade f g U) z) =
      act f.base g.base U (f.pull i z) ⊓ g.hi i ⊔ g.lo i := by
  rw [act, ← Ob.box_full_right, (hf.over_snd hg).pull_map,
    (hf.plus hg).pull_inf i ((f ⊞ g).split_cut U)
      (hf.split_plus hg hz g.stack.split_full),
    (hf.plus hg).pull_cut, hf.plus_pull hg,
    hf.plus_hi hg, hf.plus_lo hg, hg.pull_full]
  rw [meet_band
      (Ob.box_mono _ _ (f.lo_le_pull i z) (g.lo_le_hi i))
      (Ob.box_mono _ _ (f.pull_le_hi i z) le_rfl),
    Arr.map_sup, Ob.map_snd_box, sup_assoc, inf_eq_left.mpr (hg.lo_le i), sup_idem,
    Ob.box_eq, ← inf_assoc, Arr.map_inf_comap]
  rfl

theorem pull_ker (i : γ) :
    g.pull i (ker f.gr g.gr (grade f g U)) =
      act f.base g.base U (f.lo i) ⊓ g.hi i ⊔ g.lo i := by
  rw [← act_bot, pull_act hf hg f.stack.split_bot, f.pull_bot]

theorem pull_ran (i : γ) :
    g.pull i (ran f.gr g.gr (grade f g U)) =
      act f.base g.base U (f.hi i) ⊓ g.hi i ⊔ g.lo i := by
  have le : grade f g U ≤ (f.gr ⊞ g.gr).full := Fil.cut_le ..
  rw [← act_full le, pull_act hf hg f.stack.split_full, hf.pull_full]

end Lace
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
