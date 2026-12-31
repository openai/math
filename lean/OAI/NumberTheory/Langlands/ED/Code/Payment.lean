module

public import OAI.NumberTheory.Langlands.ED.Code.StarAction
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.ED.Target.TargetBasic

/-!
# Payment and replicated pencils
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

variable {C : Ac.{0}} {T : Target C} (hT : T.Effective)

section
variable (I : Type) [Finite I] {X Y Z : C}

abbrev repMap (f : Mor X Y) : Mor (copies I X) (copies I Y) :=
  bipro.map (fun _ => f)

@[instance_reducible]
def repAF : AF C C where
  obj := copies I
  map := repMap I
  map_aid _ := bipro.map_aid _
  map_seq _ _ := (bipro.map_seq_map ..).symm
  map_add _ _ := bipro.map_add ..

include hT

lemma rep_short {f : Mor X Y} {g : Mor Y Z} (s : T.short f g) :
    T.short (repMap I f) (repMap I g) := by
  obtain ⟨r⟩ := hT.realization
  rw [r.short_iff] at s ⊢
  have h : ShortExactA (repMap I (r.j.map f)) (repMap I (r.j.map g)) :=
    ⟨(bipro.monic_map_iff _).mpr (fun _ => s.monic),
      (bipro.exact_map_iff ..).mpr (fun _ => s.exact),
      (bipro.epic_map_iff _).mpr (fun _ => s.epic)⟩
  apply h.of_iso (r.j.biproIso _).symm (r.j.biproIso _).symm (r.j.biproIso _).symm
  all_goals
    unfold repMap
    rw [IsoA.symm_hom, IsoA.symm_hom]
    apply (r.j.biproIso _).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← r.j.biproIso_natural]
    simp

lemma rep_short_bip {a b : Mor X Y} {c d : Mor Y Z}
    (s : T.short (bip.lift a b) (bip.desc c d)) :
    T.short (bip.lift (repMap I a) (repMap I b)) (bip.desc (repMap I c) (repMap I d)) := by
  let F := repAF (C := C) I
  have : T.short (F.map (bip.lift a b)) (F.map (bip.desc c d)) := rep_short hT I s
  change T.short (bip.lift (F.map _) (F.map _)) (bip.desc (F.map _) (F.map _))
  apply hT.iso this (.refl _) (F.bipIso Y Y) (.refl _)
  · simp [F.bipIso_lift]
  · rw [← F.bipIso_desc]; simp

end

lemma StartsInflation.monic {X Y : C} {f : Mor X Y} (h : StartsInflation T f)
    (r : T.Realization) : (r.j.map f).Monic := by
  obtain ⟨_,_,g,k,s⟩ := h
  rw [r.short_iff, r.j.map_seq] at s
  intro x y e
  apply s.monic
  rw [Mor.seq_apply, Mor.seq_apply, e]

lemma EndsDeflation.epic {X Y : C} {f : Mor X Y} (h : EndsDeflation T f)
    (r : T.Realization) : (r.j.map f).Epic := by
  obtain ⟨_,_,k,g,s⟩ := h
  rw [r.short_iff, r.j.map_seq] at s
  intro y
  obtain ⟨x,e⟩ := s.epic y
  exact ⟨_, (Mor.seq_apply ..).symm.trans e⟩

variable {I J n : Type} [Finite I] [Finite J] [Fintype n]
variable [Division] [PencilExtension.{0}] {A : Diagram n C} (ha : IsPencil T Set.univ A)
include hT ha

variable {W V : Width n} {f : Mor (copies I (A W)) (copies J (A V))}

lemma PaidMono.starts (h : PaidMono A f) : StartsInflation T f := by
  obtain ⟨p,hp⟩ := h.split
  obtain ⟨a,b,c,d,k⟩ := PencilExtension.square.{0} W p 2 (by decide)
  have s := rep_short_bip hT I
    (k hT ha (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  obtain ⟨g,_,e⟩ := hp _ (add_sub_cancel_left ..) a
  obtain ⟨g',_,e'⟩ := hp _ (add_sub_cancel_left ..) b
  exact ⟨_,_, bip.lift g g', _, by rw [bip.seq_lift, e, e']; exact s⟩

lemma PaidEpi.ends (h : PaidEpi A f) : EndsDeflation T f := by
  obtain ⟨p,hp⟩ := h.split
  obtain ⟨U,rfl⟩ : ∃ U, U + twice p + twice p = V :=
    ⟨V - twice p - twice p, by abel⟩
  obtain ⟨a,b,c,d,k⟩ := PencilExtension.square.{0} U p 2 (by decide)
  have s := rep_short_bip hT J
    (k hT ha (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _))
  obtain ⟨g,_,e⟩ := hp _ (add_sub_cancel_left ..) c
  obtain ⟨g',_,e'⟩ := hp _ (add_sub_cancel_left ..) d
  exact ⟨_,_, _, bip.desc g g', by rw [bip.desc_seq, e, e']; exact s⟩

end OAI.NumberTheory.Langlands.ED.Code
