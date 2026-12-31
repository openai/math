module

public import OAI.NumberTheory.Langlands.DisplayAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Slide.SmallFilm
import OAI.NumberTheory.Langlands.UFrame.BrewLift
import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# Cellwise specialization of arrows

A displayed arrow through d, after multiplication by a suitable
infinitesimal scalar (thus an automorphism connection), specializes
to actual cell arrows, simultaneously on all endpoint families.
In particular, in both orientations, generating columns/equations
can be chosen with such cell arrows.

No assertion of compatibility across unbounded widths.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires Filter
open scoped Topology

namespace Slide

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {P : Pod B D}
variable {U : UFrame I} {J : Type} {W : UFrame J}
variable (Lid : Slide S a) [U.CI]

local notation "Low" => U.brew fun _ => B
local notation "see" => U.pass fun _ => B
local notation "R" => Lid.rig U
local notation "A" => Rig.actor (Lid.rig U)

variable {d : ℝ}

/-- Endpoints agree through d. -/
def Reads {X Y : (A).N} (f : Mor ((A).W.eval d X) ((A).W.eval d Y))
    (u : Script B D U X Y) : Prop :=
  ∀ z : a.Ends I, ((R).ep z).Rel d f ((Low).W.coeff (u.endpoint z) d)

/-- Admits a countable-valued (per cell) reading script through d. -/
def CellArrow {X Y : (A).N} (f : Mor ((A).W.eval d X) ((A).W.eval d Y)) : Prop :=
  ∃ u : Script B D U X Y, (∀ i, (Set.range (u i)).Countable) ∧ Lid.Reads f u

variable {Lid} {X Y : (Lid.rig U).actor.N}
variable {f : Mor ((Lid.rig U).actor.W.eval d X) ((Lid.rig U).actor.W.eval d Y)}

lemma Reads.displayed {u} (h : Lid.Reads f u) : (R).Displayed d f :=
  fun z => (h z).print

lemma CellArrow.displayed (h : Lid.CellArrow f) : (R).Displayed d f := by
  obtain ⟨_, -, h⟩ := h
  exact h.displayed

namespace Valid

variable [B.Central] [ExtensionKit.{0,0}] (h : Lid.Valid P)
include h

lemma ep_ext {p q : Sb ((A).W.eval d X)}
    (hp : ∀ z : a.Ends I, ((R).ep z).sp p = ((R).ep z).sp q) :
    p = q := by
  obtain ⟨_, sat⟩ := h.saturation
  obtain ⟨g,hq,-⟩ := sat.of_cut q
  have h' : Lid.Represents p g :=
    h.repr_iff.mpr fun z => (hp z).trans (hq.ep z)
  exact (R).ambient.sub_injective (h'.ambient.trans hq.ambient.symm)

lemma arrow_ext {g : Mor ((A).W.eval d X) ((A).W.eval d Y)}
    (eq : ∀ z : a.Ends I, ∃ v, ((R).ep z).Rel d f v ∧ ((R).ep z).Rel d g v) :
    f = g := by
  apply (((A).W.eval d).graphSb_le_graphSb).mp
  refine le_of_eq (h.ep_ext fun z => ?_)
  obtain ⟨_,hf,hg⟩ := eq z
  exact Eq.trans hf (Eq.symm hg)

lemma reads_iff (u : Script B D U X Y) :
    Lid.Reads f u ↔ Lid.Represents (((A).W.eval d).graphSb f)
      (fun i z => (B.W.eval d).graphSb (B.W.coeff (u i z) d)) := by
  rw [Reads, h.repr_iff]
  apply forall_congr'
  intro z
  rw [U.bsub_graph _ d X Y (fun i => B.W.coeff (u i (z i)) d)]
  rfl

lemma reads_reindex {u} (hf : Lid.Reads f u) [W.CI] (r : W.Reindex U) :
    Lid.Reads ((Lid.incl r).arr f) (fun j => u (r j)) := by
  rw [h.reads_iff] at hf ⊢
  have eh : (Lid.incl r).sub (((A).W.eval d).graphSb f) =
      ((Lid.rig W).actor.W.eval d).graphSb ((Lid.incl r).arr f) :=
    (Lid.incl r).rel_arr f
  erw [← eh]
  exact h.repr_reindex hf r

omit h in
private def mark (Lid : Slide S a) (d : ℝ) (s : I → ℝ) (X : (Lid.rig U).actor.N) :
    Mor ((Lid.rig U).actor.W.eval d X) ((Lid.rig U).actor.W.eval d X) :=
  (Lid.rig U).static.arr (U.twist _ d X s)

omit h in
private lemma mark_iso (d) (X : (A).N) {s} (hs : Tendsto s U.f (𝓝 0)) :
    (mark Lid d s X).IsIso := by
  obtain ⟨g,hg,gh⟩ := U.twist_iso (fun _ => B) d X hs
  refine ⟨(R).static.arr g, ?_, ?_⟩
  · erw [mark, ← Emb.arr_seq, hg, Emb.arr_aid]
    rfl
  · erw [mark, ← Emb.arr_seq, gh, Emb.arr_aid]
    rfl

private lemma mark_rel (d) (s) (X : (A).N) (z : a.Ends I) :
    ((R).ep z).Rel d (mark Lid d s X) (U.twist _ d X s) :=
  (h.holds U).ep_static_arr z _

private lemma slide_mark (hf : Lid.CellArrow f) (s) :
    mark Lid d s X ≫ₐ f = f ≫ₐ mark Lid d s Y := by
  obtain ⟨u,-,hu⟩ := hf
  refine h.arrow_ext (fun z => ⟨_, (h.mark_rel _ _ _ z).seq (hu z), ?_⟩)
  have m : U.twist _ d X s ≫ₐ (Low).W.coeff (u.endpoint z) d =
      (Low).W.coeff (u.endpoint z) d ≫ₐ U.twist _ d Y s :=
    U.twist_bedge _ d X Y s (fun i => B.W.coeff (u i (z i)) d)
  erw [m]
  exact (hu z).seq (h.mark_rel _ _ _ z)

private lemma raw (sep : Separable a P) (hf : (R).Displayed d f) :
    ∃ s, Tendsto s U.f (𝓝 0) ∧ Lid.CellArrow (mark Lid d s X ≫ₐ f) := by
  obtain ⟨p,count,rep⟩ := h.small_film sep (((A).W.eval d).graphSb f)
  choose e he using hf
  obtain ⟨s,hs,g,hg⟩ := U.twist_family _ d X Y
    (fun i (z : a.End) => p i z) e (fun z => (rep.ep z).symm.trans (he z))
  choose k hk using fun i r => B.W.lift (g i r)
  refine ⟨s,hs,(fun i z => k i (p i z)), ?_, ?_⟩
  · exact fun i => ((count i).image (k i)).mono <| by
      rintro _ ⟨z,rfl⟩
      exact ⟨_, ⟨z,rfl⟩, rfl⟩
  intro z
  have eq : (fun i => B.W.coeff (k i (p i (z i))) d) =
      (fun i => g i (p i (z i))) := funext fun _ => hk ..
  change ((R).ep z).Rel d _
    (U.bedge _ d d X Y (fun i => B.W.coeff (k i (p i (z i))) d))
  erw [eq, hg z]
  exact (h.mark_rel _ _ _ z).seq (he z)

lemma cell_convert (sep : Separable a P) (hf : (R).Displayed d f) :
    ∃ g : Mor ((A).W.eval d X) ((A).W.eval d Y),
      g.range = f.range ∧ g.ker = f.ker ∧ Lid.CellArrow g ∧
      ((R).Robust d f → (R).Robust d g) := by
  obtain ⟨s,hs,ok⟩ := h.raw sep hf
  have iso (T : (A).N) := mark_iso (Lid := Lid) d T hs
  have eq : mark Lid d s X ≫ₐ f = f ≫ₐ mark Lid d s Y := by
    apply (iso X).epic.cancel.mp
    rw [h.slide_mark ok, Mor.seq_assoc]
  refine ⟨_, (iso X).epic.range_seq f, ?_, ok, fun hr z => ?_⟩
  · rw [eq, (iso Y).monic.ker_seq]
  obtain ⟨v,rel⟩ := hf z
  rw [((h.mark_rel _ _ _ z).seq rel).covers_iff_range]
  erw [(iso X).epic.range_seq, (U.twist_iso _ d X hs).epic.range_seq]
  exact rel.covers_iff_range.mp (hr z)

lemma cell_generator (sep : Separable a P) (p : Sb ((A).W.eval d X)) :
    ∃ f : Mor ((A).W.eval d X) ((A).W.eval d X),
      f.range = p ∧ (R).Robust d f ∧ Lid.CellArrow f := by
  obtain ⟨f,e,hf⟩ := (h.holds U).generator d X p
  obtain ⟨g,er,ek,ok,r⟩ := h.cell_convert sep (Rig.Robust.displayed hf)
  exact ⟨g,er.trans e,r hf,ok⟩

lemma cell_cogenerator (sep : Separable a P) (p : Sb ((A).W.eval d X)) :
    ∃ f : Mor ((A).W.eval d X) ((A).W.eval d X),
      f.ker = p ∧ (R).Robust d f ∧ Lid.CellArrow f := by
  obtain ⟨f,e,hf⟩ := (h.holds U).cogenerator d X p
  obtain ⟨g,er,ek,ok,r⟩ := h.cell_convert sep (Rig.Robust.displayed hf)
  exact ⟨g,ek.trans e,r hf,ok⟩

end Valid
end Slide
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
