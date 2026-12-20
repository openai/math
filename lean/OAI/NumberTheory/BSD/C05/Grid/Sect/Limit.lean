module
public import OAI.NumberTheory.BSD.C05.Grid.Sect.Basic
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Limit
public import OAI.NumberTheory.BSD.Cat.VolLe

/-!
# Pencils and left exactness on compatible sections

See also `Raise.Limit`, `Sect.Basic`.
-/

public noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

/-- Tiny faces above f. -/
abbrev DFace.PCOver {ι : Bool → Type} (f : DFace ι) :=
  {p : PCFace ι // f ≤ p.val}

namespace Rep

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {C : Stage}
variable {d d' d'' : GDiag M ι C}

/-- Sections are the categorical limit (under the representability predicate). -/
theorem HasSections.isLim (hd : d.HasSections) (f : DFace ι) (W) :
    Stage.IsLim
      (fun {p q : f.PCOver} h => d.res (show p.val ≤ q.val from h) W)
      (fun p => d.seval p.val p.2 W) where
  comm {p q} h := d.res_eval p.2 _ W
  ext h := d.eval_joint fun p hp => h ⟨p,hp⟩
  exists_lift t ht := by
    obtain ⟨a, ha⟩ := hd.exists_assemble (fun p h => t ⟨p,h⟩)
      (fun p q k h => @ht ⟨p,k⟩ ⟨q,k.trans h⟩ h)
    exact ⟨a, fun p => ha p.val p.2⟩

/-- Sections inherit pencils. -/
theorem Pencils.sections (h : d.Pencils) : d.sections.Pencils := by
  intro f a b hp
  by_cases hd : d.HasSections
  · exact GOp.Lex.of_limit
      (fun {p q : f.val.PCOver} h W => d.res (show p.val ≤ q.val from h) W)
      (fun p W => d.seval p.val p.2 W)
      (hd.isLim f.val)
      (fun p => d.op p.val a) (fun p => d.op p.val b)
      (fun _ => rfl) (fun _ => rfl)
      (fun _ => d.res_op _ _) (fun _ => d.res_op _ _)
      (fun p => d.eval_op f a p.val p.2) (fun p => d.eval_op f b p.val p.2)
      (fun p => h p.val hp)
  · refine ⟨d.sections.op_commute .., fun i => ?_, ?_⟩
    · exact le_bot_iff.mp fun _ _ => Obj.Cut.mem_bot.mpr
        ((d.subsingleton_sect hd f.val i).allEq _ _)
    · intros
      exact ⟨0,
        (d.subsingleton_sect hd f.val _).allEq _ _,
        (d.subsingleton_sect hd f.val _).allEq _ _⟩

namespace HasSections

variable (hd : d.HasSections) (hd' : d'.HasSections) (hd'' : d''.HasSections)
variable {φ : d ⟶ᵣ d'} {ψ : d' ⟶ᵣ d''}

include hd

/-- Left exactness. -/
theorem lexact_map (h : φ.LExact ψ) :
    (hd'.map φ).LExact (hd''.map ψ) := by
  rintro ⟨⟨f,_⟩, W⟩
  exact (hd.isLim f W).lexact (hd'.isLim f W) (hd''.isLim f W)
    (fun p => φ.app ⟨p.val, W⟩) (fun p => ψ.app ⟨p.val, W⟩)
    (fun _ => (φ.naturality_res _ W).symm)
    (fun p => hd'.eval_map φ f W p.val p.2)
    (fun p => hd''.eval_map ψ f W p.val p.2)
    (fun p => h _)

include hd' hd'' in
theorem vol_le_add (h : φ.LExact ψ) (f W) :
    d'.vol f W ≤ d.vol f W + d''.vol f W :=
  (hd.lexact_map hd' hd'' h ⟨⟨f, trivial⟩, W⟩).vol_le

end HasSections

/-! ### Postcomposition -/

variable {D : Stage} (d) (F : AddFun C D)

/-- The canonical map down to original cells on tiny faces. -/
def postPcEval :
    (d.sections.post F).tiny ⟶ᵣ d.post F :=
  d.pcEval.post F

/-- Comparison from postcomposed sections to sections after postcomposing. -/
def postSect (hd : (d.post F).HasSections) :
    d.sections.post F ⟶ᵣ (d.post F).sections :=
  hd.lift (d.postPcEval F)

theorem eval_postSect (hd : (d.post F).HasSections)
    (f : DFace ι) (W) (p : PCFace ι) (h : f ≤ p.val) :
    (d.post F).seval p h W ∘ₒ (d.postSect F hd).app ⟨⟨f,trivial⟩, W⟩ =
      F.map (d.seval p h W) := by
  rw [postSect, hd.eval_lift _ ⟨f,trivial⟩]
  rw [← d.eval_res (f := ⟨f,trivial⟩) (g := ⟨p.val,trivial⟩) h p le_rfl W, F.map_comp]
  rfl

theorem postSect_injective [F.LExact] (hd : (d.post F).HasSections)
    {f : DFace ι} {W} {p : PCFace ι} {h : f ≤ p.val}
    (hi : Function.Injective (d.seval p h W)) :
    Function.Injective ((d.postSect F hd).app ⟨⟨f,trivial⟩, W⟩) := by
  have h' := F.map_injective hi
  rw [← d.eval_postSect F hd] at h'
  exact fun _ _ he => h' (congrArg ((d.post F).seval p h W) he)

end Rep
end OAI.NumberTheory.BSD.C05
