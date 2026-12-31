module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer
public import OAI.NumberTheory.Langlands.MarkingBasic
import OAI.NumberTheory.Langlands.Cyc.CycloBasic
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Saturation of movers from bounded annuli

A raw system assigns Jensen generators jointly on each domain.
On the punctured disk we admit also any generators marked throughout
the bounded annuli. This lets both global comparisons and chamber
estimates use the same interpolant.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open Cyc BLine Jensen Set

structure Tour (p : ℕ) [Fact p.Prime] (C : Ac.{0}) [Abel C] [TauDepth C]
    [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}] where
  raw (S : Study (K p)) (U : Set (BLine (K p))) : Rack.Gens (FB.system C) (K p)

variable {p : ℕ} [Fact p.Prime] {S : Study (K p)} {U V : Set (BLine (K p))}

/-- Study domain used during interpolation. -/
structure Guitar (S : Study (K p)) (U : Set (BLine (K p))) : Prop extends S.Domain U where
  punct_sub : U ⊆ punct p
  coord : S.RegOn U id

lemma Guitar.mono (h : Guitar S U) (o : IsOpen V) (i : V ⊆ U) : Guitar S V :=
  ⟨h.toDomain.mono o i, i.trans h.punct_sub, h.coord.mono i⟩

/-- Depth has positive lower and finite upper bounds. -/
def Annular (U : Set (BLine (K p))) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z, pt z ∈ U → v z ∈ Icc c C

lemma exists_annular (o : IsOpen U) (i : U ⊆ punct p) {x} (hx : x ∈ U) :
    ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧ Annular V := by
  obtain ⟨c,hc,lc⟩ := exists_between (depth_pos (i hx))
  obtain ⟨C,hC⟩ := exists_gt (depth x)
  obtain ⟨V,hV,ov,hxv⟩ := mem_nhds_iff.mp (Filter.inter_mem (o.mem_nhds hx)
    ((continuousAt_depth (i hx).1) (Icc_mem_nhds lc hC)))
  refine ⟨V,hxv,ov, hV.trans inter_subset_left, c,C,hc,(hc.trans lc).trans hC, ?_⟩
  intro z hz
  rw [← depth_pt]
  exact (hV hz).2

namespace Tour

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}] (t : Tour p C)

structure Valid : Prop where
  global : ∃ S, Guitar S (punct p)
  on {S : _} {U : _} : Study.Domain S U → On (FB.system C) U (t.raw S U)
  anti {S : _} {U V : _} : Study.Domain S U → Study.Domain S V → V ⊆ U → t.raw S U ≤ t.raw S V

def sat (S : Study (K p)) (U : Set (BLine (K p))) : Rack.Gens (FB.system C) (K p) :=
  fun _ => {x | ∀ ⦃V⦄, Guitar S V → Annular V → V ⊆ U →
    MarkOn (FB.system C) V (t.raw S V) x}

def mixer : Mixer p C where
  watch U g := ∃ S, Guitar S U ∧ t.sat S U = g

variable {t}

lemma Valid.le_sat (ht : t.Valid) (hU : Guitar S U) :
    t.raw S U ≤ t.sat S U :=
  fun _ _ hx _ hV _ i => (ht.on hV.toDomain).markOn (ht.anti hU.toDomain hV.toDomain i _ hx)

lemma Valid.on_sat (ht : t.Valid) (hU : Guitar S U) :
    On (FB.system C) U (t.sat S U) := by
  refine .of_cover fun x hx => ?_
  obtain ⟨V,hxv,o,i,ha⟩ := exists_annular hU.isOpen hU.punct_sub hx
  have hV := hU.mono o i
  exact ⟨V,hxv,(ht.on hV.toDomain).of_markOn o (fun hy => hy hV ha i)⟩

theorem Valid.mixer (ht : t.Valid) : t.mixer.Valid where
  some_watch := ht.global.elim fun _ h => ⟨_, _, h, rfl⟩
  on := by rintro _ _ ⟨_, h, rfl⟩; exact ht.on_sat h
  domain := by rintro _ _ ⟨_, h, -⟩; exact ⟨h.isOpen,h.punct_sub⟩

lemma Valid.mark (ht : t.Valid) {A} {x : K p → FB.system C A}
    (hx : ∀ ⦃S V⦄, Guitar S V → Annular V → MarkOn (FB.system C) V (t.raw S V) x)
    {g} (hw : t.mixer.watch U g) : MarkOn (FB.system C) U g x := by
  rcases hw with ⟨_, h, rfl⟩
  exact (ht.on_sat h).markOn (fun _ hV ha _ => hx hV ha)

end Tour
end OAI.NumberTheory.Langlands.ArithmeticShtukas
