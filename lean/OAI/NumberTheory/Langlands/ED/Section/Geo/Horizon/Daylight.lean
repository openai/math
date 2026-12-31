module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Noon
public import OAI.NumberTheory.Langlands.ED.BoxBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG Mor
open LineData Division Division.Laws

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
universe u
variable {R : Ac.{u}} {T : Target R}


namespace Horizon
variable [IsScheme (TE (d ⊕ e))]
variable {z : Horizon d e} (n : z.Noon) {P : BiAF R R R}
    {F : Assignment d R} {G : Assignment e R}

variable [PencilExtension.{u}] [Laws]
    (l : EllipticEquivalence d T) (r : EllipticEquivalence e T)
    (b : EllipticEquivalence (d ⊕ e) T)
    (t : T.Effective)

include n l r b t in
lemma daybreak (hp : BiPreserves T T T P) (f : Elliptic T F) (g : Elliptic T G) :
    ∃ H, Elliptic T H ∧ Nonempty (z.Glow P F G H) := by
  have k := isBox_box (l.lines_pencil f) (r.lines_pencil g) t hp
  have a := k.pencil
  rw [joint_univ] at a
  obtain ⟨H,h,i⟩ := b.essential a
  rw [← joint_univ] at i
  obtain ⟨s⟩ := (k.iso t i).splits
  obtain ⟨p,-⟩ := n.prolong l r hp f g h s
  exact ⟨H,h,⟨p⟩⟩

end Horizon
end OAI.NumberTheory.Langlands.ED.Section.Geo
