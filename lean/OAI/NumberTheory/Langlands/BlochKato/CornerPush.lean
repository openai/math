module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Lane
public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.NumberTheory.Langlands.BlochKato.Section.Extension.Push
public import OAI.NumberTheory.Langlands.BlochKato.Monomial

/-! # Corner transport wrappers -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes}

instance corner_sound (c : Corner F p) : c.world.Sound := ⟨c.valid⟩

namespace Surface

variable (B) (p) (i : Bool) (q : Nat.Primes)

@[simp] lemma push_lane (t) :
    B.push p (B.lane i q t) = (B.corner p).lane i q (Mask.push (B.m_le_corner p q) t) := by
  simp [lane_eq]

@[simp] lemma strip_push (d) :
    (B.corner p).strip i q (B.push p d) = Mask.push (B.m_le_corner p q) (B.strip i q d) := by
  simp [strip_eq]

lemma push_lane_const (a) :
    B.push p (B.lane i q (Mask.const a)) = (B.corner p).lane i q (Mask.const a) := by
  rw [push_lane]
  congr 1

@[simp] lemma pushP_pole (a) :
    B.pushP p (B.pole i q a) = (B.corner p).pole i q a := by
  apply Subtype.ext
  simp only [coe_pushP, coe_pole, ← lane_eq, push_lane_const]

end Surface

namespace Corner

variable (c : Corner F p)

/-- Corner shift. -/
lemma monoCut (a b x) :
    c.inc.hom (F.monoCut p a b x) = c.world.monoCut p a b (c.inc.hom x) := by
  simp [Fam.monoCut, c.inc.cut]

variable [F.Sound] [BasicAPI] [AxisAPI]

lemma twist_push (d M) :
    c.inc.push (twist d M) = twist (B.push p d) (c.inc.push M) :=
  c.inc.twist_push _ (B.push p).monotone (fun _ => (B.coe_pushP ..).symm) (B.deg_push p) d M

end Corner
end OAI.NumberTheory.Langlands.BlochKato
