module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Range
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Trim

/-! # Restricting the node -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

variable {D : Console R i} {H : D.Playback} {p : Recipe P i}

theorem Recipe.thinner (p : Recipe P i) : Thinner p.law (P.ν i) (fun e => e) :=
  thinner_trim (mist_le P.V (fun r => (p.dish r).σ)) _

namespace Slice

variable (s : Slice H.receiver p.small)

def good (A) (x : D.T A) (f : ∀ e : p.Sample, s.site e A) : Prop :=
  (p.family H.receiver).has (fun e => s.inc e (f e)) ∧
    D.d.Rel x (fun e => s.inc e (f e))

lemma basic : IsBasicRel D.T (Ω := p.Sample) s.site s.good where
  zero A := by
    simp only [good, Embedding.map_zero]
    exact ⟨(p.family H.receiver).zero A, D.d.rel_zero A⟩
  act := by
    intro _ _ e _ _ hx
    simp only [good, Embedding.map_act]
    exact ⟨(p.family H.receiver).act hx.1 e, hx.2.act e⟩

  shift := by
    intro _ _ _ hx t
    simp only [good, Embedding.map_shift]
    exact ⟨(p.family H.receiver).shift hx.1 t, hx.2.shift t⟩

  sum := by
    intro _ _ h _ _ _ _ hx hy
    simp only [good, Embedding.map_sum]
    exact ⟨(p.family H.receiver).sum hx.1 hy.1 h, hx.2.sum hy.2 h⟩

  mul := by
    intro _ _ _ _ _ _ hx hy
    simp only [good, Embedding.map_mul]
    exact ⟨(p.family H.receiver).mul hx.1 hy.1, hx.2.mul hy.2⟩

lemma meas {A x y f g} (hf : s.good A x f) (hg : s.good A y g) :
    Measurable (fun e => dist (f e) (g e)) := by
  have hm := Recipe.Seen.meas hf.1 hg.1
  simp only [Embedding.dist_map] at hm
  exact hm

lemma good_of_seen {A} {u : H.receiver.Points A} {z}
    (h : p.Seen H.receiver u) (hl : D.d.Rel z u) :
    ∃ f, s.good A z f ∧ ∀ e, s.inc e (f e) = u e := by
  obtain ⟨f,rfl⟩ := s.sees h
  exact ⟨_, ⟨h,hl⟩, fun _ => rfl⟩

lemma pick_iff {A} (x : D.T A) : p.pick D x ↔ ∃ f, s.good A x f := by
  constructor
  · rintro ⟨a,ha,_,hc,hl⟩
    obtain ⟨_,hr,hd⟩ := H.link_iff.mp hl
    obtain ⟨_,hf,_⟩ := s.good_of_seen ⟨a,ha,_,hc,hr⟩ hd
    exact ⟨_,hf⟩
  · rintro ⟨_,⟨⟨a,ha,_,hc,hr⟩,hd⟩⟩
    exact ⟨a,ha,_,hc,H.link_iff.mpr ⟨_,hr,hd⟩⟩

end Slice

theorem exists_portion [Slicing]
    (H : D.Playback) (p : Recipe P i) : Nonempty (Portion H p) := by
  obtain ⟨s⟩ := Slicing.slices H.receiver p.small p.ref_small
  obtain ⟨d,h,hs⟩ := trim_disintegration (Ω := p.Sample) (L := s.site)
    p.thinner s.inc D.d s.good s.basic
    (fun _ _ _ _ _ hf hg => (s.meas hf hg).aemeasurable)
    (fun _ _ _ hf => hf.2) (p.pick D) (fun _ => s.pick_iff)
  exact ⟨{
    slice := s
    d := d
    sound := fun h => hs h
    pure e := pure_of_embedding (T := D.site e) (s.inc e)
    on_rx := by
      intro a A ha x u z hc hr hl
      obtain ⟨f,hf,hfe⟩ := s.good_of_seen ⟨_,ha,_,hc,hr⟩ (rx_agrees hr hl)
      exact ⟨⟨z, span_has ⟨_,ha,_,hc,hl⟩⟩, f, rfl, hfe, h hf⟩
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
