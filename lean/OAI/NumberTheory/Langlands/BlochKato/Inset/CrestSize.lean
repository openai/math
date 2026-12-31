module

public import OAI.NumberTheory.Langlands.BlochKato.Inset.Crest
public import OAI.NumberTheory.Langlands.BlochKato.Square.Triangle

/-!
# Size of compressed triangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Inset

open Analysis.Langlands

open ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (Q : Pack)

open Topology

open Square Section

variable {A} {M : Age.Score G} (h : Payload A M)
include h

theorem rk_crest_H {f} (hf : 0 ≤ f) (q : Age.H f ≤ Q.size) :
    (crest A k Q f).rk = Age.H f / Q.size := by
  rw [eq_div_iff Q.size_pos.ne', mul_comm]
  have e : Tendsto (fun n : ℕ => (f.trunc n).toProfile.mass) atTop (𝓝 (Age.H f)) := by
    simp_rw [Age.mass_toProfile (f.compact_trunc _) (Payload.trunc_nonneg hf _)]
    exact (h.sound.converges_trunc f).tendsto_H
  rw [rk_crest _ _ _ h.mds e, min_eq_right q]

set_option backward.isDefEq.respectTransparency.types false in
theorem size_triangle (P : Chart G J) (d : P.wire ≠ Q.wire)
    {f} (hf : 0 ≤ f) (null : M.Null f)
    (p : Age.V f ≤ P.width) (q : Age.H f ≤ Q.size) :
    (A.obj P).size (triangle A P Q f) =
      P.width * (Age.H f / Q.size) + (1 - Age.H f / Q.size) * Age.V f := by
  let R := Post.pair Q.chart P d.symm
  apply mul_left_cancel₀ Q.size_pos.ne'
  rw [← size_repeat h.mds d (has_triangle _ _ h.mds _), triangle_repeat h.mds d]
  change (A.box R.v R.h).size (R.triAge A f) = _
  rw [Post.box_v, h.triAge_size_null R hf null]
  simp [vol, R, Post.w, max_eq_left Q.size_pos.le, max_eq_left ((Age.V_nonneg hf).trans p),
    max_eq_left (sub_nonneg.mpr p), max_eq_left (sub_nonneg.mpr q)]
  field_simp [Q.size_pos.ne']
  ring

end Inset
end OAI.NumberTheory.Langlands.BlochKato
