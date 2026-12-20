module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.A.NetMap
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Window

/-!
# Pulling back the paired conclusions

`Law.pull` transports the paired conclusions back along a scale map with
positive scale.

Also: APIs for `vertical` and `drop`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Net
open Set

variable {Λ L M : Type*} [Lattice L] [Lattice M]
  {n : Net Λ L} {n' : Net Λ M} {B b : Box} {sh : Shape} {p : Pairing Λ}
  {rank : L → ℝ} {rank' : M → ℝ} {m k : ℝ} {f : L → M}
  {g : ℕ → Λ} {d : ℕ → ℝ} {s : Finset ℕ} {r : Grant Λ} {D : ℝ}
  {u : L}

theorem vertical_le_iff :
    n.vertical b s g d ≤ u ↔ n.box b ≤ u ∧ ∀ i ∈ s, n.y i (g i) (d i) ≤ u :=
  fjoin_le_iff

theorem box_le_vertical : n.box b ≤ n.vertical b s g d := (vertical_le_iff.mp le_rfl).1

theorem y_le_vertical {i : ℕ} (hi : i ∈ s) : n.y i (g i) (d i) ≤ n.vertical b s g d :=
  (vertical_le_iff.mp le_rfl).2 i hi

theorem Basic.vertical_mem (h : n.Basic B sh) (hs : s ⊆ sh.Y)
    (hb : b ≤ B) : n.vertical b s g d ∈ Icc n.lo n.hi :=
  ⟨(h.grid.bound hb).1.trans box_le_vertical, vertical_le_iff.mpr
    ⟨(h.grid.bound hb).2, fun _ hi => (h.fan_y (hs hi)).le_hi ..⟩⟩

theorem Basic.map_vertical (h : n.Basic B sh) (c : n.Carries n' B sh f)
    (hf : LatMapOn n.lo n.hi n'.lo n'.hi f) (hs : s ⊆ sh.Y) (hb : b ≤ B) :
    f (n.vertical b s g d) = n'.vertical b s g d := by
  rw [vertical, hf.fjoin (h.grid.bound hb) (fun _ hi => (h.fan_y (hs hi)).mem ..), c.box hb]
  exact fjoin_congr fun _ hi => c.y (hs hi) ..

variable [InfSet L] [SupSet L] [InfSet M] [SupSet M]

namespace Uniform

variable (h : n.Uniform B sh rank m)
include h

theorem drop_subset (hs : s ⊆ sh.Y) (hr : r.b ≤ B) :
    insert n.hi (n.vertical r.b s r.g '' {d | Drops s r.y D d}) ⊆ Icc n.lo n.hi := by
  rintro _ (rfl | ⟨d,_,rfl⟩)
  · exact ⟨h.le,le_rfl⟩
  · exact h.vertical_mem hs hr

theorem drop_mem (hs : s ⊆ sh.Y) (hr : r.b ≤ B) : n.drop s r D ∈ Icc n.lo n.hi :=
  h.isRank.sInf_mem (insert_nonempty ..) (h.drop_subset hs hr)

theorem drop_le (hs : s ⊆ sh.Y) (hr : r.b ≤ B) (hd : Drops s r.y D d) :
    n.drop s r D ≤ n.vertical r.b s r.g d :=
  h.isRank.sInf_le (h.drop_subset hs hr) (.inr ⟨d,hd,rfl⟩)

theorem le_drop (hs : s ⊆ sh.Y) (hr : r.b ≤ B) (hu : u ≤ n.hi)
    (hle : ∀ d, Drops s r.y D d → u ≤ n.vertical r.b s r.g d) :
    u ≤ n.drop s r D := by
  refine h.isRank.le_sInf (insert_nonempty ..) (h.drop_subset hs hr) ?_
  rintro _ (rfl | ⟨d,hd,rfl⟩)
  · exact hu
  · exact hle d hd

theorem map_drop (c : n.Carries n' B sh f)
    (hf : ScaleOn n.lo n.hi rank n'.lo n'.hi rank' f k)
    (hr' : IsRankOn n'.lo n'.hi rank')
    (hs : s ⊆ sh.Y) (hr : r.b ≤ B) :
    f (n.drop s r D) = n'.drop s r D := by
  rw [drop, hf.map_sInf h.isRank hr' (insert_nonempty ..) (h.drop_subset hs hr),
    image_insert_eq, c.hi, image_image]
  simp_rw [h.map_vertical c hf.toLatMapOn hs hr]
  rfl

end Uniform

/-- Reduce the paired conclusions to a scaled model. The model has the
requisite `Law` by `h.map c hf hr`. -/
theorem Law.pull (h : n.Law B sh rank m p) (c : n.Carries n' B sh f)
    (hf : ScaleOn n.lo n.hi rank n'.lo n'.hi rank' f k)
    (hr : IsRankOn n'.lo n'.hi rank') (hk : 0 < k)
    (hp : n'.Paired B sh rank' (k * m) p) :
    n.Paired B sh rank m p where
  event_rank _ he := by
    apply mul_left_cancel₀ hk.ne'
    rw [← hf.sub h.hi_mem (h.event_mem he), c.hi, h.map_event c hf hr he,
      hp.event_rank he, mul_assoc]
  mask _ hs _ he w hw μ a hwμ := by
    have hw' := h.map_invariant c hf.toLatMapOn h.pairing hs hw
    have mass : n'.MaskMass B rank' (f w) μ (k * a) := by
      refine ⟨mul_nonneg hk.le hwμ.nonneg, hwμ.dom, ?_⟩
      intro b hb
      rw [← c.hi, ← c.box hb, ← hf.sup (h.grid.bound hb) hw.band.mem,
        hf.sub h.hi_mem (sup_mem_Icc (h.grid.bound hb) hw.band.mem), hwμ.box hb,
        mul_assoc]
    apply mul_left_cancel₀ hk.ne'
    have em := h.event_mem (he.mono hs)
    rw [← hf.sub h.hi_mem (sup_mem_Icc em hw.band.mem), hf.sup em hw.band.mem,
      c.hi, h.map_event c hf hr (he.mono hs), hp.mask hs he hw' mass, mul_assoc]
  generation _ hs _ he _ hU := by
    refine hf.inj h.isRank.toIsStrictOn hk (h.event_mem (he.mono hs))
      (h.span_mem hs (fun _ ho => ho.1.1)) ?_
    rw [h.map_event c hf hr (he.mono hs), h.map_span c hf hr hs, hp.generation hs he hU]
    exact fun _ ho => ho.1.1
  subdivision t ht U d hd := by
    have ho : ∀ r : Grant Λ, Allocated B t U d r → r.Valid B t.s := fun _ ho => ho.1
    refine (hf.le_iff (hf.inj h.isRank.toIsStrictOn hk) (h.span_mem ht.sub ho)
      (h.cone_mem le_rfl ht.sub)).mp ?_
    rw [h.map_span c hf hr ht.sub ho, h.map_cone c hf hr le_rfl ht.sub]
    exact hp.subdivision ht hd
  replacement _ ht sm r hv hy D _ pos lt bound := by
    have hs := ht.sub.trans h.pairing.left
    have cm := h.cone_mem le_rfl ht.sub
    have dm := h.drop_mem (r := r) (D := D) hs hv.sub
    refine (hf.le_iff (hf.inj h.isRank.toIsStrictOn hk) (inf_mem_Icc cm dm)
      (h.rect_mem ht.sub hv)).mp ?_
    rw [hf.inf cm dm, h.map_cone c hf hr le_rfl ht.sub,
      h.map_drop c hf hr hs hv.sub, h.map_rect c hf.toLatMapOn h.pairing ht.sub hv]
    exact hp.replacement ht sm hv hy pos lt bound

end OAI.NumberTheory.BSD.RADCOM.Cones.Net
