module
public import OAI.NumberTheory.EllipticRank.Rebase.Ember
public import OAI.NumberTheory.EllipticRank.Rebase.Shade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

section

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Sends.kernel_within (h : Sends r s f f') (hr : Frames r L U) (hs : Frames s K V)
    {D} (i : K ⊓ f.image D ≤ f.image (L ⊓ D)) :
    r.down D ⊓ f'.ker ≤ r.down (D ⊓ f.ker) := by
  intro _ _ a
  obtain ⟨d,k⟩ := Sub.mem_inf.mp a
  obtain ⟨x,d,m⟩ := mem_down.mp d
  obtain ⟨l,p,e⟩ := Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
    ⟨(hs.lower_iff (h.sends m)).mpr (Hom.mem_ker.mp k), f.mem_image_of_mem d⟩
  obtain ⟨c,d'⟩ := Sub.mem_inf.mp p
  exact mem_down.mpr ⟨x-l,Sub.mem_inf.mpr ⟨D.sub_mem d d', by simp [e]⟩,
    by simpa using m.sub (hr.lower.mpr c)⟩

end

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable {s t p k} (h : z.Pairing s t p k)
include h

theorem lo_ker : (b.paper.lo s t p).ker = (b.ry s p .canon).down (z.lo s t p).ker :=
  (b.sends_lo ⟨_,h⟩).ker (b.fy h.low h.has _) (b.fl h) inf_le_right

theorem hi_ker : (b.paper.hi s t p).ker = (b.ry t p .canon).down (z.hi s t p).ker :=
  (b.sends_hi ⟨_,h⟩).ker (b.fy h.high h.has _) (b.fl h)
    (inf_le_right.trans (b.syncL.hi h).ge)

theorem layer_kernel {w} (ws : w ≤ s) (j : w.I = s.I) :
    (b.paper.lo s t p).ker ⊓ (b.paper.resY s w p .canon).ker ≤
      (b.ry s p .canon).down ((z.lo s t p).ker ⊓ (z.resY s w p .canon).ker) := by
  have i : z.Pairing w t p k :=
    ⟨h.low.mono ws,h.high,h.has,h.pos,
      by rw [Slot.a,Slot.a,j]; exact h.left, by rw [Slot.b,Slot.b,j]; exact h.right⟩
  rw [b.lo_ker h]
  apply (b.sends_resY h.low h.has ws b.paper.valid_canon).kernel_within
    (b.fy h.low h.has _) (b.fy i.low h.has _)
  rw [b.syncL.res_lo h ws i]
  exact inf_le_inf le_rfl (z.res_lo_ker h ws le_rfl i)

theorem paired {x} (hx : b.paper.Width x) (e : (s.t + t.t) * p.log = x) :
    ((b.paper.ey s p x).pair (b.paper.ey t p x)).image (b.paper.arc p x s.a s.b).range =
      ((b.paper.lo s t p).copair (-(b.paper.hi s t p))).ker := by
  have pair := ((b.sends_ey h.low h.has hx).pair (b.sends_ey h.high h.has hx)).comp
    (b.sends_arc h.has hx s.a_pos s.b)
  have cop := (b.sends_lo ⟨_,h⟩).copair (b.sends_hi ⟨_,h⟩).neg
  have fr := (b.fy h.low h.has .canon).prod (b.fy h.high h.has .canon)
  rw [Hom.range, ← Hom.image_comp, Hom.image_top,
    pair.range (b.ff (b.slim hx) h.has), Hom.image_comp, b.syncU.joint h e, fr.down_cap,
    cop.ker fr (b.fl h)]
  apply le_trans inf_le_right
  intro _ _ j
  obtain ⟨v,d,rfl⟩ := Hom.mem_image.mp j
  exact Hom.mem_image.mpr ⟨v.pair 0, by simp [d], by simp⟩

omit [Rooted z] in
/-- A fare bounded above by the high kernel threshold is moderate. -/
theorem hi_safe {e : ℕˢ} (j : z.fare p e ≤ₐ[z.sharp.v] (s.t - t.t / (p.num ^ k)) * p.log) :
    z.Seat e := by
  have n : 0 < p.num ^ k := by
    have hp := p.num_pos
    standardize with hp; positivity
  have u : 0 ≤ t.t / (p.num ^ k) := div_nonneg (by trop [h.high]) n.le
  trop [h.low,h.has,z.fare_nonneg p e]

omit h in
instance glass : LensPage b.paper where
  lo_surj i := (b.sends_lo ⟨_,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
  hi_surj i := (b.sends_hi ⟨_,i⟩).surj (b.fy i.high i.has _) (b.fl i) (b.syncU.hi i)
  dim_Lens_mass i := (b.fl i).dim.trans (by
    rw [b.syncU.dim_glaze i,b.syncL.dim_glaze i,← sub_mul]; rfl)
  lo_ey i hx := ((b.sends_lo ⟨_,i⟩).comp (b.sends_ey i.low i.has hx)).eq
    ((b.sends_hi ⟨_,i⟩).comp (b.sends_ey i.high i.has hx)) (z.lo_ey i (b.width hx))
  ey_joint i := b.paired i
  le_lo_ker i := by
    rw [b.lo_ker i, ← b.rollY i.low i.has b.paper.valid_canon]
    exact down_mono _ (z.le_lo_ker i)
  lo_ker_le i := by
    rw [b.lo_ker i, ← b.rollY i.low i.has b.paper.valid_canon]
    exact down_mono _ (z.lo_ker_le i)
  le_hi_ker i j := by
    rw [b.hi_ker i, (b.sends_pow i.high i.has b.paper.valid_canon _).range (b.fy i.high i.has _)]
    exact down_mono _ ((Hom.image_le_range ..).trans (z.le_hi_ker i (b.near_le j)))
  hi_ker_le i j := by
    rw [b.hi_ker i,
      b.pow_down i.high i.has b.paper.valid_canon (hi_safe (z := z) i (b.near_le j))]
    exact down_mono _ (z.hi_ker_le i (b.near_le j))
  lo_ker_layer i ws same := by
    rw [← b.rollY i.low i.has b.paper.valid_canon]
    exact (b.layer_kernel i ws same).trans (down_mono _ (z.lo_ker_layer i ws same))
  focus_comm i a d j := by
    have f := b.sends_focus ⟨_,i,a,d,j⟩
    have g := z.focus_comm i a d j
    exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
      ((b.sends_lo ⟨_,j⟩).comp (b.sends_resY i.low i.has a b.paper.valid_canon)) g.1,
      (f.comp (b.sends_hi ⟨_,i⟩)).eq
      ((b.sends_hi ⟨_,j⟩).comp (b.sends_resY i.high i.has d b.paper.valid_canon)) g.2⟩
  beam_comm i a c u v j := by
    have f := b.sends_beam ⟨_,i,a,c,u,v,j⟩
    have g := z.beam_comm i a c u v j
    have m := b.paper.valid_canon
    exact ⟨(f.comp (b.sends_lo ⟨_,i⟩)).eq
      ((b.sends_lo ⟨_,i⟩).comp (b.sends_fly i.low i.has m m
        (z.flies_coherent a u le_rfl le_rfl _))) g.1,
      (f.comp (b.sends_hi ⟨_,i⟩)).eq
      ((b.sends_hi ⟨_,i⟩).comp (b.sends_fly i.high i.has m m
        (z.flies_coherent c v le_rfl le_rfl _))) g.2⟩

end Span

end OAI.NumberTheory.RankCircuits.Square
