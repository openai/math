module
public import OAI.NumberTheory.EllipticRank.Oscillator.Trial.Tally

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

namespace Console

open Arena.Pt

private theorem slant (P Y Z : V.Pt)
    (o : Y.pair Z = 0)
    (p : 0 ≤ P.pair Z) :
    P.d (Y+Z) ^ 2 ≤ P.d Y ^ 2 + Y.d (Y+Z) ^ 2 := by
  have d : Y.d (Y+Z) = Z.norm := by
    apply (sq_eq_sq₀ (d_nonneg ..) (norm_nonneg ..)).mp
    flat Y Z; cash
  have h := P.d_add_sq Y 0 Z
  simp only [add_zero_pt, zero_d, pair_zero, zero_add, sub_zero] at h
  rw [d]; cash

private theorem charge {P X Y Z : V.Pt} {cost head tail : ℝˢ}
    (px : (P.d X).val ≺ U^519) (h : Brim X Y head) (r : Brim Y Z tail)
    (b : head ≼ W ^ 2) (t : head + tail ≤ cost)
    (s : P.d Z ^ 2 ≤ P.d Y ^ 2 + Y.d Z ^ 2) :
    (P.d Z).val ^ 2 ≤ cost + U^1580 := by
  have e : (P.d Y).val ^ 2 - head ≺ U^1580 := by
    rtrop only [px,h.dsq,b,
      P.d_triangle X Y,X.d_triangle P Y,d_comm X P,d_nonneg P Y,d_nonneg X Y,
      sq_sub_sq (P.d Y).val (X.d Y).val]
  rtrop only [s,e,t,r.dsq]

variable {B C D : Obj.{0}} (c : Console E V)

/-- Adding a full signal to a warm independent anchor can be done
in head and tail, when the two pieces are independent. -/
theorem layer {H : Packet E ⟶ᵢ B} {T : Packet E ⟶ᵢ D} {Y : Packet E ⟶ᵢ C}
    (y : WideArrow Y) (b : WideArrow H) (d : WideArrow T)
    (i : hIndep Y (joint H T)) (s : hIndep H T) {u : V.Pt} (w : c.WarmOn Y u) :
    u + c.beam (joint H T) = u + c.beam H + c.beam T ∧ (u + c.beam H).pair (c.beam T) = 0 := by
  obtain ⟨_,_,t⟩ := c.beam_span (indep_assoc i s).symm d (by brief)
  have a := w.mono (joint_left _ H)
  have e := (c.beam_warm b).mono (joint_right Y _)
  rw [c.beam_joint s b d]
  exact ⟨(t _ a).1.assoc (t _ e).1,(t _ (a.add e)).2⟩

variable {c} [Oven V]

/-- Squared cost versus revealing X on top of anchor playback.
Compare via heated head to avoid multiplying foil error by full distance. -/
theorem DialPair.cost {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}
    {k l m : Keys E} {a v} (h : c.DialPair X k l a v)
    (y : WideArrow Y) (i : hIndep X Y) (t : Tunes m Y) :
    ((c.rise (jointKeys m k)).d (c.rise m + c.beam X)).val ^ 2 ≤ a + U^1580 := by
  obtain ⟨_,I,_,z,f,_,e,r,_,b,d,_⟩ := h
  have iz := i.of ((hSame_iff ..).mp e).1 (.refl _)
  have top := c.tint_const r.ferric y iz t (fun j _ => max_reveals z j)
  rw [← c.beam_same e,← top]
  rw [← heated_split] at d
  refine charge (r.tint_close y iz t) (c.tint_brim r.ferric y iz t f (heated f))
    (c.tint_brim r.ferric y iz t _ _) b d ?_
  have H := r.ferric.wide_face (wouldShow f)
  have T := r.ferric.wide_face (neverShow f)
  have s := would_never z f
  have w : c.WarmOn Y (c.rise m) := c.warm_word t.1 t.2
  obtain ⟨a,o⟩ := c.layer y H T (iz.symm.of (.refl _) ((hSame_iff ..).mp s).2)
    (would_never_indep z f r.ferric.uniform) w
  rw [top,c.tint_const r.ferric y iz t (fun j _ => would_reveals z f j),
    c.beam_same s,a]
  have w' : c.WarmOn (Leaf.joint Y z) (c.rise (jointKeys m k)) :=
    c.warm_word (t.1.joint r.tunes.1)
      ((t.2.of (joint_left ..)).joint (r.tunes.2.of (joint_right ..)))
  exact slant _ _ _ o (w'.beam T)
