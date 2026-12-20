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

namespace DialPair
open Arena.Pt

/-- Distance and tail observable approximate σ and normal tail profile. -/
structure Arrival (P Q : V.Pt) (σ : ℝˢ) : Prop where
  d : |P.d Q - topS.res σ| ≤ topS.res (σ/U^60 + U^530)
  tail (z) :
    |P.tail Q z - Normal.rtail (topS.res σ) z| ≤ topS.res (σ/U^60 + U^530)

private theorem land {σ : ℝˢ} (p : 0 ≤ σ) (s : topS.Mod σ)
    {P Q X Y : V.Pt} (px : (P.d X).val ≺ U^519) (qy : (Q.d Y).val ≺ U^519)
    {a : ℝˢ} (b : Brim X Y a) (acc : a - σ^2 ≼ σ^2/U^65 + U^520) :
    Arrival P Q σ := by
  have de : (X.d Y).val - σ ≼ σ/U^65 + U^260 := by
    rtrop [b.dsq, sq_sub_sq (X.d Y).val σ, d_nonneg X Y]
  have margin :
      P.d X + Q.d Y + |X.d Y - topS.res σ| ≤ topS.res (σ/U^60 + U^530) := by
    rw [← le_sub_iff_add_le', abs_le]
    constructor <;> rtrop only [px,qy,de,p,s]
  constructor
  · exact (abs_sub_le _ (X.d Y) _).trans
      ((add_le_add (abs_d_sub_pair P X Q Y) le_rfl).trans margin)
  intro z
  apply (abs_sub_le _ (X.tail Y z) _).trans
  refine (add_le_add (abs_tail_sub P Q X Y z) ?_).trans margin
  rw [b.tail]
  simpa using Normal.rtail_lip (X.d Y) z (topS.res σ) z

variable {B C : Obj.{0}}

/-- DialPair gives playback motion estimates (even with tiny
perturbations), anchoring against an independent piece. -/
theorem motion [Oven V] {c : Console E V}
    {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}
    {k l m : Keys E} {a σ : ℝˢ} (h : c.DialPair X k l a (σ^2)) (p : 0 ≤ σ) (s : topS.Mod σ)
    (y : WideArrow Y) (i : hIndep X Y) (t : Tunes m Y)
    {P Q : V.Pt}
    (pn : P.Near sampleS (c.rise (jointKeys m k)))
    (qn : Q.Near sampleS (c.rise (jointKeys m l))) :
    Arrival P Q σ := by
  obtain ⟨_,_,_,_,_,_,e,r,r',_,_,w⟩ := h
  have i' := i.of ((hSame_iff ..).mp e).1 (.refl _)
  exact land p s
    (fuzzy_chain (fuzzy_near pn) (r.tint_close y i' t))
    (fuzzy_chain (fuzzy_near qn) (r'.tint_close y i' t))
    (c.tint_brim r.ferric y i' t ..) w
