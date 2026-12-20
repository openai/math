module

public import OAI.NumberTheory.EllipticRank.Shield.Probe

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

lemma leak_mono {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj}
    {U V W : X.Sub} (h : U ≤ V ⊔ W) :
    U.leak W ≤ V.leak W := by
  apply (Obj.Sub.leak_mono_left h W).trans
  rw [Obj.Sub.sup_leak, sup_idem, Obj.Sub.leak_self, add_zero]

variable [Pages z] (a : Stencil) [z.G.Small a.I]

lemma Q_glue (f : t.Sep.End) (V : t.Sep.Sub)
    (h : ∀ i, ∃ T : t.Sep.Sub, T ≤ t.endSep (a.atTime i) ∧
      T.Free z.B (t.tailMass (a.atTime i)) ∧
      (f.comp (t.P a t.s .sep i)).image T ≤ V) :
    (f.image (t.Q a)).leak t.wall ≤ V.leak t.wall := by
  apply leak_mono
  rw [Hom.image_le_iff]
  intro x hx
  rw [t.mem_Q] at hx
  apply t.map_mem_of_P a t.live z.valid_sep
  intro i
  obtain ⟨T,g,r,k⟩ := h i
  obtain ⟨y,hy,w,hw,e⟩ := Obj.Sub.mem_sup.mp
    (t.return_suffix g r (Hom.mem_preimage.mpr (hx i)))
  rw [show t.P a t.s .sep i x = t.P a t.s .sep i (y+w) by
      rw [e, ← Hom.comp_apply, t.P_idem a t.live z.valid_sep],
    ← Hom.comp_apply, Hom.apply_add]
  exact Obj.Sub.mem_sup.mpr ⟨_, Hom.image_le_iff.mp k hy,
    _, t.late_wall (Hom.apply_mem_rollIm _ hw), rfl⟩

lemma encode_leak (V : t.Sep.Sub) :
    (t.encode.image V).leak t.wall = V.leak t.wall := by
  have h : t.encode.Bijective := t.E_bij t.live z.valid_sep
  simpa only [show t.encode.image t.wall = t.wall from
    t.v_wall ((z.ok_fromInt _).integralAt _) h] using h.1.leak_image V t.wall

section
variable {g : z.branch} {M : z.mat} (piv : t.Pivot g M)
include piv

lemma pivot_Q :
    (t.vert M).image (t.Q a) = t.Q a := by
  refine t.vert_Q a piv.integral piv.bij (fun i => ?_)
  unfold P proj lane vv tile
  rw [← z.verY_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon
      (t.flies ..) (z.fliesV piv.integral ..),
    piv.mask, z.verY_mul t.live t.has z.valid_canon z.valid_canon z.valid_canon
      (z.fliesV piv.integral ..) (t.flies ..)]

omit [z.G.Small a.I] in
lemma pivot_push :
    ((t.br g).comp t.encode).comp (t.vert M) = (t.vert M).comp t.push := by
  have e : t.encode.comp (t.vert M) = (t.vert M).comp t.encode := by
    unfold encode vert
    rw [← z.verY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep
        (t.flies ..) (z.fliesV piv.integral ..),
      piv.encode, z.verY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep
        (z.fliesV piv.integral ..) (t.flies ..)]
  have f : (t.br g).comp (t.vert M) = (t.vert M).comp (t.gw t.s) := by
    have v : z.FliesB t.s t.p .sep .sep (z.vert M) := z.fliesV piv.integral ..
    rw [show t.vert M = z.brY _ _ .sep .sep (z.vert M) by rfl, br,
      ← z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep piv.flies v, piv.cross]
    exact z.brY_mul t.live t.has z.valid_sep z.valid_sep z.valid_sep v (t.flies_spin ..)
  rw [Hom.comp_assoc, e, ← Hom.comp_assoc, f, Hom.comp_assoc]

lemma pivot_leak :
    (((t.br g).comp t.encode).image (t.Q a)).leak t.wall =
      (t.push.image (t.Q a)).leak t.wall := by
  nth_rw 1 [← t.pivot_Q a piv]
  nth_rw 1 [← t.v_wall piv.integral piv.bij]
  rw [← Hom.image_comp, t.pivot_push piv, Hom.image_comp, piv.bij.1.leak_image]

end

lemma sleeve_bound (b : Stencil) [z.G.Small b.I]
    (mono : ∀ k, a.depth k ≤ b.depth k)
    (balance : t.fee a ≤ t.cost b)
    {g : z.branch} {M : z.mat} (piv : t.Pivot g M)
    {lo hi : Line z.L} {V W} (sw : t.Sleeve lo hi V W)
    (below : ∀ i, a.depth (t.index i) ≤ hi i)
    (above : ∀ i, lo i ≤ b.depth (t.index i)) :
    ((t.br g).image (t.encode.image W)).leak t.wall ≤
      (t.encode.image V).leak t.wall + (t.vol b - t.vol a) := by
  have hiW : W ≤ t.Q a := by
    rw [Obj.Sub.le_iff]
    intro x hx
    rw [t.mem_Q]
    intro i
    apply Hom.image_le_iff.mp (t.R_endSep _)
    exact Hom.image_le_iff.mp (sw.high (a.switch i) _
      (fun j r => (t.depth a r).symm.trans_le (below j))) hx
  have plain : (t.Q b).leak t.wall ≤ V.leak t.wall := by
    simpa only [show (Hom.id _).image (t.Q b) = t.Q b by ext; simp [Hom.mem_image]] using
      t.Q_glue b (Hom.id _) V (fun i => by
        simpa using sw.low (b.switch i) (b.atTime i) (fun j r =>
          (above j).trans_eq (t.depth b r)))
  rw [← Hom.image_comp, t.encode_leak]
  apply (Obj.Sub.leak_mono_left (Hom.image_mono _ hiW) _).trans
  rw [t.pivot_leak a piv, t.gated_loss]
  rw [t.plain_loss] at plain
  linarith only [t.dim_gap a mono, balance, plain]

end Deck

namespace Deck
variable {z : Plates true} [Pages z] [HIdx z.L] (t : Deck z)

lemma free_endSep (gau : Gauges z) (i) : (t.endSep i).Free z.B (t.tailMass i) := by
  rw [← top_inf_eq (a := t.endSep i)]
  refine Obj.Sub.Free.kernel (t.free_sep le_rfl) (z.resY _ (t.cut i) _ _) ?_
  rw [Hom.image_top, (gau.sep_surj t.live t.has (t.cut_le i)).range]
  exact t.free_sep (t.cut_le i)

lemma gauge_bound (gau : Gauges z)
    (a b : Stencil) [z.G.Small a.I] [z.G.Small b.I]
    (cross : ∀ i j, a.depth i ≤ b.depth j + (i - j)) :
    t.fee b - t.cost a ≤ t.vol b - t.vol a := by
  have mono : ∀ i, a.depth i ≤ b.depth i := by
    intro i; have := cross i i
    generalize a.depth i = x, b.depth i = y at *
    standardize with this; omega
  obtain ⟨u,wall,correct⟩ := gau.correct t.f t.label t.k t.live t.has t.tensor
  let f := t.decode.comp u.hom
  have inj : f.Injective :=
    (t.F_bij t.live z.valid_sep).1.comp u.bijective.1
  have wallF : f.image t.wall = t.wall := by
    rw [Hom.image_comp, wall]
    exact t.v_wall ((z.ok_fromInt _).integralAt _) (t.F_bij t.live z.valid_sep)
  suffices (t.push.image (t.Q b)).leak t.wall ≤ (t.Q a).leak t.wall by
    rw [t.gated_loss,t.plain_loss] at this
    linarith only [this,t.dim_gap a mono]
  rw [← inj.leak_image, wallF, ← Hom.image_comp]
  apply t.Q_glue b
  intro j
  refine ⟨_,le_rfl,t.free_endSep gau _,?_⟩
  rw [Hom.image_le_iff]
  intro x hx
  rw [t.mem_Q]
  intro i
  apply Hom.image_le_iff.mp (t.R_endSep _)
  let d := a.atTime i - b.atTime j
  apply z.tailY_anti t.live t.has z.valid_sep
    (show a.atTime i ≤ b.atTime j + d by unfold d; standardize; omega)
  rw [← Hom.comp_apply]
  change ((t.lane _ _ _).comp
      ((((t.lane _ _ _).comp _).comp ((t.gw _).comp (t.lane _ _ _))).comp
        (t.lane _ _ _))) x ∈ₕ t.endSep _
  simp only [Hom.comp_assoc]
  rw [← Hom.comp_assoc, ← t.lane_mul t.live z.valid_sep, ← t.lane_mul t.live z.valid_sep]
  refine Hom.image_le_iff.mp
    (correct (t.order (a.switch i) (b.switch j) d ?_) _) hx
  intro l r hl hr
  have e := cross (t.index l) (t.index r)
  rw [t.depth a hl, t.depth b hr] at e
  unfold d; standardize with e; omega
