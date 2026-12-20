module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Attain
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Call
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support

/-!
# Calls are stable and realized
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

private lemma hit (s : Set ℝ) (f : ℕ → ℝ)
    (low : ∀ x ∈ s, ∀ y < x, ∀ᶠ n in atTop, y < f n)
    (high : ∀ ε : ℝ, 0 < ε → ∃ x ∈ s, ∀ᶠ n in atTop, f n < x + ε) :
    IsLUB s (sSup s) ∧ Tendsto f atTop (𝓝 (sSup s)) := by
  obtain ⟨x,hx,h⟩ := high 1 one_pos
  have bd : BddAbove s := by
    refine ⟨x+1, fun y hy => le_of_not_gt fun e => ?_⟩
    obtain ⟨n,a,b⟩ := (h.and (low y hy _ e)).exists
    exact a.not_gt b
  have lub := isLUB_csSup ⟨_,hx⟩ bd
  refine ⟨lub, tendsto_order.2 ⟨fun a ha => ?_,fun b hb => ?_⟩⟩
  · obtain ⟨y,hy,lt⟩ := lub.exists_between ha
    exact low y hy _ lt.1
  · obtain ⟨y,hy,k⟩ := high _ (sub_pos.mpr hb)
    have le := lub.1 hy
    filter_upwards [k] with n hn
    linarith only [le, hn]

def frame (a b : G.Terms W) : Patch W :=
  ⟨G.carrier, a.val, b.val⟩

variable {a b c : G.Terms W}

lemma frame_valid (p : (G.orchard W).Interval i a b) :
    (frame a b).Valid i.axes :=
  ⟨p.lower,p.upper,fun {_ _ _} _ => p.le _ _ _⟩

lemma frame_mass :
    mass i (frame a b) = (G.orchard W).r i b - (G.orchard W).r i a := rfl

lemma frame_sub (h : (G.orchard W).Fresh i c) (u : a ≤ c) (v : c ≤ b) :
    (frame a b).Sub i.axes c.val :=
  ⟨h,fun {_ _ _} _ => u _ _ _,fun {_ _ _} _ => v _ _ _⟩

lemma frame_literal (p : a ≤ b)
    {u} (h : (frame a b).Sub i.axes u) :
    ∃ c : G.Terms W, (G.orchard W).Fresh i c ∧ a ≤ c ∧ c ≤ b ∧
      ∀ ⦃t F A⦄, W.Test i.axes t F A → u t F A = c.val t F A := by
  let x := (u ⊔ a.val) ⊓ b.val
  have le : x ≤ b.val := inf_le_right
  let c : G.Terms W := ⟨x,le.trans b.property⟩
  have e : ∀ ⦃t F A⦄, W.Test i.axes t F A → u t F A = c.val t F A := by
    intro t F A k
    change _ = (_ ⊔ (frame a b).lo t F A) ⊓ (frame a b).hi t F A
    rw [sup_eq_left.mpr (h.low k), inf_eq_left.mpr (h.high k)]
  exact ⟨c,h.term.congr e,show a.val ≤ x from le_inf le_sup_right p,le,e⟩

namespace Experiment

variable (E : Experiment W G)

private lemma agree {u} (e : ∀ ⦃t F A⦄, W.Test i.axes t F A → u t F A = c.val t F A)
    (w : W.Valid E.r A) :
    E.raw i ((frame a b).upto u) A = E.raw i (frame a c) A := by
  dsimp [raw, Patch.wt, Seg.w, Patch.seg, Patch.upto, Shot.cut, Loc.read, frame]
  rw [e (E.valid_start i w)]

include E in
lemma further (p : (G.orchard W).Interval i a b) (hop : i ≤ j) :
    (G.orchard W).Interval j a b :=
  ⟨p.le, (frame_valid p).lower.mono (E.above hop), (frame_valid p).upper.mono (E.above hop)⟩

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

omit [HMat.RegionTheory] in
lemma price_frame {z : Probe v} (hz : G.coords.col z.idx z.vec = E.q)
    (p : (G.orchard W).Interval i a b) :
    E.price i (frame a b) A = (G.orchard W).pay i a b z (A.quad E.x) := by
  have dot {c : G.Terms W} (h : (G.orchard W).Fresh i c) :
      z.sq.dot ((G.orchard W).d i c) = i.border.degree i.axes c.val E.q.cov := by
    rw [G.d_eq, Appending.dot_deg (show Term W i.axes G.carrier c.val from h)
      E.ok.coords (E.stage i).border z.sq_nonneg, Probe.sq, G.coords.lift_sq, hz]
  rw [Orchard.pay, map_sub, dot p.lower, dot p.upper, add_comm]
  rfl

variable [Variation]

/-- Calls computed by spinning kernels. -/
theorem hit_call {z : Probe v} (hz : G.coords.col z.idx z.vec = E.q)
    (p : (G.orchard W).Interval i a b) (w : W.Valid E.r A) :
    IsLUB ((G.orchard W).profits i a b z (A.quad E.x))
      ((G.orchard W).call i a b z (A.quad E.x)) ∧
    Tendsto (E.h i (frame a b) A) atTop (𝓝 ((G.orchard W).call i a b z (A.quad E.x))) := by
  apply hit
  · rintro x ⟨j,hop,c,hc,lo,hi,rfl⟩ y hy
    have q := E.further p hop
    have r : (G.orchard W).Interval j a c := ⟨lo,q.lower,hc⟩
    rw [← E.price_frame hz r] at hy
    filter_upwards [(E.eu_inf (frame_valid r) w).eventually (lt_mem_nhds hy)] with n hn
    have k := E.miss_nonneg (frame_valid q) w (frame_sub hc lo hi) n
    rw [miss_eq, sub_nonneg, E.stable_h hop (frame_valid p) w] at k
    exact lt_of_lt_of_le hn k
  · intro ε pos
    obtain ⟨j,hop,u,hu,h⟩ := E.sharp w (frame_valid p) (half_pos pos)
    have q := E.further p hop
    obtain ⟨c,hc,lo,hi,e⟩ := frame_literal p.le hu
    have r : (G.orchard W).Interval j a c := ⟨lo,q.lower,hc⟩
    refine ⟨_, ⟨j,hop,c,hc,lo,hi,E.price_frame hz r⟩, ?_⟩
    filter_upwards [(E.eu_inf (frame_valid r) w).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ (half_pos pos))), h] with n hn h
    have v : ((frame a b).upto u).Valid j.axes :=
      ⟨q.lower,hu.term,fun k => hu.low k⟩
    rw [miss_eq, E.eu_eq v w, E.agree e (E.valid_bump w _),
      E.agree e (E.valid_bump w _), ← E.eu_eq (frame_valid r) w,
      E.stable_h hop (frame_valid p) w] at h
    linarith only [hn, h]

end Experiment

private lemma lone (ok : G.OK W)
    (room : ∀ c, ∃ i ∈ W.pool \ G.work, W.k i = c)
    (z : Probe v) (t : ℝ) :
    ∃ (E : Experiment W G) (A : HMat ℕ),
      G.coords.col z.idx z.vec = E.q ∧ W.Valid E.r A ∧ t = A.quad E.x := by
  obtain ⟨e,he,h⟩ := room z.idx
  let x := QMat.unitCol e
  let y := G.coords.col z.idx z.vec
  have pin : W.k.Pin {e} z.idx x := by rw [←h]; exact .unitCol (by simp)
  let L : Lab W G :=
    ⟨ok,{e},y*x.adj,by simpa using he,(ok.coords.pin z.idx z.vec).mul_adj pin⟩
  have curve : L.shape.Curve ∅ :=
    ⟨L.shape.face_empty,by simp [L, Lab.shape]⟩
  have unit : L.shape.I.quad x = 1 := by
    simp [L, Lab.shape, x, HMat.diagonal,QMat.diagId_apply]
  have gain : 0 < (QMat.unitRow e).sq.quad x := by
    rw [QMat.sq_quad]
    simp [x]
    refine pow_pos (norm_pos_iff.mpr (fun k => ?_)) _
    simpa [QMat.one_apply] using congrArg (fun y : QMat Unit Unit => y () ()) k
  refine ⟨⟨L, ∅, z.idx, x, curve, pin, by simp, unit, QMat.unitRow e,
    .unitRow (Finset.mem_singleton_self e), gain⟩, t • L.shape.I, ?_, ?_, ?_⟩
  · change y = y * x.adj * x
    simp [QMat.mul_assoc, x]
  · exact (L.shape.valid_self true).coord.smul trivial
  · change t = (t • L.shape.I).quad x
    rw [HMat.smul_quad, unit, mul_one]

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW
variable [Variation]

lemma calls (ok : G.OK W)
    (room : ∀ c, ∃ i ∈ W.pool \ G.work, W.k i = c) :
    (G.orchard W).Calls where
  lub h z t := by
    obtain ⟨E,A,hz,w,rfl⟩ := lone ok room z t
    exact (E.hit_call hz h w).1
  stable hop h z t := by
    obtain ⟨E,A,hz,w,rfl⟩ := lone ok room z t
    exact tendsto_nhds_unique
      ((E.hit_call hz (E.further h hop) w).2.congr (E.stable_h hop (frame_valid h) w))
      (E.hit_call hz h w).2

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
