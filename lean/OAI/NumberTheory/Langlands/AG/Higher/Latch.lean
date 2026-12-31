module

public import OAI.NumberTheory.Langlands.AG.Higher.Cast
public import OAI.NumberTheory.Langlands.AG.Higher.Slender

/-!
# Localization: reduction to geometry

A normalized relative cycle plus its facet extensions gives one
constructible weft condition. On the associated singular packet,
evaluate by casting this cycle. Factors through facets land in the
lip (restriction image), via casting the facet extensions. Hence
we can replace the identity simplex by a fundamental chain from
any covering packet satisfying the banner hypotheses. It is
enough to find such a packet all whose generators pull the weft
back to be snug (closeable modulo lower dimension), or lie in a
facet. This remaining purely geometric goal is `WarpLift`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology Cy simplex Run
open scoped RatTopology
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]

variable {X U : Space k} {i : ℤ} {t n m : ℕ} {s : Set (pad X n).BasePts}

/-- A nearly closing support: lies in a closed admissible one, except
for lower-dimensional error (one degree lower in current simplex). -/
def Snug (i : ℤ) (s : Set (pad X n).BasePts) : Prop :=
  ∃ v, IsClosed v ∧ Weft i v ∧ Thin (s \ v) (i+n-2)

/-- Key geometry lemma for localization. Desingularization of
the singular packet for a single constructible constraint. -/
def WarpLift (i : ℤ) (s : Set (pad X n).BasePts) : Prop :=
  ∃ (E : Space k) (D : Menu E (Fin n)) (p : E ⟶ simplex k n),
    Royal D ∧ (D ∅ 0).Nonempty ∧
    (∀ a m, ∀ x ∈ D a m, (x ≫ p) ∈ roof (warp i s) (𝟙 _) a m) ∧
    ∀ x ∈ D Set.univ n,
      (∃ a j, j ∉ a ∧ Inside a (x ≫ p)) ∨ Snug i ((post X (x ≫ p)).app ⁻¹' s)

variable [Good X] [Good U] {f : U ⟶ X}

lemma Snug.lip (hf : OpenImm f) {z} (hz : z ∈ chain U i n)
    (h : Snug i s) (hs : shadow z ⊆ (along f n).app ⁻¹' s) :
    z ∈ lip f i n := by
  obtain ⟨v,c,w,t⟩ := h
  let e := along f n
  let D := veil v
  have cd : IsClosed D := veil_closed _
  have tv : tr D = v := (tr_veil v).trans c.closure_eq
  have ce := PlotAPI.image e (closed_carrier z).cstr
  have lo : ptMap e '' carrier z \ D ⊆ dimLE _ (i+n-2) := by
    apply (thin_tr (ce.sdiff cd.cstr)).mp
    change Thin (tr (ptMap e '' carrier z) \ tr D) _
    rw [tv,tr_image e (closed_carrier z).cstr]
    exact t.sub (Set.sdiff_subset_sdiff_left (Set.image_subset_iff.mpr hs))
  apply (mem_lip hf).mpr
  have := hf.mono
  have ef : SmallK e := (MonoK.small (app_injective f)).along _
  intro x hx
  have hr : Ready i x := hz hx
  have hd := (ef.dim x).trans hr.1
  have : ptMap e x ∈ D := by
    by_contra hu
    have : iDim (ptMap e x) ≤ i+n-2 := lo ⟨⟨x,supported_carrier z hx,rfl⟩,hu⟩
    omega
  rw [← tv,weft_tr cd.cstr] at w
  exact ⟨hd,w.sub (closure_minimal (Set.singleton_subset_iff.mpr this) cd)⟩

lemma warp_royal (c : IsConstructible s) (h : Weft i s) :
    Royal (roof (warp i s) (𝟙 _)) := by
  refine roof_royal fun m a ha => ?_
  have l : Light (warp i s) (arrow a) (Fin m) :=
    warp_light s _ (c_pre _ c) ((h a ha).mono (by rw [Nat.card_fin]; omega))
  obtain ⟨b,hb⟩ := ha.hasLeftInverse
  exact (l.roof (inside_arrow a)).solid (chart k m) (arrow b)
    (fun _ _ hx => hx.2.retract hb)

lemma Weft.rush_image {a : Fin n → Fin m} (ha : Function.Injective a) (h : Weft i s) :
    Weft i ((rush X a).app '' s) := by
  cases n with
  | zero =>
    exact fun _ _ _ => (Thin.empty _).sub (by rintro _ ⟨x,-,-⟩; exact isEmptyElim x.2)
  | succ n =>
    obtain ⟨b,hb⟩ := ha.hasLeftInverse
    apply (h.pre b).sub
    rintro _ ⟨x,hx,rfl⟩
    change (rush X a ≫ rush X b).app x ∈ s
    rwa [rush_comp,hb.id,rush_id]

lemma Weft.along_image (f : X ⟶ U) (h : Weft i s) :
    Weft i ((along f n).app '' s) := by
  intro m a ha
  refine ((h a ha).image (along f m)).sub ?_
  rintro ⟨x,y⟩ ⟨⟨z,t⟩,hz,e⟩
  change (f.app z,t) = (x,(arrow a).app y) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨(z,y),hz,rfl⟩

lemma Weft.union (h : Weft i s) {u} (hu : Weft i u) : Weft i (s ∪ u) :=
  fun _ _ e => (h _ e).union (hu _ e)

lemma weft_union {ι : Type*} [Finite ι] (s : ι → Set (pad X n).BasePts)
    (h : ∀ j, Weft i (s j)) : Weft i (⋃ j, s j) := by
  intro m e he
  rw [Set.preimage_iUnion]
  exact thin_union fun j => h j e he

/-- Support controlling a relative normalized chain and chosen extensions. -/
structure Clasp (f : U ⟶ X) (i : ℤ) (z : block U (t+1))
    (s : Set (pad X (t+1)).BasePts) : Prop where
  op : OpenImm f
  chain : z ∈ chain U i (t+1)
  contains : shadow z ⊆ (along f (t+1)).app ⁻¹' s
  rim (j : Fin (t+1)) : ∃ w ∈ Higher.chain X i t, back f t w = skip U j z ∧
    shadow w ⊆ (rush X j.succAbove).app ⁻¹' s

lemma clasp (hf : OpenImm f) {z} (hz : z ∈ chain U i (t+1))
    (h : ∀ j, skip U j z ∈ lip f i t) :
    ∃ s, IsConstructible s ∧ Weft i s ∧ Clasp f i z s := by
  choose w hw e using show ∀ j, ∃ w ∈ chain X i t, back f t w = skip U j z from h
  let s := (along f _).app '' shadow z
  let v (j : Fin (t+1)) := (rush X j.succAbove).app '' shadow (w j)
  refine ⟨s ∪ ⋃ j, v j,
    (c_image _ (c_shadow z)).union (.iUnion (fun _ => c_image _ (c_shadow _))),
    ((shadow_weft hz).along_image _).union (weft_union _ fun j =>
      (shadow_weft (hw j)).rush_image Fin.succAbove_right_injective),
    hf,hz,fun x hx => .inl ⟨x,hx,rfl⟩, fun j => ⟨_,hw j,e j,fun x hx =>
      .inr (Set.mem_iUnion.mpr ⟨j,x,hx,rfl⟩)⟩⟩

namespace Clasp

variable {z : block U (t+1)} {s : Set (pad X (t+1)).BasePts}
    (c : Clasp f i z s) {x : Sig (simplex k (t+1)) m}
include c

omit [Good X] [Good U] in
lemma leg : Leg f (i-i) := by simpa using Higher.leg c.op.bsmooth

lemma aim (h : x ∈ warp i s m) : Aim i i i f f (post U x) z :=
  ⟨c.leg,c.leg,rfl,c.chain,
    ((show Weft i ((post X x).app ⁻¹' s) from h).smooth c.op.bsmooth (by simp)).sub
      (Set.preimage_mono c.contains)⟩

lemma tucked (h : x ∈ warp i s m)
    (g : Snug i ((post X x).app ⁻¹' s)) :
    castAt f (post U x) z ∈ lip f i m :=
  g.lip c.op (c.aim h).chain (fun _ hx => c.contains (draw_carrier _ _ _ hx))

lemma lap (h : x ∈ warp i s m) {a j} (ha : Inside a x) (hj : j ∉ a) :
    castAt f (post U x) z ∈ lip f i m := by
  obtain ⟨w,hw,ew,v⟩ := c.rim j
  obtain ⟨u,rfl⟩ := ha.facet hj
  have b : Aim i i i (𝟙 X) (𝟙 X) (post X u) w :=
    ⟨leg_id X i,leg_id X i,rfl,hw,
      Weft.sub (show Weft i ((post X u).app ⁻¹' ((rush X j.succAbove).app ⁻¹' s)) from h)
        (Set.preimage_mono v)⟩
  refine ⟨_,b.chain,?_⟩
  change _ = page _ _ _ at ew
  rw [b.smooth_cast c.op.bsmooth, ← (c.aim h).via j.succAbove (u:=post U u) rfl, ← ew,
    back_cast_eq b.left c.op.bsmooth]
  exact ((b.smooth c.op.bsmooth rfl).split c.leg rfl rfl).symm

lemma open_it (cs : IsConstructible s) (ws : Weft i s) (h : WarpLift i s) :
    z ∈ lip f i (t+1) ⊔ (script U i).b t := by
  obtain ⟨E,D,p,r,a,g,q⟩ := h
  let A := roof (warp i s) (𝟙 _)
  have w : Tint A (lip f i (t+1) ⊔ (script U i).b t)
      (fun x => castAt f (post U x) z) :=
    ⟨fun _ _ hj _ hx => Submodule.mem_sup_left (c.lap hx.1 hx.2 hj),
      fun _ hx => Submodule.mem_sup_right (c.aim hx.1).alt⟩
  have flag : Flag A (𝟙 _) :=
    roof_flag rfl (fun _ b => by rw [Category.comp_id]; exact ws.pre b)
  rw [← cast_id c.leg z]
  rw [← show post U (𝟙 (simplex k _)) = 𝟙 _ from rfl]
  refine w.null_of (warp_royal cs ws) flag r a p g (fun x hx => Submodule.mem_sup_left ?_)
  rcases q x hx with ⟨_,_,hj,t⟩ | t
  · exact c.lap (g _ _ x hx).1 t hj
  · exact c.tucked (g _ _ x hx).1 t

end Clasp

theorem lock_of (wiggle :
    ∀ {X : Space k} [Good X] {i : ℤ} {t : ℕ} {s : Set (pad X (t+1)).BasePts},
      0 ≤ i+t → IsConstructible s → Weft i s → WarpLift i s) :
    Lock k where
  loose hf i := by
    refine unlatch hf (fun t z hz h => ?_)
    by_cases d : 0 ≤ i+t
    · obtain ⟨s,cs,ws,c⟩ := clasp hf hz h
      exact c.open_it cs ws (wiggle d cs ws)
    · have : z = 0 := by
        ext x; by_contra ne
        have r : Ready i x := hz (Finsupp.mem_support_iff.mpr ne)
        have := r.1; have := iDim_nonneg x; omega
      rw [this]; exact Submodule.zero_mem _
