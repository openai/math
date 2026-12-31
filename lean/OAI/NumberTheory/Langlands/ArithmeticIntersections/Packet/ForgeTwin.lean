module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeTube
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpRules
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FoilRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk

/-!
# Twin lattice is an interpolation anvil
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

variable [Zoom] {S : Space} {k : ℕ}

omit [Zoom] in
lemma ZRank.cls_mul_lead_one (k : ℕ) {x : ZIdx → ℝ} {t}
    (h : Tendsto x thinU.f (𝓝 t)) :
    cls k x * lead k 1 = lead k t := by
  have bx := bdd_of_tendsto h
  have bm := (bdd_const 1).mul (bdd_zMass.pow k)
  rw [← cls_lead 1, ← cls_mul bx bm, cls_eq_lead_iff (bx.mul bm)]
  refine h.congr (fun i => ?_)
  rw [one_mul,mul_div_cancel_right₀ _ (pow_ne_zero _ (zMass_pos i).ne')]

namespace Forge

variable {E : Type} {T : Target S k E}

structure Twin (T : Target S k E) where
  ready : Ready T
  J : Ivl S
  C : ZIdx → Ivl S
  D : ZIdx → Cut S
  r : Set Wire
  link : Link T J r D
  foil : Foil k r C
  quot : (zIvl k C).IsQuot (J.map (zStd k))
  g : Sym
  moved : g • T.I = J
  send : ∀ {x : Cut S}, Supports T.s x → Supports r (g • x)
  θ : Cut (zoom S k)
  hom : θ.Hom (T.I.amp (zIvl k C)) (J.amp (zIvl k T.B))
  reach : (zCut k D).diag ≤ θ

namespace Twin

variable (p : Twin T)

structure Equipped (x : Cut S) : Prop where
  mem : T.I.Has x
  support : Supports T.s x
  map : p.θ.image (T.I.ampSub (zIvl k p.C) x) ≤ p.J.ampSub (zIvl k T.B) (p.g • x)

lemma apartC {α : Type*} [SMul Sym α] {x : α} (hx : Supports T.s x) :
    Apart (zIvl k p.C) x := separate p.ready p.link p.foil.supports_z hx

lemma apartB {α : Type*} [SMul Sym α] {x : α} (hx : Supports p.r x) :
    Apart (zIvl k T.B) x := (separate p.ready p.link hx p.ready.foil.supports_z).symm

lemma okC : T.I.AmpOK (zIvl k p.C) := ⟨p.foil.bare,p.apartC p.ready.supports⟩
lemma okB : p.J.AmpOK (zIvl k T.B) := ⟨p.ready.foil.bare,p.apartB p.link.support⟩

variable {x y : Cut S}

lemma moved_has (hx : T.I.Has x) : p.J.Has (p.g • x) :=
  p.moved ▸ hx.smul p.g

lemma low : p.Equipped T.I.lo := by
  refine ⟨T.I.has_lo,p.ready.supports.loK,?_⟩
  rw [Ivl.ampSub_lo,p.hom.image_lo]
  exact ((p.moved_has T.I.has_lo).ampSub _).1

lemma Equipped.sup {p : Twin T} (hx : p.Equipped x) (hy : p.Equipped y) :
    p.Equipped (x ⊔ y) := by
  refine ⟨hx.mem.sup hy.mem,hx.support.supK hy.support,?_⟩
  rw [Cut.smul_sup, Ivl.ampSub_sup _ p.foil.bare (p.apartC hx.support) (p.apartC hy.support),
      p.hom.image_sup (hx.mem.ampSub _)]
  exact sup_le (hx.map.trans (Ivl.ampSub_mono _ _ le_sup_left))
    (hy.map.trans (Ivl.ampSub_mono _ _ le_sup_right))

lemma Equipped.inf {p : Twin T} (hx : p.Equipped x) (hy : p.Equipped y) :
    p.Equipped (x ⊓ y) := by
  refine ⟨hx.mem.inf hy.mem,hx.support.infK hy.support,?_⟩
  rw [Cut.smul_inf, p.okB.ampSub_inf (p.moved_has hx.mem) (p.moved_has hy.mem)
    (p.apartB (p.send hx.support)) (p.apartB (p.send hy.support))]
  exact le_inf ((Cut.image_mono le_rfl (Ivl.ampSub_mono _ _ inf_le_left)).trans hx.map)
    ((Cut.image_mono le_rfl (Ivl.ampSub_mono _ _ inf_le_right)).trans hy.map)

lemma closed : IsClosed {x | p.Equipped x} := by
  rw [← isSeqClosed_iff_isClosed]
  intro f x hf lim
  change ∀ i, p.Equipped (f i) at hf
  have hx : T.I.Has x := isClosed_Icc.mem_of_tendsto lim (.of_forall fun i => (hf i).mem)
  have sx : Supports T.s x := by
    intro g hg
    exact tendsto_nhds_unique (((Cut.isometry_smul g).continuous.tendsto _).comp lim |>.congr
      (fun i => (hf i).support g hg)) lim
  refine ⟨hx,sx,Cut.gap_nonpos.mp ?_⟩
  by_contra! fail
  obtain ⟨a,ha,h⟩ := ZRank.exists_pos_lead_lt fail
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp lim _ ha).exists
  apply h.not_ge
  apply (Cut.gap_triangle _ (p.θ.image (T.I.ampSub (zIvl k p.C) (f i))) _).trans
  apply (add_le_add (Cut.gap_image_right ..) (Cut.gap_mono_left (hf i).map _)).trans
  rw [p.okC.gap hx (hf i).mem (p.apartC sx) (p.apartC (hf i).support),
      p.okB.gap (p.moved_has (hf i).mem) (p.moved_has hx)
        (p.apartB (p.send (hf i).support)) (p.apartB (p.send sx)),
      Cut.gap_smul,p.foil.rank,p.ready.foil.rank,← add_mul,← map_add,
      ZRank.std_mul_lead,mul_one,ZRank.lead_le_lead,add_comm,← Cut.dist_eq_gap]
  exact hi.le

lemma interpolate {u} (hu : p.Equipped u) (hn : u ≠ T.I.hi)
    (x : ZIdx → Cut S)
    (hx : ∀ᶠ i in thinU.f, T.I.Has (x i) ∧ Supports T.s (x i))
    (g : Tendsto (fun i => (x i).gap u) thinU.f (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in thinU.f, ∀ᶠ e in T.pat.f, T.I.size (x i ⊓ T.X i e) ≤ ε * zMass i ^ k := by
  have hv : p.g • u ≠ p.J.hi := by
    rw [← p.moved,Ivl.smul_hi]
    exact (MulAction.injective _).ne hn
  refine p.link.interpolate p.ready (p.moved_has hu.mem) (p.send hu.support) hv x hx ?_ he
  have w := Ivl.ZRep.std k T.I
  have z := w.hi.of_le (hx.mono fun i h => h.1.2)
  have zx := w.has z (hx.mono fun i h => h.1)
  have sx := z.supports (hx.mono fun i h => h.2)
  have shrink : (T.I.map (zStd k)).cyl (p.J.map (zStd k)) (zCut k x) ≤
      T.I.ampSub (zIvl k p.C) u := by
    apply le_trans (b := (T.I.map (zStd k)).cyl (zIvl k p.C) (zCut k x))
    · rw [Ivl.cyl_eq zx,Ivl.cyl_eq zx,p.quot.hi_eq]
      exact sup_le_sup le_rfl (Cut.tensor_mono le_rfl p.quot.lo_le)
    rw [← Cut.gap_eq_zero,Ivl.ampSub,Ivl.gap_cyl zx (hu.mem.map _) p.okC.bare
      p.okC.d (p.apartC sx) (p.apartC (hu.support.zStd _)),
      p.foil.rank,z.gap (Cut.ZRep.std _ _),ZRank.cls_mul_lead_one k g,map_zero]
  refine le_trans ?_ hu.map
  rintro a ⟨ha,hb⟩
  exact Cut.mem_image.mpr ⟨a,shrink hb,p.reach (Cut.pair_mem_diag.mpr ⟨ha,rfl⟩)⟩

lemma anvil (test : ∀ i e, p.Equipped (T.X i e)) :
    Anvil T {x | p.Equipped x} where
  toReady := p.ready
  has h := Equipped.mem h
  supp _ h := Equipped.support h
  closed := p.closed
  sup := Equipped.sup
  mem := test
  interpolate x _ hx hu hn g _ he :=
    p.interpolate hu hn x (hx.mono fun _ h => ⟨Equipped.mem h,Equipped.support h⟩) g he

end Twin

end Forge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
