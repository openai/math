module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleStrong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Limits commute with fixed rescaling

Remark following amb:limits in Paper 1. `ALim.scale` (resp.
`Passage.scale`) scales the whole diagram by any fixed positive c.
`Bridge.scale` scales a bridge; this affects neither cuts nor arrows.
Here we deliberately write the scaled functor by hand. On the bundle
categories the object types are no longer definitionally the same,
but arrows etc. are, so we can retain definitional preservation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith}

variable {S T L : Arith} {s : Map T L} {A : ∀ i, (R i).Bundle} {B : S.Bundle}
  (c : {x : ℝ // 0 < x})

private theorem gauge_eq {p q : ℝ → ℝ → Prop}
    (h : ∀ ε t : ℝ, p (c * ε) (c * t) ↔ q ε t) :
    (∀ ε : ℝ, 0 < ε → ∃ t, p ε t) ↔ (∀ ε : ℝ, 0 < ε → ∃ t, q ε t) := by
  have e : Function.Surjective ((c : ℝ) * ·) := fun x => ⟨_, mul_div_cancel₀ _ c.property.ne'⟩
  rw [e.forall]
  refine forall_congr' fun ε => ?_
  rw [e.exists, mul_pos_iff_of_pos_left c.property]
  simp only [h]

theorem UI.scale_iff : UI U (fun i => (A i).scale c) ↔ UI U A := by
  have hl (i : I) (t r : ℝ) :
      (((A i).scale c).tiltSup [] (c * t) ≤ ↑((c : ℝ) * r)) ↔
      ((A i).tiltSup [] t ≤ r) := by
    have hh : ((A i).scale c).tiltSup [] (c * t) = _ := (A i).scaleTiltList_tiltSup c [] t
    rw [hh, EReal.coe_mul,
      ← scaleE_apply, OrderIso.le_iff_le]
  constructor
  · intro h
    refine ⟨h.rank, (gauge_eq c ?_).mp h.upper, (gauge_eq c ?_).mp h.lower⟩
    · intro ε t
      simp only [hl]
    intro ε t
    simp only [← mul_neg, Bundle.scale_deg, Bundle.scale_rank, mul_assoc, ← mul_add, hl]
  · intro h
    refine ⟨h.rank, (gauge_eq c ?_).mpr h.upper, (gauge_eq c ?_).mpr h.lower⟩
    · intro ε t
      simp only [hl]
    intro ε t
    simp only [← mul_neg, Bundle.scale_deg, Bundle.scale_rank, mul_assoc, ← mul_add, hl]

theorem UI.scale (u : UI U A) : UI U (fun i => (A i).scale c) :=
  (scale_iff c).mpr u

theorem UI.unscale {c} {A : ∀ i, ((R i).scale c).Bundle} (u : UI U A) :
    UI U (fun i => (A i).unscale) := (scale_iff c).mp u

theorem UIClosed.scale (h : UIClosed U R) : UIClosed U (fun i => (R i).scale c) where
  zero := h.zero.scale c
  unit := h.unit.scale c
  bip a b := (h.bip a.unscale b.unscale).scale c
  tensor a b := (h.tensor a.unscale b.unscale).scale c

theorem Reg.scale (h : S.Reg) : (S.scale c).Reg :=
  letI := h.coherent
  reg_of_coherent _

namespace ALimData

variable (l : ALimData U R s)

@[implicit_reducible]
def src (X : UISeq (l.closed.scale c)) : UISeq l.closed :=
  ⟨_, (UISeq.ui X).unscale⟩

@[implicit_reducible]
def srcMor {X Y : UISeq (l.closed.scale c)} (f : Mor X Y) :
    Mor (l.src c X) (l.src c Y) := f

@[implicit_reducible]
def bundleIso (X Y : T.B) (e : IsoA X Y) :
    IsoA (C := (T.scale c).B) (Bundle.scale X c) (Bundle.scale Y c) :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩


@[implicit_reducible]
def scaleB : TFun (UISeq (l.closed.scale c)) (T.scale c).B where
  obj X := Bundle.scale (l.b (l.src c X)) c
  map {X Y} f := l.b.map (X := l.src c X) (Y := l.src c Y) f
  map_aid X := l.b.map_aid (l.src c X)
  map_seq f g := l.b.map_seq (l.srcMor c f) (l.srcMor c g)
  map_add f g := l.b.map_add (l.srcMor c f) (l.srcMor c g)
  mul X Y := bundleIso c _ _ (l.b.mul (l.src c X) (l.src c Y))
  mul_nat f g := l.b.mul_nat (l.srcMor c f) (l.srcMor c g)
  assoc X Y Z := l.b.assoc (l.src c X) (l.src c Y) (l.src c Z)
  braid X Y := l.b.braid (l.src c X) (l.src c Y)
  unit := bundleIso c _ _ l.b.unit
  lunit X := l.b.lunit (l.src c X)
  runit X := l.b.runit (l.src c X)

@[implicit_reducible]
def boost : ALimData U (fun i => (R i).scale c) (s.scale c) where
  closed := l.closed.scale c
  g := l.g
  b := l.scaleB c
  fiber :=
    { app := fun X => l.fiber.app (l.src c X)
      natural := fun f => l.fiber.natural (l.srcMor c f)
      mul := fun X Y => l.fiber.mul (l.src c X) (l.src c Y)
      unit := l.fiber.unit }

end ALimData

private theorem d_unscale (A : (S.scale c).Bundle) (X : A.Cut) :
    A.d X = scaleE c (A.unscale.d X) := A.unscale.scale_d c X

set_option backward.isDefEq.respectTransparency.types false in
def ALim.scale (l : ALim U R s) :
    ALim U (fun i => (R i).scale c) (s.scale c) where
  toALimData := l.boost c
  reg_src i := (l.reg_src i).scale c
  reg := l.reg.scale c
  reg_wide := l.reg_wide.scale c
  exact := l.exact
  rank := l.rank
  eso := l.eso
  cuts := l.cuts
  strong := l.strong.scale c
  same := l.same
  deg u := (l.deg u.unscale).const_mul (c : ℝ)
  upper u X := by
    intro r hr
    rw [d_unscale, ← (scaleE c).symm_apply_le]
    apply l.upper u.unscale X
    simp_rw [d_unscale] at hr
    have t := ((scaleE c).symm.continuous.tendsto r).comp hr
    simpa [Function.comp_def] using t
  lower u Y := by
    obtain ⟨X, h, t⟩ := l.lower u.unscale Y
    refine ⟨X, h, ?_⟩
    simp_rw [d_unscale]
    exact ((scaleE c).continuous.tendsto _).comp t
  cover Y :=
    let ⟨X, ⟨e⟩⟩ := l.cover (Bundle.unscale Y)
    ⟨⟨_, (UISeq.ui X).scale c⟩, ⟨ALimData.bundleIso c _ _ e⟩⟩

def Passage.scale (p : Passage U R S) :
    Passage U (fun i => (R i).scale c) (S.scale c) :=
  (p.core.scale c).passAlong (p.outMap.scale c) (p.strong.scale c) (p.reg.scale c)

theorem ALim.scale_pass (l : ALim U R s) : (l.scale c).pass = l.pass.scale c := rfl

namespace Bridge

variable {p : Passage U R S} (b : Bridge p A B)
  {A' : ∀ i, (R i).Bundle} {B' : S.Bundle} (b' : Bridge p A' B')

def scale (b : Bridge p A B) :
    Bridge (p.scale c) (fun i => (A i).scale c) (B.scale c) :=
  ⟨b.ui.scale c, b.iso⟩

theorem scale_mor (f : ∀ i, Mor (A i).obj (A' i).obj) :
    (b.scale c).mor (b'.scale c) f = b.mor b' f := rfl

theorem scale_cut_iff (X : ∀ i, (A i).Cut) (Y : B.Cut) :
    (b.scale c).Cut X Y ↔ b.Cut X Y := .rfl

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
