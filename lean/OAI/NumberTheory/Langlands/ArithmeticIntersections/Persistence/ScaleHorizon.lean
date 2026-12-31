module

public import OAI.NumberTheory.Langlands.EN.EvalGood.ZoomGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.ScaleRegs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleSections
import OAI.NumberTheory.Langlands.LMS.Resize.ResizeLaws
import OAI.NumberTheory.Langlands.EN.Print.PrintMetric

/-! # Horizons on resizing -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence

open EN Arith PhysSG
variable {R : Arith} {F : Regs PhysSG R} {c : PosReal}
    (w : PosReal)
local notation "OLD" => F.pull (slot (prior c w))
local notation "NEW" => Regs.pull (rescaled c F) (slot w)

section
variable {S : LMS R.B} {T : LMS (R.scale c).B}
    (f : LMS.Resize (0 : S.Section) c.val (T.pull (R.scaleRow c)))

lemma scaled_centered {A} {x : S A} (h : S.Centered x) : T.Centered (f x) := by
  have k := f.centered h
  rw [LMS.Centered,LMS.pull_mul,
    show (R.scaleRow c).mulIso A A = Row.Iso.refl _ from rfl] at k
  erw [LMS.act_refl] at k
  exact k

lemma scaled_rail {x} (h : S.Rail (OLD).toSGFun x) :
    T.Rail (NEW).toSGFun (fun L t => f (x L t)) where
  zero L := by rw [h.zero]; exact f.map_center _
  line L s t := by beta_reduce; erw [f.dist_eq,f.dist_eq,h.line L s t]; exact mul_left_comm ..
  centered L t := scaled_centered f (h.centered L t)
  push e t := (scaled_push F f w ..).trans (congrArg (fun z => f z) (h.push e t))
  mul L M t := (scaled_tens F f w ..).trans (congrArg (fun z => f z) (h.mul L M t))
  control e he s t ht := by
    dsimp only
    erw [scaled_tens, scaled_push, h.control e he s t ht]

@[implicit_reducible]
def scaledPrint {G : Geo finiteKit}
    (g : Print G S (OLD).toSGFun 1) : Print (G.zoom c) T (NEW).toSGFun 1 where
  app x := f (g (unzoom x))
  dist_sq _ _ := by erw [f.dist_eq,dist_zoom,mul_pow,g.dist_sq,mul_pow]; ring
  map_zero A := by rw [unzoom_zero,g.map_zero]; exact f.map_center _
  centered x := scaled_centered f (g.centered _)
  map_push e x := by erw [unzoom_push,g.map_push,scaled_push]; rfl
  map_tens x y := by erw [unzoom_tens,g.map_tens,scaled_tens]; rfl

end

variable [HaveSys] [EvalSimplex] {u : R.Place} {v : (R.scale c).Place}
    (s : u.Scales v c)

@[implicit_reducible]
def Horizon.rescale (D : Horizon u OLD) : Horizon v NEW where
  loc := D.loc.zoom c
  fiber e := (D.fiber (s.eval.symm e)).zoom c
  reg x := D.reg (unzoom x)
  eval e _ x := unzoom.symm (D.eval (s.eval.symm e) (unzoom x))
  rep := scaledPrint w s.resize D.rep
  image e := scaledPrint w (s.there e) (D.image _)

lemma Horizon.Valid.rescale {D : Horizon u OLD} (h : D.Valid) :
    (D.rescale w s).Valid where
  good := h.good.zoom c s.eval.symm.continuous s.eval.symm.surjective
    (fun g => s.back_mp.integral_comp s.eval.symm.measurableEmbedding g)
  sections _ hx := s.good_resize (h.sections _ hx)
  eval e _ _ hx :=
    (s.there_exact (h.sections _ hx) e).symm.trans
      (congrArg (fun z => s.there e z) (h.eval _ _ hx))
  regular _ := (h.regular _).trans (s.bounded_resize _).symm
  law e _ x y := by
    have d (Z) {x y} := ((D.rescale w s).image e).dist_eq (A := Z) x y
    rw [← show dist ((D.rescale w s).image e x) ((D.rescale w s).image e y) = dist x y
      from by rw [d]; simp]
    refine (s.there e).gaussian ?_
    erw [h.law, Print.dist_eq]
    simp

lemma Horizon.regular_rescale (D : Horizon u OLD) {L}
    (x : u.system ((OLD).row L)) :
    (D.rescale w s).Regular (s.resize x) ↔ D.Regular x :=
  ⟨fun ⟨y,hy,e⟩ => ⟨unzoom y,hy,s.resize.injective e⟩,
   by rintro ⟨y,hy,rfl⟩; exact ⟨unzoom.symm y,hy,rfl⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
