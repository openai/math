module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplayFilter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RecoveryUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt

/-!
# Roofs, short exacts and limit laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay

open scoped Ac Topology Swing
open Filter Stalks

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {R : I → Arith}
  {T L W D : Arith} {s : Map T L} {s' : Map W D}


variable {u : ALim U R s}

/-- Underlying coherent values on a family of bundles. -/
abbrev objπ (R : I → Arith) : TFun (πB R) (πC R) :=
  TFun.piMap fun i => (R i).objT

abbrev read (c : UIClosed U R) := c.sub.inclT ⋙ₜ objπ R

variable {A A' : ∀ i, (R i).Bundle} {B B' : T.Bundle}

def bar (b : Bridge u.pass A B) : IsoA (u.b b.source) B.inB := isoObj b.iso

theorem comm (b : Bridge u.pass A B) (b' : Bridge u.pass A' B')
    {f : Mor B.inB B'.inB} {v} (h : b.mor b' v = T.obj.map f) :
    u.b.map (UISeq.mor _ _ v) ≫ₐ (bar b').hom = (bar b).hom ≫ₐ f := by
  change (bar b).inv ≫ₐ u.b.map (UISeq.mor _ _ v) ≫ₐ (bar b').hom = f at h
  rw [← h, IsoA.hom_inv_seq]

variable (u)

theorem roofs : Swing.Roofs u.b where
  cover := u.cover
  lift := by
    intro X Y f
    let b := u.bridge (UISeq.ui X)
    let c := u.bridge (UISeq.ui Y)
    obtain ⟨E,e,v,w,h,k⟩ := b.lift_mor c (T.obj.map f)
    refine ⟨e.source, UISeq.mor e.source X v, UISeq.mor e.source Y w, ?_⟩
    have a := comm e b (f := aid _) h
    have d := comm e c (f := f) k

    change u.b.map (UISeq.mor e.source X v) ≫ₐ aid _ =
      (bar e).hom ≫ₐ aid _ at a
    rw [Mor.seq_aid, Mor.seq_aid] at a
    change u.b.map (UISeq.mor e.source Y w) ≫ₐ aid _ = (bar e).hom ≫ₐ f at d
    rw [Mor.seq_aid] at d
    rw [a, d]
    exact ⟨(bar e).hom_isIso,rfl⟩

theorem check_short {N : Ac} [Abel N] {F : AF T.B N}
    (h : ∀ {X Y Z} {f : Mor X Y} {g : Mor Y Z},
      ShortExactA ((read u.closed).map f) ((read u.closed).map g) →
        ShortExactA (F.map (u.b.map f)) (F.map (u.b.map g)))
    {X Y Z} {f : Mor X Y} {g : Mor Y Z}
    (he : ShortExactA (T.obj.map f) (T.obj.map g)) : ShortExactA (F.map f) (F.map g) := by
  obtain ⟨A,⟨b⟩⟩ := u.exists_bridge Y
  obtain ⟨C,E,c,e,v,w,hv,hw,k⟩ := Bridge.lift_short (K := X) (Q := Z) b he
  have p := h (f := UISeq.mor c.source b.source v) (g := UISeq.mor b.source e.source w)
    ((ShortExactA.pi_iff ..).mpr k)
  exact p.of_iso (F.iso (bar c)) (F.iso (bar b)) (F.iso (bar e))
    (by simp only [AF.iso_hom, ← F.map_seq]; exact congrArg F.map (comm c b hv))
    (by simp only [AF.iso_hom, ← F.map_seq]; exact congrArg F.map (comm b e hw))

theorem pass_short {X Y Z} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA ((read u.closed).map f) ((read u.closed).map g)) :
    ShortExactA (T.obj.map (u.b.map f)) (T.obj.map (u.b.map g)) := by
  have a := Bridge.mor_short (b := u.bridge (UISeq.ui X)) (d := u.bridge (UISeq.ui Y))
    (e := u.bridge (UISeq.ui Z)) (Eventually.of_forall ((ShortExactA.pi_iff ..).mp h))
  change ShortExactA (aid _ ≫ₐ T.obj.map (u.b.map f) ≫ₐ aid _)
    (aid _ ≫ₐ T.obj.map (u.b.map g) ≫ₐ aid _) at a
  simpa only [Mor.aid_seq, Mor.seq_aid] using a

theorem tilt_lim (X : UISeq u.closed) (x : ℝ) :
    Tendsto (fun i => Bundle.tiltSup (X.1 i) [] x) U.f
      (𝓝 (Bundle.tiltSup (u.b X) [] x)) :=
  (u.bridge (UISeq.ui X)).tendsto_tiltSup_nil tendsto_const_nhds

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay
