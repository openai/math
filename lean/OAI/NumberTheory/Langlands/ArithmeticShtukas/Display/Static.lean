module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Arm
public import OAI.NumberTheory.Langlands.BrewWire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Order
public import OAI.NumberTheory.Langlands.WireSys.Spec.SpecIso
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Static arm

An arm reading over the static part of a display is fully faithful.
Indeed every reading is bounded from below in distance by some endpoint
reading. This is an application of slot order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
open scoped Ac

variable [Serre.Available.{0}] [Brew]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {d : ℝ}

local notation "Low" => U.brew fun _ => B

variable [Blend] [Wires.ExtensionKit.{0,0}]

omit [Serre.Available] [Brew] [Blend] [Wires.ExtensionKit] in
private theorem distLe {K : Ac} [Tensor K] {P Q Q' : WireSys K}
    (f : P.Spec Q) (g : P.Spec Q') {X} (p q : P.pred X)
    (h : gap (f.sp p) (f.sp q) ≤ gap (g.sp p) (g.sp q)) :
    dist (f.sp p) (f.sp q) ≤ dist (g.sp p) (g.sp q) := by
  rw [dist_eq_rdist, dist_eq_rdist]
  unfold rdist
  refine add_le_add h ?_
  unfold gap at *
  rw [inf_comm, inf_comm (g.sp q), f.rk_sp, g.rk_sp]
  rw [f.rk_sp, g.rk_sp] at h
  linarith only [h]

/-- The static part. -/
def Rig.staticEmb (R : Rig S a U) (hd : 0 < d) :
    ((Low).R.port hd).Emb (R.actor.R.port hd) where
  toHom := (R.static.windowOver hd).toEmb.toHom
  rk_app := (R.static.windowOver hd).rk_app
  app_cyl Y _ p := ((R.static.windowOver hd).app_cyl Y p).trans
    ((R.actor.R.port hd).sys.map_aid _)

variable [B.Central] {P : Pod B D}

theorem Rig.Holds.ep_staticEmb {R : Rig S a U} (h : R.Holds P)
    (hd : 0 < d) (z : a.Ends I) {X} (p : ((Low).R.port hd).sys.pred X) :
    (R.epSpec h hd z).sp (R.staticEmb hd p) = p :=
  h.ep_static_sub z p

namespace Slide.Valid

variable [U.CI] {Lid : Slide S a}

local notation "Lab" => Lid.rig U

private theorem nearer (h : Lid.Valid P)
    (t : (Lab).actor.Test) {K} (s : Shot S a U K) :
    ∃ g : I → D.Spin, (t.sp ((Lab).ep (a.rotate s.z g))).gap ≤
      (t.sp ((Lab).slot s)).gap / s.scale := by
  obtain ⟨g,hg⟩ := h.slot_order (.id U) (fun _ : Unit => t) (fun _ => 1)
    (K := fun _ => K) (fun _ => s.reindex (.id U)) (fun _ => Or.inl zero_le_one)
  refine ⟨g, ?_⟩
  rw [← (h.reindex (.id U)).gap_ep, ← (h.reindex (.id U)).gap_slot]
  simpa using! hg

/-- An arm always separates any two given cuts at least as well as some
endpoint over the same center up to rotation. -/
theorem nearer_ep (h : Lid.Valid P) (hd : 0 < d) (b : Arm S a U)
    {X} (p q : ((Lab).actor.R.port hd).sys.pred X) :
    ∃ g : I → D.Spin,
      let ep := (Lab).epSpec (h.holds U) hd (a.rotate b.z g)
      let read := b.spec (h.holds U) hd
      dist (ep.sp p) (ep.sp q) ≤ dist (read.sp p) (read.sp q) := by
  cases b with
  | ep z =>
    refine ⟨fun _ => 1, ?_⟩
    have e : a.rotate (Arm.ep (S := S) (U := U) z).z (fun _ => 1) = z :=
      funext fun i => Subtype.ext (D.rot_one _)
    rw [e]
    exact le_rfl
  | slot s =>
    let t : (Lab).actor.Test := ⟨d,X,p,q⟩
    obtain ⟨g,hg⟩ := h.nearer t s
    refine ⟨g, distLe _ _ _ _ ?_⟩
    let e := (Lab).ep (a.rotate s.z g)
    have l := ((Low).R.port hd).gap_tag (e.sp p) (e.sp q)
    have r := (Rig.slotPort s hd).gap_tag (((Lab).slot s).sp p) (((Lab).slot s).sp q)
    refine l.le.trans (le_trans ?_ r.symm.le)
    change (t.sp e).gap / d ≤ (t.sp ((Lab).slot s)).gap / (d * s.scale)
    rw [mul_comm, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hg hd.le

theorem read_static_dist (h : Lid.Valid P) (hd : 0 < d) (b : Arm S a U)
    {X} (p q : ((Low).R.port hd).sys.pred X) :
    dist ((b.spec (h.holds U) hd).sp ((Lab).staticEmb hd p))
      ((b.spec (h.holds U) hd).sp ((Lab).staticEmb hd q)) = dist p q := by
  apply le_antisymm
  · exact ((b.spec (h.holds U) hd).dist_sp_le _ _).trans
      (((Lab).staticEmb hd).dist_app p q).le
  obtain ⟨g,hg⟩ := h.nearer_ep hd b ((Lab).staticEmb hd p) ((Lab).staticEmb hd q)
  dsimp only at hg
  rwa [(h.holds U).ep_staticEmb, (h.holds U).ep_staticEmb] at hg

/-- Static read. -/
def readStatic (h : Lid.Valid P) (hd : 0 < d) (b : Arm S a U) :
    ((Low).R.port hd).sys.Emb (b.target hd) :=
  ((b.spec (h.holds U) hd).comp ((Lab).staticEmb hd).spec).isoEmb (h.read_static_dist hd b)

end Slide.Valid
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
