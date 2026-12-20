module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Raw
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Appending
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Project
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Reserve
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Entrance
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support

/-!
# Exposure

Use the probe-coordinate cross induced by the substitution.
Lane widths are given by original slope colors, pulled through
the substitution. We realize raw negatives on every requested Lab
and reserve.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Law

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {A B : HMat ℕ} {i j : G.Tree W}
  {F : Face} {n : ℕ}

namespace Lab
variable (L : Lab W G)

-- Same check as Cult.Region; repeated to keep imports lighter.
include L in
private lemma valid_slope (x : G.carrier.idx) :
    W.k.Valid G.coords.axes true (G.root.border.slope G.root.axes (G.carrier.lane x)) := by
  have hb := L.ok.root.border
  have hl := (L.ok.carrier.lane x).toSupport
  have hi : W.k.Valid G.root.axes true (.diagId G.root.axes) := .diagId
  refine hb.D.sub (hb.C.pull ⟨⟨QMat.colLE_diagId.mp (hl.face.kcost.tinv_colLE _),
    QMat.rowLE_diagId.mp (hl.face.kcost.tinv_rowLE _)⟩,
    HMat.Graded.tinv hi.width hl.face.kvalid.width (hl.offset.add hb.A).width⟩)

variable {R : ProbeCoords (jointDims n)} (p : Photo (G.orchard W) n)

private lemma project (hz : L.Z = G.coords.frame R p.Z.mat) (fit : R.Fits W.k)
    {c x} (t : Tangent W.k L.r F c x) :
    let z := p.Z.probe (Realize.sample R c x)
    G.coords.col z.idx z.vec = L.Z * x := by
  change G.coords.col c ((p.Z.mat c).mulVec (R.read c x)) = _
  rw [hz, ← G.coords.frame_mul_col R, col_vec_sample fit t.pin.graded,
    ← QMat.mul_assoc, (G.coords.frame_cols R _).mul_diagId]

private lemma lift_color (hz : L.Z = G.coords.frame R p.Z.mat) (x : p.lane.α) :
    R.lift (p.color x) =
      (G.root.border.slope G.root.axes (G.carrier.lane x)).pull L.Z := by
  rw [hz, Photo.color, G.g_eq, ← G.coords.pull_lift, Border.slopeForm,
    L.ok.coords.lift_drop (L.valid_slope x)]

private def plane (W : World T C) (l : Lane C) : Patch W :=
  Patch.term W l.single (l.full W)

private lemma plane_wt (l : Lane C) :
    (plane W l).wt (.single (L.loc i F A)) = ((L.lane i l).X F A).rk := by
  rw [plane, Patch.wt_term]
  rfl

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

private lemma lane_stage {l : Lane C} (h : l.Valid W i.axes) (hop : i ≤ j)
    (f : L.shape.IsFace F) (w : L.shape.Valid true A) :
    j.border.μ * ((L.lane j l).X F A).rk = i.border.μ * ((L.lane i l).X F A).rk := by
  have u : (plane W l).Valid i.axes := Patch.term_valid (Term.full h.single)
  have k := L.stab hop u f w.coord
  rw [plane_wt,plane_wt,scale,scale,div_mul_eq_mul_div,div_mul_eq_mul_div] at k
  exact (div_left_inj' (L.fac_pos f).ne').mp k

private lemma lane_rank (hz : L.Z = G.coords.frame R p.Z.mat)
    (x : p.lane.α) (f : L.shape.IsFace F) (w : L.shape.Valid true A) (i : G.Tree W) :
    i.border.μ * ((L.lane i (G.carrier.lane x)).X F A).rk =
      p.lane.w x * L.shape.cap F (A + R.lift (p.color x)) := by
  have h := L.ok.carrier.lane x
  rw [L.lift_color p hz, L.lane_stage (i := G.first W) h (G.first_le W i) f w,
    lane,Grid.shift_X,L.center_add,Lane.grid_X]
  have eq := Appending.append_lane h L.ok.root.border (L.disj (G.first W)) L.cross
    (L.at_face f w.coord)
  refine (congrArg (_ * ·) eq).trans ?_
  rw [← mul_assoc]
  rfl

variable [Variation] {d : Sat.Dial W.k}

private lemma raw (hz : L.Z = G.coords.frame R p.Z.mat) (fit : R.Fits W.k)
    (hd : Transverse d) :
    let i : G.Tree W := p.stage
    Raw p i.border.μ R d L.r
      (fun x => L.lane i (G.carrier.lane x))
      (fun a b => L.canvas i (frame a b)) := by
  intro i
  refine ⟨fun x => L.lane_regular ((L.grove i).lane x),
    fun x => L.lane_cuts ((L.grove i).lane x),
    fun x _ _ f w => L.lane_rank p hz x f w i,
    fun h => L.ready hd h, fun h => L.left h,
    ?_,?_,?_⟩
  · obtain ⟨f,hf⟩ := L.total i
    exact ⟨f,G.carrier.shape,hf⟩
  · intro a b h F A f w
    have q := frame_valid (i := i) h
    rw [L.rk q f.node w,L.point f w.coord q]
    exact mul_comm ..
  · intro a b h F c x A t w
    exact L.curve_call hd h t w (L.project p hz fit t)

set_option maxHeartbeats 800000 in
private lemma expose (hz : L.Z = G.coords.frame R p.Z.mat) (fit : R.Fits W.k)
    {pad} (r : L.Room pad) :
    ∃ μ, ∃ d : Sat.Dial W.k, ∃ X Y, Negative W.toPadGrid p μ R d L.r pad X Y := by
  let i : G.Tree W := p.stage
  obtain ⟨d,hd⟩ := dial_exists W.k
  refine ⟨i.border.μ,d,fun x => L.reserveLane i (G.carrier.lane x),
    fun a b => L.reserveCanvas i (frame a b),
    L.positive i, ?_, fun h => r.split (frame_valid h)⟩
  intro a h
  simp only [r.lane h, r.canvas h]
  exact (r.wide h).raw p hz fit hd

end Lab

public theorem exposure [HMat.RegionTheory] [Variation] [Appending] :
    Exposure where
  get {T} _ {C} _ _ _ _ _ _ _ _ _ {W} _ {v G} ok room := by
    refine ⟨calls ok room,?_⟩
    intro s pad disj f g n R fit axes p
    let L : Lab W G := ⟨ok,s,G.coords.frame R p.Z.mat,f,
      (ok.coords.cross fit _).mono le_rfl axes⟩
    exact L.expose p rfl fit ⟨g,disj⟩

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
