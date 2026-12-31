module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.BundleRowSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.LMS.Completion.CompletionExtend
public import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# Map on local LMS
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S T : Arith} (m : Map R S) {v : R.Place} {w : S.Place}
  (h : m.place v = w)

def rawLoc : v.raw.Embedding (w.raw.pull m.bundleR) where
  toFun x := Weight.mk (m.lat h (Weight.val x))
  dist_map {A} x y := by
    rcases Place.Lat.bijective_inRaw.2 x with ⟨x,rfl⟩
    rcases Place.Lat.bijective_inRaw.2 y with ⟨y,rfl⟩
    refine (Place.Lat.dist_inRaw (A := m.bundleR.row A) (m.lat h x) (m.lat h y)).trans ?_
    erw [Place.Lat.dist_inRaw, dist_lat, RowFun.row_dim]
  map_zero A := Weight.ext (m.lat_zero h (A := A.bdl))
  map_act {_ B} e x := Weight.ext (m.lat_via h (Weight.val x) (B := B.bdl) (R.obj.iso e.toIsoA))
  map_shift x t := Weight.ext (m.lat_shift h (Weight.val x) t)
  map_sum _ x y := Weight.ext (m.lat_bip h (Weight.val x) (Weight.val y))
  map_mul x y := Weight.ext (m.lat_tensor h (Weight.val x) (Weight.val y))

variable [LMS.CompletionTheory.{0}]

/-- Embedding of local systems induced by extension at a place. -/
def loc : v.system.Embedding (w.system.pull m.bundleR) :=
  v.completion.extend ((m.rawLoc h).trans (w.rawEmb.pull m.bundleR))

variable {A : Row R.B}

theorem loc_pt (x : v.Lat A.bdl) :
    m.loc h x.pt = Place.Lat.pt (A := m.bundleR.row A) (m.lat h x) :=
  v.completion.extend_emb ((m.rawLoc h).trans (w.rawEmb.pull m.bundleR)) x.inRaw

theorem id_loc (x : v.system A) :
    v.system.act (idBundleRow A) ((id R).loc (id_place v) x) = x := by
  refine (v.denseRange_pt A).induction_on (p := fun x =>
    v.system.act (idBundleRow A) ((id R).loc (id_place v) x) = x) x
    (isClosed_eq ((v.system.continuous_act _).comp (((id R).loc (id_place v)).continuous A))
      continuous_id) ?_
  intro x
  rw [loc_pt, Place.Lat.act_pt]
  exact congrArg Place.Lat.pt (id_lat x)

theorem seq_loc {z : T.Place} (n : Map S T) (k : n.place w = z)
    (hk : (m.seq n).place v = z) (x : v.system A) :
    z.system.act (m.seqBundleRow n A) ((m.seq n).loc hk x) =
      n.loc k (A := m.bundleR.row A) (m.loc h x) := by
  refine (v.denseRange_pt A).induction_on (p := fun x =>
    z.system.act (m.seqBundleRow n A) ((m.seq n).loc hk x) =
      n.loc k (A := m.bundleR.row A) (m.loc h x)) x
    (isClosed_eq ((z.system.continuous_act _).comp (((m.seq n).loc hk).continuous A))
      (((n.loc k).continuous (m.bundleR.row A)).comp ((m.loc h).continuous A))) ?_
  intro x
  rw [loc_pt, Place.Lat.act_pt, loc_pt, loc_pt]
  exact congrArg Place.Lat.pt (m.seq_lat h x n k hk)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
