module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.SpanScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Catalog.Spans
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Glass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.GateBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz.QuizTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-!
Transport spanning places across a bridge.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Arith
variable [LMS.CompletionTheory.{0}]
  {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {v : ∀ i, (R i).Place} {w : S.Place} (br : PlaceBridge p v w)
  {A : ∀ i, Row (R i).B} {B : Row S.B}
  (q : Bridge p (fun i => (A i).bdl) B.bdl)

private theorem mover [GoodModelAPI] (J : Type) [Finite J] [Nonempty J] :
    Quiz.Transport U.f 1 (br.glass.Rel (fun i => (A i).reps J) (B.reps J) (q.reps J)) where
  pos := zero_lt_one
  zero := .zero
  shifts h t := by rw [one_mul]; exact h.shift t
  joins h k := h.sup k
  gates h g := h.act (fun i => (A i).gate g) (B.gate g) (q.mor_gate g)
  ranks h := by simp only [one_mul]; exact h.tendsto_rk
  dists h k := by simp only [one_mul]; exact h.tendsto_dist k
  double h := by simp only [one_mul]; exact (h.mul h).tendsto_dist .zero

variable [∀ i, (R i).Complete]

private theorem lift (x : ∀ i, (v i).system (A i)) (t)
    (lo : ∀ i, shift 0 (-t) ≤ x i) (hi : ∀ i, x i ≤ shift 0 t) :
    ∃ y, br.glass.Rel A B q x y := by
  choose z hz using fun i => (Place.exists_pt_iff (x i)).mpr ⟨t,lo i,hi i⟩
  have l (i) : (v i).scalarLat (A i).bdl (-t) ≤ z i :=
    Place.Lat.pt_le.mp (by rw [Place.Lat.pt_scalarLat, hz]; exact lo i)
  have u (i) : z i ≤ (v i).scalarLat (A i).bdl t :=
    Place.Lat.pt_le.mp (by rw [Place.Lat.pt_scalarLat, hz]; exact hi i)
  obtain ⟨w,h⟩ := br.exists_latPair q z (.of_forall l) (.of_forall u)
  have hb : br.BoundPair q z w := ⟨h,-t,t,fun i => ⟨l i,u i⟩⟩
  rw [← funext hz]
  exact ⟨_, hb.glass_rel⟩

variable [GoodModelAPI]

include br q in
theorem Parcel.pass (m : Parcel) {t} (h : ∀ i, m.Won (v i).system (A i) t) :
    m.Won w.system B t := by
  choose x hx using h
  choose y hy using fun k =>
    lift br (q.reps m.I) (fun i => x i k) _
      (fun i => (hx i).lower k) (fun i => (hx i).upper k)
  have r := (mover br q m.I).wins hy hx
  rw [one_mul] at r
  exact ⟨y,r⟩

include br in
theorem Catalog.pass_spans (c : Catalog) (h : ∀ i, c.Spans (v i)) : c.Spans w := by
  intro k t ht
  choose A ha hr hw using fun i => h i k t ht
  have u : UI U (fun i => (A i).bdl) :=
    UI.of_neutral ⟨1,.of_forall fun i => (hr i).le⟩ (.of_forall ha)
  have d : (p.lim u).rank = 1 :=
    tendsto_nhds_unique (p.bridge u).tendsto_rank
      (tendsto_const_nhds.congr fun i => (hr i).symm)
  have hd : 0 < (p.lim u).rank := by rw [d]; exact zero_lt_one
  let B : Row S.B := ⟨(p.lim u).inB,1,hd⟩
  exact ⟨B,(p.bridge u).neutral (.of_forall ha),d,
    Parcel.pass br (B := B) (p.bridge u) _ hw⟩

theorem Catalog.pass_open [PlaceBridgeAPI] (p : Passage U R S)
    (c : Catalog) (h : ∀ i, c.Open (R i)) : c.Open S := by
  choose v hv hw using fun i => (h i).unit
  obtain ⟨w,⟨br⟩⟩ := PlaceBridgeAPI.paired p v zero_lt_one
    (tendsto_const_nhds.congr (fun i => (hw i).symm))
  exact ⟨_, c.pass_spans br hv⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
