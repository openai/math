module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Pair
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Safe
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Tests
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.TicketAPI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem

/-!
# From a frame to a pair
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Frames FrameBridge

structure Hand (C : Sheet) [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]
    (_β : Beta) where
  a : StageA C
  m : Mixed a
  W : Col a.r 2
  c : Bool → FChain a.W.Lat

namespace Hand

/-- h parameters on a J-null plane, d parameters on a positive plane. -/
def arg (i : Bool) (x : Axis) : Param 2 := (x, cond i 0 x)

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

def dense {A : StageA C} (m : Mixed A) : Set (Col A.r 2) :=
  {w | ∀ k i, ∃ q : ℚ, (q : ℝ) = m.p.vector (w.1 k,0) i}

variable {β : Beta} (H : Hand C β)

abbrev F := H.m.frame β

def desk : Desk C where
  W := H.a.W
  σ := H.a.Coord
  J := H.a.Coord ⊕ Unit
  I := H.a.Coord
  Λ := H.a.Λ
  r := H.a.raw
  grid := H.a.grid
  sel := H.a.coords
  spare := .inr ()

def z (i : Bool) : Axis →ₗ[ℝ] Twin H.a.r where
  toFun x := eval H.W (arg i x)
  map_add' x y := by cases i <;> simp [eval,arg,add_smul,Finset.sum_add_distrib]
  map_smul' r x := by cases i <;> simp [eval,arg,smul_smul]

def p (k : Bool) : Ticket H.desk where
  atlas := H.m.p.atlas
  X := H.a.T.comp (H.z false)
  Y := H.m.p.vector.comp (H.z true)
  c := H.c k

def b : Pair C where
  D := H.desk
  p := H.p
  v i x := H.F.centeredEnergy (H.c true) i (H.z i x)

lemma snd (x) : (H.z true x).2 = 0 := by simp [z,eval,arg]

lemma lane (x) : H.F.lane.c (H.z true x) = 0 := by
  change H.a.lane.c (H.z true x) = 0
  ext
  simp [LaneData.c, LaneData.mean, LaneData.raw, PermCharge.slope, snd]

lemma cgram (z x) : H.F.cgram z (H.z true x) = 0 := by
  simp [Data.cgram, lane, LaneData.dot]

lemma e (k x y) : (H.p k).e x y =
    H.F.e (H.F.test false (H.z false x)) (H.F.test false (H.z false y)) :=
  (H.m.e_ll ..).symm

lemma primary (k x) : (H.p k).h x =
    (H.a.raw.primary β).test (H.a.hTest β (H.z false x)) :=
  (H.p k).h_eq β _

lemma dense_dense {A : StageA C} {m : Mixed A} (h : m.Valid) : Dense (dense m) :=
  ((dense_pi (Set.univ : Set (Fin 2)) (fun _ _ => h.hits.rational)).prod
    (dense_univ (X := Fin 2 → Half A.r))).mono fun _ h' i => h'.1 i (Set.mem_univ _)

variable [C.Rectangle]

structure Valid (G : Guard C) : Prop where
  desk : H.desk.Valid β G
  mixed : H.m.Valid
  joint : H.m.JointGood β
  dense : H.W ∈ dense H.m
  active : H.F.Graded (H.c true)
  safe : Harbor H.F (H.c false)

namespace Valid
variable {G : Guard C} {H} (h : H.Valid G)
include h

lemma reg (k) : H.F.d.ChainReg (H.c k) := by
  cases k
  · exact h.safe.reg
  · exact h.active.reg

lemma valid (k) : (H.p k).Valid where
  strict := by
    cases k
    · exact h.safe.strict
    · exact h.active.strict
  h x := by
    rw [primary]
    have r := ((H.a.raw.joint_chainReg ..).mp (h.reg k)).1
    exact ⟨r.lo,r.hi⟩
  d := ((H.a.raw.joint_chainReg ..).mp (h.reg k)).2
  flat y l := (h.mixed.hits.value l (H.z true y)).trans (by simp [PermCharge.slope,snd])
  rational y hy i := by
    change H.a.Coord at i
    choose q hq using fun k => h.dense k i
    choose t hz using hy
    have eq : H.z true y = ∑ k, (y k) • (H.W.1 k, (0 : Half H.a.r)) := by
      simp [z,eval,arg]
    refine ⟨∑ k, t k * q k, ?_⟩
    change H.m.p.vector (H.z true y) i = _
    rw [eq]
    simp only [map_sum,map_smul]
    simp [hz,hq]

variable [SectionBasic] [C.Ab]

lemma top (y) : (H.m.p.test (H.z true y)).dot (H.m.d.deg ⊤) = 0 :=
  (h.valid false).d_top y

lemma right (k y X) :
    (H.F.d.test (H.F.test true (H.z true y))).deg X = ((H.p k).d y).deg X :=
  (H.m.right_deg ..).trans (by rw [h.top, mul_zero, sub_zero]; rfl)

lemma g (k i x a) : (H.p k).lot.g i x a = H.F.g (H.c k) i (H.z i x) a := by
  rw [Data.g, ← Deg.test_means]
  cases i
  · rw [Ticket.g_false, primary, Deg.means_def, Deg.means_def]
    have e (X) : (H.F.d.test (H.F.test false (H.z false x))).deg X =
        ((H.a.raw.primary β).test (H.a.hTest β (H.z false x))).deg X :=
      H.m.left_deg ..
    rw [e,e]; rfl
  · rw [Ticket.g_true, Deg.means_def, Deg.means_def, h.right k, h.right k]; rfl

lemma gram_all (k i j x y) : (H.b.p k).lot.gram i j x y =
    H.F.gram (H.c k) i j (H.z i x) (H.z j y) := by
  change (H.p k).lot.gram i j x y = _
  simp only [Lot.gram, Lot.avg, h.g]
  rfl

lemma gram (k i x y) : H.b.g k i x y = H.F.gram (H.c k) i i (H.z i x) (H.z i y) :=
  h.gram_all ..

end Valid
end Hand
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
