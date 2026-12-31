module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FrameMove
public import OAI.NumberTheory.Langlands.MatIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ShelfLaw
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.ULPlan.Map

/-! # Live matrix families and switch manufacture -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands.ArithmeticIntersections Filter _root_.Topology
open scoped NumberTheory.Langlands.Ac

open Measurements
open scoped NNRat

variable {I : Type} {c : Clock I}

/-- A matrix live where requested. -/
structure Relay (X Y : PureWire c) (ok : I → Prop) where
  ae : ∀ᶠ i in c.U.f, ok i
  energy i : ok i → X.energy i = Y.energy i
  m : X.Mat Y
  n : Y.Mat X
  mn i : ok i → m.seq n i = X.idMat i
  nm i : ok i → n.seq m i = Y.idMat i

namespace Relay

open NumberTheory.Langlands

variable {X Y : PureWire c} {ok : I → Prop} (r : Relay X Y ok)

def live {M : X.Mat X} (h : LAND.Live M) : Relay X X (fun _ => True) where
  ae := .of_forall fun _ => trivial
  energy _ _ := rfl
  m := M
  n := h.choose
  mn i _ := congrFun h.choose_spec.1 i
  nm i _ := congrFun h.choose_spec.2 i

def mat {i : I} (hi : ok i) : MatIso (X.idx i) (Y.idx i) := by
  classical
  letI := Fintype.ofFinite (X.idx i)
  letI := Fintype.ofFinite (Y.idx i)
  exact .ofInverse (r.m i) (r.n i) ((r.nm i hi).trans moveMatrix_id)
    ((r.mn i hi).trans moveMatrix_id)

open scoped Classical in
def perm (ae : ∀ᶠ i in c.U.f, ok i) (en : ∀ i, ok i → X.energy i = Y.energy i)
    (e : ∀ i, ok i → X.idx i ≃ Y.idx i) : Relay X Y ok where
  ae := ae
  energy := en
  m i := if h : ok i then moveMatrix (e i h) else 0
  n i := if h : ok i then moveMatrix (e i h).symm else 0
  mn i hi := by
    let := Fintype.ofFinite (Y.idx i)
    simp [PureWire.Mat.seq, hi, ← moveMatrix_comp, PureWire.idMat]
  nm i hi := by
    let := Fintype.ofFinite (X.idx i)
    simp [PureWire.Mat.seq, hi, ← moveMatrix_comp, PureWire.idMat]

lemma perm_m {ae en} (e : ∀ i, ok i → X.idx i ≃ Y.idx i) {i} (hi : ok i) :
    (perm ae en e).m i = moveMatrix (e i hi) :=
  dite_eq_left hi

variable {C : Ac.{0}} [Tensor C] [QLinear C] (K : Ribbon C)

def shelfIso {i} (hi : ok i) : IsoA (shelf K X i).obj (shelf K Y i).obj where
  hom := shelfMap K X Y i (r.m i)
  inv := shelfMap K Y X i (r.n i)
  hom_inv := by rw [← shelfMap_seq _ _ (r.energy i hi), r.mn i hi, shelfMap_id]
  inv_hom := by rw [← shelfMap_seq _ _ (r.energy i hi).symm, r.nm i hi, shelfMap_id]

variable [Abel C] [Measured C] [TensorMeasured C] [Serre.Available.{0}]
    (hK : Tempered K)
local notation "Ω" => bean c K hK
local notation "F" => Frame.obs c K hK
local notation "q" => Spool.q c.U C
local notation "W" => watchPlan c C

def frameIso : (F).Iso X Y where
  hom := (F).map _ _ r.m
  inv := (F).map _ _ r.n
  hom_inv := by
    dsimp only [Frame.obs]
    rw [← (W).map_seq, ← (W).map_aid]
    exact (W).map_congr_ae _ _ (r.ae.mono fun _ hi => (r.shelfIso K hi).hom_inv)
  inv_hom := by
    dsimp only [Frame.obs]
    rw [← (W).map_seq, ← (W).map_aid]
    exact (W).map_congr_ae _ _ (r.ae.mono fun _ hi => (r.shelfIso K hi).inv_hom)
  has_hom := Frame.has_map (r.ae.mono fun i hi => r.energy i hi) _
  has_inv := Frame.has_map (r.ae.mono fun i hi => (r.energy i hi).symm) _

variable [LMS.RevalueAPI.{0}] {J : Type} {V : UFrame J}
    {R : Arith} [R.Full] {v : R.Place} {e : v.Eval} (s : Loom c.U V C e) {t t' : ℚ≥0}

def switch (a b : Bean c.U C)
    (f : ∀ i, Mor (Spool.eval c.U C i a.X) (Spool.eval c.U C i b.X))
    (hf : ∀ᶠ i in c.U.f, (f i).IsIso) :
    Switch s a b where
  f := (W).seqMor _ _ f
  iso := (s.refines.eventually hf).mono fun _ hi => s.demo.map_isIso hi

section

variable (g : Relay (c.binary t) (c.binary t) ok)

def wheel : Switch s (Ω t) (Ω t) :=
  switch s _ _ (fun i => shelfMap K _ _ i (g.m i)) (g.ae.mono fun _ hi =>
    (g.shelfIso K hi).hom_isIso)

lemma wheel_q : (q).map (wheel K hK s g).f = (g.frameIso K hK).hom := rfl

lemma wheel_eval {i} (hi : ok i) :
    (Spool.eval c.U C i).map (wheel K hK s g).f = (g.shelfIso K hi).hom := rfl

end

variable (g : Relay ((c.binary t).tensor (c.binary t')) (c.binary (t+t')) ok)

def combineIso {i} (hi : ok i) :=
  (shelfMul K (c.binary t) (c.binary t') i).trans (g.shelfIso K hi)

def join : Switch s (Ω t * Ω t') (Ω (t+t')) :=
  switch s _ _ (fun i =>
      (shelfMul K (c.binary t) (c.binary t') i).hom ≫ₐ shelfMap K _ _ i (g.m i))
    (g.ae.mono fun _ hi => (g.combineIso K hi).hom_isIso)

lemma join_q : (q).map (g.join K hK s).f = (((F).mul (c.binary t) (c.binary t')).trans
    (g.frameIso K hK).toIsoA).hom :=
  (W).map_seq ((F) (c.binary t) ⊗ₒ (F) (c.binary t')) ((F) _) ((F) (c.binary (t+t')))
    (fun i => (shelfMul K (c.binary t) (c.binary t') i).hom)
    (fun i => shelfMap K _ _ i (g.m i))

lemma join_eval {i} (hi : ok i) :
    (Spool.eval c.U C i).map (g.join K hK s).f = (g.combineIso K hi).hom := rfl

end Relay
end OAI.ArithmeticGeometry.Langlands.LAND.Local
