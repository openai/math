module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Water
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Minted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.SlantSeq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.One
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BacklotAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Basin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.K.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Feeds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Negative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Notes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Sheets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Waterline
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Double
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Bubble

/-!
# From the slant construction to Backlot

Here we use a Garden and any feed on the modular base,
first going to cubical K on the total space, then descending
one elliptic factor at a time.
The theorem `reaches` puts the resulting slant extension in
`backlot`, using projection and finite transfer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate
namespace Waterline

/-! ## Transfer through split testers -/
section
open AlgebraicGeometry
open scoped Common.Analytic
variable {X Y Z : QP ℚ} {E : EC ℚ}
variable {f : X ⟶ E.qp}

private theorem see_test (o : Z ⟶ E.sap.obj) (m : ℕ) (hm : 2 ≤ m)
    (detect : ∀ {x : E.sap.obj.BQ}, E.sap.obj.BQ.Deg 1 x → o.BQ x = 0 → x = 0) :
    Function.Injective
      (Cord.Hom.push (X := Cord.unit meshQ) ((see_hom o).twist m)) :=
  see_inj o m
    ((Z.cordOne_negative m hm).push_injective _ (see₁_injective _ detect))

/-- Choose a fiber product with finite flat map to the punctured curve. -/
structure Crossing (f : X ⟶ E.qp) where
  obj : QP ℚ
  i : obj ⟶ X
  p : obj ⟶ E.sap.obj
  square : QP.PB i p f E.sap.ι
  [finite : IsFinite p.hom.scheme.left]
  [flat : Flat p.hom.scheme.left]

attribute [instance] Crossing.finite Crossing.flat

def Crossing.transfer (C : Crossing f) {d : ℤ} :
    VB.K X d →ₗ[ℚ] VB.K E.sap.obj d :=
  VB.K.transfer C.p ∘ₗ VB.K.pull C.i

theorem crossing_exists (h : Feed 0 f) [IsAffine X.space.scheme.left] (dim : X.Dim 1) :
    Nonempty (Crossing f) := by
  obtain ⟨Y,i,p,sq⟩ : ∃ (Y : QP ℚ) (i : Y ⟶ X) (p : Y ⟶ E.sap.obj),
      QP.PB i p f E.sap.ι :=
    ⟨_,_,_,QP.fiberSquare (QP.fiberSmooth' _ _ inferInstance)⟩
  obtain ⟨_,_⟩ := E.sap_feeds dim h sq
  exact ⟨⟨Y,i,p,sq⟩⟩

theorem gate (h : Feed 0 f) (C : Crossing f)
    (low : X.BQ.LE 1) (n : ℕ) (hn : 0 < n) (x) :
    stream h n x = basin E n (C.transfer x) := by
  have : ConnectedSpace (E.qp.space.pt archQ) := E.connected_pt archQ
  obtain ⟨Z,o,_,_,s,test,read⟩ :=
    h.exists_testSheets C.square inferInstance (sap_miss E) C.finite inferInstance
  exact stream_gate h low n o (see_test o (n+1) (by omega) test.detects) C.i s read
    (VB.K.pull_transfer C.p test _)
end

open Esis Garden
open scoped Common.Analytic

variable {D t : ℕ} [Tall D]
  {E : EC ℚ} {f : vine D 0 ⟶ E.qp}
  (h : ((vine D 0).scene here).Feeds (E.qp.scene here) 0 (0 : E.pt here) (f.pt here))
  (l : Lantern (vine D t))

/-! ## Garden stages -/

theorem vine_low (D t : ℕ) [Tall D] : (vine D t).BQ.LE (2*t+1) :=
  fun n hn _ hx => (book D t here).betti_zero (by omega) hx

include h in
theorem vine_crossing : Nonempty (Crossing f) := by
  have := Aff.scheme (vine D 0).space
  exact crossing_exists h (dim_vine D 0)

open Sing

private theorem classic_pole [CompactSpace ((QP.ps ℚ Bool).space.pt here)] :
    ((QP.ps ℚ Bool).scene here).orientation.classic ℚ pole = 1 := by
  exact Fabric.classic_ch

private theorem discharge (t : ℕ) {b : (vine D t).B here ℚ}
    (hb : ((vine D t).B here ℚ).Deg (2*t+1) b) :
    (h.pre_foot (t+1)).pour ℚ
      (bCup _ ℚ ((line D t).B here ℚ pole) ((pr D t).B here ℚ b)) =
      (2:ℚ) • (h.pre_foot t).pour ℚ b := by
  have := QP.ps_proj ℚ Bool
  have d : ((QP.ps ℚ Bool).B here ℚ).Deg 2 pole := pole_deg
  rw [bCup_comm (((line D t).B here ℚ).deg₀ d)
      (((pr D t).B here ℚ).deg₀ hb), tw_even _ (by simp), h.pour_pr_line t d b,
      classic_pole]
  norm_num

/-- Repeated Drop through the tower. -/
def Descends {d : ℤ} : {t : ℕ} → VB.K (vine D t) d → VB.K (vine D 0) d → Prop
  | 0, z, x => z=x
  | t+1, z, x => ∃ y, Drop (pr D t) (line D t) (mirror D t) z y ∧ Descends y x

theorem descends_exists {d : ℤ} (z : VB.K (vine D t) d) : ∃ x, Descends z x := by
  induction t with
  | zero => exact ⟨z, by rw [Descends]⟩
  | succ t ih =>
    obtain ⟨y,k⟩ := drop_exists (patch D t) z
    obtain ⟨x,j⟩ := ih y
    exact ⟨x,by rw [Descends]; exact ⟨y,k,j⟩⟩

theorem stages (n : ℕ) {z : VB.K (vine D t) (charge n)} {x}
    (hx : Descends z x) :
    stream (h.pre_foot t) n z = stream h n x := by
  induction t with
  | zero =>
    rw [Descends] at hx
    subst x
    suffices ∀ g : vine D 0 ⟶ E.qp, g = f →
        ∀ k : Feed 0 g, stream k n z = stream h n z from
      this _ (by rw [foot_zero_id,Category.id_comp]) _
    rintro _ rfl _
    rfl
  | succ t ih =>
    rw [Descends] at hx
    obtain ⟨y,d,e⟩ := hx
    exact (stream_step _ (h.pre_foot t) n (vine_low ..) (vine_low ..)
      (fun y => h.pour_mirror t y) (fun _ b => discharge h t b) d).trans (ih e)

/-! ## Slant -/

abbrev LiftK (D t : ℕ) [Tall D] := VB.K (vine D t) ((t+1:ℕ):ℤ)

def cross (α β : LiftK D t) :
    VB.K (vine D t ×ᶜ vine D t) (charge (t+1)) :=
  ((l.mass : ℚ)^2)⁻¹ • VB.K.mul (by unfold charge; omega)
    (VB.K.pull (ProdCat.fst _ _) α) (VB.K.pull (ProdCat.snd _ _) β)

def cup (α β : LiftK D t) :
    VB.K (vine D t) (charge (t+1)) :=
  ∑ i, l.amount i • VB.K.pull (l.fork i) (cross l α β)

lemma value_cross (α β : LiftK D t) :
    valueB (cross l α β) = l.spark (valueB α) (valueB β) := by
  rw [cross,map_smul,valueB_mul,valueB_pull,valueB_pull]
  rfl

variable {x y : (vine D t).B here ℚ} {α β : LiftK D t}
variable {ξ : Hold (E.qp.cordOne.twist (mass (t+1)))}

theorem stream_cup
    (hx : ((vine D t).B here ℚ).Deg ((t+1:ℕ):ℤ) x)
    (hy : ((vine D t).B here ℚ).Deg ((t+1:ℕ):ℤ) y)
    (a : valueB α = x) (b : valueB β = y)
    (hc : l.Casts (V := E.qp.cordOne.twist (mass (t+1))) (charge (t+1))
      ((h.pre_foot t).pourOne ℚ) x y ξ) :
    stream (h.pre_foot t) (t+1) (cup l α β) = ξ := by
  have sw : charge (t+1) = stage (mass (t+1)) t := by
    rw [stage_eq]; unfold mass charge; omega
  rw [sw] at hc
  obtain ⟨dark,k,_,rfl⟩ := hc
  have hd : l.slant.BQ = 0 := by ext z; exact dark z
  refine slant _ hd _ _ l.slant_eq_sum (cross l α β) (l.spark x y) ?_ k
    (flow (h.pre_foot t) (mass (t+1))) ?_
  · rw [←sw, show 2*charge (t+1)-charge (t+1) = ((t+1:ℕ):ℤ)+(t+1:ℕ) by unfold charge; omega]
    exact l.deg_spark hx hy
  · subst x y
    exact value_cross l α β

theorem trace (C : Crossing f)
    (hx : ((vine D t).B here ℚ).Deg ((t+1:ℕ):ℤ) x)
    (hy : ((vine D t).B here ℚ).Deg ((t+1:ℕ):ℤ) y)
    (a : valueB α = x) (b : valueB β = y)
    {z} (hz : Descends (cup l α β) z)
    (hc : l.Casts (V := E.qp.cordOne.twist (mass (t+1))) (charge (t+1))
      ((h.pre_foot t).pourOne ℚ) x y ξ) :
    basin E (t+1) (C.transfer z) = ξ := by
  rw [← gate h C (vine_low ..) (t+1) (by omega), ← stages h _ hz]
  exact stream_cup h l hx hy a b hc

theorem trace_sum {ι : Type*} [Fintype ι]
    {f : ι → (vine D 0 ⟶ E.qp)}
    (h : ∀ i, ((vine D 0).scene here).Feeds (E.qp.scene here) 0 (0 : E.pt here) ((f i).pt here))
    (C : (i : ι) → Crossing (f i)) (w : ι → ℚ)
    (hx : ((vine D t).B here ℚ).Deg ((t+1:ℕ):ℤ) x)
    (hy : ((vine D t).B here ℚ).Deg ((t+1:ℕ):ℤ) y)
    (a : valueB α = x) (b : valueB β = y)
    {z} (hz : Descends (cup l α β) z)
    (hc : l.Casts (V := E.qp.cordOne.twist (mass (t+1))) (charge (t+1))
      (∑ i, w i • ((h i).pre_foot t).pourOne ℚ) x y ξ) :
    basin E (t+1) (∑ i, w i • (C i).transfer z) = ξ := by
  have pours (i) :
      ((vine D t).cordQ.twist (charge (t+1))).HomQ (E.qp.cordOne.twist (mass (t+1)))
        (((h i).pre_foot t).pourOne ℚ) := by
    have sw : charge (t+1) = stage (mass (t+1)) t := by
      rw [stage_eq]; unfold mass charge; omega
    rw [sw]
    exact flow _ _
  obtain ⟨_,hk,rfl⟩ := hc.decompose pours (c := w) rfl
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul, trace (h i) l (C i) hx hy a b hz (hk i)]

/-! ## The resulting Backlot inclusion -/

theorem reaches
    (hx : (family D t).Minted x) (hy : (family D t).Minted y)
    (hc : l.Casts (V := E.qp.cordOne.twist (t+2:ℕ)) (2*(t+1):ℕ)
      ((h.pre_foot t).pourOne ℚ) x y ξ) :
    ξ ∈ backlot E (t+2) := by
  obtain ⟨_,a⟩ := lifts hx
  obtain ⟨_,b⟩ := lifts hy
  rename_i α β
  obtain ⟨_,hz⟩ := descends_exists (cup l α β)
  obtain ⟨C⟩ := vine_crossing h
  rw [←trace h l C hx.deg hy.deg a b hz hc,backlot_eq]
  exact mem_backyard_succ.mpr ⟨_,basin_read _⟩

end Waterline


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
