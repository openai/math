module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Scope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSensors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Specialize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Embed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Dimensioned


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec

open _root_.CategoryTheory CategoryTheory Limits
open Probe
open BSDSpec Laurent SAC

variable {C : P4.Context}

/-! ## Sensor fields -/

-- So independent definitions of tensor products agree even on a non-constructor list.
set_option smartUnfolding false

open CategoryTheory Limits MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {K : Type 1} [SmallCategory K] [Abelian K] [MonoidalCategory K]
  [SharedCat.TensorExact K] [SharedCat.Length K]
  [SharedCat.Length.Multiplicative K] [SharedCat.Length.Complete K]
  [SymmetricCategory K]

variable (W : P2.Wire K)
  (v : ∀ p, P2.JetIndex → P2.Score (Subobject (W.obj p))) (j : Jets (wire W))

/-- Criteria on a stock built on the wire. -/
public structure Subordinate : Prop where
  sensor {I : Type} [Finite I] (d : I → Pole)
      (u : Subobject (rectangle (wire W) d)) :
    Sensor j d u → P2.IsSensor (W.onRect v (fun i => poles (d i))) u
  jet (s : Slot) (x : s.P.Point) :
    ∃ y : P2.JetIndex, ∀ {I : Type} [Finite I] (d : I → Pole) (i : I) (t : ℝ),
      cylinder j d (i, .inr ⟨s,x⟩) t = (W.onRect v (fun a => poles (d a)) (i, .inr y)).level t

variable {W v j} (L : C.R.Link W v)
  (hj : Subordinate W v j)

public abbrev phys (I : Finset ℝ) : I ↪ ℝ :=
  (Function.Embedding.subtype _).trans P4.realAxis

private def send (I : Finset ℝ) (d : I → Pole)
    (u : Subobject (rectangle (wire W) d)) : C.R.B.up.Privacy :=
  (L.field (phys I) (fun i => poles (d i)) u).up

private theorem send_top (I : Finset ℝ) (d : I → Pole) :
    send L I d ⊤ = C.R.field (P2.Box.window C.R.ref (phys I) (fun i => poles (d i))) := by
  exact congrArg Stone.Privacy.up (L.top ..)


private theorem send_push (I : Finset ℝ) {d e : I → Pole} (h : d ≤ e)
    (u : Subobject (rectangle (wire W) d))
    (hu : P2.IsSensor (W.onRect v (fun i => poles (d i))) u) :
    send L I e (imageSubobject (u.arrow ≫ transition (wire W) h)) = send L I d u :=
  congrArg Stone.Privacy.up (L.push (phys I) (fun i => poles_mono (h i)) hu)

private theorem window_enlarge {I J : Finset ℝ} (h : I ⊆ J) (e : J → Pole)
    (he : ∀ j : J, j.val ∉ I → e j = C.R.b • H) :
    P2.Box.window C.R.ref (phys I) (fun i => poles (e ⟨i.val, h i.property⟩)) =
      P2.Box.window C.R.ref (phys J) (fun j => poles (e j)) := by
  refine P2.Box.ext fun x => ?_
  by_cases hx : x ∈ Set.range (phys I)
  · obtain ⟨i,rfl⟩ := hx
    rw [P2.Box.window_hit]
    exact (P2.Box.window_hit (r := C.R.ref) (phys J) (fun j => poles (e j)) ⟨i.val, h i.property⟩).symm
  rw [P2.Box.window_miss _ _ hx]
  by_cases h' : x ∈ Set.range (phys J)
  · obtain ⟨j,rfl⟩ := h'
    rw [P2.Box.window_hit, he, map_smul, poles_H]
    exact fun hj => hx ⟨⟨j.val,hj⟩, rfl⟩
  · rw [P2.Box.window_miss _ _ h']

private theorem send_enlarge {I J : Finset ℝ} (h : I ⊆ J) (e : J → Pole)
    (he : ∀ j : J, j.val ∉ I → e j = C.R.b • H) :
    send L I (fun i => e ⟨i.val, h i.property⟩) ⊤ = send L J e ⊤ := by
  rw [send_top, send_top, window_enlarge h e he]

include hj in
private theorem send_enlarge_jet {I J : Finset ℝ} (h : I ⊆ J) (e : J → Pole)
    (he : ∀ a : J, a.val ∉ I → e a = C.R.b • H)
    (i : I) (s : Slot) (x : s.P.Point) (t : ℝ) :
    let ι (a : I) : J := ⟨a.val, h a.property⟩
    let d := e ∘ ι
    send L I d (cylinder j d (i, .inr ⟨s,x⟩) t) =
      send L J e (cylinder j e (ι i, .inr ⟨s,x⟩) t) := by
  intro ι d
  obtain ⟨y, hy⟩ := hj.jet s x
  rw [hy, hy]
  unfold send
  rw [L.jet, L.jet]
  have hw : P2.Box.window C.R.ref (phys I) (fun a => poles (d a)) = _ := window_enlarge h e he
  rw [hw]
  rfl

variable [Linear ℚ K]


@[expose] public def scopeOn : Scope (stock W L.standard j) (plaza C) C.R.b where
  toAlphabet := alphabet C
  dimensioned := by exact alphabet_dimensioned C
  field I d u := signal (L.field (phys I) (fun i => poles (d i)) u).up
  quiet I d u := Stone.Privacy.up_mono (L.le (phys I) _ u)
  mono I d := fun h => Stone.Privacy.up_mono (L.mono (phys I) _ h)
  bot I d := congrArg (fun p => signal (Stone.Privacy.up p))
    (L.bot (phys I) (fun i => poles (d i)))
  inf I d u v hu hv := by
    exact (signal_intersect ..).mpr
      ((L.calibrated (phys I) _).up.inf (hj.sensor _ _ hu) (hj.sensor _ _ hv))
  calibration I d := by
    intro u hu Z _ _
    refine (signal_info _ C.R.q.up _).trans ?_
    have hc := (L.width (phys I) (hj.sensor d u hu)).up.info_eq Z
    rw [Nat.card_eq_fintype_card (α := I), Fintype.card_coe] at hc
    exact hc
  push I d e h u hu := by
    exact congrArg signal (send_push L I h _ (hj.sensor _ _ hu))
  enlarge h e he := by exact congrArg signal (send_enlarge L h e he)
  enlarge_jet h e he i s x t := by exact congrArg signal (send_enlarge_jet L hj h e he i s x t)


public theorem scopeOn_certifies (I : Finset ℝ) (live : ↑I ⊆ C.model.axes) :
    (scopeOn L hj).Certifies (rig C live) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun d => embed (sheet C live d),
      fun d M => ⟨embed_mono _ _, ?_⟩, fun _ _ _ => embed_inc _⟩
    have him := embed_image (sheet C live d) M
    rw [sheet_rect, ← send_top L I d.val] at him
    exact him
  · intro d e h M
    have g := NatTrans.congr_app (embed_inc (sheet_mono C live h)) M
    have := embed_mono (sheet C live d) M
    exact mono_of_mono_fac g
  · intro d M _
    refine (site_entropy C.R.B.up _).trans (((sheet C live d).elen_W M).trans ?_)
    rw [Raw.Sheet.charge, sheet_volume]

public theorem scopeOn_field (I : Finset ℝ) (live : ↑I ⊆ C.model.axes) (d) :
    (scopeOn L hj).field I d.val ⊤ = signal (C.R.field (sheet C live d).rect) := by
  rw [sheet_rect, ← send_top L I d.val]
  rfl

include hj in
public theorem scope_view :
    ∃ (S : Scope (stock W L.standard j) (plaza C) C.R.b) (e : S.toAlphabet = alphabet C),
      ∀ (I : Finset ℝ) (live : ↑I ⊆ C.model.axes), S.Certifies (rig C live) ∧
        ∀ d, cast (congrArg (fun M : Alphabet (plaza C) => M.S.Signal) e) (S.field I d.val ⊤) =
          signal (C.R.field (sheet C live d).rect) :=
  ⟨scopeOn L hj, rfl, fun I live => ⟨scopeOn_certifies L hj I live, scopeOn_field L hj I live⟩⟩

public theorem subordinate_of_jets {u : P2.Factorial} (J : P2.Joint u) (r : Tickets) :
    Subordinate J.W J.j (jets J r) where
  sensor d _ := sensor_imp J r d
  jet s x := ⟨r.send ⟨s,x⟩, fun _ _ _ => rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
