module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline.Mount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Quote
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Exists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Full.Construct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Connect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open P2 P4 Raw SharedCat

variable {u : Factorial}

structure Workbench (C : Context) (J : Joint u) (L : C.R.Link J.W J.j) : Prop where
  positive (p : Pole) : 0 < p.width ↔ ¬ IsZero (J.W.obj p)
  axes (I : Type) [Fintype I] : Nonempty (Mount C I)
  rectangle {I : Type} [Fintype I] (m : Mount C I) (p : I → Pole)
      (hp : ∀ i, 0 < (p i).width) :
    let D := m.sheet p hp
    D.rect = Box.window C.R.ref m.distinguished p ∧
    D.volume = ∏ i, ((p i).width / C.R.b) ∧
    /- D.W is wiring using label classes, for the field attached to
       whole arithmetic sections on the rectangle, transferred to saturation. -/
    Nonempty (D.W ≅ forget₂ _ _ ⋙
      (L.field m.distinguished p ⊤).up.groupCoeff C.R.q.up)
  /-- The active axes can be any nonempty subset of the rectangle axes. -/
  active {I : Type} [Fintype I] (m : Mount C I) (F : Finset I) :
    (m.active F : Set ℝ) ⊆ C.model.axes ∧ (m.active F).card = F.card
  faithful (D : Sheet C) : D.W.Faithful
  lex (D : Sheet C) : PreservesFiniteLimits D.W
  rex (D : Sheet C) : PreservesFiniteColimits D.W
  norm (D : Sheet C) (B : ModuleCat ℤ) [Finite B] :
    elen (D.W.obj B) = ENNReal.ofReal (D.volume * Real.log (Nat.card B))

theorem workbench (C : Context) (J : Joint u) (L : C.R.Link J.W J.j) :
    Workbench C J L where
  positive := positive_iff _ L.standard
  axes _ _ := inferInstance
  rectangle m p hp := by
    refine ⟨m.sheet_rect .., m.sheet_volume .., ?_⟩
    rw [L.top, ← m.sheet_rect p hp]
    exact ⟨(m.sheet p hp).labelIso⟩
  active m F := ⟨m.active_live F, m.active_card F⟩
  faithful D := D.faithful_W
  lex _ := inferInstance
  rex _ := inferInstance
  norm D B _ := D.elen_W B

/-- Can fix a context, getting a simultaneous realization allowing arbitrary
rectangles in all our headline results. -/
theorem setup (b : ℝ) (hb : 0 < b) :
    (∃ C : Context, C.R.b = b) ∧
    ∀ C : Context, ∃ (u : Factorial) (J : Joint u) (L : C.R.Link J.W J.j),
      J.Full ∧ C.R.jetFilter = u.u ∧ Workbench C J L :=
  ⟨Context.exists b hb, fun C => by
    obtain ⟨u,J,h,e,⟨L⟩⟩ := C.R.linked_full
    exact ⟨u,J,L,h,e,workbench ..⟩⟩

theorem setup_from_joint (b : ℝ) (hb : 0 < b) (J : Joint u) (h : J.Full) :
    ∃ (C : Context) (L : C.R.Link J.W J.j),
      C.R.b = b ∧ C.R.jetFilter = u.u ∧ Workbench C J L := by
  obtain ⟨R,w,e,e',⟨L⟩⟩ := h.exists_realization b hb
  obtain ⟨M,f⟩ := Model.exists_full R
  exact ⟨⟨R,M⟩,L,e,e',workbench ..⟩

open Common Filter

/-- Auxiliary choices are possible for every number field. -/
theorem number_field (K : Type) [Field K] [NumberField K] :
    Nonempty (Places K) ∧
    Nonempty (AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) ∧
    ∀ [Places K], Nonempty (Ref K) ∧
      ∀ᶠ S : Finset Nat.Primes in atTop, ⟨2, Nat.prime_two⟩ ∈ S ∧ FieldUnram ℚ K S := by
  refine ⟨⟨Places.canonical K⟩, ⟨IsAlgClosed.lift⟩, fun [_] => ⟨⟨Ref.canon K⟩, ?_⟩⟩
  obtain ⟨S,h⟩ := exists_fieldUnram ℚ K
  filter_upwards [eventually_ge_atTop S, eventually_finset_mem_atTop
    (⟨2,Nat.prime_two⟩ : Nat.Primes)] with T le mem
  exact ⟨mem,h.mono le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
