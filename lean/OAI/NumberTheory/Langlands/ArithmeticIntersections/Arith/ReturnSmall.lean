module
public import Mathlib.SetTheory.Cardinal.Regular

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq

/-!
# Returns to EC via small presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


open Filter

variable {R S T : Arith} {θ : Cardinal.{0}} {m : Map R S} {n : Map S T}

@[instance_reducible]
def Return.pre (h : n.Strong) (r : Return (m.seq n)) : Return m where
  toMap := n.seq r.toMap
  strong := h.seq r.strong
  backC := r.backC
  backG := r.backG

theorem calc3 {C D : Ac} (p : AF C D)
    {X Y Z : C} {S T : D} (a : Mor S (p X)) (b : Mor X Y) (c : Mor Y Z) (d : Mor (p Z) T) :
    (a ≫ₐ p.map b) ≫ₐ p.map c ≫ₐ d = a ≫ₐ p.map (b ≫ₐ c) ≫ₐ d := by
  rw [Mor.seq_assoc, p.map_seq, Mor.seq_assoc]

@[instance_reducible]
def ReturnFilter.pre (h : n.Strong) (f : ReturnFilter (m.seq n) θ) : ReturnFilter m θ where
  l := f.l.map (Return.pre h)
  neBot := by infer_instance
  inter := by infer_instance
  isoC X := eventually_map.mpr (f.isoC X)
  isoG X := eventually_map.mpr (f.isoG X)
  naturalC g := eventually_map.mpr (f.naturalC g)
  naturalG g := eventually_map.mpr (f.naturalG g)
  mulC X Y := eventually_map.mpr ((f.mulC X Y).mono fun r e =>
    (calc3 r.c (r.tc.mul ..).hom (n.tc.mul ..).hom (n.c.map (m.tc.mul ..).hom) _).trans e)
  mulG X Y := eventually_map.mpr ((f.mulG X Y).mono fun r e =>
    (calc3 r.g (r.tg.mul ..).hom (n.tg.mul ..).hom (n.g.map (m.tg.mul ..).hom) _).trans e)

  unitC := eventually_map.mpr (f.unitC.mono fun r e =>
    (calc3 r.c r.tc.unit.hom n.tc.unit.hom (n.c.map m.tc.unit.hom) _).trans e)
  unitG := eventually_map.mpr (f.unitG.mono fun r e =>
    (calc3 r.g r.tg.unit.hom n.tg.unit.hom (n.g.map m.tg.unit.hom) _).trans e)
  fiber X := eventually_map.mpr ((f.fiber X).mono fun r e =>
    (calc3 r.g (r.fiber.app _).hom (n.fiber.app _).hom (n.g.map (m.fiber.app _).hom) _).trans e)

/-- Return filter on any presentation of small extension.

For instance take `n` to be an arithmetic equivalence to one's chosen
small presentation (always strong). -/
theorem EC.small [Full T] [Trimmed T] {Λ} (e : EC R Λ) (size : T.SizeLE Λ)
    (hm : m.Strong) (hn : n.Strong) : Nonempty (ReturnFilter m Λ.ord.cof) := by
  obtain ⟨f⟩ := e.returns _ (hm.seq hn) inferInstance size
  exact ⟨f.pre hn⟩

open Set Cardinal

/-- Parameters for fixing requests. List all objects in the diagram by
`objC`, `objG`; the other requests are individual compatibility equations
(and do not themselves impose fixing of objects). -/
inductive Request (R : Arith)
  | objC (X : R.C)
  | objG (X : R.G)
  | arrC {X Y : R.C} (f : Mor X Y)
  | arrG {X Y : R.G} (f : Mor X Y)
  | mulC (X Y : R.C)
  | mulG (X Y : R.G)
  | unitC
  | unitG
  | fiber (X : R.C)

/-- A fixing request on a decorated return. -/
def Return.Fixes (r : Return m) : Request R → Prop
  | .objC X => (r.backC X).IsIso
  | .objG X => (r.backG X).IsIso
  | .arrC f => r.c.map (m.c.map f) ≫ₐ r.backC _ = r.backC _ ≫ₐ f
  | .arrG f => r.g.map (m.g.map f) ≫ₐ r.backG _ = r.backG _ ≫ₐ f
  | .mulC X Y =>
    (r.tc.mul _ _).hom ≫ₐ r.c.map (m.tc.mul X Y).hom ≫ₐ r.backC _ = r.backC X ⊗ₐ r.backC Y
  | .mulG X Y =>
    (r.tg.mul _ _).hom ≫ₐ r.g.map (m.tg.mul X Y).hom ≫ₐ r.backG _ = r.backG X ⊗ₐ r.backG Y
  | .unitC =>
    r.tc.unit.hom ≫ₐ r.c.map m.tc.unit.hom ≫ₐ r.backC _ = aid _

  | .unitG =>
    r.tg.unit.hom ≫ₐ r.g.map m.tg.unit.hom ≫ₐ r.backG _ = aid _
  | .fiber X =>
    (r.fiber.app _).hom ≫ₐ r.g.map (m.fiber.app X).hom ≫ₐ r.backG _ = R.η.map (r.backC X)

/-- Local (small parameter list) formulation. -/
def Returns (m : Map R S) (θ : Cardinal) : Prop :=
  ∀ d : Set (Request R), #d < θ → ∃ r : Return m, ∀ q ∈ d, r.Fixes q

theorem ReturnFilter.fixes (f : ReturnFilter m θ) (q : Request R) :
    ∀ᶠ r in f.l, r.Fixes q := by
  cases q with
  | objC X => exact f.isoC X
  | objG X => exact f.isoG X
  | arrC g => exact f.naturalC g
  | arrG g => exact f.naturalG g
  | mulC X Y => exact f.mulC X Y
  | mulG X Y => exact f.mulG X Y
  | unitC => exact f.unitC
  | unitG => exact f.unitG
  | fiber X => exact f.fiber X

theorem returns_iff (h : θ.IsRegular) :
    Returns m θ ↔ Nonempty (ReturnFilter m θ) := by
  constructor
  · intro H
    let P : Set (Set (Return m)) :=
      {V | ∃ d : Set (Request R), #d < θ ∧ {r | ∀ q ∈ d, r.Fixes q} ⊆ V}
    have cap (V : Set (Set (Return m))) (hv : #V < θ) (s : V ⊆ P) : ⋂₀ V ∈ P := by
      choose d hd he using (show ∀ W : V, ∃ d : Set (Request R), #d < θ ∧
        {r | ∀ q ∈ d, r.Fixes q} ⊆ W.val from fun W => s W.property)

      refine ⟨⋃ w, d w,(card_iUnion_lt_iff_forall_of_isRegular h hv).mpr hd, ?_⟩
      exact fun _ t W hw => he ⟨W,hw⟩ fun q k => t q (mem_iUnion.mpr ⟨_,k⟩)
    have two : 2 < θ := (by simp : (2 : Cardinal) < ℵ₀).trans_le h.aleph0_le
    let l := Filter.ofCardinalInter P two cap
      (fun _ _ hx le => let ⟨_,h,t⟩ := hx; ⟨_,h,t.trans le⟩)
    have f q : ∀ᶠ r in l, r.Fixes q :=
      ⟨{q},by simpa using (Cardinal.one_lt_two.trans two), fun _ g => g q rfl⟩
    refine ⟨⟨l,?_, by unfold l; infer_instance, fun X => f (.objC X), fun X => f (.objG X),
      fun g => f (.arrC g), fun g => f (.arrG g), fun X Y => f (.mulC X Y),
      fun X Y => f (.mulG X Y), f .unitC, f .unitG, fun X => f (.fiber X)⟩⟩
    refine ⟨empty_mem_iff_bot.not.mp ?_⟩
    rintro ⟨d,hd,t⟩
    obtain ⟨r,g⟩ := H d hd
    exact t g
  · rintro ⟨f⟩ d hd
    exact ((eventually_cardinal_ball hd).mpr fun q _ => f.fixes q).exists

theorem LargeCard.returnRegular {Λ} (h : LargeCard Λ) : Λ.ord.cof.IsRegular :=
  isRegular_cof (Ordinal.one_lt_cof_iff.mp
    (Cardinal.one_le_aleph0.trans_lt (aleph0_lt_continuum.trans h.cof_gt)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
