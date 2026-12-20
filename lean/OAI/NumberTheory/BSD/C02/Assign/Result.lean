module

public import OAI.NumberTheory.BSD.C02.Assign.Palette
public import OAI.NumberTheory.BSD.C02.Sync.Deck

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign
open HeckeWeil AR G Palette

variable {Site I : Type} {C : Catalog Site} {ρ : Roster I} [Nonempty I]
local notation "F" => palette C ρ

/-- Register with no extra legs. -/
def Plain (A : F) : Prop := Nonempty (A.rack.Iso 1)

theorem Plain.unit : Plain (F).unit := ⟨.refl 1⟩

theorem Plain.copy (K : Slots) : Plain ((F).copy K) := ⟨.refl 1⟩

theorem Plain.box {A B : F} (hA : Plain A) (hB : Plain B) : Plain (A ▣ B) := by
  obtain ⟨e⟩ := hA
  obtain ⟨f⟩ := hB
  exact ⟨(e.prod f).trans (.rightUnit 1)⟩

/-- Singleton-leg register for use with separation. -/
abbrev twig (ρ : Roster I) (k : C.kind) : palette C ρ :=
  badge C ρ (.single k) 1 (ρ.slot 1)

/-- Measure displacement by `g` after tensoring with a left spectator. -/
def watch {U : Web (palette C ρ)} {A B D : F}
    (x : U (A ▣ B)) (y : U D) (g : B ▣ D ⟶ᵍ B ▣ D) : ℝ :=
  let z := (F).assoc A B D ▷ᵍ (x ⊗ᵍ y)
  dist z (((F).id A ⊠ᵍ g) ▷ᵍ z)

/-- Same measurement on a row web, by reindexing. -/
def watchRow (W : RowWeb I C) (A B D : Row I) {R : Rack C}
    (x : W R (A*B)) (y : W 1 D) (a : Row.Iso (B*D) (B*D)) : ℝ :=
  let z := W.reindex (Row.prodAssoc A B D) (W.ten x y)
  dist z (W.reindex (.prod (.refl A) a) z)

/-- Pointwise identifications. -/
structure Reads (W : RowWeb I C) [W.TrayData]
    (U : Web (palette C ρ)) [Lat U] [Blocks U]
    (L : C.kind → Slot) (Y : ∀ k, W (.single k) (L k).row) where
  plain {A : F} (h : Plain A) : U A ≃ᵢ W 1 A.row
  plain_zero {A : F} (h : Plain A) : plain h 0 = 0
  plain_shift {A : F} (h : Plain A) (x : U A) (s) :
    plain h (shift x s) = shift (plain h x) s
  plain_inf {A : F} (h : Plain A) (x y : U A) :
    plain h (x ⊓ y) = plain h x ⊓ plain h y
  plain_sup {A : F} (h : Plain A) (x y : U A) :
    plain h (x ⊔ y) = plain h x ⊔ plain h y
  plain_len {A : F} (h : Plain A) (x : U A) :
    len (plain h x) = len x
  plain_act {A B : F} (hA : Plain A) (hB : Plain B) (g : A ⟶ᵍ B) (x : U A) :
    plain hB (g ▷ᵍ x) = W.reindex g.perm (plain hA x)
  plain_tensor {A B : F} (hA : Plain A) (hB : Plain B) (x : U A) (y : U B) :
    plain (hA.box hB) (x ⊗ᵍ y) = W.ltensor (plain hA x) (plain hB y)
  plain_stack (K : Slots) {A : F} (hA : Plain A) (x : K → U A) :
    plain ((Plain.copy K).box hA) (stack K x) =
      W.stack (.ofSlots K) (fun k => plain hA (x k))
  plain_mix (K : Slots) {A : F} (hA : Plain A) (g : K.GLQ)
      (x : U ((F).copy K ▣ A)) :
    plain ((Plain.copy K).box hA) (mix K g x) =
      W.mix (.ofSlots K) g (plain ((Plain.copy K).box hA) x)

  spectator {A B : F} (hB : Plain B) (x : U (A ▣ B)) :
    ∃ (R : Rack C) (E : Row I) (x' : W R (E * B.row)),
      ∀ {D : F} (hD : Plain D) (g : B ▣ D ⟶ᵍ B ▣ D) (y : U D),
        watch x y g = watchRow W E B.row D.row x' (plain hD y) g.perm

  solo (k) (K : Slot) : U ((F).copy K.slots ▣ twig ρ k) ≃ᵢ
    W (.single k) (K.row * (L k).row)
  solo_zero (k) (K : Slot) : solo k K 0 = W.diag K (Y k)
  solo_shift (k) (K : Slot) (x) (s) :
    solo k K (shift x s) = shift (solo k K x) s
  solo_sup (k) (K : Slot) (x y) :
    solo k K (x ⊔ y) = solo k K x ⊔ solo k K y
  solo_mix (k) (K : Slot) (g : K.GLQ) (x) :
    solo k K (mix K.slots g x) = W.mix K g (solo k K x)
  solo_block (k) (K J : Slot) (x : K → U ((F).copy J.slots ▣ twig ρ k)) :
    solo k (K*J) (Win.fuse K.slots J.slots _ ▷ᵍ stack K.slots x) =
      W.reindex (Row.prodAssoc K.row J.row (L k).row).symm
        (W.stack K (fun i => solo k J (x i)))

variable {P : Type} [Fintype P] {ν : P → ℝ} {M : Sync.Mesh ν}

/-- Output properties for an enlarged family. -/
structure Issued
    (W : M.Ω → RowWeb I C) [∀ ω, (W ω).TrayData]
    (common : CommonPred W) (test : TestPred W) (vow : VowPred W)
    (L : C.kind → Slot) (Y : ∀ k ω, W ω (.single k) (L k).row)
    (D : Sync.Persona M (palette C ρ))
    (r : ∀ ω, Reads (W ω) (D.W ω) L (fun k => Y k ω)) : Prop where
  valid : D.Valid
  windows (ω) : Windows (D.W ω)
  plain {A : F} (h : Plain A) (x : D.Family A) (c : ℝ) :
    vow (fun ω t => (r ω).plain h (x ω t)) c → D.Quote x c
  solo (k : C.kind) (K : Slot) (x : D.Family ((F).copy K.slots ▣ twig ρ k))
      (p : Paths W (K.row * (L k).row)) :
    test p → (∀ t, common (K := K * L k) (fun ω => p ω t)) →
    (∀ ω, ∃ b, ∀ t : ℝ, 0 ≤ t →
      dist ((r ω).solo k K (x ω t)) ((W ω).pad (.single k) (p ω t)) ≤ b) →
    D.Quote x 0

end OAI.NumberTheory.BSD.C02.Assign

namespace OAI.NumberTheory.BSD.C02.Assign

/-- Assignments enlargement. -/
class Enlarge : Prop where
  obtain_system {P : Type} [Fintype P] [Nonempty P] {ν : P → ℝ} {M : Sync.Mesh ν}
      {Site : Type} {C : Catalog Site} {I : Type} [Nonempty I]
      (W : M.Ω → RowWeb I C) [∀ ω, (W ω).Orthogonal]
      [∀ ω, (W ω).TrayData] [∀ ω, (W ω).Trays] [∀ ω, (W ω).Windowed]
      (ρ : Roster I) (common : CommonPred W) (test : TestPred W) (vow : VowPred W)
      (hc : CommonLaws W common) (ht : TestLaws W ρ test) (hv : VowLaws W ρ test vow)
      (hcmp : Comparison W ρ common test vow M.Compare)
      (L : C.kind → Slot) (Y : ∀ k ω, W ω (.single k) (L k).row) (hy : ∀ k, common (Y k)) :
    ∃ (D : Sync.Persona M (palette C ρ))
      (r : ∀ ω, Reads (W ω) (D.W ω) L (fun k => Y k ω)),
      Issued W common test vow L Y D r

end OAI.NumberTheory.BSD.C02.Assign
