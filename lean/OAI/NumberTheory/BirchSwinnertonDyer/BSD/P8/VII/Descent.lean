module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Locks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gibraltar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EmpyreanKummer

/-!
# Invariant Selmer classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open CategoryTheory Function Common Common.CRep

variable {K F : Type} [Field K] [Field F] [Algebra K F] (A : AV K)

local notation "G" => Gal(F/K)
local notation "W" => Weil F A

section
variable [FiniteDimensional K F] [CharZero K] [IsGalois K F]

abbrev uPts (g : G) : (W).pts K →+ (W).pts K := (label A g).onPts K

omit [IsGalois K F] in
lemma ptsActs (b : Binary G) : Acts (uPts (F := F) A) where
  binary := b
  one x := congr($(label_one A (F := F)).onPts K x)
  mul g j x := congr($(label_mul A g j).onPts K x)

def Dry : Prop := ∀ x : A.pts K, (2 : ℕ) • x = 0 → x = 0

lemma Dry.weil (d : Dry A) (b : Binary G) : Dry W := by
  intro x hx
  by_contra hn
  obtain ⟨y, -, y2, yn, hy⟩ := (ptsActs A b).reach ⊤ (by simp) (by simp) hx hn
  let T := trivialForm (F := F) A
  obtain ⟨z, rfl, z2⟩ := T.of_fixed (RingHom.id K) y2 (mem_fixed.mp hy)
  exact yn (by rw [show z = 0 from d z z2, map_zero])

variable {A} {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

lemma Form.dry (d : Dry W) : Dry T.B := by
  intro x hx
  apply T.β_injective (RingHom.id _)
  rw [map_zero]
  apply d
  let f := T.β.app (RingHom.id K)
  exact (map_nsmul f 2 x).symm.trans ((congrArg f hx).trans (map_zero f))

end

variable [NumberField K] [Places K] [NumberField F] [Places F]

abbrev S₂ := A.toGS.SelLev 2

abbrev upper (F : Type) [Field F] [Algebra K F] := A.bc (algebraMap K F)

local notation "J" => upper A F
local notation "ι" => algebraMap K F

abbrev sway (g : G) : S₂ J →+ S₂ J := A.deckSel d₂ g.toAlgHom

omit [NumberField K] [Places K] in
lemma selActs (b : Binary G) : Acts (sway (F := F) A) where
  binary := b
  one x := DFunLike.congr_fun (A.deckSel_id d₂) x
  mul g j x := A.deckSel_comp d₂ j.toAlgHom g.toAlgHom x

variable {A} {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

/-- Restrict and then twist. -/
def Form.climb : S₂ T.B →+ S₂ J :=
  (T.φ.hom.onSel d₂).comp (T.B.selBc d₂ ι)

structure Ray (A : AV K) (F : Type) [Field F] [NumberField F] [Places F] [Algebra K F] : Prop where
  b : Binary Gal(F/K)
  dry : Dry A
  card : Nat.card (S₂ A) = 2
  pull : ∀ {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ) (x : T.B.S1 d₂),
    T.B.bcSlice _ (algebraMap K F) x ∈ (T.B.toGS.bc _).selSlice _ → x ∈ T.B.selSlice d₂

variable [IsGalois K F]

omit [Places K] [Places F] [IsGalois K F] in
private lemma Form.adjoint (x : T.B.S1 d₂) :
    T.φ.hom.s1 d₂ (T.B.bcSlice _ ι x) =
    (eval A).s1 d₂ ((W).bcSlice _ ι (T.β.s1 d₂ x)) := by
  rw [GS.bcSlice_s1, ← T.β_eval, GS.s1_comp]
  rfl

omit [Places K] [NumberField K] in
private lemma peel
    (P : ∀ A B X : AV K, A.Hom X → B.Hom X → Prop)
    {A B X : AV K} (f : A.Hom X) (g : B.Hom X)
    (h : P (A.bc (.id K)) (B.bc (.id K)) (X.bc (.id K))
      (f.bc (.id K)) (g.bc (.id K))) : P A B X f g := h

local notation "U" => trivialForm (F := F) A

omit [Places K] [Places F] in
private lemma Form.via_V :
    ∃ e : V T.B ≅ V A, ∀ x : T.B.S1 d₂,
      T.φ.hom.s1 d₂ (T.B.bcSlice _ ι x) =
        A.bcSlice d₂ ι (e.hom.H1 x) := by
  obtain ⟨e, he⟩ : ∃ e : V T.B ≅ V A,
      e.hom ≫ Vmap (A := A) (B := W) (U).β = Vmap (B := W) (A := T.B) T.β :=
    peel (fun A B X f g => ∃ e : V B ≅ V A,
      e.hom ≫ Vmap (A := A) (B := X) f = Vmap (A := B) (B := X) g)
      _ _ (T.common_V (.id K))
  refine ⟨e, fun x => ?_⟩
  have xeq : (U).β.s1 d₂ (e.hom.H1 x) = T.β.s1 d₂ x := by
    change (Vmap (A := A) (B := W) (U).β).H1 (e.hom.H1 x) =
      (Vmap (A := T.B) (B := W) T.β).H1 x
    rw [← he, Hom.H1_comp]; rfl
  rw [T.adjoint, ← xeq, ← (U).adjoint]
  exact DFunLike.congr_fun (GS.s1_id d₂) _

namespace Ray
variable (h : Ray A F)
include h

lemma dryW : Dry W := h.dry.weil A h.b

lemma dryF : Dry J :=
  NoP.of_injective (p := two) h.dryW
    ((J).resPts K).symm.toAddMonoidHom ((J).resPts K).symm.injective

lemma invariant_line :
    Injective (A.selBc d₂ ι) ∧
      (A.selBc d₂ ι).range = fixed (sway A) := by
  obtain ⟨hi,hr⟩ := A.bcSlice_pass d₂ (Slice.lev_le_pri two) h.dryF
  refine ⟨fun _ _ e => Subtype.ext (hi congr($(e).val)),
    SetLike.ext fun y => ?_⟩
  rw [mem_fixed]
  constructor
  · rintro ⟨x,rfl⟩ g
    exact A.deckSel_selBc d₂ g.toAlgHom _
  · intro hy
    obtain ⟨x,hx⟩ := (hr y.val).mpr fun g => congr($(hy g).val)
    have mem : x ∈ A.selSlice d₂ := by
      apply h.pull (trivialForm A) x
      exact hx.symm ▸ y.property
    exact ⟨⟨x,mem⟩,Subtype.ext hx⟩

lemma fixed_card : Nat.card (fixed (sway A (F := F))) = 2 := by
  rw [← h.invariant_line.2]
  refine Eq.trans ?_ h.card
  exact (Nat.card_congr (Equiv.ofInjective _ h.invariant_line.1)).symm

/-- All twists have the same Selmer line in H¹. -/
lemma line : ∃ e : V T.B ≅ V A, ∀ x : T.B.S1 d₂,
    x ∈ T.B.selSlice d₂ ↔ e.hom.H1 x ∈ A.selSlice d₂ := by
  obtain ⟨e,he⟩ := T.via_V
  refine ⟨e,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · have hy := GS.s1_mem d₂ T.φ.hom (T.B.maps_bcSlice d₂ ι hx)
    rw [he] at hy
    exact h.pull (trivialForm A) _ hy
  · apply h.pull T
    have hy := A.maps_bcSlice d₂ ι hx
    rw [← he] at hy
    have hz := GS.s1_mem d₂ T.φ.inv hy
    rwa [← AddMonoidHom.comp_apply, ← GS.s1_comp,
      T.φ.hom_inv_id, GS.s1_id] at hz

lemma form_card : Nat.card (S₂ T.B) = 2 := by
  obtain ⟨e,he⟩ := h.line T
  exact (Nat.card_congr ((h1Congr e).toEquiv.subtypeEquiv he)).trans h.card

end Ray

lemma Room.ray (r : Room A F) (b : Binary G) (d : Dry A)
    (c : Nat.card (S₂ A) = 2) (p : SymPol A) (hp : Odd p.degree) : Ray A F :=
  ⟨b, d, c, fun T => r.pull p hp T⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
