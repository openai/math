module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Keel
import OAI.NumberTheory.BirchSwinnertonDyer.Sandwich
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Lattices in terms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat Adic
open Subobject

variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]
variable {D : Type*} [Category* D] [Preadditive D] {p : ℕ}

abbrev bill (i : ℤ) : ℝ := i

namespace Keel
variable (K : Keel C D p)

abbrev Floor (R : ℤ → D) := ∀ i, Subobject (K.rev.obj (R i))

def wtVec (R : ℤ → D) : K.Floor R :=
  Function.update (fun i => K.wt (R i)) 0 ⊥

/-- A lattice polynomially close to the weight, blanked at zero. -/
structure Bed (R : ℤ → D) (L : K.Floor R) : Prop where
  blank : L 0 = ⊥
  close : Close p bill L (K.wtVec R)

@[simp] lemma wtVec_zero (R : ℤ → D) : K.wtVec R 0 = ⊥ := Function.update_self ..

lemma wtVec_of_ne (R : ℤ → D) {i : ℤ} (hi : i ≠ 0) :
    K.wtVec R i = K.wt (R i) := Function.update_of_ne hi ..

lemma wtVec_le (R : ℤ → D) (i : ℤ) : K.wtVec R i ≤ K.wt (R i) := by
  rcases eq_or_ne i 0 with rfl|h
  · simp
  · exact (K.wtVec_of_ne R h).le

lemma bed_wtVec (R : ℤ → D) : K.Bed R (K.wtVec R) :=
  ⟨K.wtVec_zero _, Close.refl ..⟩

lemma tf (X : D) : TF p (K.rev.obj X) :=
  have := K.invert X
  inferInstanceAs (Mono _)

lemma wt_zero {X : D} (h : IsZero X) : K.wt X = ⊥ := by
  let z := K.rev.map_isZero h
  apply le_bot_iff.mp
  exact le_of_comm (0 : (K.wt X : C) ⟶ _) (z.eq_of_tgt ..)

lemma bed_wt {R : ℤ → D} (z : IsZero (R 0)) : K.Bed R (fun i => K.wt (R i)) := by
  refine ⟨K.wt_zero z, Close.of_eq (fun i => ?_)⟩
  rcases eq_or_ne i 0 with rfl|h
  · simp [K.wt_zero z]
  · exact (K.wtVec_of_ne R h).symm

namespace Bed
variable {K} {R : ℤ → D} {L : K.Floor R}

lemma complete [HasLimitsOfShape (Discrete ℕ) C] [HasExactLimitsOfShape (Discrete ℕ) C]
    (b : K.Bed R L) (i : ℤ) : Adic.Complete p (L i : C) := by
  apply b.close.symm.complete i (K.tf _)
  rcases eq_or_ne i 0 with rfl|h
  · rw [K.wtVec_zero]
    apply complete_of_killed 0
    rw [← cancel_mono (⊥ : Subobject (K.rev.obj (R 0))).arrow]
    simp
  · rw [K.wtVec_of_ne R h]
    exact K.complete _

lemma spans (b : K.Bed R L) {i : ℤ} (h : i ≠ 0) : Frac.Spans (some p) (L i) := by
  obtain ⟨a,-,g⟩ := b.close.2.big.choose_poly
  have e := g i
  rw [K.wtVec_of_ne R h] at e
  exact ((K.hull _).spans.scale _).mono e

end Bed

section
variable {A B X : D}

/-- A frame directly splitting the weight. -/
structure Sober (s : SumFrame A B X) : Prop where
  inl : K.Int s.inl
  inr : K.Int s.inr
  fst : K.Int s.fst
  snd : K.Int s.snd

namespace Sober
variable {K} {s : SumFrame A B X}

lemma wt_eq (h : K.Sober s) :
    K.wt X = (s.image K.rev).bin.subobj (K.wt A) (K.wt B) :=
  K.wt_frame s h.inl h.inr h.fst h.snd

lemma wt_bin {t : BinSum A B} (h : K.Sober t.fixed) :
    K.wt t.pt = (t.image K.rev).subobj (K.wt A) (K.wt B) := h.wt_eq

lemma maps_inl (h : K.Sober s) :
    MapsTo (s.image K.rev).inl (K.wt A) (K.wt X) := h.inl

lemma maps_inr (h : K.Sober s) :
    MapsTo (s.image K.rev).inr (K.wt B) (K.wt X) := h.inr

lemma maps_fst (h : K.Sober s) :
    MapsTo (s.image K.rev).fst (K.wt X) (K.wt A) := h.fst

lemma maps_snd (h : K.Sober s) :
    MapsTo (s.image K.rev).snd (K.wt X) (K.wt B) := h.snd

lemma swap (h : K.Sober s) : K.Sober s.swap :=
  ⟨h.inr,h.inl,h.snd,h.fst⟩

end Sober
end

section
variable {R S T : ℤ → D} {K}

lemma Bed.frame_add {L : K.Floor R} {M : K.Floor S}
    (b : K.Bed R L) (c : K.Bed S M)
    (s : ∀ i, SumFrame (R i) (S i) (T i))
    (h : ∀ i, K.Sober (s i)) :
    K.Bed T (fun i => ((s i).image K.rev).bin.subobj (L i) (M i)) where
  blank := by rw [b.blank, c.blank, BinSum.subobj_bot]
  close :=
    Close.trans
      ((b.close.push (fun i => ((s i).image K.rev).bin.inl)).sup
        (c.close.push (fun i => ((s i).image K.rev).bin.inr)))
      (Close.of_eq (by
        intro i
        change BinSum.subobj _ _ _ = _
        rcases eq_or_ne i 0 with rfl|e
        · simp [BinSum.subobj_bot]
        · simp only [wtVec_of_ne _ _ e]
          exact (h i).wt_eq.symm))
end

section
variable {R S : ℤ → D} {K} {f : ∀ i, R i ⟶ S i}

lemma Safe.bounded_vec (h : K.Safe bill f) :
    Bounded p bill (K.wtVec R) (K.wtVec S) (fun i => K.rev.map (f i)) := by
  refine h.bounded.lighter.big.mono (fun i n e => ?_)
  rcases eq_or_ne i 0 with rfl|hi
  · simp [scale_nat]
  · simpa only [K.wtVec_of_ne _ hi]

lemma Safe.bounded_bed (h : K.Safe bill f) {L : K.Floor R} {M : K.Floor S}
    (b : K.Bed R L) (c : K.Bed S M) :
    Bounded p bill L M (fun i => K.rev.map (f i)) :=
  h.bounded_vec.mono b.close.1 c.close.2

lemma Bed.pull {M : K.Floor S} (b : K.Bed S M)
    {g : ∀ i, S i ⟶ R i} (r : ∀ i, f i ≫ g i = 𝟙 _)
    (hf : K.Safe bill f) (hg : K.Safe bill g) :
    K.Bed R (fun i => (M i).pull (K.rev.map (f i))) := by
  let e (i) : K.rev.map (f i) ≫ K.rev.map (g i) = 𝟙 _ := by
    rw [← Functor.map_comp, r, K.rev.map_id]
  have le (i) : (M i).pull (K.rev.map (f i)) ≤ (M i).push (K.rev.map (g i)) := by
    let Z := (M i).pull (K.rev.map (f i))
    calc
      Z = Z.push (𝟙 _) := by simp
      _ ≤ _ := by
        rw [← e, push_comp]
        exact push_mono _ (push_pull_le ..)
  refine ⟨?_, ?_, ?_⟩
  · exact le_bot_iff.mp ((le 0).trans (by rw [b.blank,push_bot]))
  · exact (hg.bounded_bed b (K.bed_wtVec R)).lighter.mono_left le
  · exact (hf.bounded_bed (K.bed_wtVec R) b).pull

end

section
variable {R : ℤ → D} {K} {L M : K.Floor R}

lemma lighter_wtVec (h : Lighter p bill L (fun i => K.wt (R i))) (z : L 0 = ⊥) :
    Lighter p bill L (K.wtVec R) := by
  refine h.big.mono (fun i n e => ?_)
  rcases eq_or_ne i 0 with rfl|hi
  · simp [scale_nat,z]
  · simpa only [K.wtVec_of_ne _ hi]

lemma Bed.lighter_wt (b : K.Bed R L) : Lighter p bill L (fun i => K.wt (R i)) :=
  b.close.1.mono_right (K.wtVec_le _)

lemma Bed.of_lighter (b : K.Bed R L)
    (w : Lighter p bill M (fun i => K.wt (R i))) (z : M 0 = ⊥)
    (e : Lighter p bill L M) : K.Bed R M :=
  ⟨z, lighter_wtVec w z, b.close.2.trans e⟩

lemma Bed.sup (b : K.Bed R L)
    (w : Lighter p bill M (fun i => K.wt (R i))) (z : M 0 = ⊥) :
    K.Bed R (fun i => L i ⊔ M i) :=
  b.of_lighter (b.lighter_wt.of_join w)
    (by rw [b.blank,z,sup_bot_eq]) (.of_le fun _ => le_sup_left)

end

section change

/- Transport from a lifted realization back to the original one. -/
variable {D' : Type*} [Category* D'] [Preadditive D'] (E : D' ⥤ D) [E.Additive]

lemma int_pull {X Y : D'} (f : X ⟶ Y) :
    (K.pull E).Int f ↔ K.Int (E.map f) := Iff.rfl

lemma sober_pull {A B X : D'} (s : SumFrame A B X) :
    (K.pull E).Sober s ↔ K.Sober (s.image E) :=
  ⟨fun h => ⟨h.inl,h.inr,h.fst,h.snd⟩, fun h => ⟨h.inl,h.inr,h.fst,h.snd⟩⟩

lemma bed_pull (R : ℤ → D') (L : (K.pull E).Floor R) :
    (K.pull E).Bed R L ↔ K.Bed (fun i => E.obj (R i)) L :=
  ⟨fun h => ⟨h.blank,h.close⟩, fun h => ⟨h.blank,h.close⟩⟩

end change
end Keel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
