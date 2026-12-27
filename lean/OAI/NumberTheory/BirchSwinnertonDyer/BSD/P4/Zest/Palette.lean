module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnsSubspace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Flags
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WideBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.LeftExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.ToV
import OAI.NumberTheory.BirchSwinnertonDyer.Sum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame

/-!
# Filtered splittings on designated sequences

General mechanism for both signs (for minus, in the opposite category).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Zest
open Log Wide

universe u v
variable {P : Type u} [Category.{v} P] [Preadditive P]
  {D : Primary ⥤ P} {U V W : Primary} {j : ℕ} {p : Nat.Primes}

noncomputable section
@[expose] public section

/-- One local test: finite realization and jet coordinates. -/
structure Tint (D : Primary ⥤ P) (p : Nat.Primes) where
  Q : Type u
  [cat : Category.{v} Q]
  [pre : Preadditive Q]
  [lin : Linear ℚ_[p] Q]
  pen : P ⥤ Q
  [ink : pen.Additive]
  scl : Q
  jet (V : Primary) : Columns ℚ_[p] (V.dR p) scl (pen.obj (D.obj V))
  col {U V : Primary} (f : U ⟶ V) (x) :
    (jet U).col x ≫ pen.map (D.map f) = (jet V).col (Primary.dRMap p f x)

attribute [instance] Tint.cat Tint.pre Tint.lin Tint.ink

namespace Tint

variable (T : Tint D p)

abbrev Step (j : ℕ) (e : D.obj V ⟶ D.obj V) :=
  (T.jet V).Crop (V.flag p j) (T.pen.map e)

abbrev Filtered (j : ℕ) (f : D.obj U ⟶ D.obj V) :=
  (T.jet U).Carries (T.jet V) (U.flag p j) (V.flag p j) (T.pen.map f)

lemma filtered_map (j) (f : U ⟶ V) : T.Filtered j (D.map f) := by
  intro x hx
  rw [T.col]
  exact .col (Primary.map_mem_flag f hx)

variable {i : U ⟶ V} {q : V ⟶ W}

-- Test on s and the first step. Use strictness on the left.
open scoped _root_.Matrix
lemma first
    (seq : Coeff.Designated i.hom q.hom)
    (s : Splitting (D.map i) (D.map q))
    (h : T.Filtered 0 s.s)
    (j : ℕ) :
    T.Filtered j s.r ∧ T.Filtered j s.s := by
  have k : T.Filtered j s.s := by
    obtain rfl | hj := Nat.eq_zero_or_pos j
    · exact h
    intro x _
    obtain m | l := seq.cases
    · exact (h x ((W.flag_top (j := 0) p m (by decide)).symm ▸ trivial)).mono
        (V.flag_mono p (Nat.zero_le j))
    · exact .full (V.flag_top p l.2.2.1.effective.drWeights (by omega))
  refine ⟨fun x hx => ?_, k⟩
  refine Columns.lands_of_map (M := V.flag p j) (Primary.dRMap p i) (T.col i) ?_ ?_
  · -- strict mono on dR
    intro v
    refine (Common.Hodge.DR.map_mem_fil_iff ?_ _ v).mp
    change Function.Injective (i.hom.atPrimeV p p).hom
    obtain ⟨g⟩ := seq.split
    intro x y eq
    rw [Coeff.Hom.atPrimeV_apply, Coeff.Hom.atPrimeV_apply] at eq
    have := congrArg (fun z => g.r.castInt ℚ_[p] *ᵥ z) eq
    simpa only [Matrix.mulVec_mulVec, ← Matrix.castInt_mul, g.ri, Matrix.castInt_one,
      Matrix.one_mulVec] using this
  · rw [Category.assoc, ← Functor.map_comp, eq_sub_of_add_eq s.total,
      Functor.map_sub, T.pen.map_id, Preadditive.comp_sub, Category.comp_id, Functor.map_comp]
    exact (Columns.Lands.col hx).sub (((T.filtered_map j q).comp k) x hx)
end Tint

/-- Data for lifting a section on the first step. -/
structure Palette (D : Primary ⥤ P) where
  T (p : Nat.Primes) : Tint D p
  L : Primary → P
  rise (V : Primary) : L V ⟶ D.obj V
  split {U V W : Primary} (i : U ⟶ V) (q : V ⟶ W) (seq : Coeff.Designated i.hom q.hom) :
    Splits (D.map i) (D.map q) ∧
    ∃ r : L W ⟶ L V, r ≫ rise V ≫ D.map q = rise W
  lands (V : Primary) (p : Nat.Primes) : ((T p).jet V).Lands (V.flag p 0) ((T p).pen.map (rise V))
  base (V : Primary) (wt : V.obj.DRWeights 0 1) :
    ∃ h : D.obj V ⟶ L V, ∀ p, (T p).Step 0 (h ≫ rise V)
  band (V : Primary) (j : ℕ) (hj : 0 < j) (wt : V.obj.DRWeights j ((j : ℤ)+1)) :
    ∃ e : D.obj V ⟶ D.obj V, ∀ p, (T p).Step j e

end

namespace Palette

variable (S : Palette D) {i : U ⟶ V} {q : V ⟶ W}

lemma right (seq : Coeff.Designated i.hom q.hom) :
    W.obj.DRWeights 0 1 := by
  obtain m | l := seq.cases
  · exact m.mono le_rfl (by decide)
  · exact l.2.2.2.effective.drWeights

/-- Choose the section on the first step using the split projection
from lower cutoff and a lift downstairs, and extend on a complement. -/
public theorem splitting (seq : Coeff.Designated i.hom q.hom) :
    ∃ d : Splitting (D.map i) (D.map q),
      ∀ p j, (S.T p).Filtered j d.r ∧ (S.T p).Filtered j d.s := by
  obtain ⟨⟨d⟩, r, hr⟩ := S.split i q seq
  obtain ⟨h, hh⟩ := S.base _ (right seq)
  let z := h ≫ r ≫ S.rise V + (𝟙 _ - h ≫ S.rise W) ≫ d.s
  have ok : z ≫ D.map q = 𝟙 _ := by
    unfold z
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, hr, Category.assoc,
      d.s_p, Category.comp_id, add_sub_cancel]
  refine ⟨.adjust d.r z d.i_r ok d.zero d.ses.kernel, fun p => (S.T p).first seq _ ?_⟩
  change (S.T p).Filtered 0 z
  unfold z
  intro x hx
  rw [Functor.map_add, Preadditive.comp_add, (S.T p).pen.map_comp _ d.s,
    Functor.map_sub, (S.T p).pen.map_id, ← Category.assoc _ _ ((S.T p).pen.map d.s),
    Preadditive.comp_sub, Category.comp_id, (hh p).left x hx, sub_self, Limits.zero_comp,
    add_zero, ← Category.assoc h, Functor.map_comp, ← Category.assoc]
  exact (S.lands V p).pre _

def Ready (V : Primary) (j : ℕ) : Prop :=
  ∃ e : D.obj V ⟶ D.obj V, ∀ p, (S.T p).Step j e

lemma ready_band (m : ℕ) (wt : V.obj.DRWeights m ((m : ℤ)+1)) :
    S.Ready V j := by
  rcases lt_trichotomy j m with h|rfl|h
  · exact ⟨0, fun p => by
      unfold Tint.Step
      rw [Functor.map_zero]
      exact .zero (V.flag_bot p wt (by omega))⟩
  · obtain rfl | pos := Nat.eq_zero_or_pos j
    · obtain ⟨_, k⟩ := S.base _ wt
      exact ⟨_, k⟩
    · exact S.band _ j pos wt
  · exact ⟨𝟙 _, fun p => by
      unfold Tint.Step
      rw [(S.T p).pen.map_id]
      exact .full (V.flag_top p wt (by omega))⟩

lemma ready_iso (e : U.obj ≅ V.obj) (h : S.Ready U j) :
    S.Ready V j := by
  let f : V ⟶ U := ⟨e.inv⟩
  let g : U ⟶ V := ⟨e.hom⟩
  have eq : f ≫ g = 𝟙 _ := by
    ext : 1
    exact e.inv_hom_id
  obtain ⟨d,b⟩ := h
  refine ⟨D.map f ≫ d ≫ D.map g, fun p => ?_⟩
  unfold Tint.Step
  rw [Functor.map_comp, Functor.map_comp]
  refine (b p).retract ((S.T p).filtered_map j f) ((S.T p).filtered_map j g) ?_
  rw [← Functor.map_comp, ← Functor.map_comp, eq, D.map_id, (S.T p).pen.map_id]

lemma ready_pair
    (l : D.obj V ⟶ D.obj U) (g : D.obj U ⟶ D.obj V)
    (r : D.obj V ⟶ D.obj W) (s : D.obj W ⟶ D.obj V)
    (eq : l ≫ g + r ≫ s = 𝟙 _)
    (ok : ∀ p,
      (S.T p).Filtered j l ∧ (S.T p).Filtered j g ∧
      (S.T p).Filtered j r ∧ (S.T p).Filtered j s)
    (m : S.Ready U j) (n : S.Ready W j) :
    S.Ready V j := by
  obtain ⟨d,c⟩ := m
  obtain ⟨e,b⟩ := n
  refine ⟨l ≫ d ≫ g + r ≫ e ≫ s, fun p => ?_⟩
  unfold Tint.Step
  simp only [Functor.map_add, Functor.map_comp]
  obtain ⟨L,G,R,Z⟩ := ok p
  refine (c p).pair (b p) L G R Z ?_
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, eq, (S.T p).pen.map_id]

lemma ready_designated (seq : Coeff.Designated i.hom q.hom)
    (m : S.Ready U j) (n : S.Ready W j) : S.Ready V j := by
  obtain ⟨d,h⟩ := S.splitting seq
  exact S.ready_pair _ _ _ _ d.total (fun p =>
    ⟨(h p j).1, (S.T p).filtered_map j _, (S.T p).filtered_map j _, (h p j).2⟩) m n

variable [D.Additive]

lemma ready_sum (m : S.Ready U j) (n : S.Ready W j) :
    S.Ready (U.sum W) j := by
  let l : U.sum W ⟶ U := ⟨Coeff.fst _ _⟩
  let r : U.sum W ⟶ W := ⟨Coeff.snd _ _⟩
  let g : U ⟶ U.sum W := ⟨Coeff.inl _ _⟩
  let s : W ⟶ U.sum W := ⟨Coeff.inr _ _⟩
  have eq : l ≫ g + r ≫ s = 𝟙 _ := by
    ext : 1
    exact Coeff.fst_inl_add_snd_inr ..
  refine S.ready_pair (D.map l) (D.map g) (D.map r) (D.map s) ?_ (fun p =>
    ⟨(S.T p).filtered_map j _, (S.T p).filtered_map j _,
     (S.T p).filtered_map j _, (S.T p).filtered_map j _⟩) m n
  rw [← D.map_comp, ← D.map_comp, ← D.map_add, eq, D.map_id]

/-- Integral step projector by induction over the primary alphabet. -/
public theorem step (V : Primary) (j : ℕ) :
    ∃ e : D.obj V ⟶ D.obj V, ∀ p, (S.T p).Step j e := by
  change S.Ready V j
  induction V using Primary.induction with
  | low V h => exact S.ready_band 0 h.isLow.effective.drWeights
  | sticker V h _ =>
    obtain ⟨m,_,w⟩ := h.weights
    exact S.ready_band m w
  | stamp U V W i q h m n =>
    exact S.ready_designated (i := ⟨i⟩) (q := ⟨q⟩) h.designated m n
  | sum _ _ m n => exact S.ready_sum m n
  | iso _ _ e m => exact S.ready_iso e m

end Palette
end
end BSD.P4.Zest

end OAI.NumberTheory.BirchSwinnertonDyer
