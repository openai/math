module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Choir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Belfry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Ripple

/-!
# Applying the calibration criterion to a Stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local
open Studio Studio.Lens

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open DC Function Filter Studio.Fabric

theorem solid_cycles {E : Point} {X : DC E.R} (h : X.Polished) (p : X.Nonneg) :
    E.SolidRank (X.cycles 0) where
  stone := Point.Stone.of_bijective (h.stone 0) (E.equivar_linearMap _) p.bij
  finite := ne_top_of_le_ne_top (h.finite 0) (E.length_le_of_injective _ p.inj)

theorem hits_win {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric E.R D} {a d : D} (ha : 0 ≤ a)
    (h : (F.w (d-a)).cx.Van 1) : Ripple.Hits F {a} d := by
  have le : F.den {a} d ≤ F.w d := by
    rw [F.den_singleton ha]; exact F.mono (sub_le_self d ha)
  rw [← F.den_singleton ha] at h
  exact ((Short.ofSES (Sub.cut_ses le)).ses_cycles 0 h).surj

namespace Choir

variable (S : Stage K) {p : ℕ} [Fact p.Prime]

/-- Spectators hot; supports high arguments. -/
def clearDay (i : ℕ) (d : Paint K) : Prop :=
  S.bed.Hot {i}ᶜ d

variable {S} (h : S.Primed)
include h

theorem sheet_solid (M) {L} (fin : Set.Finite L) (reg : (S.F M).Reg L) (d) :
    S.E.SolidRank (sheet (S.F M) L d) :=
  solid_cycles (h.perfect M fin reg d) ((h.loom M).pos.slot L d)

theorem single_mark (M) (i) (a : Pole K) (ha : 0 ≤ a) {d} (hd : clearDay S i d) :
    S.E.SolidRank (sheet (S.F M) {mark i a} d) ∧
    ((S.F M).slot {mark i a} d).Van 1 := by
  have nn : ∀ _ ∈ ({i} : Finset ℕ), 0 ≤ a := fun _ _ => ha
  have hot : S.bed.Hot (((∅ : Finset ℕ) : Set ℕ) ∪ (({i} : Finset ℕ) : Set ℕ))ᶜ d :=
    by simpa using (show S.bed.Hot {i}ᶜ d from hd)
  have van := (h.boost M).upper_marks nn ∅ hot
  have reg := (h.loom M).reg (Forest.marks _ nn)
  rw [marks_singleton] at van reg
  exact ⟨sheet_solid h M (Set.finite_singleton _) reg d, van 1 (by simp)⟩

theorem single (i M) (U : Spot p) {d} (hd : clearDay S i d) (t : ℝ) (ht : 0 ≤ t) :
    S.E.SolidRank (sheet (S.F M) {U.stepper (tack K i) t} d) ∧
    ((S.F M).slot {U.stepper (tack K i) t} d).Van 1 := by
  have nn := map_nonneg (U.stepper (tack K i)) ht
  rw [Spot.stepper_apply,tack_eq] at nn ⊢
  exact single_mark h M i _ (mark_nonneg.mp nn) hd

theorem horizon (i M) (U : Spot p) :
    Horizon (S.F M) (U.stepper (tack K i)) (clearDay S i) where
  shift {d} hd s := by
    rw [Spot.stepper_apply,tack_eq]
    refine Bed.Hot.of_le hd ?_ (fun j hj => ?_)
    · rw [Prod.snd_add,mark_snd,add_zero]
    · have ne : j ≠ i := Set.mem_compl_singleton_iff.mp hj
      rw [Bed.w_add,Bed.shift_mark,Finsupp.single_eq_of_ne ne,add_zero]
  solid hd t ht := (single h i M U hd t ht).1
  van hd t ht := (single h i M U hd t ht).2

theorem pair_mark (i j M) (a : Pole K) (ha : 0 ≤ a) (d) :
    S.E.Firm (sheet (S.F M) {mark i a,mark j a} d) := by
  have nn : ∀ _ ∈ ({i,j} : Finset ℕ), 0 ≤ a := fun _ _ => ha
  have reg := (h.loom M).reg (Forest.marks _ nn)
  rw [marks_insert,marks_singleton] at reg
  exact (sheet_solid h M ((Set.finite_singleton _).insert _) reg d).stone.firm

theorem pair (i j M) (t : ℝ) (ht : 0 ≤ t) (d) :
    S.E.Firm (sheet (S.F M) {timer p (tack K i) t, timer p (tack K j) t} d) := by
  have nn := map_nonneg (timer p (tack K i)) ht
  simp only [timer,Spot.stepper_apply,tack_eq] at nn ⊢
  exact pair_mark h i j M _ (mark_nonneg.mp nn) d

theorem late (i M) (U : Spot p) (t : ℝ) (ht : 0 ≤ t) (d) :
    ∀ᶠ a in (baseScore K).late,
      clearDay S i (d+a) ∧ Ripple.Hits (S.F M) {U.stepper (tack K i) t} (d+a) := by
  have wide : ∀ d, ∀ᶠ a in (baseScore K).late, S.bed.Wide (d+a) :=
    (S.P.baseScore_loud _).late_wide (h.loom M).ok
  let x := U.stepper (tack K i) t
  filter_upwards [wide d, wide (d-x)] with a ha hb
  refine ⟨ha.subset (Set.subset_univ _), hits_win (map_nonneg _ ht) ?_⟩
  have hot : S.bed.Hot ((∅ : Finset ℕ) : Set ℕ)ᶜ (d+a-x) := by
    rw [show d+a-x = d-x+a by abel]
    exact hb.subset (Set.subset_univ _)
  exact (h.loom M).upper ∅ hot 1 (by simp)

omit h
variable {G : ℕ → Globe}

/-- The representation by Lens and compatibility of ambient actions, in the
form used for ripple transfer. -/
def EchoInput (C : Carillon S.spools (tack K) G) (N : Coef) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module S.E.R M)
    (P : _) (f : T S.E.R M ⟶d (S.F N).A),
      (S.F N).Reveals (baseScore K) P f ∧
      ∀ i x, ∃ b : Module.End S.E.R M,
        ∀ z, ((C.act i N).run x).f (f.f z) = f.f ((Lens.map b).f z)

include h

theorem stage (C : Carillon S.spools (tack K) G)
    (works : ∀ i, (G i).Works) (input : ∀ N, EchoInput C N) :
    Belfry C (clearDay S) where
  works := works
  vertical := h.vertical
  horizon i N _ _ := horizon h i N
  probe i N _ _ U t ht := by
    obtain ⟨M,_,_,P,f,r,sync⟩ := input N
    exact Ripple.tested r _ _ _ (sync i) (late h i N U t ht)
  firm p _ i j _ N d t ht := by
    obtain ⟨M,_,_,P,f,r,_⟩ := input N
    exact Ripple.firm r (Eventually.of_forall (fun _ => pair h i j N t ht _))

omit h

theorem fixed (V : Fixed K) (C : Carillon V.stage.spools (tack K) G)
    (reveals : ∀ U, (V.stage.F U).Reveals (baseScore K)
      ((V.P.bar V.b).sat (V.X U)) (T V.E.R (V.M U)).id)
    (sync : Sync V C) :
    ∀ N, EchoInput C N := by
  intro N
  refine ⟨V.M N,inferInstance,(inferInstance : Module V.E.R (V.M N)),_,_,reveals N,fun i x => ?_⟩
  obtain ⟨b,e⟩ := sync i N x
  refine ⟨b,fun z => ?_⟩
  rw [← e]
  rfl
