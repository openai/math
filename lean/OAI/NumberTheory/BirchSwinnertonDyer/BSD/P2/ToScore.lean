module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Add
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Add

/-!
Embedding simple scores as scores when the lattice is complete.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.SimpleScore
open Set Filter Topology

variable {L : Type*} [CompleteLattice L]
variable (f g : SimpleScore L) {a b : ℝ}

def toScore : Score L where
  level := f.level
  left a := by
    refine le_antisymm (le_iInf₂ fun _ h => f.antitone h.le) ?_
    obtain ⟨b,hb,hba⟩ := ((f.left a).and self_mem_nhdsWithin).exists
    exact iInf₂_le_of_le b hba hb.le
  exhaustive :=
    let ⟨a,h⟩ := f.exhaustive
    top_unique (le_iSup_of_le a h.ge)
  separates :=
    let ⟨a,h⟩ := f.separates
    bot_unique (iInf_le_of_le a h.le)

@[simp] theorem level_toScore (a) : f.toScore.level a = f.level a := rfl

@[simp] theorem strict_toScore (a) : f.toScore.strict a = f.strict a :=
  le_antisymm (iSup₂_le fun _ => f.level_le_strict)
    ((strict_le_iff ..).mpr fun _ h => f.toScore.level_le_strict h)

@[simp] theorem toScore_le_toScore : f.toScore ≤ g.toScore ↔ f ≤ g := Iff.rfl

theorem toScore_injective : Function.Injective (toScore (L := L)) :=
  fun _ _ h => le_antisymm ((toScore_le_toScore ..).mp h.le) ((toScore_le_toScore ..).mp h.ge)

@[simp] theorem toScore_inj : f.toScore = g.toScore ↔ f = g := toScore_injective.eq_iff

@[simp] theorem toScore_const (a) : (const a : SimpleScore L).toScore = Score.const a := rfl

@[simp] theorem toScore_zero : (0 : SimpleScore L).toScore = 0 := rfl

@[simp] theorem toScore_shift (a) : (f.shift a).toScore = f.toScore.shift a := rfl

@[simp] theorem toScore_scale (a) : (f.scale a).toScore = f.toScore.scale a := by
  unfold scale Score.scale
  split <;> rfl

@[simp] theorem toScore_op : f.op.toScore = f.toScore.op := by ext; simp

@[simp] theorem toScore_inf [Score.HasGap L] :
    (f ⊓ g).toScore = f.toScore ⊓ g.toScore := rfl

@[simp] theorem toScore_sup [Score.HasGap L] :
    (f ⊔ g).toScore = f.toScore ⊔ g.toScore := rfl

@[simp] theorem toScore_add [Score.HasGap L] :
    (f + g).toScore = f.toScore + g.toScore :=
  (Score.add_eq_iff'.mpr (fun _ _ =>
    ⟨inf_le_level_add le_rfl,level_add_le_sup le_rfl⟩)).symm

theorem bounded_toScore : f.toScore.Bounded :=
  let ⟨a,b,h₁,h₂⟩ := f.bounded
  ⟨a,b,h₁,h₂⟩

theorem toScore_map {K : Type*} [CompleteLattice K] (φ : L → K)
    (h : IsMap φ) (h' : Score.IsMap φ) :
    (f.map φ h).toScore = f.toScore.map φ h' := rfl

end BSD.P2.SimpleScore

namespace BSD.P2.Score
open Set Filter

variable {L : Type*} [CompleteLattice L] (f : Score L)

def IsSimple : Prop := (range f.level).Finite

theorem exists_fits (hf : f.IsSimple) : ∃ s, SimpleScore.Fits f.level s := by
  classical
  let A (x : L) := {a | x ≤ f.level a}
  have hr : (range f.level).Finite := hf
  refine ⟨hr.toFinset.image (fun x => sSup (A x)), ?_⟩
  intro a b hab h
  refine le_antisymm ?_ (f.antitone hab)
  by_cases hn : f.level a ≤ ⊥
  · exact hn.trans bot_le
  have hbdd : BddAbove (A (f.level a)) := by
    have : ¬∀ c, f.level a ≤ f.level c :=
      fun hall => hn (by rw [← f.separates]; exact le_iInf hall)
    obtain ⟨c,hc⟩ := not_forall.mp this
    exact ⟨c,fun _ hx => le_of_not_gt fun hlt =>
      hc (le_trans hx (f.antitone hlt.le))⟩
  have ha : a ∈ A (f.level a) := le_rfl
  have hb := h _ (Finset.mem_image_of_mem _ (hr.mem_toFinset.mpr ⟨a,rfl⟩)) (le_csSup hbdd ha)
  rw [f.left b]
  refine le_iInf₂ fun c hc => ?_
  obtain ⟨d,hd,hcd⟩ := exists_lt_of_lt_csSup ⟨a,ha⟩ (hc.trans_le hb)
  exact le_trans hd (f.antitone hcd.le)

def simpleOfFits {s} (h : SimpleScore.Fits f.level s) : SimpleScore L where
  level := f.level
  antitone := f.antitone
  exhaustive := by
    obtain ⟨a,ha⟩ := ((eventually_all_finset s).mpr fun c _ => eventually_le_atBot c).exists
    refine ⟨a,top_unique ?_⟩
    rw [← f.exhaustive]
    refine iSup_le fun b => ?_
    rcases le_total a b with hab|hba
    · exact f.antitone hab
    · exact (h hba fun c hc _ => ha c hc).le
  separates := by
    obtain ⟨a,ha⟩ := ((eventually_all_finset s).mpr fun c _ => eventually_gt_atTop c).exists
    refine ⟨a,bot_unique ?_⟩
    rw [← f.separates]
    refine le_iInf fun b => ?_
    rcases le_total b a with hba|hab
    · exact f.antitone hba
    · exact (h hab fun c hc hac => ((ha c hc).not_ge hac).elim).le
  exists_fit := ⟨_,h⟩

theorem isSimple_of_fits {s} (h : SimpleScore.Fits f.level s) : f.IsSimple :=
  (f.simpleOfFits h).finite_range

def toSimple (hf : f.IsSimple) : SimpleScore L := f.simpleOfFits (f.exists_fits hf).choose_spec

@[simp] theorem level_toSimple (hf : f.IsSimple) (a) : (f.toSimple hf).level a = f.level a := rfl

@[simp] theorem toScore_toSimple (hf : f.IsSimple) : (f.toSimple hf).toScore = f := rfl

@[simp] theorem isSimple_toScore (g : SimpleScore L) : g.toScore.IsSimple := g.finite_range

@[simp] theorem toSimple_toScore (g : SimpleScore L) :
    g.toScore.toSimple (isSimple_toScore g) = g := rfl

end BSD.P2.Score

end OAI.NumberTheory.BirchSwinnertonDyer
