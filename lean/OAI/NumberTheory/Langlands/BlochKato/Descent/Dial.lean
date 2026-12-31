module

public import OAI.NumberTheory.Langlands.CellFrame.FramePoint
public import OAI.NumberTheory.Langlands.ConeDefs
public import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.Biscore.BiscoreOps
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Finite heat dials

A finite frame together with an injective list of weights.
Coarsening an opposite pair into such frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Set _root_.Filter Topology MeasureTheory

variable (E : Type) [CompleteLattice E]

structure Dial where
  ι : Type
  [finite : Fintype ι]
  frame : CellFrame E ι
  f : ι → ℝ
  inj : Function.Injective f

attribute [instance] Dial.finite

variable {E}

namespace Dial

variable (d : Dial E)

def north (t) := {i | t ≤ d.f i}

variable [Ranked E] [CutOK E]

def up := d.frame.point d.f
def down := d.frame.point (-d.f)

/-- Positive cuts come from closed upper cuts of a given heat. -/
def Trims (x y : Score2 E) : Prop := ∀ t,
  let a := d.up.ge t
  let b := d.down.gt (-t)
  (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤) ∨ ∃ r, a = x.ge r ∧ b = y.gt (-r)
lemma ge_up (t) : d.up.ge t = d.frame (d.north t) := rfl

lemma gt_down (t) : d.down.gt (-t) = d.frame (d.north t)ᶜ := by
  rw [down,d.frame.gt_point]
  congr 1; ext; simp [north]

lemma opp_iff (x y : Score2 E) : ConeOpposite x y ↔ x.toScore + y.toScore = 0 := by
  rw [ConeOpposite, Score2.coneAdd_eq, ← Score2.toScore_injective.eq_iff]
  rw [Score2.toScore_add, Score2.toScore_zero]

lemma opposite : ConeOpposite d.up d.down := by
  rw [opp_iff]
  apply Biscore.opp_of_cuts
  intro t
  rw [ge_up, gt_down, isCompl_iff, disjoint_iff, codisjoint_iff, ← d.frame.inter,
      ← d.frame.union]
  simp

lemma isCompl {x y : Score2 E} (h : ConeOpposite x y) (t : ℝ) :
    IsCompl (x.ge t) (y.gt (-t)) := by
  exact Biscore.isCompl (L:=E) ⟨x,y,(opp_iff ..).mp h⟩ t

private lemma pull {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] (G : Grid Ω E)
    {ι : Type} (f : Ω → ι)
    (h : ∀ s, ∃ e, UpperEvent e ∧ e =ᵐ[G.law] (f ⁻¹' s)) :
    ∃ A : CellFrame E ι, ∀ s e, UpperEvent e → e =ᵐ[G.law] (f ⁻¹' s) → A s = G.cut e := by
  choose l u m using h
  have c s e v p := G.cut_congr (u s) (t:=e) v ((m s).trans p)
  refine ⟨⟨⟨⟨⟨fun s => G.cut (l s), ?_⟩, ?_⟩, ?_, ?_⟩⟩, fun s e v p => c s e v p.symm⟩
  · exact fun s t => (c (s ∪ t) _ ((u s).union (u t)) ((m s).union (m t)).symm).trans
      (G.cut_union (u s) (u t))
  · exact fun s t => (c (s ∩ t) _ ((u s).inter (u t)) ((m s).inter (m t)).symm).trans
      (G.cut_inter (u s) (u t))
  · exact (c ⊤ _ .univ .rfl).trans G.cut_univ
  · exact (c ⊥ _ .empty .rfl).trans G.cut_empty

private lemma liftEvent (μ : Measure (ℝ × ℝ)) (hμ : ∀ᵐ p ∂μ, p.1 + p.2 = 0)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    ∃ e, UpperEvent e ∧ e =ᵐ[μ] s := by
  refine ⟨{p | 0 < p.1 + p.2} ∪ ({p | p.1 + p.2 = 0} ∩ s), ⟨?_,?_⟩,?_⟩
  · exact (measurableSet_lt measurable_const (by fun_prop)).union
      ((measurableSet_eq_fun (by fun_prop) measurable_const).inter hs)
  · rintro p q ⟨a,b⟩ (e|⟨e,g⟩)
    · exact .inl (lt_of_lt_of_le e (add_le_add a b))
    · change p.1 + p.2 = 0 at e
      rcases (show 0 ≤ q.1 + q.2 by linarith).lt_or_eq with u|u
      · exact .inl u
      · have : p = q := Prod.ext (by linarith) (by linarith)
        subst p
        exact .inr ⟨e, g⟩
  · filter_upwards [hμ] with p hp
    change (0 < p.1 + p.2 ∨ p.1 + p.2 = 0 ∧ s p) = s p
    simp [hp]

lemma cutDial {x y : Score2 E} (h : ConeOpposite x y) (n : ℕ) :
    ∃ d : Dial E, d.up = x.binApprox n ∧ d.Trims x y := by
  let G := x.pairGrid y
  have a : G.Realizes x Prod.fst := x.realizes_fst y
  have b : G.Realizes y Prod.snd := x.realizes_snd y
  have e : ∀ᵐ p ∂G.law, p.1 + p.2 = 0 :=
    ((a.add b).eq_iff G.realizes_zero).mp ((opp_iff ..).mp h)
  let := (Score.finite_range_roundDown n).fintype
  let f (p : ℝ × ℝ) : range (Score.roundDown n) := ⟨_,p.1,rfl⟩
  have mf : Measurable f :=
    ((Score.monotone_roundDown n).measurable.comp measurable_fst).subtype_mk
  obtain ⟨A,m⟩ := pull G f fun _ =>
    liftEvent _ e (mf (toFinite _).measurableSet)
  let d : Dial E := ⟨_,A,Subtype.val,Subtype.val_injective⟩
  refine ⟨d,?_,?_⟩
  · apply Score2.ext
    funext t
    rw [ge_up]
    have r : G.Realizes (x.binApprox n) (fun p => Score.roundDown n p.1) :=
      a.map _ (Score.monotone_roundDown n)
    exact (m _ _ (r.event_ge t) .rfl).trans (r.cut_ge t)
  intro t
  rw [ge_up,gt_down]
  let r := (⌈t * (n+1)⌉ : ℝ) / (n+1)
  have iff (p : ℝ × ℝ) : f p ∈ d.north t ↔
      r ≤ max (-n:ℝ) (min n p.1) := Score.roundDown_ge_iff ..
  have onto : Function.Surjective f := by rintro ⟨_,p,rfl⟩; exact ⟨(p,0),rfl⟩
  by_cases h : r ≤ -n
  · left
    have : d.north t = univ := eq_univ_of_forall fun i => by
      obtain ⟨p,rfl⟩ := onto i
      exact (iff p).mpr (le_max_of_le_left h)
    simp [this]
  right
  simp only [le_max_iff,h,false_or,le_min_iff] at iff
  by_cases k : r ≤ n
  · simp only [k,true_and] at iff
    right
    refine ⟨r,(m (d.north t) _ (a.event_ge r) (Eventually.of_forall fun p => propext (iff p).symm)).trans
      (a.cut_ge r), (m (d.north t)ᶜ _ (b.event_gt (-r)) ?_).trans (b.cut_gt _)⟩
    filter_upwards [e] with p hp
    change (-r < p.2) = (f p ∉ d.north t)
    rw [iff]
    exact propext (by constructor <;> intro z <;> linarith)
  · left
    have : d.north t = ∅ := eq_empty_of_forall_notMem fun i => by
      obtain ⟨p,rfl⟩ := onto i
      simp [iff,k]
    simp [this]

lemma exists_approx {x y : Score2 E} (h : ConeOpposite x y) :
    ∃ d : ℕ → Dial E, (∀ n, (d n).Trims x y) ∧
      Tendsto (fun n => (d n).up) atTop (𝓝 x) := by
  choose d e m using cutDial h
  exact ⟨d,m, by simp only [e]; exact x.tendsto_binApprox⟩

end Dial
end Descent
end OAI.NumberTheory.Langlands.BlochKato
