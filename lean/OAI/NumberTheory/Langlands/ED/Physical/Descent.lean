module

public import OAI.NumberTheory.Langlands.ED.Euler
public import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.Section.Completion

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open scoped ComplexConjugate

universe u
variable {d : Type} [Fintype d] {D E : Set (Width d)}

private lemma walk (n : ℕ) :
    ∃ l : List d, (l.map ED.axis).sum = n • Section.ample d := by
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨l ++ Finset.univ.toList, by rw [succ_nsmul]; simp [h,Section.ample]⟩

lemma descend (hd : IsDomain D) (he : Upper E) (p : Width d → Prop)
    (step : ∀ W ∈ D, ∀ i, p (W + ED.axis i) → p (W + ED.axis i + ED.axis i) → p W)
    (ok : ∀ W ∈ D, W ∈ E → p W) (W) (hw : W ∈ D) :
    p W := by
  have aux (l : List d) (V) (hv : V ∈ D) (h : V + (l.map ED.axis).sum ∈ E) : p V := by
    induction l generalizing V with
    | nil => exact ok V hv (by simpa using h)
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons, ← add_assoc] at h
      apply step _ hv i (ih _ (hd.axis hv i) h)
      apply ih _ (hd.axis (hd.axis hv i) i)
      rw [add_right_comm]
      exact he.domain.axis h i
  obtain ⟨V,hv⟩ := he.nonempty
  obtain ⟨n,hn⟩ := ((Section.ample_positive d).eventually_nsmul_sub (V - W)).exists
  obtain ⟨l,hl⟩ := walk (d := d) n
  apply aux l W hw
  rw [hl]
  apply he.up hv
  rw [show W + n • Section.ample d - V = n • Section.ample d - (V - W) by abel]
  exact hn.nonneg

omit [Fintype d] in
private lemma axis_rect {P : Matrix d d ℂ → ℂ} (h : Rect P) (W : Width d) (i : d) :
    P W.mat + P (W + ED.axis i + ED.axis i).mat =
    P (W + ED.axis i).mat + P (W + ED.axis i).mat := by
  unfold ED.axis
  rw [add_assoc, ← add_smul,Width.mat_add,Width.mat_add,Width.mat_smul,Width.mat_smul,
    Width.mat_sq,h.aff,h.aff,Rat.cast_add]
  ring

variable [Division] {C : Ac.{u}} {T : Target C} {f : C → ℝ} {A : Diagram d C}

lemma layer_prop (ht : T.Effective) (hf : AdditiveFor T f) (ha : IsPencil T D A)
    (he : Upper E) {P} (hp : IsEuler f E A P) : IsEuler f D A P where
  toRect := hp.toRect
  agrees := by
    change ∀ W ∈ D, P W.mat = _
    refine descend ha.domain he _ (fun W hw i a b => ?_) (fun W _ g => hp.agrees W g)
    have l := axis_rect hp.toRect W i
    rw [a,b] at l
    have h := congrArg Complex.ofReal (hf (ha.pencil W hw i))
    rw [hf.bip ht,Complex.ofReal_add,Complex.ofReal_add] at h
    exact add_right_cancel (l.trans h)

def Layered (D : Set (Width d)) : Prop := ∃ E, Upper E ∧ E ⊆ D

lemma Layered.euler [PencilExtension.{u}] (l : Layered D) (ht : T.Effective)
    (hf : AdditiveFor T f) (ha : IsPencil T D A) :
    IsEuler f D A (ED.euler f D A) := by
  obtain ⟨E,he,s⟩ := l
  exact isEuler_of_exists ⟨_,layer_prop ht hf ha he ((ha.mono he.domain s).isEuler ht he hf)⟩

lemma Layered.unique (l : Layered D)
    {P Q} (hp : IsEuler f D A P) (hq : Poly Q)
    (h : ∀ W ∈ D, Q W.mat = f (A W)) : P = Q := by
  obtain ⟨E,he,s⟩ := l
  have g : IsEuler f E A P := ⟨hp.toRect,fun W hw => hp.agrees W (s hw)⟩
  exact g.eq_of_eval he hq (fun W hw => h W (s hw))

end OAI.NumberTheory.Langlands.ED.Physical
