module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Recovery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic

/-!
# Mosaic rule for depth tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open Filter MeasureTheory Reading VerticalSystem
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
local notation "R" => AinfC p
variable {a : Apt N} {t : ℝ} {r : Reading p X} {f : Plane → ℝ}

open scoped RealInnerProductSpace

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]

lemma mosaic (c : LocalScene p N)
    (hr : r.Valid) (hf : IsDepth f) (hf0 : f 0 ≤ 0)
    (a t) (v : Plane) (hlip : ∀ q q', (f q)⁺ ≤ (f q')⁺ + |⟪v,q-q'⟫|)
    {L : Type} [Finite L] (b : L → Bool) (x y : L → X) :
    (c.test a t r f).pull (fun l => if b l then x l else y l) ≤
      (c.D.record (0,t) b ⊔ c.D.record (a.atTime t v) b ⊔ c.D.record (a.atTime t (-v)) b) ⊔
      (c.test a t r f).pull x ⊔ (c.test a t r f).pull y := by
  rcases isEmpty_or_nonempty L with _|_
  · exact (Subsingleton.elim ..).le
  have step {z v : State c.D.data L} (h : ∀ s, v ≤ s → z ≤ s) : z ≤ v := h _ le_rfl
  refine step fun s hs => ?_
  simp only [sup_le_iff,local_iff hr hf,← c.held_iff] at hs
  obtain ⟨⟨⟨⟨hb,hp⟩,hn⟩,hx⟩,hy⟩ := hs
  let S := c.spectrum s
  let z (l) := (b l,x l,y l)
  let m (i : Bool × X × X) := if i.1 then i.2.1 else i.2.2
  have hz : c.Held s (0,t) z :=
    LocalScene.held_prod.mpr ⟨hb, LocalScene.held_prod.mpr ⟨hx.1,hy.1⟩⟩
  refine (local_iff hr hf).mpr ⟨hz.comp m,fun q _ => ?_⟩

  obtain ⟨_,_,k,u,he⟩ := hr.model' (f q)
  have model (w) (q' : Plane) (d : ℝ) (hd : d ≤ f q) :
      ENNReal.ofReal d ≤ S.profile a t w r q' ↔
      ∀ i, ENNReal.ofReal d ≤ S.digitProfile a (k i) (S.evalDigit t w (u i)) q' := by
    simp only [← S.profile_digit]
    exact Capacity.depth_model (e:=fun _ => d) _ hr (fun _ => valid_digit ..) (he _ hd)
  refine (model (m ∘ z) q _ le_rfl).mpr (fun i => ?_)
  let g (q : Plane) := |⟪v,q⟫|
  have hg : PolyGuard g := by
    simpa only [inner_neg_left,g,abs_eq_max_neg] using (PolyGuard.linear v).sup (.linear (-v))
  have term (w) (hw : S.Accepts a t w r f) (e : Bool → R) :
      ENNReal.ofReal (f q) ≤ S.digitProfile a (k i)
        (S.evalDigit t w (u i) * S.evalDigit t b e) q := by
    refine (S.cutData t a).guard_mul hg (fun q' => ?_) (fun q' => ?_)
    · refine (model w q' _ (sub_le_self _ (abs_nonneg _))).mp ?_ i
      refine (depth_ofReal_le.mpr (sub_le_iff_le_add.mpr
        ((le_posPart _).trans (hlip q q')))).trans ?_
      by_cases hq : q' = 0
      · simp [hq,ENNReal.ofReal_of_nonpos hf0]
      exact hw.2 q' hq
    · have h (v) (hv : c.Held s (a.atTime t v) b) :
          ENNReal.ofReal ⟪v,q'⟫ ≤ S.digitProfile a (k i) (S.evalDigit t b e) q' := by
        rw [← S.profile_digit]
        exact (S.baseline hb hv q').le_depth (valid_digit ..)
      refine (ENNReal.ofReal_le_ofReal (min_le_right _ (g q'))).trans ?_
      dsimp only [g]
      rw [abs_eq_max_neg,← inner_neg_left,ENNReal.ofReal_max]
      exact max_le (h _ hp) (h _ hn)
  let e (v : Bool) (i : Bool) : R := if i = v then 1 else 0
  let X₁ (i : Bool × X × X) := i.2.1
  let X₂ (i : Bool × X × X) := i.2.2
  have eq : u i ∘ m =
      (u i ∘ X₁) * (e true ∘ Prod.fst) + (u i ∘ X₂) * (e false ∘ Prod.fst) := by
    apply funext; rintro ⟨(_|_),_,_⟩ <;> simp [m,e,X₁,X₂]
  rw [S.evalDigit_comp hz,eq,map_add]
  simp only [S.evalDigit_mul hz,← S.evalDigit_comp hz]
  exact (le_min (term _ hx _) (term _ hy _)).trans ((S.cutData t a).digitProfile_add ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
