module

public import OAI.NumberTheory.Langlands.Price.Scan
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.DG.Exact

/-! Sampling heart readings at slowly perturbed floors. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence

open CategoryTheory

open Filter Topology DG

section

variable {I : Type} {U : UFrame I} {b : ℝ}

/-- Predicates true for sufficiently slow approaches to the floor from above. -/
def Ultimately (U : UFrame I) (b : ℝ) (p : (I → ℝ) → Prop) : Prop :=
  ∃ v : I → ℝ, Tendsto v U.f (𝓝 b) ∧
    ∀ w, Tendsto w U.f (𝓝 b) → (∀ᶠ i in U.f, v i ≤ w i) → p w

theorem Ultimately.and {p q} (hp : Ultimately U b p) (hq : Ultimately U b q) :
    Ultimately U b (fun w => p w ∧ q w) := by
  obtain ⟨v, hv, f⟩ := hp
  obtain ⟨x, hx, g⟩ := hq
  refine ⟨fun i => max (v i) (x i), by simpa using hv.max hx,
    fun w hw l => ⟨f w hw ?_, g w hw ?_⟩⟩
  · exact l.mono fun _ h => (le_max_left ..).trans h
  · exact l.mono fun _ h => (le_max_right ..).trans h

theorem Ultimately.exists {p} (hp : Ultimately U b p) :
    ∃ w, Tendsto w U.f (𝓝 b) ∧ p w :=
  let ⟨v, hv, f⟩ := hp
  ⟨v, hv, f v hv (.of_forall fun _ => le_rfl)⟩

end

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {P : BUP.Prices C} [BUP.Law] [U.CI]

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

theorem sample_readIm (m : K.MatchesNow P)
    {wi : ∀ i, (C i).Obj → G} (hwi : ∀ i, IsCharge (C := (C i).triCat) (wi i))
    {w : K.cat.Obj → G} (hw : IsCharge (C := K.cat.triCat) w)
    (lim : ∀ X : K.pre.Obj, Tendsto (fun i => wi i (X.1 i)) U.f (𝓝 (w (K.ob X))))
    (b : ℝ) {X Y : K.pre.Obj} (f : X ⟶ Y) :
    Ultimately U b fun c =>
      Tendsto (fun i => (P i).readIm (wi i) (c i) ((K.eval i).h.map f)) U.f
        (𝓝 ((K.nowPrice P m.priced).readIm w b (K.q.h.map f))) := by
  let := m.valid.pre_stable
  obtain ⟨Z, g, t⟩ := K.pre.triCat.cone f
  have z := m.aligned_now Z
  obtain ⟨v, hv, -, r⟩ := m.slow_cut z (b + 1)
  refine ⟨fun i => v i - 1, by simpa using hv.sub_const 1, fun c hc l => ?_⟩
  let d := fun i => c i + 1
  have cut := r d (hc.add_const _) (l.mono fun _ hi => sub_le_iff_le_add.mp hi)
  dsimp only
  erw [(K.nowPrice P m.priced).readIm_eq hw b (K.q.exact t), hw.iso cut.lower.some]
  refine ((lim Y).sub (lim (m.run (z.lower d)))).congr' (.of_forall ?_)
  intro i
  exact ((P i).readIm_eq (hwi i) (c i) ((K.eval i).exact t)).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
