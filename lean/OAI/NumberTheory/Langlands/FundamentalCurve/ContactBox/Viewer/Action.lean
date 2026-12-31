module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer.Montage

/-!
# Products on enlarged actual experiments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    [SecondCountableTopology K] {I : Type} [Fintype I]
    {S : Site K} {E : Engine S} {ι : Type} {U : UFrame ι} {V : ι → Tray K I}

open LocalLaw

variable (X : Viewer E U V) (w : Shape I)

/-- Products in the enlarged film itself. -/
inductive Act : I → I → Light K → RMap (X.film w).L → Prop where
  | test {i j r} (a : Signal U V i j r) (h : i = j → r.val.Away) :
      Act i j r.val ((X.film w).act a)
  | zero (i j) : Act i j 0 1
  | add {i j F G T T'} : Act i j F T → Act i j G T' → Act i j (F+G) (T*T')
  | reverse {i j F T} : Act i j F T → Act j i F.back T

structure Laws : Prop where
  edge {i j} (ne : i ≠ j) {F T} : X.Act w i j F T → T.pre ⊥ = X.slit w ne F
  self {i F T} : X.Act w i i F T → T.pre ⊥ = (X.film w).axis i (S.depth F)
  slide {i j} (ne : i ≠ j) {G T} : X.Act w i j G T →
    ∀ F, T.img (X.slit w ne (F+G)) ≤ X.slit w ne F

variable {X w} {i j : I} {F : Light K} {T : RMap (X.film w).L}

section
variable [U.CI] [HasRoll]

lemma Act.stage (a : X.Act w i j F T) :
    ∃ R : (E.street U V).Action, E.Play i j F R ∧
      ∀ x, X.pad w ((R.act w).pre x) = T.pre (X.pad w x) := by
  induction a with
  | test a h => exact ⟨_,.test _ _ _ a h,X.pad_pre a⟩
  | zero => exact ⟨_,.zero ..,fun _ => rfl⟩
  | reverse _ ih =>
    obtain ⟨R,e,p⟩ := ih
    exact ⟨R,e.reverse,p⟩
  | add _ _ ih ig =>
    obtain ⟨_,e,p⟩ := ih
    obtain ⟨_,e',p'⟩ := ig
    exact ⟨_,e.add e',fun x => (p' _).trans (congrArg _ (p x))⟩

lemma catalog_laws [T2Space K] (c : Catalog U V) : X.Laws w where
  edge ne _ _ a := by
    obtain ⟨R,e,p⟩ := a.stage
    erw [← map_bot (X.pad w), ← p]
    exact X.pad_slit ne c ((E.laws c).product ne e) w
  self a := by
    obtain ⟨R,e,p⟩ := a.stage
    erw [← map_bot (X.pad w), ← p, ← X.pad_axis]
    exact congrArg _ (congrArg (fun m => Street.Mark.val m w) ((E.laws c).self e))
  slide {i j} ne {G T} a F := by
    obtain ⟨A,h,_⟩ := (E.laws c).slit ne F
    obtain ⟨B,k,_⟩ := (E.laws c).slit ne (F+G)
    obtain ⟨R,e,p⟩ := a.stage
    rw [← X.pad_slit ne c h, ← X.pad_slit ne c k, T.gc, ← p]
    exact OrderHomClass.monotone _ (((R.act w).gc ..).mp ((E.laws c).slide ne e h k w))

end

variable {κ : Type} {U' : UFrame κ} {V' : κ → Tray K I}
    {Y : Viewer E U' V'} {p : Supplement U V U' V'}
    (m : X.Montage Y p w)

namespace Montage

lemma act (a : X.Act w i j F T) :
    ∃ T', Y.Act w i j F T' ∧
      ∀ {x y}, m.matchCut x y → m.matchCut (T.pre x) (T'.pre y) := by
  induction a with
  | test a h => exact ⟨_,.test (p.up a) h,m.pre a⟩
  | zero => exact ⟨_,.zero ..,fun h => h⟩
  | reverse _ ih =>
    obtain ⟨_,e,q⟩ := ih
    exact ⟨_,e.reverse,q⟩
  | add _ _ ih ig =>
    obtain ⟨_,e,q⟩ := ih
    obtain ⟨_,e',q'⟩ := ig
    exact ⟨_,e.add e',fun h => q' (q h)⟩

lemma le {x y x' y'} (h : m.matchCut x y) (k : m.matchCut x' y') : x ≤ x' ↔ y ≤ y' := by
  rw [← gap_eq_zero, ← gap_eq_zero, gap,m.rank h,m.rank (m.inf h k)]
  rfl

lemma eq {x y x' y'} (h : m.matchCut x y) (k : m.matchCut x' y') : x = x' ↔ y = y' := by
  rw [le_antisymm_iff,le_antisymm_iff,m.le h k,m.le k h]

include m in
lemma laws (h : Y.Laws w) : X.Laws w where
  edge ne _ _ a := by
    obtain ⟨_,e,q⟩ := m.act a
    exact (m.eq (q m.bot) (m.slit ne _)).mpr (h.edge ne e)
  self a := by
    obtain ⟨_,e,q⟩ := m.act a
    exact (m.eq (q m.bot) (m.axis ..)).mpr (h.self e)
  slide ne _ T a F := by
    obtain ⟨v,e,q⟩ := m.act a
    exact (T.gc ..).mpr ((m.le (m.slit ne _) (q (m.slit ne _))).mpr
      ((v.gc ..).mp (h.slide ne e F)))

end Montage
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Viewer
