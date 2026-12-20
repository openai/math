module

public import OAI.NumberTheory.BSD.AG.Deck.Field
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Widths.PullOK

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)

open AG Module

-- Avoid trying to infer Kalg scalar action by restriction from ℂ (performance).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

/-- Map of stages induced by inclusion of subfields of ℂ. -/
abbrev AG.stage.incl (E : Geo) {F K : ShaFiniteness.Amb} (h : F ≤ K) (t : Bool) (J : Scope) :
    AG.Hom (stage E K t J) (stage E F t J) :=
  stage.change E (IntermediateField.inclusion h).toRingHom t J

/-- Represented by a section on L over F, via encoding after extension to Kalg. -/
def AG.Line.Represents {E : Geo} {F : ShaFiniteness.Amb} {t : Bool} {J : Scope}
    (L : Line (stage E F t J)) (h : F ≤ ShaFiniteness.alg) (s : MarkVal) : Prop :=
  ∃ r, L.Section r ∧
    encode (L.pull (stage.incl E h t J)) ((stage.incl E h t J).val r) = s

/-- Ordinary-level marker section of width W defined over F.
Includes validity (raw width, subfield of Kalg, real width or i available,
membership). -/
structure DefinedOrd (E : Geo) (W : Width) (F : ShaFiniteness.Amb) (s : MarkVal) : Prop where
  raw : RawWidth false W
  le_alg : F ≤ ShaFiniteness.alg
  real_or : RealMatrix W ∨ Complex.I ∈ F
  mem : s ∈ sections E false W
  descends : ∃ J, W.In J ∧ (stage.line E (iu F) false J W).Represents le_alg s

class DefinedOrdAPI : Prop where
  pull_line_incl (E) {F K} (h : F ≤ K) (t J) {W} (ho : RealMatrix W ∨ Complex.I ∈ F) :
    (stage.line E (iu F) t J W).pull (stage.incl E h t J) = stage.line E (iu K) t J W
  iff_represents {E W F s} (hW : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
      (ho : RealMatrix W ∨ Complex.I ∈ F) {J} (hJ : W.In J) :
    DefinedOrd E W F s ↔ (stage.line E (iu F) false J W).Represents hF s
  iff_represents_rel {E W F s} (hW : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
      (ho : RealMatrix W ∨ Complex.I ∈ F) {J} (hJ : W.In J)
      {L} (hL : stage.Rel L (stage.line E (iu F) false J W)) :
    DefinedOrd E W F s ↔ L.Represents hF s
  mono {E W F K s} (hs : DefinedOrd E W F s) (h : F ≤ K) (hK : K ≤ ShaFiniteness.alg) :
    DefinedOrd E W K s
  zero {E W F} (hW : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
      (ho : RealMatrix W ∨ Complex.I ∈ F) :
    DefinedOrd E W F 0
  one {E F} (hF : F ≤ ShaFiniteness.alg) :
    DefinedOrd E 0 F 1
  add {E W F s t} (hs : DefinedOrd E W F s) (ht : DefinedOrd E W F t) :
    DefinedOrd E W F (s+t)
  smul {E W F s} (hs : DefinedOrd E W F s) {c : Kalg} (hc : (c : ℂ) ∈ F) :
    DefinedOrd E W F (c • s)
  mul {E W U F s t} (hs : DefinedOrd E W F s) (ht : DefinedOrd E U F t) :
    DefinedOrd E (W+U) F (s*t)
  pull {E W F s} (hs : DefinedOrd E W F s) {A} (hA : AGSubst false false A)
      (hok : PullOK false false A W) (ho : RealMatrix A ∨ Complex.I ∈ F) :
    DefinedOrd E (pullW A W) F (pullM A s)
  definedOrd_markZ (E : Geo) (i : Axis) :
    DefinedOrd E (FMat.outer i.row) ⊥ (markZ E i)
  definedOrd_markX (E : Geo) (i : Axis) :
    DefinedOrd E (2 • FMat.outer i.row) ⊥ (markX E i)
  definedOrd_markY (E : Geo) (i : Axis) :
    DefinedOrd E (3 • FMat.outer i.row) ⊥ (markY E i)
  span (E : Geo) {W F} (hW : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
      (ho : RealMatrix W ∨ Complex.I ∈ F) :
    Submodule.span Kalg {x : sections E false W | DefinedOrd E W F x} = ⊤
  projection (E : Geo) {W F} (hW : RawWidth false W) (hF : F ≤ ShaFiniteness.alg)
      (ho : RealMatrix W ∨ Complex.I ∈ F) :
    ScalarDescent.Projection Kalg (fun c => (c : ℂ) ∈ F)
      (fun x : sections E false W => DefinedOrd E W F x)

export DefinedOrdAPI (definedOrd_markZ definedOrd_markX definedOrd_markY)

namespace AG.stage
export DefinedOrdAPI (pull_line_incl)

lemma pull_line_incl_alg [DefinedOrdAPI] (E : Geo) {F} (h : F ≤ ShaFiniteness.alg) (t J)
    {W} (ho : RealMatrix W ∨ Complex.I ∈ F) :
    (line E (iu F) t J W).pull (incl E h t J) = line E Kalg.I t J W := by
  rw [pull_line_incl E h t J ho, iu_alg]

end AG.stage

variable [DefinedOrdAPI]
variable {E : Geo} {W : Width} {F : ShaFiniteness.Amb} {s t : MarkVal}

namespace DefinedOrd

export DefinedOrdAPI (iff_represents iff_represents_rel mono zero one add smul mul pull span projection)

lemma represents (hs : DefinedOrd E W F s) {J} (hJ : W.In J) :
    (stage.line E (iu F) false J W).Represents hs.le_alg s :=
  (iff_represents hs.raw hs.le_alg hs.real_or hJ).mp hs

lemma represents_rel (hs : DefinedOrd E W F s) {J} (hJ : W.In J)
    {L} (hL : stage.Rel L (stage.line E (iu F) false J W)) :
    L.Represents hs.le_alg s :=
  (iff_represents_rel hs.raw hs.le_alg hs.real_or hJ hL).mp hs

lemma mono_nf (hs : DefinedOrd E W F s) {K : ShaFiniteness.Amb} [NumberField K] (h : F ≤ K) :
    DefinedOrd E W K s := hs.mono h (ShaFiniteness.le_alg _)

lemma neg (hs : DefinedOrd E W F s) : DefinedOrd E W F (-s) := by
  simpa using hs.smul (c := -1) (by simp)

lemma sub (hs : DefinedOrd E W F s) (ht : DefinedOrd E W F t) : DefinedOrd E W F (s-t) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

lemma pow (hs : DefinedOrd E W F s) (n : ℕ) : DefinedOrd E (n • W) F (s ^ n) := by
  induction n with
  | zero => simpa using one (E := E) hs.le_alg
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul hs

lemma const (hF : F ≤ ShaFiniteness.alg) {c : Kalg} (hc : (c : ℂ) ∈ F) :
    DefinedOrd E 0 F (algebraMap Kalg MarkVal c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (one hF).smul hc

variable {ι : Type*}

lemma sum (hW : RawWidth false W) (hF : F ≤ ShaFiniteness.alg) (ho : RealMatrix W ∨ Complex.I ∈ F)
    {u : ι → MarkVal} {a : Finset ι} (hu : ∀ i ∈ a, DefinedOrd E W F (u i)) :
    DefinedOrd E W F (∑ i ∈ a, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero hW hF ho) hu

lemma prod (hF : F ≤ ShaFiniteness.alg) {w : ι → Width} {u : ι → MarkVal} {a : Finset ι}
    (hu : ∀ i ∈ a, DefinedOrd E (w i) F (u i)) :
    DefinedOrd E (∑ i ∈ a, w i) F (∏ i ∈ a, u i) := by
  classical
  induction a using Finset.induction_on with
  | empty => simpa using one (E := E) hF
  | @insert i a hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (hu i (Finset.mem_insert_self ..)).mul
        (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

lemma coeff_mem (hs : DefinedOrd E W F s)
    (b : Basis ι Kalg (sections E false W))
    (hb : ∀ i, DefinedOrd E W F (b i)) (i : ι) :
    (b.repr ⟨s,hs.mem⟩ i : ℂ) ∈ F :=
  (projection E hs.raw hs.le_alg hs.real_or).repr b hb (x := ⟨s,hs.mem⟩) hs i

lemma iff_coeff_mem (hW : RawWidth false W) (hF : F ≤ ShaFiniteness.alg) (ho : RealMatrix W ∨ Complex.I ∈ F)
    (b : Basis ι Kalg (sections E false W))
    (hb : ∀ i, DefinedOrd E W F (b i))
    (x : sections E false W) :
    DefinedOrd E W F x ↔ ∀ i, (b.repr x i : ℂ) ∈ F := by
  refine ⟨fun h => h.coeff_mem b hb, fun h => ?_⟩
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum]
  exact sum hW hF ho fun i _ => (hb i).smul (h i)

end DefinedOrd

theorem exists_definedOrd (hW : RawWidth false W) (hs : s ∈ sections E false W) :
    ∃ F : ShaFiniteness.Amb, NumberField F ∧ DefinedOrd E W F s := by
  let S := {x : sections E false W | DefinedOrd E W gaussField x}
  suffices h : ∀ x ∈ Submodule.span Kalg S, ∃ F : ShaFiniteness.Amb, NumberField F ∧ DefinedOrd E W F x from
    h ⟨s,hs⟩ (by rw [show Submodule.span Kalg S = ⊤ from
                  DefinedOrd.span E hW (ShaFiniteness.le_alg _) (.inr I_mem_gaussField)]; trivial)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨gaussField, inferInstance, hx⟩
  | zero => exact ⟨gaussField, inferInstance, .zero hW (ShaFiniteness.le_alg _) (.inr I_mem_gaussField)⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨F,hF,hx⟩ := ihx
      obtain ⟨K,hK,hy⟩ := ihy
      exact ⟨F ⊔ K, inferInstance, (hx.mono_nf le_sup_left).add (hy.mono_nf le_sup_right)⟩
  | smul c x _ ih =>
      obtain ⟨F,hF,hx⟩ := ih
      obtain ⟨K,hK,hc⟩ := ShaFiniteness.exists_numberField c.property
      exact ⟨F ⊔ K, inferInstance, (hx.mono_nf le_sup_left).smul ((le_sup_right : K ≤ F ⊔ K) hc)⟩

theorem definedOrd_alg (hW : RawWidth false W) (hs : s ∈ sections E false W) :
    DefinedOrd E W ShaFiniteness.alg s := by
  obtain ⟨_,_,h⟩ := exists_definedOrd hW hs
  exact h.mono h.le_alg le_rfl

end OAI.NumberTheory.BSD
