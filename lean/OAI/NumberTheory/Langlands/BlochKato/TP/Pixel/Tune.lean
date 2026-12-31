module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Resolve
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Chorus

/-!
# Pixel: compactness of alias constellations

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Light

lemma closed_all {X : Type} [TopologicalSpace X] {D : Sort*} {p : X → D → Prop}
    (h : ∀ d, IsClosed {x | p x d}) : IsClosed {x | ∀ d, p x d} := by
  simpa [ofPred_forall] using isClosed_iInter h

lemma exact_tuning {X I J : Type} [TopologicalSpace X] [T2Space X] {s : Set X}
    (k : IsCompact s) (f : I → J → X → ℝ) (c : ∀ i j, Continuous (f i j))
    (a : ∀ F : Finset I, ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ s, ∀ i ∈ F, ∀ j, |f i j x| ≤ ε) :
    ∃ x ∈ s, ∀ i j, f i j x = 0 := by
  classical
  let W := Finset I × {ε : ℝ // 0 < ε}
  let o : W := ⟨∅,1,one_pos⟩
  let S (w : W) := s ∩ {x | ∀ i ∈ w.1, ∀ j, |f i j x| ≤ w.2.val}
  have ks (w) : IsCompact (S w) := k.inter_right (closed_all (fun i => closed_all
    (fun _ => closed_all (fun j => isClosed_le (c i j).abs continuous_const))))
  have d : Directed (· ⊇ ·) S := by
    intro u v
    refine ⟨(u.1 ∪ v.1,min u.2 v.2),?_,?_⟩
    · exact fun x h => ⟨h.1, fun i hi j => (h.2 i (Finset.mem_union_left _ hi) j).trans
        (show min u.2 v.2 ≤ u.2 from min_le_left ..)⟩
    · exact fun x h => ⟨h.1, fun i hi j => (h.2 i (Finset.mem_union_right _ hi) j).trans
        (show min u.2 v.2 ≤ v.2 from min_le_right ..)⟩
  let : Nonempty W := ⟨o⟩
  obtain ⟨x,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S d
    (fun w => a w.1 _ w.2.prop) ks (fun w => (ks w).isClosed)
  rw [mem_iInter] at h
  refine ⟨x,(h o).1, fun i j => ?_⟩
  by_contra ne
  have hp := abs_pos.mpr ne
  let w : W := ⟨{i},_,half_pos hp⟩
  exact (half_lt_self hp).not_ge ((h w).2 i (Finset.mem_singleton.mpr rfl) j)

lemma closed_alias {X : Type} [TopologicalSpace X] {x y : X → TimeGroup K}
    (v : Place ℚ) (a : Continuous x) (b : Continuous y) :
    IsClosed {z | Alias v (x z) (y z)} := by
  let Y := placeFiber K (.id ℚ) v
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_placeFiber ..)
  let S := {p : X × Y | x p.1 • p.2.val = y p.1 • p.2.val}
  have e : {z | Alias v (x z) (y z)} = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨u,h,p⟩; exact ⟨(z,⟨u,h⟩),p,rfl⟩
    · rintro ⟨⟨_,u⟩,p,rfl⟩; exact ⟨_,u.prop,p⟩
  rw [e]
  apply isClosedMap_fst_of_compactSpace
  exact isClosed_eq (by fun_prop) (by fun_prop)

lemma compact_port (q : Nat.Primes) (c : ℝ) :
    IsCompact {x : TimeGroup K | InPort q c x} := by
  let r := logPrime q / 2 + 1/5
  let s : Set (Multiplicative ℝ) := (Icc (c-r) (c+r) : Set ℝ)
  have k : IsCompact s := (isCompact_Icc (a := (c-r : ℝ)))
  have e : {x : TimeGroup K | InPort q c x} = s ×ˢ univ := by
    ext x
    rw [mem_ofPred, InPort, abs_le, mem_prod, and_iff_left (mem_univ _)]
    change _ ↔ c-r ≤ x.1.toAdd ∧ x.1.toAdd ≤ c+r
    unfold r; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [e]
  exact k.prod isCompact_univ

abbrev Probe (l : LieQuotient K) := {f // Letter l f}

variable {l : LieQuotient K} {q : Nat.Primes} {J : Type} {c : J → ℝ}
    {target : J → Set (TimeGroup K)}

/-- At any finite resolution, can realize tags, with pair contacts via
representatives agreeing at that resolution. -/
def Tunable (l : LieQuotient K) (q : Nat.Primes) (c : J → ℝ)
    (goal : J → Set (TimeGroup K)) : Prop :=
  ∀ (F : Finset (Probe l)) (ε : ℝ), 0 < ε →
  ∃ X : J → Option (J ⊕ J) → TimeGroup K,
    (∀ i r, InPort q (c i) (X i r)) ∧ (∀ i, X i none ∈ goal i) ∧
    (∀ i j, Alias (pier q) (X i (some (.inl j))) (X j (some (.inr i)))) ∧
    ∀ f ∈ F, ∀ i r, |cuffed (c i) f.val (X i none) - cuffed (c i) f.val (X i r)| ≤ ε

lemma tune [HaveEdgeGeometry] (a : Aligned q c) (tall : 4 < logPrime q)
    (cl : ∀ i, IsClosed (target i)) (h : Tunable l q c target) :
    ∃ z, Chimes l q c z ∧ ∀ i, z i ∈ target i := by
  let W := Option (J ⊕ J)
  let Space := J → W → TimeGroup K
  have ct (i : J) (w : W) : Continuous (fun X : Space => X i w) :=
    (continuous_apply w).comp (continuous_apply i)
  let S : Set Space := {X | ∀ i w, InPort q (c i) (X i w)} ∩
    ({X | ∀ i, X i none ∈ target i} ∩
      {X | ∀ i j, Alias (pier q) (X i (some (.inl j))) (X j (some (.inr i)))})
  have k : IsCompact S :=
    (isCompact_pi_infinite (fun i => isCompact_pi_infinite (fun _ => compact_port q (c i))))
      |>.inter_right ((closed_all (fun i => (cl i).preimage (ct i none))).inter
      (closed_all (fun _ => closed_all (fun _ => closed_alias _ (ct _ _) (ct _ _)))))
  let f (p : Probe l) (iw : J × W) (X : Space) :=
    cuffed (c iw.1) p.val (X iw.1 none) - cuffed (c iw.1) p.val (X iw.1 iw.2)
  have cont (p iw) : Continuous (f p iw) := by
    have c0 := continuous_cuffed p.prop.continuous (c iw.1)
    exact (c0.comp (ct _ _)).sub (c0.comp (ct _ _))
  have ex : ∃ X ∈ S, ∀ p iw, f p iw X = 0 := exact_tuning k f cont (by
    intro F ε pos
    obtain ⟨X,b,y,o,e⟩ := h F ε pos
    exact ⟨X,⟨b,y,o⟩, fun p hp iw => e p hp iw.1 iw.2⟩)
  obtain ⟨X, ⟨b,y,o⟩, e⟩ := ex
  have sync (i w) : Sync l (c i) (X i none) (X i w) :=
    fun g hg => sub_eq_zero.mp (e ⟨g,hg⟩ (i,w))
  have r (i j) := resolve tall (sync i _) (sync j _) (b i _) (b j _) (a i j) (o i j)
  exact ⟨fun i => X i none, ⟨fun i j => (r i j).1, fun i j => (r i j).2⟩,y⟩


end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
