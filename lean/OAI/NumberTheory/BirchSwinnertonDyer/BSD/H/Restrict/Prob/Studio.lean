module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Contracts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Flat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Indicator

/-!
# Observation studio

Any finite set of planned chains can be read at once in the sense of
the studio: per path, the chain measurements plus a query, all using
the prescribed microphones. The observations measure cut indicators;
linear combinations (`Signal`) are the general taps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob

open SharedCat P2 Geo MeasureTheory Real Set
open scoped BigOperators

set_option maxHeartbeats 20000

abbrev Form (K : Type) := StrongDual ℝ (K → ℝ)

/-- Interface for reading signals from observations. Even if some
signals are unavailable (the patch does not cover the support), `tap`
is defined; it also does not depend on what else is being read. -/
structure Deck (X K : Type) (n : ℕ) where
  patch : (Fin n → Finset X) → Set K
  tap : Fin n → Signal X → Form K
  dep : ∀ (A : Fin n → Finset X) i u, u.support ⊆ A i →
    DependsOn (tap i u) (patch A)

variable {n : ℕ} {X K : Type} [Fintype K]

def Deck.mix (d : Deck X K n) (u : Fin n → Signal X) : Form K :=
  ∑ i, d.tap i (u i)

omit [Fintype K] in
lemma Deck.mix_dep (d : Deck X K n) (A) {u : Fin n → Signal X}
    (h : ∀ i, (u i).support ⊆ A i) : DependsOn (d.mix u) (d.patch A) := by
  intro x y e
  simp only [Deck.mix,sum_apply]
  exact Finset.sum_congr rfl (fun i _ => d.dep A i _ (h i) e)

/-- Microphones equipped with a deck interface. -/
structure Studio (X Y K : Type) [CompleteLattice Y] (n : ℕ)
    extends Deck X K n where
  port : K
  mic : K → Score Y

variable {Y : Type}
  [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

namespace Studio

/-- Accurate recording along prescribed cuts, with one loan score `f`. -/
structure Heard (d : Studio X Y K n) (G : Score X → Score Y) (W : ℝ)
    (A : Fin n → Finset X) (f : Score X) (t : Take Y K) : Prop where
  sync : ∀ k ∈ d.patch A, t.mic k = d.mic k
  query : t.mic d.port = (G f).scale (√W)⁻¹
  variance : cvs t.law (coord d.port) (coord d.port) = f.inner f / W
  tap_port : ∀ i u, u.support ⊆ A i →
    cvs t.law (d.tap i u) (coord d.port) = against u f / n
  tap : ∀ i u j v, u.support ⊆ A i → v.support ⊆ A j →
    cvs t.law (d.tap i u) (d.tap j v) = if i = j then cov u v / n else 0

def Can (d : Studio X Y K n) (G : Score X → Score Y) (W : ℝ)
    (A : Fin n → Finset X) :=
  ∀ f : Score X, f.Bounded → ∃ t, d.Heard G W A f t

namespace Heard

variable {d : Studio X Y K n} {G : Score X → Score Y} {W : ℝ}
  {A : Fin n → Finset X} {f : Score X} {t : Take Y K}

lemma tap_mix (h : d.Heard G W A f t)
    (i) {u : Signal X} (hu : u.support ⊆ A i)
    {v : Fin n → Signal X} (hv : ∀ j, (v j).support ⊆ A j) :
    cvs t.law (d.tap i u) (d.mix v) = cov u (v i) / n := by
  simp [Deck.mix, h.tap i u _ _ hu (hv _)]

lemma mix (h : d.Heard G W A f t) {u v : Fin n → Signal X}
    (hu : ∀ i, (u i).support ⊆ A i)
    (hv : ∀ i, (v i).support ⊆ A i) :
    cvs t.law (d.mix u) (d.mix v) = 𝔼 i, cov (u i) (v i) := by
  rw [Deck.mix, map_sum,sum_apply]
  simp [h.tap_mix _ (hu _) hv,← Finset.sum_div,Finset.expect_eq_sum_div_card]

lemma mix_port (h : d.Heard G W A f t) {u : Fin n → Signal X}
    (hu : ∀ i, (u i).support ⊆ A i) :
    cvs t.law (d.mix u) (coord d.port) = 𝔼 i, against (u i) f := by
  rw [Deck.mix, map_sum,sum_apply]
  simp [h.tap_port _ _ (hu _),← Finset.sum_div,Finset.expect_eq_sum_div_card]

end Heard

/-! ## Concrete deck covering a finite family of scripts -/

namespace Build
open scoped Classical

abbrev Keys (n : ℕ) {X : Type} (D : Finset X) := Option (Fin n × ↥D)

omit [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X] in
private def atom (D : Finset X) (i : Fin n) (x : X) : Form (Keys n D) :=
  if h : x ∈ D then coord (some (i,⟨x,h⟩)) else 0

private def deck (D : Finset X) : Deck X (Keys n D) n where
  patch A := {k | ∃ (i : Fin n) (x : ↥D), k = some (i,x) ∧ x.val ∈ A i}
  tap i u := u.sum fun x c => c • atom D i x
  dep A i u h := by
    intro a b e
    simp only [Finsupp.sum,sum_apply,smul_apply]
    refine Finset.sum_congr rfl fun x hx => congrArg (u x • ·) ?_
    rw [atom]
    split
    · exact e _ ⟨_,_,rfl,h hx⟩
    · rfl

private def lamp (i : Fin n) (x : X) (j : Fin n) : Score X :=
  if i = j then Score.ind x else 0

private def studio (D : Finset X) (F : (Fin n → Score X) → Score Y)
    (W : ℝ) : Studio X Y (Keys n D) n where
  toDeck := deck D
  port := none
  mic
    | none => 0
    | some (i,x) => (F (lamp i x.val)).scale (√W)⁻¹

private def castList (D : Finset X) (A : Fin n → Finset X) (f : Score X) :
    Keys n D → Fin n → Score X
  | none => fun _ => f
  | some (i,x) => if x.val ∈ A i then lamp i x.val else 0

variable (D : Finset X) (A : Fin n → Finset X) (f : Score X)

private lemma castL2 (hf : f.Bounded) : ∀ k j, (castList D A f k j).L2 := by
  rintro (_|⟨i,x⟩) j
  · exact hf.l2
  rw [castList]
  split
  · rw [lamp]
    split
    · exact Score.ind_L2 _
    · exact .zero
  · exact Score.L2.zero

private lemma castFlat (hc : ∀ i, IsChain (· ≤ ·) (A i : Set X)) (j : Fin n) :
    Score.Flat (fun k => castList D A f k j) := by
  obtain ⟨S,h,sub,hf⟩ := Score.exists_flatChain (hc j) f
  refine ⟨_,h,?_⟩
  rintro (_|⟨i,x⟩)
  · exact hf
  dsimp only
  rw [castList]
  split
  next hx =>
    rw [lamp]
    split
    next e =>
      subst i
      intro t
      rw [Score.level_ind]
      split_ifs
      · exact h.top_mem
      · exact sub hx
      · exact h.bot_mem
    · exact h.zero
  · exact h.zero

variable {D A f} {μ : Measure (Keys n D → ℝ)}

private def Pulse (A : Fin n → Finset X) (f : Score X) (μ : Measure (Keys n D → ℝ)) :=
  ∀ k l, cvs μ (coord k) (coord l) =
    (𝔼 j, (castList D A f k j).inner (castList D A f l j)) / size (⊤:X)

private lemma port_atom (sub : ∀ i, A i ⊆ D) (hf : f.Bounded) (h : Pulse A f μ)
    {i x} (hx : x ∈ A i) :
    cvs μ (atom D i x) (coord none) = ((f.restrict x).trace / size (⊤:X)) / n := by
  rw [atom,_root_.dite_eq_left (sub i hx),h]
  rw [Finset.expect_eq_sum_div_card,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [castList,hx,lamp,Score.ind_inner hf.l2,Score.deg]
    ring
  · intro j _ hji
    simp [castList,hx,lamp,hji.symm]

private lemma pair_atom (sub : ∀ i, A i ⊆ D) (h : Pulse A f μ)
    {i x j y} (hx : x ∈ A i) (hy : y ∈ A j) :
    cvs μ (atom D i x) (atom D j y) =
      if i = j then size (x ⊓ y) / size (⊤:X) / n else 0 := by
  rw [atom,_root_.dite_eq_left (sub i hx),atom,_root_.dite_eq_left (sub j hy),h]
  rw [Finset.expect_eq_sum_div_card,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases e : i = j
    · subst j; simp [castList,hx,hy,lamp]; ring
    · simp [castList,hx,hy,lamp,e,Ne.symm e]
  · intro j' _ hji
    simp [castList,hx,lamp,hji.symm]

private lemma channel_port (sub : ∀ i, A i ⊆ D) (hf : f.Bounded) (h : Pulse A f μ)
    (i : Fin n) (u : Signal X) (hu : u.support ⊆ A i) :
    cvs μ ((deck D).tap i u) (coord none) = against u f / n := by
  simp only [deck,Finsupp.sum,map_sum,sum_apply,against,Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_smul,smul_apply,port_atom sub hf h (hu hx),smul_eq_mul,mul_div_assoc]

private lemma channels (sub : ∀ i, A i ⊆ D) (h : Pulse A f μ)
    (i : Fin n) (u : Signal X) (j : Fin n) (v : Signal X)
    (hu : u.support ⊆ A i) (hv : v.support ⊆ A j) :
    cvs μ ((deck D).tap i u) ((deck D).tap j v) =
      if i = j then cov u v / n else 0 := by
  simp only [deck,Finsupp.sum,cov]
  rw [map_sum (cvs μ),sum_apply]
  split
  next e =>
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul,smul_apply,smul_eq_mul,mul_div_assoc,Finset.sum_div,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [map_smul,pair_atom sub h (hu hx) (hv hy),_root_.ite_eq_left e,smul_eq_mul,mul_div_assoc]
  next e =>
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [map_smul (cvs μ),smul_apply,map_smul,pair_atom sub h (hu hx) (hv hy),_root_.ite_eq_right e]
    simp

private lemma can [CompleteSpace Y] [NeZero n] (sub : ∀ i, A i ⊆ D)
    (hc : ∀ i, IsChain (· ≤ ·) (A i : Set X)) {W : ℝ} (hw : size (⊤:X) = W)
    {F : (Fin n → Score X) → Score Y} {G : Score X → Score Y}
    (sp : Spreads F) (diag : ∀ f : Score X, f.L2 → F (fun _ => f) = G f) :
    (studio D F W).Can G W A := by
  intro f hf
  obtain ⟨t,m,v⟩ := sp.take _ (castL2 D A f hf) (castFlat D A f hc)
    (c := fun _ => (√W)⁻¹) (fun _ => by positivity)
  have pulse : Pulse A f t.law := fun k l => by
    have nn : 0 ≤ W := hw ▸ size_nonneg _
    rw [v,← sq,inv_pow,sq_sqrt nn,hw,div_eq_inv_mul]
  refine ⟨t,?_,?_,?_,channel_port sub hf pulse,channels sub pulse⟩
  · rintro k ⟨i,x,rfl,hx⟩
    rw [m,castList,_root_.ite_eq_left hx]
    rfl
  · change t.mic none = _
    rw [m,castList,diag _ hf.l2]
  · change cvs t.law (coord none) (coord none) = _
    rw [pulse,hw]
    simp [castList]

end Build

lemma exists_can [CompleteSpace Y] {G : Score X → Score Y}
    (h : Broad G) {W : ℝ} (hw : size (⊤:X) = W) (k : ℕ)
    {L : Type} [Fintype L] (A : L → Fin (2^k) → Finset X)
    (hc : ∀ l i, IsChain (· ≤ ·) (A l i : Set X)) :
    ∃ (K : Type) (_ : Fintype K) (d : Studio X Y K (2^k)), ∀ l, d.Can G W (A l) := by
  classical
  let D := Finset.univ.biUnion (fun l => Finset.univ.biUnion (A l))
  have sub l i : A l i ⊆ D := fun _ hx =>
    Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,hx⟩⟩
  obtain ⟨F,diag,sp⟩ := h k
  exact ⟨_,inferInstance,Build.studio D F W,fun l => Build.can (sub l) (hc l) hw sp diag⟩

end Studio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob
