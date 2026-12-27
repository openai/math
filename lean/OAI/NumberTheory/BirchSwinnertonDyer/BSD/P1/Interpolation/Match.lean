module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Blaschke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Continuous

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

/-!
# Matching of Hermite data

The interpolation equivalence relation: the jets agree up to freedom to shift the
data equally at every label at the node zero.
-/

namespace Interpolation

open Filter Topology
open scoped ComplexConjugate

variable {J E : Type*} {a : ℝ} {m : ℝ → ℕ}

abbrev shift (t : ℝ) (f : J → ℝ → E) : J → ℝ → E :=
  fun j x => f j (x-t)

abbrev realPart (f : J → ℝ → ℂ) : J → ℝ → ℝ :=
  fun j x => (f j x).re

abbrev complexify (f : J → ℝ → ℝ) : J → ℝ → ℂ :=
  fun j x => (f j x : ℂ)

def jetC (f : J → ℝ → ℂ) (y : ℝ) (k : ℕ) (j : J) : ℂ :=
  iteratedDeriv k (laplace (f j)) (iy y)

def jet (f : J → ℝ → ℝ) : ℝ → ℕ → J → ℂ :=
  jetC (complexify f)

/-- Agreement at a single degree and node. -/
structure SameJet (f g : J → ℝ → ℝ) (y : ℝ) (k : ℕ) : Prop where
  eq (hy : y ≠ 0) (j : J) : jet f y k j = jet g y k j
  diff (i j : J) : jet f y k i - jet f y k j = jet g y k i - jet g y k j

/-- Agreement as in (jets). -/
def JetMatch (m : ℝ → ℕ) (f g : J → ℝ → ℝ) : Prop :=
  ∀ y k, k < m y → SameJet f g y k

lemma iy_ok (ha : 0 < a) (y : ℝ) : |(iy y).re| < a := by simpa

lemma conj_iy (y : ℝ) : conj (iy y) = iy (-y) := by simp [iy]

lemma jet_realPart (ha : 0 < a) {f : J → ℝ → ℂ} (hf : HasDecay a f)
    (y : ℝ) (k : ℕ) (j : J) :
    jet (realPart f) y k j = (jetC f y k j + conj (jetC f (-y) k j)) / 2 := by
  let g (x : ℝ) := conj (f j x)
  have h : LaplaceAt (f j) (conj (iy y)) := by
    rw [conj_iy]
    exact hf.laplaceAt (iy_ok ha _) j
  have he : complexify (realPart f) j = fun x => (2:ℂ)⁻¹ * (f j + g) x := by
    ext
    simp [complexify, realPart, g, Complex.add_conj]
  simp only [jet, jetC, he]
  rw [iteratedDeriv_laplace_const_mul,
    (hf.laplaceAt (iy_ok ha _) j).iterated_add (show LaplaceAt g _ from h.conjugate),
    show g = (fun x => conj (f j x)) from rfl,
    h.iterated_conj, conj_iy, div_eq_inv_mul]

@[simp] lemma jet_zero (y : ℝ) (k : ℕ) (j : J) : jet 0 y k j = 0 := by
  simp only [jet, jetC, show complexify 0 j = 0 by ext; simp [complexify]]
  simp

variable {f g f' g' : J → ℝ → ℝ}

lemma jet_conj (ha : 0 < a) (hf : HasDecay a f) (y : ℝ) (k : ℕ) (j : J) :
    conj (jet f (-y) k j) = jet f y k j := by
  have h : LaplaceAt (complexify f j) (conj (iy y)) := by
    rw [conj_iy]
    exact hf.ofReal.laplaceAt (iy_ok ha _) j
  rw [jet, jetC, ← conj_iy, ← h.iterated_conj,
    show (fun x => conj (complexify f j x)) = complexify f j by ext; simp [complexify]]
  rfl

lemma jet_add (ha : 0 < a) (hf : HasDecay a f) (hg : HasDecay a g)
    (y : ℝ) (k : ℕ) (j : J) :
    jet (f+g) y k j = jet f y k j + jet g y k j := by
  rw [jet, show complexify (f+g) = complexify f + complexify g by ext; simp [complexify]]
  exact hf.ofReal.laplace_jet_add hg.ofReal (iy_ok ha _) k j

lemma jet_smul (f : J → ℝ → ℝ) (r y : ℝ) (k : ℕ) (j : J) :
    jet (r • f) y k j = r * jet f y k j := by
  rw [jet, jetC, show complexify (r • f) j =
    (fun x => (r : ℂ) * complexify f j x) by ext; simp [complexify]]
  exact iteratedDeriv_laplace_const_mul ..

lemma jet_shift (ha : 0 < a) (hf : HasDecay a f) (t y : ℝ) (n : ℕ) (j : J) :
    jet (shift t f) y n j =
      ∑ k ∈ Finset.range (n+1), ↑(n.choose k) * jet f y k j *
        ((t : ℂ) ^ (n-k) * Complex.exp (t * iy y)) :=
  (hf.ofReal.laplaceAt (iy_ok ha y) j).iterated_shift t n

namespace SameJet
variable {y : ℝ} {k : ℕ}

lemma of_eq (h : ∀ j, jet f y k j = jet g y k j) : SameJet f g y k :=
  ⟨fun _ => h, fun i j => by rw [h,h]⟩

lemma trans (h : SameJet f g y k) (h' : SameJet g f' y k) : SameJet f f' y k :=
  ⟨fun hy j => (h.eq hy j).trans (h'.eq hy j),
    fun i j => (h.diff i j).trans (h'.diff i j)⟩

lemma symm (h : SameJet f g y k) : SameJet g f y k :=
  ⟨fun hy j => (h.eq hy j).symm, fun i j => (h.diff i j).symm⟩

variable {ι : Type*}

lemma limit (ha : 0 < a) {u v : ι → J → ℝ → ℝ} {l : Filter ι} [l.NeBot]
    (hu : DecayLimit a u l f) (hv : DecayLimit a v l g)
    (h : ∀ᶠ i in l, SameJet (u i) (v i) y k) : SameJet f g y k := by
  have hf := hu.ofReal.laplace_jet ha (iy_re y) k
  have hg := hv.ofReal.laplace_jet ha (iy_re y) k

  exact ⟨fun hy j => tendsto_nhds_unique_of_eventuallyEq (hf j) (hg j)
      (h.mono fun _ hi => hi.eq hy j),
    fun i j => tendsto_nhds_unique_of_eventuallyEq ((hf i).sub (hf j)) ((hg i).sub (hg j))
      (h.mono fun _ hi => hi.diff i j)⟩

end SameJet

namespace JetMatch

lemma refl : JetMatch m f f := fun _ _ _ => .of_eq (fun _ => rfl)

lemma trans (h : JetMatch m f g) (h' : JetMatch m g f') : JetMatch m f f' :=
  fun _ _ hk => (h _ _ hk).trans (h' _ _ hk)

lemma symm (h : JetMatch m f g) : JetMatch m g f :=
  fun _ _ hk => (h _ _ hk).symm

lemma add (h : JetMatch m f f') (h' : JetMatch m g g') (ha : 0 < a)
    (hf : HasDecay a f) (hf' : HasDecay a f') (hg : HasDecay a g) (hg' : HasDecay a g') :
    JetMatch m (f+g) (f'+g') := by
  intro y k hk
  constructor
  · intro hy j
    rw [jet_add ha hf hg, jet_add ha hf' hg', (h y k hk).eq hy, (h' y k hk).eq hy]
  · intro i j
    simp only [jet_add ha hf hg, jet_add ha hf' hg']
    rw [add_sub_add_comm, add_sub_add_comm (jet f' y k i), (h y k hk).diff, (h' y k hk).diff]

lemma smul (h : JetMatch m f g) (r : ℝ) : JetMatch m (r • f) (r • g) := by
  intro y k hk
  constructor
  · intro hy j
    rw [jet_smul, jet_smul, (h y k hk).eq hy]
  · intro i j
    simp only [jet_smul, ← mul_sub, (h y k hk).diff]

lemma shift (h : JetMatch m f g) (ha : 0 < a) (hf : HasDecay a f) (hg : HasDecay a g) (t : ℝ) :
    JetMatch m (shift t f) (shift t g) := by
  intro y n hn
  have hk (k : ℕ) (hk : k ∈ Finset.range (n+1)) :=
    h y k (by rw [Finset.mem_range] at hk; omega)
  constructor
  · intro hy j
    rw [jet_shift ha hf, jet_shift ha hg]
    exact Finset.sum_congr rfl (fun k hkn => by rw [(hk k hkn).eq hy])
  · intro i j
    simp only [jet_shift ha hf, jet_shift ha hg, ← Finset.sum_sub_distrib, ← sub_mul, ← mul_sub]
    exact Finset.sum_congr rfl (fun k hkn => by rw [(hk k hkn).diff])

lemma sum {ι : Type*} {u v : ι → J → ℝ → ℝ}
    (ha : 0 < a) (hu : ∀ i, HasDecay a (u i)) (hv : ∀ i, HasDecay a (v i))
    (h : ∀ i, JetMatch m (u i) (v i)) (s : Finset ι) :
    JetMatch m (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (refl (m := m) (f := (0 : J → ℝ → ℝ)))

  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih ha (hu i) (hv i) (.sum (fun i _ => hu i)) (.sum (fun i _ => hv i))

lemma limit {ι : Type*} {u v : ι → J → ℝ → ℝ} {l : Filter ι} [l.NeBot]
    (ha : 0 < a) (hu : DecayLimit a u l f) (hv : DecayLimit a v l g)
    (h : ∀ i, JetMatch m (u i) (v i)) : JetMatch m f g :=
  fun y k hk => .limit ha hu hv (.of_forall (fun i => h i y k hk))

lemma jets (h : JetMatch m f g) (ha : 0 < a) (hf : HasDecay a f) (hg : HasDecay a g) :
    ∃ c : ℕ → ℝ, ∀ (y : ℝ) (k : ℕ), k < m y → ∀ j : J,
      iteratedDeriv k (laplace (complexify f j) - laplace (complexify g j)) (iy y) =
        if y = 0 then (c k : ℂ) else 0 := by
  cases isEmpty_or_nonempty J
  · exact ⟨0,fun _ _ _ j => isEmptyElim j⟩
  let j₀ : J := Classical.ofNonempty
  refine ⟨fun k => (jet f 0 k j₀ - jet g 0 k j₀).re, fun y k hk j => ?_⟩
  rw [iteratedDeriv_sub (hf.ofReal.laplaceAt (iy_ok ha _) j).analyticAt.contDiffAt
    (hg.ofReal.laplaceAt (iy_ok ha _) j).analyticAt.contDiffAt]
  change jet f y k j - jet g y k j = _

  split
  · subst y
    rw [show jet f 0 k j - jet g 0 k j = jet f 0 k j₀ - jet g 0 k j₀ from
      by linear_combination ((h 0 k hk).diff j j₀)]
    refine (Complex.conj_eq_iff_re.mp ?_).symm
    rw [map_sub]
    exact congrArg₂ _ (by simpa using jet_conj ha hf 0 k j₀) (by simpa using jet_conj ha hg 0 k j₀)
  · rw [(h y k hk).eq ‹_›, sub_self]

/-- Real sums over clusters. Each complex term reproduces just one cluster; the
corresponding real term is allowed the jet freedom in addition to taking the real part.
-/
theorem clusters {ι : Type*} {B : ℝ}
    {p : ι → J → ℝ → ℝ} {v : ι → J → ℝ → ℂ}
    (ha : 0 < a) (hB : 0 < B) (hsymm : ∀ y, m (-y) = m y)
    (hp : DecaySeries B p) (hv : DecaySeries B v)
    (hm : ∀ i, JetMatch m (p i) (realPart (v i)))
    (hf : HasDecay a f)
    (hjet : ∀ (y : ℝ) (k : ℕ), k < m y →
      ∃ i, jetC (v i) y k = jet f y k ∧ ∀ l ≠ i, jetC (v l) y k = 0) :
    JetMatch m (∑' i, p i) f := by
  have main (y : ℝ) (k : ℕ) (hk : k < m y) (j : J) :
      jetC (∑' i, v i) y k j = jet f y k j := by
    obtain ⟨i,hi,hi'⟩ := hjet y k hk
    rw [jetC, ← hi, ← (hv.laplace_jet hB (iy_re y) k j).tsum_eq]
    exact tsum_eq_single i (fun l h => congrFun (hi' l h) j)
  have step : JetMatch m (∑' i, p i) (realPart (∑' i, v i)) := by
    refine limit hB hp.limit (hv.limit.clm Complex.reCLM) (fun s => ?_)
    have hs : realPart (∑ i ∈ s, v i) = ∑ i ∈ s, realPart (v i) := by ext; simp [realPart]
    change JetMatch _ _ (realPart _)
    rw [hs]
    exact sum hB hp.term (fun i => (hv.term i).re) hm s
  refine step.trans fun y k hk => .of_eq fun j => ?_
  rw [jet_realPart hB hv.decay, main _ _ hk, main _ _ (by rwa [hsymm]), jet_conj ha hf]
  ring

end JetMatch
end Interpolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
