module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockFace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord.Adjacent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.ClockWeights
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse.Radical

/-!
# Central translations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord

open P5.Raw P6.Higher Impulse Common AV CategoryTheory
open scoped Dyadic

def Tune (A : AV ℚ) [A.BlochSetup] : Prop :=
  ∃ f : A.Hom A.dual, IsPolarization f ∧ IsIso f ∧
    ∀ j, A.blochQ j = f.onPts ℚ (A.blochP j)

def toneEntry (A : AV ℚ) [A.BlochSetup] (j k : Fin A.rank) : ℂ :=
  A.height (algebraMap ℚ ℚ) (A.blochP k) (A.blochQ j)

def Chime (A : AV ℚ) [A.BlochSetup] (t : Impulse) (c : ℂ) : Prop :=
  ∀ u, kick (ρU A) t u =
    c • ∑ j, ∑ k, toneEntry A j k • slot A u k • into A (tor A j)

private lemma kick_inj (A : AV ℚ) [A.BlochSetup] :
    ∃ t, Function.Injective (kick (ρV A) t) := by
  obtain ⟨f, h⟩ := (eventually_good A).exists
  refine exists_injective f.q (y := f.g) (H := ⊤)
    ⟨map_one _, fun _ _ _ _ => map_mul _ _ _⟩ trivial ?_
  intro z hz
  have wt : Weight.wt f.q (z^2) = -2 := by
    rw [← Weight.wt_self f.one_lt_q]
    unfold Weight.wt
    rw [norm_pow, h.eigV z hz.mem_spectrum, Real.sq_sqrt (by positivity), Complex.norm_natCast]
  rw [Weight.wt_pow] at wt
  intro e
  rw [e] at wt
  norm_num at wt

section simultaneous
variable {ι : Type} [Finite ι] (X : ι → AV ℚ) [∀ i, (X i).BlochSetup]

/-- Impulse translations separate points.

Apply the invariant lift of `Radical`: if evaluation at x kills translations,
its Kummer extension splits. -/
private lemma separate (i : ι) (x : Notes (X i)) (hx : ∀ t, music X i t x = 0) :
    x = 0 := by
  let A := X i
  let b := A.isMWBasis_blochP.baseChange ℂ
  let a := b.repr x
  choose z hz using fun j => grab A (A.blochP j)
  have dec : ∑ j, a j • note A (A.blochP j) = x := by
    simpa only [b, IsMWBasis.baseChange_apply] using b.sum_repr x
  suffices ha : ∀ j, a j = 0 by
    rw [← dec]
    simp [ha]
  apply record A A.isMWBasis_blochP hz
  apply fixed_lift (fun i => ρV (X i)) (fun j => (X j).ρVC_isSemisimple little)
    cycC i (kick_inj A)
  · intro g k
    simp_rw [fun j => pack_cocycle (hz j) g k]
    simp [smul_add, Finset.sum_add_distrib, A]
  · intro t h e
    have hm : t ∈ muted X := ⟨h, e⟩
    replace hx := hx ⟨t, hm⟩
    rw [← dec, map_sum] at hx
    simp_rw [map_smul, fun j => (echo X i ⟨t, hm⟩).hears (hz j)] at hx
    simp_rw [← map_smul, ← map_sum] at hx
    refine Eq.trans (congrArg _ (funext fun g => ?_)) hx
    rw [Finset.sum_apply]; rfl

private lemma paired (i : ι) (f : (X i).Hom (X i).dual) (hf : IsPolarization f) [IsIso f]
    (ho : Pairwise (fun i j => Subsingleton ((X i).Hom (X j)))) :
    ∃ (n : ℕ) (s t : Fin n → muted X),
      (∀ j, j ≠ i → ∀ l, music X j (s l) = 0) ∧
      ∀ x y, pitch (X i) f x y =
        ∑ l, strum (X i) f (music X i (s l) x) (music X i (t l) y) := by
  obtain ⟨n, u, v, he⟩ := repertoire _ f hf (music X i).range
    (by
      rintro g _ ⟨t, rfl⟩
      obtain ⟨s, h⟩ := transpose X g t
      exact ⟨s, LinearMap.ext (h i)⟩)
    (fun x hx => separate X i x fun t => hx _ ⟨t, rfl⟩)
    (by rintro w _ ⟨t, rfl⟩; exact (echo ..).natural w)
  choose s hs hh using fun l => isolate X ho _ (transpose X) i _ (u l).property
  choose t ht using fun l => LinearMap.mem_range.mp (v l).property
  exact ⟨n, s, t, fun j h l => hh l j h,
    fun x y => by simp only [hs, ht]; exact he x y⟩

/-- Stack brackets to realize the height form as a central translation,
with zero on all the other blocks. -/
private lemma center
    (hp : ∀ i, Tune (X i))
    (ho : Pairwise (fun i j => Subsingleton ((X i).Hom (X j))))
    (i : ι) :
    ∃ t, Chime (X i) t (-4 * (X i).blochMult) ∧
      ∀ j, j ≠ i → ∀ u, kick (ρU (X j)) t u = 0 := by
  obtain ⟨f, hf, hf', he⟩ := hp i
  obtain ⟨n, s, t, hs, hv⟩ := paired X i f hf ho
  refine ⟨∑ l, (s l).val.bracket (t l).val, fun u => ?_, fun j hj u => ?_⟩
  · rw [map_sum, LinearMap.sum_apply]
    simp_rw [fun l => (echo X i (s l)).bracket f he hf (echo X i (t l)) u]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, ← Finset.mul_sum, Finset.sum_add_distrib, ← hv, ← hv,
      pitch_note_symm _ _ hf, pitch_note, toneEntry, he]
    conv => rhs; rw [← mul_smul]
    congr 1
    ring
  · obtain ⟨f', h, h', e⟩ := hp j
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [(echo X j (s l)).bracket f' e h (echo X j (t l)) u, hs j hj]
    simp

end simultaneous

theorem chime {ι : Type} [Finite ι] (A : ι → AV ℚ) [∀ i, (A i).BlochSetup]
    (hp : ∀ i, Tune (A i))
    (ho : Pairwise (fun i j => Subsingleton ((A i).Hom (A j))))
    (c : ι → ℂ) : ∃ t, ∀ i, Chime (A i) t (c i) := by
  let := Fintype.ofFinite ι
  choose t ht h using center A hp ho
  refine ⟨∑ i, (c i / (-4 * (A i).blochMult)) • (t i : Impulse), fun i u => ?_⟩
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [map_smul, LinearMap.smul_apply, ht i u, ← mul_smul, div_mul_cancel₀]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (A i).blochMult_pos.ne')
  · intro j _ ne
    rw [map_smul, LinearMap.smul_apply, h j i (Ne.symm ne), smul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord
