module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Closed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Words
import Mathlib.FieldTheory.Finite.Basic

/-!
# The torus and the exceptions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage

open Module Function Polynomial
open scoped TensorProduct

open Common.Faltings.Billow

variable {n : ℕ}

section

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W] {l : Scale n}

variable (K) in
/-- Nontrivial ratio character on the torus. -/
def Apart (l : Scale n) (i j : Fin n) : Prop :=
  ∃ p : Note K l, p.t (some i) ≠ p.t (some j)

variable (K) in
def Partners (l : Scale n) : Prop :=
  ∀ i : Fin n, ∃ j : Fin n, Apart K l i j ∧
    ∀ t : Key n → K, l ⊆ scale t → t (some i) * t (some j) = t none

variable (K) in
def Radiant (l : Scale n) : Prop :=
  ∀ z : Kˣ, ∃ p : Note K l, p.t = fun i => z.val ^ meter i

variable (b : Basis (Fin n) K W) (μ : GLV K W → K)

def Sends (p : Note K l) (y : GLV K W) : Prop :=
  y.toLinearMap.charpoly = (p.diag b).toLinearMap.charpoly ∧ μ y = μ (p.diag b)

def Exception (l : Scale n) (y : GLV K W) : Prop :=
  ∃ p, Sends b μ p y ∧
    ∃ i j, Apart K l i j ∧ (p : Note K l).t (some i) = p.t (some j)

end

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {K : Type} [Field K] [Algebra F K]
variable {Γ : Subgroup (GLV F V)} {m : GLV F V → F} {d C : ℕ}
  {l : Scale n}

variable (K) in
def Square (m : GLV F V → F) (g : GLV F V) : Prop :=
  ∃ x, (g.toLinearMap.charpoly.map (algebraMap F K)).IsRoot x ∧ x^2 = algebraMap F K (m g)

variable (K) in
structure Bright (Γ : Subgroup (GLV F V)) (C : ℕ) (m : GLV F V → F) : Prop where
  scalar_index : (scalars Γ).index ≤ C
  rare : Nat.card F * {g : Γ | Square K m g}.ncard ≤ C^2 * Nat.card Γ

variable [Finite F]

variable (K) in
structure Bowl (l : Scale n) (Γ : Subgroup (GLV F V)) (d C : ℕ) (m : GLV F V → F) where
  window : Window Γ d C
  b : Basis (Fin n) K (K ⊗[F] V)
  μ : GLV K (K ⊗[F] V) → K
  match_m (g) : μ (taller K g) = algebraMap F K (m g)
  inside (p : Note K l) : p.diag b ∈ roof K Γ d
  on_diag (p : Note K l) : μ (p.diag b) = p.t none
  captures (y) : y ∈ roof K Γ d → ∃ p : Note K l, Sends b μ p y
  radiant : Radiant K l
  partners : Partners K l
  rare : Nat.card F * {g : outerGroup Γ d | Exception b μ l (taller K g)}.ncard ≤
    C * Nat.card (outerGroup Γ d)

namespace Bowl

variable (S : Bowl K l Γ d C m)

include S in
lemma scalars (z : Kˣ) : scalar K _ z ∈ roof K Γ d := by
  obtain ⟨p, h⟩ := S.radiant z
  suffices p.diag S.b = scalar K _ z by rw [←this]; exact S.inside p
  apply LinearEquiv.toLinearMap_injective
  refine S.b.ext fun i => ?_
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, p.diag_apply, scalar_apply, h]
  simp [meter]

lemma exception_of_square {g} (hg : g ∈ outerGroup Γ d) (h : Square K m g) :
    Exception S.b S.μ l (taller K g) := by
  obtain ⟨p, hp⟩ := S.captures _ ((in_roof ..).mpr hg)
  obtain ⟨x, hx, hs⟩ := h
  rw [←taller_charpoly, hp.1, p.diag_charpoly, form_root_iff] at hx
  rw [←S.match_m, hp.2, S.on_diag] at hs
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, apart, hj⟩ := S.partners i
  refine ⟨p, hp, i, j, apart, mul_left_cancel₀ (p.nz (some i)) ?_⟩
  rw [hj _ p.plays, ←sq, hs]

include S in
theorem bright : Bright K Γ C m := by
  have : Finite (GLV F V) := finite_GL
  constructor
  · apply scalars_index_le (B := d)
    · intro z
      rw [←in_roof K, taller_scalar]
      exact S.scalars _
    · rw [←Nat.card_coe_set_eq]
      exact S.window.size
  apply S.window.transfer (Square K m)
  exact (Nat.mul_le_mul_left _ (Set.ncard_le_ncard
    (fun g h => S.exception_of_square g.property h))).trans S.rare
end Bowl

variable [IsAlgClosed K]

private def shadow (l : Scale n) (p : Fin n × Fin n) := mute l p.1 p.2

private def clearance (l : Scale n) :=
  Finset.univ.sup (cost ∘ shadow l) * Fintype.card (Fin n × Fin n)

omit [Finite F] in
private lemma veil (hd : 1 ≤ d) (hn : finrank F V = n) (low : Low 2 m)
    (q : Note K l) (hs : Sharp l d q.t)
    (g : GLV F V) (hgf : g.toLinearMap.charpoly.map (algebraMap F K) = form q.t)
    (hgm : algebraMap F K (m g) = q.t none) :
    ∃ f, Low (clearance l) f ∧ f g ≠ 0 ∧
      ∀ i j, Apart K l i j → ∀ x, heard K (mute l i j) m x → f x = 0 := by
  have sep (p : Fin n × Fin n) :
      ∃ f, Low (Finset.univ.sup (cost ∘ shadow l)) f ∧ f g ≠ 0 ∧
        (Apart K l p.1 p.2 → ∀ x, heard K (shadow l p) m x → f x = 0) := by
    by_cases ha : Apart K l p.1 p.2
    · obtain ⟨v, hv⟩ := ha
      have diff : diff l p.1 p.2 := by
        intro he
        have := v.plays he
        exact hv (by simpa [scale] using this)
      obtain ⟨f, hf, hn, hz⟩ := separating hn low (show ¬heard K (shadow l p) m g by
        rw [heard, hgf, hgm]
        exact hs.unmuted hd diff)
      exact ⟨_, hf.mono (Finset.le_sup (f := cost ∘ shadow l) (Finset.mem_univ p)), hn, fun _ => hz⟩
    exact ⟨_, .konst 1, one_ne_zero, (ha · |>.elim)⟩
  choose f low ne hz using sep
  exact ⟨_, Low.prod Finset.univ f (fun p _ => low p),
    Finset.prod_ne_zero_iff.mpr (fun p _ => ne p),
    fun i j ha x hx => Finset.prod_eq_zero (Finset.mem_univ (i, j)) (hz (i, j) ha x hx)⟩

omit [Finite F] in
private lemma captures (hn : finrank F V = n) (hd : cost l ≤ d)
    {μ : GLV K (K ⊗[F] V) → K} (low : Low 2 μ)
    (he : ∀ g, μ (taller K g) = algebraMap F K (m g))
    (hh : ∀ g ∈ Γ, heard K l m g)
    {y} (hy : y ∈ roof K Γ d) :
    Sounds l y.toLinearMap.charpoly (μ y) := by
  have equiv (y) : heard K l μ y ↔ Sounds l y.toLinearMap.charpoly (μ y) := by
    simp [heard]
  rw [←equiv]
  by_contra hc
  obtain ⟨f, hf, ne, hz⟩ := separating (by rw [finrank_baseChange, hn]) low hc
  refine ne (hy _ (hf.mono hd) ?_)
  rintro _ ⟨g, hg, rfl⟩
  apply hz
  rw [equiv, he, taller_charpoly]
  exact hh _ hg

omit [Finite F] in
lemma slot_ne (t : Key n → F) (y : GLV F V)
    (he : y.toLinearMap.charpoly = form t) (i : Fin n) : t (some i) ≠ 0 := by
  intro hz
  have h : End.HasEigenvalue y.toLinearMap 0 := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, he, form_root_iff]
    exact ⟨i, hz⟩
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  exact hx.2 (y.injective (by simpa using hx.apply_eq_smul))

omit [FiniteDimensional F V] [Finite F] [IsAlgClosed K] in
private lemma enters_roof (g : GLV F V)
    (hd : 2 ≤ d) (hg : g ∈ Γ)
    (q : Note K l) (hs : Sharp l d q.t)
    {b} (hb : q.diag b = taller K g)
    (μ : GLV K (K ⊗[F] V) → K) (low : Low 2 μ)
    (hp : ∀ k : ℕ, μ (taller K (g ^ k)) = q.t none ^ k)
    (p : Note K l) :
    p.diag b ∈ roof K Γ d ∧ μ (p.diag b) = p.t none := by
  constructor
  · intro f hf hz
    refine q.crest hs (Note.diag_band b hf) ?_ p
    intro k
    rw [Note.diag_power, hb, ←taller_pow]
    exact hz _ ⟨_, Γ.pow_mem hg _, rfl⟩
  apply sub_eq_zero.mp
  refine q.crest hs (Submodule.sub_mem _
    (Note.diag_band b (low.mono hd)) (Note.in_band (by omega) none)) ?_ p
  intro k
  rw [Pi.sub_apply, Note.diag_power, hb, ←taller_pow, hp]
  exact sub_self _
@[no_expose] def distance (l : Scale n) := max 2 (max (cost l) (clearance l))

/-- Construct the torus and the exceptional set inside a window group.
The hypothesis on `g` will come from a fixed good Frobenius.
We diagonalize (a power which semisimplifies the Frobenius spectrum) for
the embedding and test the ratio characters there for properness of
the exceptional loci. -/
theorem bowl (hn : finrank F V = n) (hn₀ : 0 < n) (hF : n ≤ Nat.card F)
    (hd : distance l ≤ d) (w : Window Γ d C)
    (low : Low 2 m) (hh : ∀ g ∈ Γ, heard K l m g)
    (radiant : Radiant K l) (partners : Partners K l)
    (g : GLV F V) (hg : g ∈ Γ)
    (hp : ∀ k : ℕ, m (g ^ k) = m g ^ k)
    (q : Note K l) (hs : Sharp l d q.t)
    (hgf : g.toLinearMap.charpoly.map (algebraMap F K) = form q.t)
    (hgm : algebraMap F K (m g) = q.t none) :
    Nonempty (Bowl K l Γ d C m) := by
  rw [distance, max_le_iff, max_le_iff] at hd
  obtain ⟨b, hb⟩ := q.freeze g hn hF hgf
  obtain ⟨μ, hμ, match_m⟩ := low.ascends K
  have pow (k : ℕ) : μ (taller K ((g ^ Nat.card F) ^ k)) = q.t none ^ k := by
    let := Fintype.ofFinite F
    rw [match_m, ←pow_mul, hp, pow_mul, Nat.card_eq_fintype_card, FiniteField.pow_card, map_pow, hgm]
  have inside := enters_roof _ hd.1 (Γ.pow_mem hg _) q hs hb μ hμ pow
  refine ⟨w, b, μ, match_m, fun p => (inside p).1, fun p => (inside p).2,
    ?_, radiant, partners, ?_⟩
  · intro y hy
    obtain ⟨t, hf, hm, hl⟩ := captures hn hd.2.1 hμ match_m hh hy
    have nz (i) : t i ≠ 0 := by
      have ne := slot_ne t y hf.symm
      cases i with
      | some i => exact ne i
      | none =>
        obtain ⟨j, _, hj⟩ := partners ⟨0, hn₀⟩
        rw [←hj _ hl]; exact mul_ne_zero (ne _) (ne _)
    let p : Note K l := ⟨t, hl, nz⟩
    exact ⟨p, (hf.symm.trans (p.diag_charpoly b).symm), hm.symm.trans (inside p).2.symm⟩
  · have : Finite (GLV F V) := finite_GL
    obtain ⟨f, hf, hne, hz⟩ := veil (by omega) hn low q hs g hgf hgm
    refine le_trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_))
      (w.rare (hf.mono hd.2.2) ⟨g, le_outerGroup hg, hne⟩)
    rintro x ⟨p, hp, i, j, ha, e⟩
    apply hz i j ha
    rw [heard, ←taller_charpoly, ←match_m, hp.1, hp.2, p.diag_charpoly, (inside p).2]
    exact sounds_mute p.plays e

lemma le_distance (l : Scale n) : 1 ≤ distance l :=
  le_trans (by decide : 1 ≤ 2) (le_max_left ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage
