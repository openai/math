module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Subdivision
public import Mathlib.Algebra.Order.Module.Basic

/-! # Lipschitz profiles (in an ordered real vector space) -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Band

variable {U : Type} [AddCommGroup U] [Module ℝ U]
variable {I J : Band} {p q : ℝ → U} {d e : U}

section
variable [PartialOrder U]

/-- Lipschitz bound with rate d. -/
structure LipBound (I : Band) (p : ℝ → U) (d : U) : Prop where
  nonneg : 0 ≤ d
  bound : ∀ r ∈ I.range, ∀ s ∈ I.range, p r ≤ p s + |r - s| • d

/-- Lipschitz along some direction. -/
def Lip (I : Band) (p : ℝ → U) : Prop := ∃ d, I.LipBound p d

theorem LipBound.mono (hp : I.LipBound p d) (h : J ≤ I) : J.LipBound p d :=
  ⟨hp.nonneg, fun r hr s hs => hp.bound r (range_mono h hr) s (range_mono h hs)⟩

theorem Lip.mono (hp : I.Lip p) (h : J ≤ I) : J.Lip p :=
  hp.imp fun _ hd => hd.mono h

theorem lipBound_const (I : Band) (d : U) : I.LipBound (fun _ => d) 0 :=
  ⟨le_rfl, fun _ _ _ _ => by simp⟩

theorem lip_const (I : Band) (d : U) : I.Lip (fun _ => d) := ⟨_, lipBound_const ..⟩

variable [IsOrderedAddMonoid U]

theorem LipBound.add (hp : I.LipBound p d) (hq : I.LipBound q e) :
    I.LipBound (fun r => p r + q r) (d + e) :=
  ⟨add_nonneg hp.nonneg hq.nonneg, fun r hr s hs => by
    refine (add_le_add (hp.bound r hr s hs) (hq.bound r hr s hs)).trans ?_
    rw [smul_add, add_add_add_comm]⟩

theorem Lip.add (hp : I.Lip p) (hq : I.Lip q) : I.Lip (fun r => p r + q r) := by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, hq⟩ := hq
  exact ⟨_, hp.add hq⟩

variable [PosSMulMono ℝ U]

theorem LipBound.weaken (hp : I.LipBound p d) (h : d ≤ e) : I.LipBound p e :=
  ⟨hp.nonneg.trans h, fun r hr s hs =>
    (hp.bound r hr s hs).trans (add_le_add le_rfl (smul_le_smul_of_nonneg_left h (abs_nonneg _)))⟩

theorem LipBound.small (hp : I.LipBound p d) {ε : ℝ} (h : I.span ≤ ε)
    {r s : ℝ} (hr : r ∈ I.range) (hs : s ∈ I.range) :
    p r ≤ p s + ε • d :=
  (hp.bound r hr s hs).trans (add_le_add le_rfl
    (smul_le_smul_of_nonneg_right ((abs_sub_le_span hr hs).trans h) hp.nonneg))

theorem Lip.exists_bound (hp : I.Lip p) : ∃ d, ∀ r ∈ I.range, p r ≤ d := by
  obtain ⟨_, hp⟩ := hp
  exact ⟨_, fun _ hr => hp.small le_rfl hr I.lo_mem⟩

end

variable [Lattice U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

theorem lipBound_smul (I : Band) (d : U) : I.LipBound (fun r => r • d) |d| := by
  refine ⟨abs_nonneg _, fun r _ s _ => ?_⟩
  rw [add_comm, ← sub_le_iff_le_add, ← sub_smul]
  generalize r - s = t
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]; exact smul_le_smul_of_nonneg_left (le_abs_self _) h
  · rw [abs_of_nonpos h, ← neg_smul_neg t d]
    exact smul_le_smul_of_nonneg_left (neg_le_abs _) (neg_nonneg.mpr h)

theorem lip_smul (I : Band) (d : U) : I.Lip (fun r => r • d) := ⟨_, lipBound_smul ..⟩

theorem lip_affine (I : Band) (d e : U) : I.Lip (fun r => r • d + e) :=
  (I.lip_smul d).add (I.lip_const e)

omit [PosSMulMono ℝ U] in
theorem LipBound.inf (hp : I.LipBound p d) (hq : I.LipBound q d) :
    I.LipBound (fun r => p r ⊓ q r) d :=
  ⟨hp.nonneg, fun r hr s hs => by
    rw [inf_add]
    exact inf_le_inf (hp.bound r hr s hs) (hq.bound r hr s hs)⟩

theorem Lip.inf (hp : I.Lip p) (hq : I.Lip q) : I.Lip (fun r => p r ⊓ q r) := by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, hq⟩ := hq
  exact ⟨_, (hp.weaken le_sup_left).inf (hq.weaken le_sup_right)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Band
