module

public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Bpf
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space

/-!
# Existence of pencils on multiples of theta
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open AG AG.Space CategoryTheory

variable {A : Type} [CommRing A]

namespace AG.Line

variable {X Y : Space A} {L : Line X}

def HasPencil (L : Line X) : Prop :=
  ∃ s ∈ L.sects, ∃ t ∈ L.sects, Bpf s t

lemma HasPencil.nsmul (h : L.HasPencil) (n : ℕ) : (n • L).HasPencil := by
  obtain ⟨_, hs, _, ht, hb⟩ := h
  exact ⟨_, pow_mem hs _, _, pow_mem ht _, hb.pow ..⟩

lemma HasPencil.pull (h : L.HasPencil) (f : Y ⟶ X) : (L.pull f).HasPencil := by
  obtain ⟨_, hs, _, ht, hb⟩ := h
  exact ⟨_, L.comap_mem f hs, _, L.comap_mem f ht, hb.comap f⟩

end AG.Line

namespace Curve

variable (E : Curve) (A)

lemma bpf_sz_sx : Bpf (E.sz A) (E.sx A) :=
  fun _ p => (Proj.x_or_z p).symm

lemma bpf_sz_sy : Bpf (E.sz A) (E.sy A) := by
  intro R p
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨u, e⟩ := Proj.near p h
  rw [sy_apply, e]
  exact u

/-- Pencil generator nonvanishing at the origin (orders ≥ 2). -/
def snear (n : ℕ) : (E.X A).Fn :=
  E.sx A ^ ((n - 3 * (n % 2)) / 2) * E.sy A ^ (n % 2)

lemma snear_mem {n : ℕ} (hn : n ≠ 1) : E.snear A n ∈ (n • E.theta A).sects := by
  have h := Line.mul_mem (Line.pow_mem (E.sx_mem A) ((n - 3 * (n % 2)) / 2))
    (Line.pow_mem (E.sy_mem A) (n % 2))
  rw [← mul_smul, ← mul_smul, ← add_smul,
    show (n - 3 * (n % 2)) / 2 * 2 + n % 2 * 3 = n by omega] at h
  exact h

lemma bpf_sz_snear (n : ℕ) : Bpf (E.sz A) (E.snear A n) := by
  intro R p
  refine or_iff_not_imp_left.mpr fun h => ?_
  rw [snear, Fn.mul_apply, Fn.pow_apply, Fn.pow_apply]
  exact (((E.bpf_sz_sx A p).resolve_left h).pow _).mul
    (((E.bpf_sz_sy A p).resolve_left h).pow _)

lemma hasPencil_theta {n : ℕ} (hn : n ≠ 1) : (n • E.theta A).HasPencil := by
  have b := (E.bpf_sz_snear A n).pow n 1
  rw [pow_one] at b
  exact ⟨_, Line.pow_mem (E.sz_mem A) n, _, E.snear_mem A hn, b⟩

lemma hasPencil_pull_theta {n : ℕ} {X : Space A} (f : X ⟶ E.X A) (hn : n ≠ 1) :
    (n • (E.theta A).pull f).HasPencil := by
  rw [← Line.pull_nsmul]
  exact (E.hasPencil_theta A hn).pull f

end Curve
end OAI.NumberTheory.BSD.RADCOM
