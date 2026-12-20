module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Recover

/-!
# Projection centering helpers
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Filter
open scoped Topology Quaternion

/-- A converging edge for a recovery probe. -/
structure ProbeLine {α : Type} (l : Filter α) (u v : ℕ) (p : α → Packet)
    (x : ℍ) : Prop where
  entry : Tendsto (fun n => star (p n).q) l (𝓝 x)
  error : Tendsto (fun n => (p n).δ) l (𝓝 0)
  comass (h : u ≤ v) : Tendsto (fun n => (p n).comass) l (𝓝 0)
  mass (h : v ≤ u) : Tendsto (fun n => (p n).mass) l (𝓝 0)

namespace ProbeLine
variable {α : Type} {l : Filter α} {u v : ℕ} {p : α → Packet} {x : ℍ}

lemma zero : ProbeLine l u v (fun _ => 0) 0 := by
  constructor
  · simp; exact tendsto_const_nhds
  · simp; exact tendsto_const_nhds
  · intro; simp; exact tendsto_const_nhds
  · intro; simp; exact tendsto_const_nhds

lemma recover (h : u < v) (x : ℍ) :
    ProbeLine atTop u v (Packet.recover (star x)) x where
  entry := by simp only [Packet.q_recover, star_star]; exact tendsto_const_nhds
  error := Packet.tendsto_δ_recover _
  comass _ := Packet.tendsto_comass_recover _
  mass e := False.elim (h.not_ge e)

lemma recover_star (h : v < u) (x : ℍ) :
    ProbeLine atTop u v (fun n => star (Packet.recover x n)) x where
  entry := by simp only [Packet.q_star, Packet.q_recover, star_star]; exact tendsto_const_nhds
  error := by simp only [Packet.δ_star]; exact Packet.tendsto_δ_recover _
  comass e := False.elim (h.not_ge e)
  mass _ := by simp only [Packet.mass_star]; exact Packet.tendsto_comass_recover _

lemma comp {β : Type} {m : Filter β} (h : ProbeLine l u v p x)
    {f : β → α} (hf : Tendsto f m l) :
    ProbeLine m u v (fun n => p (f n)) x where
  entry := h.entry.comp hf
  error := h.error.comp hf
  comass huv := (h.comass huv).comp hf
  mass hvu := (h.mass hvu).comp hf

end ProbeLine

variable {G : QGroup} {a : ℕ} {α ι : Type}

/-- A converging family of edges for a recovery probe. -/
def ProbeLines (l : Filter α) (r : ι → ℕ) (s : ℕ) (p : α → ι → Packet) (x : QCol ι) : Prop :=
  ∀ i, ProbeLine l (r i) s (fun n => p n i) (x i ())

variable {l : Filter α} {r : ι → ℕ} {s : ℕ} {p : α → ι → Packet} {x : QCol ι}

namespace ProbeLines

lemma exists_forward (x : QCol ι) (h : ∀ i, r i < s) :
    ∃ p : ℕ → ι → Packet, ProbeLines atTop r s p x :=
  ⟨fun n i => Packet.recover (star (x i ())) n, fun i => ProbeLine.recover (h i) _⟩

lemma exists_backward (x : QCol ι) (h : ∀ i, s < r i) :
    ∃ p : ℕ → ι → Packet, ProbeLines atTop r s p x :=
  ⟨fun n i => star (Packet.recover (x i ()) n), fun i => ProbeLine.recover_star (h i) _⟩

lemma erase [Finite ι] (hp : ProbeLines l r s p x) (i : ι) :
    ProbeLines l (verase r i) s (fun n => verase (p n) i)
      (QMat.select (Subtype.val : {j // j ≠ i} → ι) * x) := by
  intro j
  rw [QMat.select_mul_apply]
  exact hp j

lemma sum_mass [Fintype ι] (hp : ProbeLines l r s p x) (h : ∀ i, s ≤ r i) :
    Tendsto (fun n => ∑ i, (p n i).mass) l (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (hp i).mass (h i))

lemma vaug_zero (hp : ProbeLines l r s p x) (u : ℕ) :
    ProbeLines l (vaug r u) s (fun n => vaug (p n) 0) (x.vcat 0) := by
  rintro (i|i)
  · exact hp i
  · exact ProbeLine.zero

end ProbeLines

namespace Centering

variable [Finite ι] {A : α → Edges ι Packet} {k : α → ι → ℝ} {D : HMat ι}

lemma probe (h : Centering a l r A k D) (hp : ProbeLines l r s p x) (t : ℝ) :
    Centering a l (vaug r s) (fun n => (A n).aug (p n)) (fun n => vaug (k n) t)
      (D.aug x (t/a)) :=
  h.aug s x tendsto_const_nhds (fun i => (hp i).entry) (fun i => (hp i).error)
    (fun i => (hp i).comass) (fun i => (hp i).mass)

lemma probe_vol (h : Centering a l r A k D) (hp : ProbeLines l r s p x) (t : ℝ)
    (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet) :
    Tendsto (fun n => S.v ((B + A n).aug (p n)) (vaug (k n) t))
      l (𝓝 (S.center (B.aug 0) (D.aug x (t/a)))) := by
  simpa only [← Edges.aug_add, zero_add] using (h.probe hp t).vol S (B.aug 0)

lemma vol0 (h : Centering a l r A k D) (S : Sky G a) [S.BaseLaw] :
    Tendsto (fun n => S.v (A n) (k n)) l (𝓝 (S.center 0 D)) := by
  simpa only [zero_add] using h.vol S 0

lemma shift_zero (h : Centering a l r A k D) {e : α → ι → ℝ} (he : Tendsto e l (𝓝 0)) :
    Centering a l r A (fun n => k n + e n) D := by simpa using h.shift he

lemma shift_sub (h : Centering a l r A k D) {e : α → ι → ℝ} {d}
    (he : Tendsto e l (𝓝 d)) :
    Centering a l r A (fun n => k n - e n) (D - wdiag a d) := by
  have hn : wdiag a (-d) = -wdiag a d := by simpa using wdiag_sub a 0 d
  simpa only [hn, sub_eq_add_neg] using h.shift he.neg

end Centering
end OAI.NumberTheory.BSD.RADCOM.C09
