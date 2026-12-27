module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Clock

@[expose] public section
noncomputable section

/-!
# Slope meshes
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

/-- Nonempty closed interval for slopes. Nonemptiness is useful because
the pieces can include zero-frequency terms. -/
structure Span where
  a : ℝ
  b : ℝ
  ok : a ≤ b

namespace Span

def sub (s t : Span) := t.a ≤ s.a ∧ s.b ≤ t.b
def width (s : Span) := s.b - s.a
def bound (s : Span) (T : ℝ) := -T ≤ s.a ∧ s.b ≤ T

variable {s t : Span} {T U : ℝ}

lemma sub_rfl : s.sub s := ⟨le_rfl,le_rfl⟩

lemma sub.trans {r} (h : s.sub t) (g : t.sub r) : s.sub r :=
  ⟨g.1.trans h.1,h.2.trans g.2⟩

lemma bound.mono (h : s.bound T) (e : T ≤ U) : s.bound U :=
  ⟨(neg_le_neg e).trans h.1,h.2.trans e⟩

lemma bound.sub (h : t.bound T) (g : s.sub t) : s.bound T :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

lemma bound.abs (h : s.bound T) : |s.a| ≤ T :=
  abs_le.mpr ⟨h.1,s.ok.trans h.2⟩

lemma bound.width (h : s.bound T) : s.width ≤ 2*T := by
  obtain ⟨p,q⟩ := h; unfold Span.width; linarith

def full (T : ℝ) (_h : 0 ≤ T) : Span := ⟨-T,T,by linarith⟩

lemma bound_full (T : ℝ) (h : 0 ≤ T) : (full T h).bound T := ⟨le_rfl,le_rfl⟩

end Span

structure Mesh (s : Span) where
  n : ℕ
  pos : 0 < n
  g : ℤ → ℝ
  mono : Monotone g
  left : g (-n) = s.a
  right : g n = s.b

namespace Mesh

variable {s : Span} (m : Mesh s)

abbrev Index := ↥(bins m.n)

def cell (i : m.Index) : Span :=
  ⟨m.g i,m.g (i+1),m.mono (by omega)⟩

lemma sub (i) : (m.cell i).sub s := by
  obtain ⟨a,b⟩ := mem_bins.mp i.property
  exact ⟨m.left ▸ m.mono a, m.right ▸ m.mono (show (i:ℤ)+1 ≤ m.n by omega)⟩

lemma card : Fintype.card m.Index = 2*m.n := by simp [Index]

variable {W : Type} [CommRing W] [Shop W] {M : Clock W} {d : ℕ}

lemma fine (h : s.bound (M d)) :
    ∃ m : Mesh s, (2:ℝ)*m.n ≤ M (d+1) ∧
      ∀ i, (m.cell i).width ≤ 1 / M d := by
  let n := ⌈M d ^ 2⌉₊
  have hp := M.pos d
  have hq : 0 < M d ^ 2 := by positivity
  have pn : 0 < n := Nat.ceil_pos.mpr hq
  let w := (s.b - s.a)/(2*n)
  let g (i : ℤ) := s.a + ((i:ℝ)+n)*w
  have mg : Monotone g := by
    have sw : 0 ≤ w := div_nonneg (sub_nonneg.mpr s.ok) (by positivity)
    intro i j hij
    unfold g
    gcongr
  have gr : g n = s.b := by
    unfold g w
    rw [Int.cast_natCast,← two_mul,mul_div_cancel₀ _ (by positivity)]
    ring
  refine ⟨⟨n,pn,g,mg,by simp [g],gr⟩, ?_, ?_⟩
  · change 2*(n:ℝ) ≤ _
    calc
      _ ≤ 4*M d ^ 2 := by
        linarith [Nat.ceil_lt_add_one hq.le, one_le_pow₀ (n := 2) (M.one d)]
      _ ≤ M d ^ 3 := by
        rw [pow_succ' _ 2]
        exact mul_le_mul_of_nonneg_right (by linarith [M.huge d]) hq.le
      _ ≤ _ := M.step (by omega) (by decide)
  · intro i
    change g ((i:ℤ)+1) - g i ≤ _
    rw [show g ((i:ℤ)+1) - g i = w by unfold g; push_cast; ring]
    refine (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)*n) hp).mpr ?_
    calc
      _ ≤ 2*M d*M d := mul_le_mul_of_nonneg_right h.width hp.le
      _ ≤ _ := by linarith [Nat.le_ceil (M d ^ 2)]

end Mesh
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
