module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Win

/-! A closed-prefix optimizer, with a sharp strike certificate.
Unlike `Tip`, usable on a subdomain and requiring no supermodularity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

section

variable {L L' : Type} [Lattice L] [Ranked L]
    [Lattice L'] [Ranked L']

/-- Peak in the feasible set `A`, with left-derivative certificate for net rank. -/
structure Crest (A : Set L) (d : L → ℝ) (t : ℝ) (P : L) : Prop where
  mem : P ∈ A
  peak (x) (hx : x ∈ A) : net d t x ≤ net d t P
  largest (x) (hx : x ∈ A) : net d t P ≤ net d t x → x ≤ P
  sharp (u) :
    (∀ s b, (∀ x, x ∈ A → net d s x ≤ b) → net d t P + (t-s)*u ≤ b) →
    u ≤ rk P

variable {A : Set L} {A' : Set L'} {d : L → ℝ} {d' : L' → ℝ} {t : ℝ} {P : L} {Q : L'}

theorem Tip.crest {a b} (h : Tariff d) (p : Tip d a b t P) :
    Crest (Set.Icc a b) d t P where
  mem := ⟨p.lo,p.hi⟩
  peak x hx := p.max h hx.1 hx.2
  largest x hx := p.ge h hx.1 hx.2
  sharp u hu := by
    apply (sub_le_sub_iff_right (rk a)).mp
    apply p.cap
    intro s
    rw [← p.eq]
    have z := hu s (win d a b s + net d s a)
      (fun _ hx => sub_le_iff_le_add.mp (h.le_win hx.1 hx.2 s))
    unfold gain net
    unfold net at z
    linarith only [z]

theorem Crest.push (p : Crest A d t P) (f : L → L') (r c : ℝ)
    (onto : ∀ y, y ∈ A' ↔ ∃ x ∈ A, f x = y)
    (mono : Monotone f)
    (rank : ∀ x ∈ A, rk (f x) = rk x + r)
    (fee : ∀ x ∈ A, d' (f x) = d x + c) :
    Crest A' d' t (f P) := by
  have eq x (hx : x ∈ A) s : net d' s (f x) = net d s x + c - s*r := by
    unfold net
    rw [fee x hx, rank x hx]
    ring
  constructor
  · exact (onto _).mpr ⟨_,p.mem,rfl⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (onto _).mp hy
    rw [eq x hx, eq P p.mem, sub_le_sub_iff_right, add_le_add_iff_right]
    exact p.peak _ hx
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (onto _).mp hy
    rw [eq x hx, eq P p.mem, sub_le_sub_iff_right, add_le_add_iff_right]
    exact fun e => mono (p.largest _ hx e)
  · intro u hu
    rw [rank _ p.mem, ← sub_le_iff_le_add]
    apply p.sharp
    intro s b h
    specialize hu s (b+c-s*r) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (onto _).mp hy
      rw [eq x hx, sub_le_sub_iff_right, add_le_add_iff_right]
      exact h x hx)
    rw [eq P p.mem] at hu
    linarith only [hu]

/-- A crest moves under feasible extension if no-strike gains. -/
theorem Crest.same (p : Crest A d t P) (q : Crest A' d' t Q)
    (R : L') (good : R ∈ A') (rank : rk R = rk P) (fee : d' R = d P)
    (no : ∀ s b, (∀ x, x ∈ A → net d s x ≤ b) → ∀ y, y ∈ A' → net d' s y ≤ b) :
    R = Q := by
  have eq : net d' t R = net d t P := by rw [net,fee,rank]; rfl
  have eq' : net d' t Q = net d t P :=
    le_antisymm (no _ _ p.peak _ q.mem) (eq.ge.trans (q.peak _ good))
  apply eq_of_le_of_rk_ge (q.largest R good (eq'.trans eq.symm).le)
  rw [rank]
  refine p.sharp _ fun s b h => ?_
  rw [← eq']
  specialize no s b h _ q.mem
  unfold net at *
  linarith only [no]

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
