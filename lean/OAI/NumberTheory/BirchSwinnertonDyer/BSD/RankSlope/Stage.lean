module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Cut

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}
variable {f g : Two V} {i r b : List V} {k : ℕ}
variable {p : Phase}

/-- Hypotheses for one stage of extension.
`f` is the current candidate; `tot f` is an obstruction supported (in degree k+1)
at phase p and later phases. The goal is to correct the phase-p part. -/
structure Stage (A B : Submodule F V) (k : ℕ) (f : Two V) (p : Phase) : Prop where
  le : A ≤ B
  bound : k < 2 * (rank B - rank A)
  pos : 0 < p.len
  small : Small A B f
  earlier : ∀ ⦃w b⦄, Valid A B w → Valid A B b → w.length + b.length = k+1 →
    phase A w b < p → tot f w b = 0

/-- Rank induction hypothesis. -/
def Lower (A B : Submodule F V) : Prop :=
  ∀ ⦃D : Submodule F V⦄, A ≤ D → rank D < rank B →
    ∀ ⦃n⦄, n < 2 * (rank D - rank A) → Vanishes A D n

def mask (A : Submodule F V) (p : Phase) (g : Two V) : Two V :=
  fun w b ↦ if phase A w b = p then g w b else 0

/-- There is a small cochain, after restricting to phase p, solving the red coboundary
equation at that phase. -/
def Solved (A B : Submodule F V) (k : ℕ) (f : Two V) (p : Phase) : Prop :=
  ∃ g, Small A B (mask A p g) ∧
    ∀ ⦃w b⦄, Valid A B w → Valid A B b → w.length + b.length = k+1 → phase A w b = p →
      Tight A B w b → δ (fun u ↦ mask A p g u b) w = tot f w b

lemma Stage.red_closed (s : Stage A B k f p) (hw : Valid A B w) (hb : Valid A B b)
    (l : w.length + b.length = k+2) (len : b.length = p.len) :
    δ (fun u ↦ tot f u b) w = 0 := by
  have t : δ (tot f w) b = 0 := by
    refine δ_eq_zero fun v tv ↦ ?_
    have := tv.length
    exact s.earlier hw (hb.face tv) (by omega)
      (Phase.of_len (show v.length < p.len by omega))
  have h := tot_tot f w b
  rwa [tot, t, mul_zero, add_zero] at h

lemma small_mask (ha : ∀ b, Altern (fun w ↦ g w b))
    (hi : ∀ ⦃e : V ≃ₗ[F] V⦄, Fix e A → image e B = B →
      ∀ ⦃w b⦄, Valid A B w → Valid A B b → phase A w b = p → g (w.map e) (b.map e) = g w b)
    (hs : ∀ ⦃w b⦄, Valid A B w → Valid A B b → phase A w b = p → g w b ≠ 0 → Tight A B w b) :
    Small A B (mask A p g) := by
  constructor
  · intro e he he' w b hw hb
    unfold mask
    rw [phase_map he]
    split
    · exact hi he he' hw hb (by assumption)
    rfl
  · intro b l x y r
    dsimp only [mask]
    rw [phase_perm A b ((List.Perm.swap y x r).append_left l)]
    split
    · exact ha b l x y r
    · rw [neg_zero]
  · intro w b hw hb n
    unfold mask at n
    split at n
    · exact hs hw hb (by assumption) n
    · contradiction

variable [FiniteDimensional F V]

lemma Stage.improve (s : Stage A B k f p) (h : Solved A B k f p) :
    ∃ f', Small A B f' ∧ (∀ w, f' w [] = f w []) ∧
      ∀ ⦃w b⦄, Valid A B w → Valid A B b → w.length + b.length = k+1 →
        phase A w b ≤ p → tot f' w b = 0 := by
  obtain ⟨g,hg,eq⟩ := h
  refine ⟨_,s.small.sub hg,?_,?_⟩
  · intro w
    have e : phase A w [] < p := Phase.of_len s.pos
    simp [mask, e.ne]
  intro w b hw hb l hp
  by_contra n
  have t := (s.small.sub hg).cob.support hw hb n
  have blue : δ (mask A p g w) b = 0 := by
    refine δ_eq_zero fun v tv ↦ ?_
    have e : phase A w v < phase A w b :=
      Phase.of_len (show v.length < b.length by rw [← tv.length]; exact Nat.lt_succ_self _)
    exact _root_.ite_eq_right (e.trans_le hp).ne
  apply n
  rw [tot_sub]
  conv_lhs => rhs; rw [tot]
  rw [blue, mul_zero, add_zero]
  rcases hp.eq_or_lt with e|lt
  · rw [eq hw hb l e t, sub_self]
  · rw [s.earlier hw hb l lt, δ_eq_zero, sub_self]
    exact fun u tu ↦ _root_.ite_eq_right ((phase_red A b tu.sublist).trans_lt lt).ne

def AllSolved (A : Submodule F V) : Prop :=
  ∀ ⦃B : Submodule F V⦄, Lower A B → ∀ ⦃k f p⦄, Stage A B k f p → Solved A B k f p

lemma AllSolved.extend (h : AllSolved A) (lower : Lower A B) (le : A ≤ B)
    (bound : k < 2 * (rank B - rank A))
    {a : List V → ℚ} (ha : Reduced A B a) (hc : ClosedAt A B k a) :
    ∃ f, Small A B f ∧ (∀ w, f w [] = a w) ∧
      ∀ ⦃w b⦄, Valid A B w → Valid A B b → w.length + b.length = k+1 → tot f w b = 0 := by
  -- Consider all candidates, recording the earliest phase of failure for each.
  let failures (f : Two V) : Set Phase := {p | ∃ w b, Valid A B w ∧ Valid A B b ∧
    w.length + b.length = k+1 ∧ phase A w b = p ∧ tot f w b ≠ 0}
  let S : Set Phase := {p | ∃ f, Small A B f ∧ (∀ w, f w [] = a w) ∧ IsLeast (failures f) p}
  have fin : S.Finite := by
    apply (phase_finite A (k+1)).subset
    rintro p ⟨f,-,-,least⟩
    obtain ⟨w,b,-,-,l,e,-⟩ := least.1
    exact ⟨w,b,l,e⟩
  by_contra no
  have fails (f : Two V) (hf : Small A B f) (ext : ∀ w, f w [] = a w) :
      ∃ p ∈ S, p ∈ failures f := by
    have ne : (failures f).Nonempty := by
      by_contra empty
      refine no ⟨f,hf,ext,fun w b hw hb l ↦ ?_⟩
      by_contra n
      exact empty ⟨_,w,b,hw,hb,l,rfl,n⟩
    have mem := wellFounded_lt.min_mem _ ne
    exact ⟨_,⟨f,hf,ext,mem,fun _ hp ↦ WellFoundedLT.min_le hp⟩,mem⟩
  have ne : S.Nonempty := by
    obtain ⟨f,hf,ext⟩ := ha.thicken
    obtain ⟨p,hp,-⟩ := fails f hf ext
    exact ⟨p,hp⟩
  obtain ⟨p,⟨f,hf,ext,least⟩,max⟩ := fin.exists_maximalFor id S ne
  have s : Stage A B k f p := by
    refine ⟨le,bound,?_,hf,?_⟩
    · obtain ⟨w,b,hw,-,l,e,n⟩ := least.1
      rw [← e]
      change 0 < b.length
      by_contra! z
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z)
      apply n
      rw [tot_nil, funext ext]
      exact hc hw l
    intro w b hw hb l lt
    by_contra n
    exact lt.not_ge (least.2 ⟨w,b,hw,hb,l,rfl,n⟩)
  obtain ⟨g,hg,ext',imp⟩ := s.improve (h lower s)
  obtain ⟨_,mem,w,b,hw,hb,l,rfl,n⟩ := fails g hg (fun w ↦ (ext' w).trans (ext w))
  have lt : p < phase A w b := lt_of_not_ge (fun le ↦ n (imp hw hb l le))
  exact lt.not_ge (max mem lt.le)

lemma AllSolved.vanishes (h : AllSolved A) (le : A ≤ B) (bound : k < 2 * (rank B - rank A)) :
    Vanishes A B k := by
  induction he : rank B using Nat.strong_induction_on generalizing B k with
  | _ n ih =>
    have lower : Lower A B :=
      fun D hd lt _ hk ↦ ih _ (lt.trans_eq he) hd hk rfl
    have lt : A < B := lt_of_le_of_ne le (by rintro rfl; omega)
    apply Vanishes.mk le
    intro a ha hc
    obtain ⟨f,hf,ext,t⟩ := h.extend lower le bound ha hc
    rw [← funext ext]
    exact hf.finish lt t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
