module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Pair

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

open Classical

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {A B C D : Submodule F V} {x y : V} {w u : List V} {e : V ≃ₗ[F] V}
variable {f g : Two V} {i r b : List V} {k : ℕ}
variable {p : Phase}

namespace Bottom

/-- At a low degree we can upgrade vanishing where blue doesn't span to vanishing everywhere,
for the coboundary of a small cochain. This is where we use the pairing calculation. -/
lemma upgrade [FiniteDimensional F V]
    (le : A ≤ B) (bound : k ≤ 2 * (rank B - rank A)) (hf : Small A B f)
    (h : ∀ ⦃w b⦄, Valid A B w → Valid A B b →
      w.length + b.length = k → span A b ≠ B → tot f w b = 0) :
    ∀ ⦃w b⦄, Valid A B w → Valid A B b → w.length + b.length = k → tot f w b = 0 := by
  -- Isolate this degree and restrict to valid words.
  let F' : Two V := fun w b ↦
    if Valid A B w ∧ Valid A B b ∧ w.length + b.length = k then tot f w b else 0
  have eq (w b) (hw : Valid A B w) (hb : Valid A B b) :
      F' w b = if w.length + b.length = k then tot f w b else 0 := by simp [F',hw,hb]
  have inv (e : V ≃ₗ[F] V) (he : Fix e A) (he' : image e B = B) (w b) :
      F' (w.map e) (b.map e) = F' w b := by
    simp only [F', valid_map he he', List.length_map]
    split
    · rename_i h; exact hf.cob.inv he he' h.1 h.2.1
    rfl
  have closed (w b) (hw : Valid A B w) (hb : Valid A B b) : tot F' w b = 0 := by
    by_cases l : w.length + b.length = k+1
    · rw [← tot_tot f w b]
      unfold tot
      congr 1
      · refine δ_congr fun u t ↦ ?_
        rw [eq _ _ (hw.face t) hb, _root_.ite_eq_left (by have := t.length; omega)]
        rfl
      congr 1
      refine δ_congr fun u t ↦ ?_
      rw [eq _ _ hw (hb.face t), _root_.ite_eq_left (by have := t.length; omega)]
      rfl
    · rw [tot, δ_eq_zero, δ_eq_zero, mul_zero, add_zero]
      · exact fun u t ↦ by rw [eq _ _ hw (hb.face t), _root_.ite_eq_right (by have := t.length; omega)]
      · exact fun u t ↦ by rw [eq _ _ (hw.face t) hb, _root_.ite_eq_right (by have := t.length; omega)]
  -- Both words span wherever nonzero, so the degree is forced and both are bases.
  have supp (w b) (n : F' w b ≠ 0) : Basis A B w ∧ Basis A B b := by
    unfold F' at n
    split at n
    swap; · contradiction
    rename_i hw
    obtain ⟨hw,hb,l⟩ := hw
    have sw := le_antisymm (hw.span_le le) (hf.cob.support hw hb n).full
    have sb : span A b = B := by_contra fun ne ↦ n (h hw hb l ne)
    have rw' := rank_span_le A w; rw [sw] at rw'
    have rb := rank_span_le A b; rw [sb] at rb
    have := rank_mono le
    exact ⟨⟨sw,by omega⟩,⟨sb,by omega⟩⟩
  -- So total closedness gives separate closedness.
  have pair : IsPair A B F' := by
    have dl (w b) (hw : Valid A B w) (hb : Valid A B b) :
        δ (fun u ↦ F' u b) w = 0 := by
      by_cases len : b.length = rank B - rank A
      · have r : δ (F' w) b = 0 := by
          refine δ_eq_zero fun v t ↦ ?_
          by_contra ne
          exact Nat.succ_ne_self _ (t.length.trans (len.trans (supp w v ne).2.length.symm))
        have c := closed w b hw hb
        rwa [tot, r, mul_zero, add_zero] at c
      refine δ_eq_zero fun u _ ↦ ?_
      by_contra ne
      exact len (supp u b ne).2.length
    refine ⟨le,dl,?_,supp,inv⟩
    intro w b hw hb
    have c := closed w b hw hb
    rwa [tot, dl w b hw hb, zero_add, mul_eq_zero_iff_left (by simp)] at c
  -- Since F' comes from the coboundary of a *tight* cochain,
  -- it also vanishes on the diagonal.
  have diag (w) : F' w w = 0 := by
    by_contra n
    have basis := (supp _ _ n).1
    have hw := basis.valid
    have low (u) (t : Face u w) (s : B ≤ span A u) : False := by
      have := (rank_mono s).trans (rank_span_le A u)
      have := basis.2
      have := t.length
      omega
    apply n
    rw [eq _ _ hw hw, tot, δ_eq_zero, δ_eq_zero, mul_zero, add_zero, ite_self]
    · intro u t
      by_contra ne
      have s := (hf.support hw (hw.face t) ne).faces t
      rw [sup_idem] at s
      exact low u t s
    · intro u t
      by_contra ne
      exact low u t (hf.support (hw.face t) hw ne).full
  intro w b hw hb l
  have e := pair.zero diag w b
  rwa [eq _ _ hw hb, _root_.ite_eq_left l] at e

end Bottom

variable [FiniteDimensional F V]

/-- Local calculation in a frame for the split phase.

With the inside letters and the blue word fixed, the outside cochain
is exact (the residual vanishes). Split according to the two degrees.
If outside degree is low, use rank induction; if inside total degree is at or
below the critical degree, apply the pairing calculation to the shadow,
using vanishing at earlier phases to get the nonspanning case. -/
lemma Stage.shadow_zero (s : Stage A B k f p) (lower : Lower A B) (P : Frame A B D C)
    (hr : Valid A D r) (hi : Valid A C i) (hb : Valid A C b) (sb : span A b = C)
    (l : (r ++ i).length + b.length = k+1) (eq : phase A (r ++ i) b = p) :
    shadow A D r (tot f) i b = 0 := by
  have len : b.length = p.len := by rw [← eq]; rfl
  rw [P.phase_sorted hr hi sb] at eq
  rw [List.length_append] at l
  have pos : rank A < rank C := by
    apply rank_lt
    refine lt_of_le_not_ge P.sub_right (fun le ↦ ?_)
    have nz := s.pos
    rw [← len] at nz
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b (List.ne_nil_of_length_pos nz)
    exact (hb x hx).2 (le (hb x hx).1)
  have rk := P.rank_eq
  by_cases low : r.length < 2 * (rank D - rank A)
  · have van := lower P.sub_left (by omega) low
    refine van.residual_zero P.sub_left hr (s.small.cob.sliced P hi hb) ?_
    -- Outside closedness by the inside-length subfiltration.
    intro w hw lw
    have ii : δ (fun u ↦ tot f (w ++ u) b) i = 0 := by
      refine δ_eq_zero fun u t ↦ ?_
      have := t.length
      apply s.earlier (P.valid hw (hi.face t)) (hb.mono_right P.right)
        (by rw [List.length_append]; omega)
      rw [← eq, P.phase_sorted hw (hi.face t) sb]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (by omega)))
    have rc := s.red_closed (P.valid hw hi) (hb.mono_right P.right)
      (by rw [List.length_append]; omega) len
    rw [δ_append, ii, mul_zero, add_zero] at rc
    exact rc
  have bound : i.length + b.length ≤ 2 * (rank C - rank A) := by
    have := s.bound
    omega
  have sh := s.small.shadowed P hr
  rw [s.small.shadow_tot P hr hi hb, Bottom.upgrade P.sub_right bound sh _ hi hb rfl, mul_zero]
  intro i' b' hi' hb' l' gap
  by_contra ne
  have len' : b'.length ≤ b.length := by
    have h₁ := rank_span_le A b; rw [sb] at h₁
    have h₂ := (rank_mono (sh.cob.support hi' hb' ne).full).trans (rank_span_le A i')
    omega
  -- Now the nonspan is an earlier phase.
  have e : shadow A D r (tot f) i' b' = 0 := by
    refine residual_zero hr (fun w hw lw ↦ ?_)
    refine s.earlier (P.valid hw hi') (hb'.mono_right P.right) (by rw [List.length_append]; omega) ?_
    rw [← eq]
    rcases len'.eq_or_lt with e|lt
    · exact Phase.of_rk e (rank_lt (lt_of_le_of_ne (hb'.span_le P.sub_right) gap))
    · exact Phase.of_len lt
  rw [s.small.shadow_tot P hr hi' hb', mul_eq_zero_iff_left (by simp)] at e
  exact ne e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
