module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import OAI.NumberTheory.Langlands.CutMetric

/-!
# Simultaneous approximate complements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter

namespace Forge

variable {S : Space} {I B : Ivl S}

lemma exists_maximal {p : Set (Cut S)} (h : IsClosed p) (b : BddAbove p)
    {x} (hx : x ∈ p) : ∃ y, x ≤ y ∧ Maximal (· ∈ p) y := by
  refine zorn_le_nonempty₀ p ?_ x hx
  intro c cp ch y hy
  obtain ⟨u,hu⟩ := Ranked.exists_isLUB c ⟨_,hy⟩ (b.mono cp)
  have : Nonempty c := ⟨⟨_,hy⟩⟩
  have : IsDirectedOrder c := ch.directedOn.isDirectedOrder
  exact ⟨u,h.mem_of_tendsto (SupConvergenceClass.tendsto_coe_atTop_isLUB u c hu)
    (.of_forall (fun z => cp z.2)),hu.1⟩

/-- Test lattice conditions including a "general position" property:
for a finite list of proper elements, a single new element meets each
in a small fraction of its size. -/
structure Natural (I : Ivl S) (Λ : Set (Cut S)) : Prop where
  has {x} : x ∈ Λ → I.Has x
  closed : IsClosed Λ
  sup {x y} : x ∈ Λ → y ∈ Λ → x ⊔ y ∈ Λ
  new {τ : Type} [Finite τ] [Nonempty τ] (x : τ → Cut S)
    (h : ∀ j, x j ∈ Λ ∧ x j ≠ I.hi) {σ : ℝ} (hσ : 0 < σ) :
    ∃ y ∈ Λ, ∀ j, I.size (x j ⊓ y) < σ * I.size y

variable {Λ : Set (Cut S)} {τ : Type} [Finite τ] [Nonempty τ]

lemma Natural.complement (h : Natural I Λ)
    (x : τ → Cut S) (hx : ∀ j, x j ∈ Λ) {d} (hd : d ∈ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ Λ, d ≤ c ∧ (∃ j, c ⊔ x j = I.hi) ∧
      ∀ j, I.size (c ⊓ x j) ≤ I.size (d ⊓ x j) + ε := by
  obtain ⟨σ,hσ,hs,hs'⟩ : ∃ σ : ℝ, 0 < σ ∧ σ * I.rk ≤ ε ∧ σ ≤ 1 := by
    have hr : 0 < I.rk + 1 := by linarith [I.rk_nonneg]
    refine ⟨_,lt_min (div_pos hε hr) zero_lt_one,?_,min_le_right ..⟩
    exact (mul_le_mul (min_le_left ..) (le_add_of_nonneg_right zero_le_one)
      I.rk_nonneg (div_pos hε hr).le).trans_eq (div_mul_cancel₀ _ hr.ne')
  let p := Λ ∩ {c | ∀ j, I.size (c ⊓ x j) ≤ I.size (d ⊓ x j) + σ * I.size c}
  have cp : IsClosed p := by
    apply h.closed.inter
    rw [Set.ofPred_forall]
    refine isClosed_iInter (fun j => ?_)
    have hc : Continuous I.size := Cut.continuous_rk.sub continuous_const
    exact isClosed_le (hc.comp (continuous_id.inf continuous_const))
      (continuous_const.add (continuous_const.mul hc))
  have dp : d ∈ p := ⟨hd,fun _ =>
    le_add_of_nonneg_right (mul_nonneg hσ.le (h.has hd).size_nonneg)⟩
  obtain ⟨c,dc,⟨cm,ch⟩,mx⟩ :=
    exists_maximal cp ⟨_,fun _ z => (h.has z.1).2⟩ dp
  refine ⟨c,cm,dc,?_,fun j => (ch j).trans
    (by gcongr; exact (mul_le_mul_of_nonneg_left (h.has cm).size_le hσ.le).trans hs)⟩
  by_contra! hn
  obtain ⟨y,ym,yh⟩ := h.new (fun j => c ⊔ x j) (fun j => ⟨h.sup cm (hx j),hn j⟩) hσ
  have step (j) :
      I.size ((c ⊔ y) ⊓ x j) < I.size (c ⊓ x j) + σ * I.size (c ⊔ y) - σ * I.size c := by
    have eq := I.size_sup_add_size_inf (c ⊔ y) (x j)
    rw [sup_right_comm] at eq
    have bound := mul_le_of_le_one_left
      ((h.has cm).inf (h.has ym)).size_nonneg hs'
    have b := I.size_sup_add_size_inf c y
    linarith only [eq,b,bound, I.size_sup_add_size_inf (c ⊔ x j) y,
      I.size_sup_add_size_inf c (x j), yh j, congrArg (σ * ·) b]
  have hp : c ⊔ y ∈ p := by
    refine ⟨h.sup cm ym,fun j => ?_⟩
    linarith only [step j, ch j]
  have ht := step (Classical.ofNonempty)
  rw [le_antisymm (mx hp le_sup_left) le_sup_left] at ht
  simp at ht

private lemma project {x c} (hx : I.Has x) (hc : I.Has c) (hb : B.IsQuot I)
    (inj : B.lo ⊓ x = I.lo) (full : c ⊔ x = I.hi) :
    let a := ((I.quot c).ident ≫ₖ (I.sub x).ident) ≫ₖ B.ident
    a.Rel I B ∧ a.dom = I.hi ∧ a.ker = c ∧ B.size a.mulVal ≤ I.size (c ⊓ x) := by
  have q := I.isQuot_quot c
  have s := I.isSub_sub x
  have qr : (I.quot c).ident.Rel I I := (q.within.prod q.within).has (I.quot c).rel_ident
  have sr : (I.sub x).ident.Rel I I := (s.within.prod s.within).has (I.sub x).rel_ident
  refine ⟨(qr.seq sr).seq hb.proj.rel,?_,?_,?_⟩
  · rw [hb.proj.dom_seq (qr.seq sr),Cut.dom_seq,Ivl.dom_ident,hx.sub_hi,Ivl.rev_ident,
        Ivl.image_ident,q.clamp hx,hc.quot_lo,sup_comm,full]
  · rw [Cut.seq_assoc,Cut.ker_seq,Cut.ker_seq,Ivl.rev_ident,Ivl.rev_ident,Ivl.ker_ident,
        (I.sub x).image_ident,s.clamp hb.within.has_lo,hx.sub_hi,inj,q.proj.image_lo,hc.quot_lo]
  · rw [Cut.mulVal_seq,Cut.mulVal_seq,Ivl.mulVal_ident,hc.quot_lo,(I.sub x).image_ident,s.clamp hc,
        hx.sub_hi]
    exact hb.proj.size_image_le (hc.inf hx)

lemma Natural.project (h : Natural I Λ) {s : Set Wire}
    (support : ∀ x ∈ Λ, Supports s x) (si : Supports s I)
    (hb : B.IsQuot I) (sb : Supports s B)
    (x : τ → Cut S) (hx : ∀ j, x j ∈ Λ) (hi : ∀ j, B.lo ⊓ x j = I.lo)
    {d} (hd : d ∈ Λ) {ε : ℝ} (hε : 0 < ε) (meet : ∀ j, I.size (d ⊓ x j) ≤ ε) :
    ∃ a : Cut S, Supports s a ∧ a.Rel I B ∧ a.dom = I.hi ∧ d ≤ a.ker ∧
      B.size a.mulVal ≤ ε + ε ∧
      ∀ j, I.size (x j) - (ε + ε) ≤ B.size (a.image (x j)) := by
  obtain ⟨c,hc,dc,⟨j,hf⟩,bound⟩ := h.complement x hx hd hε
  obtain ⟨r,w,k,m⟩ := Forge.project (h.has (hx j)) (h.has hc) hb (hi j) hf
  have l i : I.size (c ⊓ x i) ≤ ε + ε := (bound i).trans (by gcongr; exact meet i)
  refine ⟨_,?_,r,w,dc.trans_eq k.symm,m.trans (l j),?_⟩
  · intro g hg
    simp [si g hg,sb g hg,support c hc g hg,support _ (hx j) g hg]
  · intro i
    rw [I.size_image B,w,k,inf_of_le_right (h.has (hx i)).2]
    exact sub_le_sub (le_add_of_nonneg_left r.has_mulVal.size_nonneg) (l i)

end Forge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
