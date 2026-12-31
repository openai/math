module

public import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.DG.SeqTri

/-!
# Pointwise cuts and orthogonality for sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory DG

variable {D : DGCat.{0}} [Stable D] (P : Cuts D.triCat)
variable {X Y : Diag seq D}

/-- Cut a sequence, possibly at antitone thresholds. -/
lemma cut_sequence {p : ℕ → ℝ} (hp : Antitone p) (X : Diag seq D) :
    ∃ A B, (seq ⤇ D).triCat.ext A X B ∧
      ∀ i, P.High (p i) (A.ob i) ∧ P.Low (p i) (B.ob i) := by
  choose H L hi lo f g t using fun i => P.exists_cut (p i) (X.ob i)
  choose s hs using fun i : ℕ => P.lift (t (i+1)) (lo _)
    (P.high_mono (hi i) (hp (Nat.le_succ i))) (f i ≫ X.step i)
  obtain ⟨j,hj⟩ := seq.full (seq.mk H s) X f (fun i => by rw [seq.mk_step]; exact hs i)
  obtain ⟨_,_,u⟩ := (seq ⤇ D).triCat.cone j
  refine ⟨_,_,u.ext,fun i => ⟨hi i, ?_⟩⟩
  have v := u.vertex i
  rw [hj] at v
  exact P.low_iso (lo i) ((t i).cone_iso v).choose

lemma cut_seq (p : ℝ) (X : Diag seq D) :
    ∃ A B, (seq ⤇ D).triCat.ext A X B ∧
      ∀ i, P.IsCut p (A.ob i) (X.ob i) (B.ob i) := by
  obtain ⟨A,B,⟨_,_,t⟩,cuts⟩ := P.cut_sequence (p := fun _ => p) antitone_const X
  exact ⟨A,B,t.ext,fun i => ⟨(cuts i).1,(cuts i).2,(t.vertex i).ext⟩⟩

lemma sequence_orth {p : ℕ → ℝ} (hp : Antitone p)
    (hx : ∀ i, P.High (p i) (X.ob i)) (hy : ∀ i, P.Low (p i) (Y.ob i))
    (f : X ⟶ Y) : f = 0 := by
  obtain ⟨S,s⟩ := (seq ⤇ D).triCat.exists_susp X
  have d : seqGraph.Detect X Y := by
    rw [seqGraph.detect_iff_left s, seq.deltaSurj_iff]
    intro b
    refine ⟨fun _ => 0,fun i => ?_⟩
    have v := s.map (vert D (K := seq) i).exact
    have z : b i = 0 := P.orth (P.high_shift v (hx i)
      ((hp (Nat.le_succ i)).trans (by linarith))) (hy _) _
    simp [z]
  exact d _ fun i => P.orth (hx i) (hy i) _

lemma seq_orth {p : ℝ}
    (hx : ∀ i, P.High p (X.ob i)) (hy : ∀ i, P.Low p (Y.ob i))
    (f : X ⟶ Y) : f = 0 :=
  P.sequence_orth (p := fun _ => p) antitone_const hx hy f

/-- Upper phase bounds of a colimit in the order of "high" pieces. -/
lemma colim_high {f : X ⟶ Y} {p : ℝ} (hf : seq.IsColim f)
    (hx : ∀ i, P.High p (X.ob i)) : ∀ i, P.High p (Y.ob i) := by
  have a : P.High p (Y.ob 0) := by
    apply P.high_of_orth
    intro B hb g
    obtain ⟨u,e⟩ := (hf.isConst.bijective_zero (seq.const B)).2 g
    have z : u = 0 := (hf.universal _ (seq.isConst_const B)).1
      ((P.seq_orth hx (fun _ => hb) (f ≫ u)).trans (Limits.comp_zero ..).symm)
    rw [← e,z]
    exact atV_zero _
  intro i
  have := hf.isConst.go (Nat.zero_le i)
  exact P.high_iso a (asIso (Y.go (Nat.zero_le i)))

/-- To prove a sequence colimits to zero it suffices to do so on
all its lower pieces. Into each target truncate above the target phases. -/
lemma isNull_of_lower
    (h : ∀ (p : ℝ) (A B : Diag seq D), (seq ⤇ D).triCat.ext A X B →
      (∀ i, P.IsCut p (A.ob i) (X.ob i) (B.ob i)) → seq.IsNull B) : seq.IsNull X := by
  rw [seq.isNull_iff]
  intro T k
  obtain ⟨_,p,_,lo⟩ := P.bounded T
  obtain ⟨A,B,⟨f,g,t⟩,cuts⟩ := P.cut_seq p X
  exact t.desc_zero (h p A B t.ext cuts _ (seq.isConst_const T))
    (P.seq_orth (fun i => (cuts i).high) (fun _ => lo) _)

/-- Likewise with all upper pieces. Exhaust from below, using the Δ
criterion for exactness at the limit. -/
lemma isNull_of_upper
    (h : ∀ (p : ℝ) (A B : Diag seq D), (seq ⤇ D).triCat.ext A X B →
      (∀ i, P.IsCut p (A.ob i) (X.ob i) (B.ob i)) → seq.IsNull A) : seq.IsNull X := by
  choose lo hi b using fun i : ℕ => P.bounded (X.ob i)
  let p (n : ℕ) := (Finset.range (n+1)).inf' (by simp) lo
  have mp (n : ℕ) : p (n+1) ≤ p n :=
    Finset.inf'_mono lo (Finset.range_mono (Nat.le_succ _)) _
  choose A B tr cuts using fun n => P.cut_seq (p n) X
  have nul (n : ℕ) := h _ _ _ (tr n) (cuts n)
  choose f g t using tr
  have z (n : ℕ) : f n ≫ g (n+1) = 0 := P.seq_orth
    (fun i => P.high_mono (cuts n i).high (mp n)) (fun i => (cuts (n+1) i).low) _
  choose u hu using fun n => (t (n+1)).lift (z n)
  rw [seq.isNull_iff_contract]
  refine fun T => seq.Contract.exhaust A f u (fun n i => by rw [← atV_comp, hu]) (fun n => ?_)
    (fun n => seq.isNull_iff_contract.mp (nul n) T)
  have hd : p n ≤ lo n := Finset.inf'_le lo (by simp)
  exact ((t n).vertex n).iso₁_iff.mpr ((cuts n n).high_iff.mp (P.high_mono (b n).1 hd))

lemma induction_seq {R : Diag seq D → Prop} {δ : ℝ} (hd : 0 < δ)
    (small : ∀ a (X : Diag seq D), (∀ i, P.Ioc a (a+δ) (X.ob i)) → R X)
    (step : ∀ (p : ℝ) (A X B : Diag seq D), (seq ⤇ D).triCat.ext A X B →
      (∀ i, P.IsCut p (A.ob i) (X.ob i) (B.ob i)) → R A → R B → R X)
    {a b : ℝ} (hx : ∀ i, P.Ioc a b (X.ob i)) : R X := by
  obtain ⟨n,w⟩ := exists_nat_gt ((b-a)/δ)
  rw [div_lt_iff₀ hd] at w
  induction n generalizing a X with
  | zero =>
    apply small a _ fun i => ⟨(hx i).1,P.low_mono (hx i).2 (by push_cast at w; linarith)⟩
  | succ n ih =>
    obtain ⟨A,B,t,cuts⟩ := P.cut_seq (a+δ) X
    exact step _ _ _ _ t cuts (ih (fun i => ((cuts i).ioc (hx i)).1) (by push_cast at w; linarith))
      (small _ _ fun i => ((cuts i).ioc (hx i)).2)

end OAI.NumberTheory.Langlands.Cuts
