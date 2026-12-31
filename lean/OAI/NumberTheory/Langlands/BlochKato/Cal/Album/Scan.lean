module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Naturality

/-!
# Scanning albums

Saturation with both rank hypotheses bundled. Rays tested at the identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Album

open Probability.Langlands

open Filter _root_.Matrix EN Cov

variable {I κ m n k v : Type} {q : Filter I}
  {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {E : κ → Type} {B : Album W E} {G : I → Geo finiteKit} {r : ℝ}
  [Fintype m] [Fintype n] [Fintype k] [Fintype v]
  {S : Stack E m}

-- Use a general one-base scan to minimize duplication in transferring rules.
abbrev pulse (A : ∀ i, Matrix n m (W i)) (a : ℝ) : Probes (Words W m) :=
  fun i => heat Port.std (A i) a

abbrev frost (A : ∀ i, Matrix m n (W i)) (a : ℝ) : Probes (Words W m) :=
  fun i => cool Port.std (A i) a

variable (B S) in
structure Scan (d : ℕ) (t : ℝ → Probes (Words W m)) (V : Herm m) : Prop where
  test : ∀ [DecidableEq m], ∀ a, 0 ≤ a → ∀ s, 0 ≤ s →
    a*s*d ≤ B.j S (t a) (Cov.exp (s • V))

variable {d : ℕ} {t : ℝ → Probes (Words W m)} {V : Herm m}

lemma scan_iff [dec : DecidableEq m] :
    B.Scan S d t V ↔ ∀ a, 0 ≤ a → ∀ s, 0 ≤ s →
    a*s*d ≤ B.j S (t a) (Cov.exp (s • V)) := by
  constructor
  · exact fun h => h.test
  · intro h; constructor; intro e; obtain rfl : dec = e := Subsingleton.elim ..; exact h

variable (hB : B.Sound q G r) (hr : WordRate q G r W)

include hB

lemma Scan.perm (h : B.Scan S d t V) (g : m ≃ k)
    (ht : ∀ a, 0 ≤ a → Moderate q G (t a))
    {t' : ℝ → Probes (Words W k)}
    (he : ∀ a, t' a = reindexProbes g (t a)) :
    B.Scan (S.reindex g) d t' (V.reindex g) := by
  constructor
  intro _ a ha s hs
  classical
  rw [he, ← Herm.reindex_smul, ← reindex_exp, hB.perm S g (ht a ha)]
  exact h.test a ha s hs

lemma Scan.congr (h : B.Scan S d t V) (ht : ∀ a, 0 ≤ a → Moderate q G (t a))
    {u} (he : ∀ a, ∀ᶠ i in q, t a i = u a i) : B.Scan S d u V := by
  constructor
  intro _ a ha s hs
  rw [← (hB.law S).congr (ht a ha) (he a)]
  exact h.test a ha s hs

lemma scan_split [DecidableEq k] (T : Stack E k) (γ : ℝ)
    (ht : ∀ a, 0 ≤ a → Moderate q G (t a))
    {t' : ℝ → Probes (Words W (m ⊕ k))}
    (he : ∀ a, 0 ≤ a → t' a = sumProbes (t a) (fun _ => Tone.full _ (γ*a)))
    {z : ℕ} (hz : (z:ℝ) = d + γ^2 * Fintype.card k) :
    B.Scan (S.sum T) z t' (V.prod ((-γ) • 1)) ↔ B.Scan S d t V := by
  classical
  rw [scan_iff,scan_iff]
  refine forall_congr' fun a => forall_congr' fun ha =>
    forall_congr' fun s => forall_congr' fun hs => ?_
  rw [he a ha,Herm.smul_prod,exp_prod,hB.prod S T (ht a ha),hz,logVol_exp,
    ← Herm.inner_one, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, Cov.norm_one_sq]
  constructor <;> intro h <;> linarith only [h]

lemma scan_pad (T : Stack E k)
    (ht : ∀ a, 0 ≤ a → Moderate q G (t a))
    {t' : ℝ → Probes (Words W (m ⊕ k))}
    (he : ∀ a, 0 ≤ a → t' a = sumProbes (t a) (fun _ => Tone.full _ 0)) :
    B.Scan (S.sum T) d t' (V.prod 0) ↔ B.Scan S d t V := by
  classical
  simpa only [neg_zero,zero_smul] using
    scan_split hB (S := S) (V := V) (d := d) (z := d) (t' := t')
      T 0 ht (by simpa only [zero_mul]) (by ring)

omit hB

variable (q B S) in
structure Warm (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) : Prop where
  word : ∀ᶠ i in q, On (A i)
  complex : On M
  scan : B.Scan S (Fintype.card n) (pulse A) (-proj M)

variable (q B S) in
structure Icy (A : ∀ i, Matrix m n (W i)) (M : Matrix m n ℂ) : Prop where
  word : ∀ᶠ i in q, Into (A i)
  complex : Into M
  scan : B.Scan S (Fintype.card n) (frost A) (proj Mᴴ)

section
variable {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ}

private lemma hot_one [DecidableEq m] (s : ℝ) :
    hot 1 M s = Cov.exp (s • (-proj M)) := by
  simpa [ray] using hot_frame (F := 1) M s

include hB hr

lemma Warm.sat [DecidableEq m] (h : B.Warm q S A M) :
    SatHot (B.j S) (fun _ => Port.std) A M := by
  apply SatHot.of_point (hB.law _) hr h.word 1
  intro a ha s hs
  rw [hot_one,(hB.law S).origin (hr.moderate_heat _ h.word ha),sub_zero]
  exact h.scan.test a ha s hs

lemma warm [DecidableEq m] (hA : ∀ᶠ i in q, On (A i)) (hM : On M)
    (h : SatHot (B.j S) (fun _ => Port.std) A M) :
    B.Warm q S A M := by
  refine ⟨hA,hM,scan_iff.mpr (fun a ha s hs => ?_)⟩
  have := (satHot_iff ..).mp h a ha 1 s hs
  rwa [hot_one,(hB.law S).origin (hr.moderate_heat _ hA ha),sub_zero] at this

lemma Warm.congr (h : B.Warm q S A M)
    {A' : ∀ i, Matrix n m (W i)} {M' : Matrix n m ℂ}
    (e : ∀ᶠ i in q, A i = A' i) (e' : M = M') :
    B.Warm q S A' M' := by
  subst M'
  refine ⟨?_, h.complex,
    h.scan.congr hB (fun _ => hr.moderate_heat _ h.word) ?_⟩
  · exact (e.and h.word).mono fun _ hi => hi.1 ▸ hi.2
  · exact fun a => e.mono fun _ hi => by unfold pulse; rw [hi]

lemma Warm.perm (h : B.Warm q S A M) (g : m ≃ k) (f : n ≃ v) :
    B.Warm q (S.reindex g) (fun i => reindex f g (A i)) (reindex f g M) := by
  refine ⟨h.word.mono (fun _ hi => hi.perm _ _),h.complex.perm _ _,?_⟩
  rw [proj_perm, ← Fintype.card_congr f]
  exact h.scan.perm hB g (fun _ => hr.moderate_heat _ h.word)
    (fun _ => by funext i x y; exact heat_perm ..)

lemma warm_pad (T : Stack E k) :
    B.Warm q S A M ↔
    B.Warm q (S.sum T) (fun i => fromCols (A i) 0) (fromCols M 0) := by
  have proj : -proj (fromCols M (0 : Matrix n k ℂ)) = (-proj M).prod 0 := by
    rw [proj_pad]
    apply Herm.ext
    simp [fromBlocks_neg]
  constructor
  · intro h
    refine ⟨h.word.mono (fun _ => (on_pad_iff _).mpr), (on_pad_iff _).mpr h.complex,?_⟩
    rw [proj]
    exact (scan_pad hB T (fun _ => hr.moderate_heat _ h.word)
      (fun _ ha => by funext i; exact heat_pad _ ha)).mpr h.scan
  · intro h
    have hw := h.word.mono (fun _ => (on_pad_iff _).mp)
    refine ⟨hw, (on_pad_iff _).mp h.complex,?_⟩
    have hs := h.scan
    rw [proj] at hs
    refine (scan_pad hB T (fun _ => hr.moderate_heat _ hw) ?_).mp hs
    intro a ha; funext i; exact heat_pad _ ha

end

section
variable {A : ∀ i, Matrix m n (W i)} {M : Matrix m n ℂ}

private lemma cold_one [DecidableEq m] (s : ℝ) :
    cold 1 M s = Cov.exp (s • (proj Mᴴ)) := by
  simpa [ray] using cold_frame (F := 1) M s

include hB hr

lemma Icy.sat [DecidableEq m] (h : B.Icy q S A M) :
    SatCold (B.j S) (fun _ => Port.std) A M := by
  apply SatCold.of_point (hB.law _) hr h.word 1
  intro a ha s hs
  rw [cold_one,(hB.law S).origin (hr.moderate_cool _ h.word ha),sub_zero]
  exact h.scan.test a ha s hs

lemma icy [DecidableEq m] (hA : ∀ᶠ i in q, Into (A i)) (hM : Into M)
    (h : SatCold (B.j S) (fun _ => Port.std) A M) :
    B.Icy q S A M := by
  refine ⟨hA,hM,scan_iff.mpr (fun a ha s hs => ?_)⟩
  have := (satCold_iff ..).mp h a ha 1 s hs
  rwa [cold_one,(hB.law S).origin (hr.moderate_cool _ hA ha),sub_zero] at this

lemma Icy.congr (h : B.Icy q S A M)
    {A' : ∀ i, Matrix m n (W i)} {M' : Matrix m n ℂ}
    (e : ∀ᶠ i in q, A i = A' i) (e' : M = M') :
    B.Icy q S A' M' := by
  subst M'
  refine ⟨?_, h.complex,
    h.scan.congr hB (fun _ => hr.moderate_cool _ h.word) ?_⟩
  · exact (e.and h.word).mono fun _ hi => hi.1 ▸ hi.2
  · exact fun a => e.mono fun _ hi => by unfold frost; rw [hi]

lemma Icy.perm (h : B.Icy q S A M) (g : m ≃ k) (f : n ≃ v) :
    B.Icy q (S.reindex g) (fun i => reindex g f (A i)) (reindex g f M) := by
  refine ⟨h.word.mono (fun _ hi => hi.perm _ _),h.complex.perm _ _,?_⟩
  change B.Scan _ _ _ (proj (reindex f g Mᴴ))
  rw [proj_perm, ← Fintype.card_congr f]
  exact h.scan.perm hB g (fun _ => hr.moderate_cool _ h.word)
    (fun _ => by funext i x y; exact cool_perm ..)

lemma icy_pad (T : Stack E k) :
    B.Icy q S A M ↔
    B.Icy q (S.sum T) (fun i => fromRows (A i) 0) (fromRows M 0) := by
  have proj : proj (fromRows M (0 : Matrix k n ℂ))ᴴ = (proj Mᴴ).prod 0 := by
    rw [← proj_pad]
    congr 1; ext _ (_|_) <;> simp
  constructor
  · intro h
    refine ⟨h.word.mono (fun _ => (into_pad_iff _).mpr), (into_pad_iff _).mpr h.complex,?_⟩
    rw [proj]
    exact (scan_pad hB T (fun _ => hr.moderate_cool _ h.word)
      (fun _ ha => by funext i; exact cool_pad _ ha)).mpr h.scan
  · intro h
    have hw := h.word.mono (fun _ => (into_pad_iff _).mp)
    refine ⟨hw, (into_pad_iff _).mp h.complex,?_⟩
    have hs := h.scan
    rw [proj] at hs
    refine (scan_pad hB T (fun _ => hr.moderate_cool _ hw) ?_).mp hs
    intro a ha; funext i; exact cool_pad _ ha

end

end OAI.NumberTheory.Langlands.BlochKato.Cal.Album
