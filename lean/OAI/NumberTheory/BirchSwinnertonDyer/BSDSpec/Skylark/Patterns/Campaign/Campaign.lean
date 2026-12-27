module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign.Bank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pricing.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Pattern


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign
open scoped Classical
open BSD.P2 Protocol

variable {S : Type} [SemilatticeInf S] {v : S → ℝ}

open Pricing Bank Pattern

abbrev Read (S : Type) := Pattern (WithBot S) .reader

abbrev kit (S : Type) [SemilatticeInf S] :=
  Pattern.kit (WithBot S) .reader

def Predict (B : Bank S) (H : Setoid B.Ω) (A : Zone S) (y : Setoid B.Ω) : Prop :=
  ∀ s : S, A.has s → ∀ ⦃x z⦄, H x z → B.see s x z → y x z

/-- Each reader can predict their part; in particular the freshly
adjoined bottom reader (knows no inputs) checks public prediction
of the quiet part. -/
def Know (B : Bank S) (H : Setoid B.Ω) (U : Read S) (f : B.Ω → U.Letter) : Prop :=
  ∀ s, ∀ ⦃x z⦄, H x z → B.see s x z → U.agree s (f x) (f z)

inductive Story (v : S → ℝ) (B : Bank S) : Setoid B.Ω → List (Read S) → ℝ → Prop where
  | done : Story v B ⊥ [] 0
  | out {H A y us c} : Predict B H A y → Story v B (H ⊓ y) us c →
      Story v B H us (v A.base * B.dist.fee H y + c)
  | buy {H U f us c} : Know B H U f → Story v B (H ⊓ Setoid.ker f) us c →
      Story v B H (U :: us) c

namespace Story

variable {B C : Bank S} {H : Setoid B.Ω} {K : Setoid C.Ω} {U V : Read S}
  {f : B.Ω → U.Letter} {g : C.Ω → V.Letter}
  {us vs ws : List (Read S)} {c d : ℝ}

/-- Simulate a single reading. -/
lemma simulate (r : Recovery (kit S) U vs) (p : Know B H U f)
    (h : Story v B (H ⊓ Setoid.ker f) us c) :
    Story v B H (vs ++ us) c := by
  induction r generalizing H with
  | done q =>
    have le : H ≤ Setoid.ker f :=
      fun x z e => q (p ⊥ e (B.see_bot x z))
    rwa [inf_eq_left.mpr le] at h
  | @step U V _ a _ ih =>
    have pg : Know B H V (a ∘ f) :=
      fun s _ _ e b => respects a _ (p s e b)
    refine buy pg (ih (f := f) (fun s _ _ e b =>
      (agree_fiber a ..).mpr ⟨e.2,p s e.1 b⟩) ?_)
    have le : Setoid.ker f ≤ Setoid.ker (a ∘ f) := fun _ _ e => congrArg a e
    rw [inf_assoc, inf_eq_right.mpr le]
    exact h

lemma substitute (a : Read S → List (Read S)) (r : ∀ U, Recovery (kit S) U (a U))
    (h : Story v B H us c) :
    Story v B H (us.flatMap a) c := by
  induction h with
  | done => exact done
  | out p _ ih => exact out p ih
  | buy p _ ih => exact simulate (r _) p ih

private lemma out_left {A y} (p : Predict B H A y)
    (h : Story v (B.sum C) (joint (H ⊓ y) K) ws (c+d)) :
    Story v (B.sum C) (joint H K) ws
      ((v A.base * B.dist.fee H y + c) + d) := by
  have pq : Predict (B.sum C) (joint H K) A (y.comap (B.left C)) :=
    fun s hs _ _ e b => p s hs e.1 (fun i => b (.inl i))
  rw [add_assoc, ← fee_left H K y]
  exact out pq (by rw [update_left]; exact h)

private lemma buy_left (p : Know B H U f)
    (h : Story v (B.sum C) (joint (H ⊓ Setoid.ker f) K) ws c) :
    Story v (B.sum C) (joint H K) (U :: ws) c := by
  have pq : Know (B.sum C) (joint H K) U (f ∘ (B.left C)) :=
    fun s _ _ e b => p s e.1 (fun i => b (.inl i))
  rw [← update_left] at h
  exact buy pq h

private lemma out_right {A y} (p : Predict C K A y)
    (h : Story v (B.sum C) (joint H (K ⊓ y)) ws (c+d)) :
    Story v (B.sum C) (joint H K) ws
      (c + (v A.base * C.dist.fee K y + d)) := by
  have pq : Predict (B.sum C) (joint H K) A (y.comap (B.right C)) :=
    fun s hs _ _ e b => p s hs e.2 (fun i => b (.inr i))
  rw [add_left_comm, ← fee_right H K y]
  exact out pq (by rw [update_right]; exact h)

private lemma buy_right (p : Know C K V g)
    (h : Story v (B.sum C) (joint H (K ⊓ Setoid.ker g)) ws c) :
    Story v (B.sum C) (joint H K) (V :: ws) c := by
  have pq : Know (B.sum C) (joint H K) V (g ∘ (B.right C)) :=
    fun s _ _ e b => p s e.2 (fun i => b (.inr i))
  rw [← update_right] at h
  exact buy pq h

private lemma buy_pair (p : Know B H U f) (q : Know C K V g)
    (h : Story v (B.sum C) (joint (H ⊓ Setoid.ker f) (K ⊓ Setoid.ker g)) ws c) :
    Story v (B.sum C) (joint H K) (U.prod V :: ws) c := by
  let t (x) := (f (B.left C x), g (B.right C x))
  have pq : Know (B.sum C) (joint H K) (U.prod V) t :=
    fun s _ _ e b => (agree_prod ..).mpr ⟨p s e.1 (fun i => b (.inl i)), q s e.2 (fun i => b (.inr i))⟩
  have ker : Setoid.ker t =
      (Setoid.ker f).comap (B.left C) ⊓ (Setoid.ker g).comap (B.right C) :=
    Setoid.ext fun _ _ => Prod.ext_iff
  refine buy pq ?_
  change Story v _ (_ ⊓ Setoid.ker t) _ _
  rw [ker,← inf_assoc,update_left,update_right]
  exact h

lemma mix (h : Story v B H us c) (k : Story v C K vs d)
    (m : Interleave (kit S) us vs ws) :
    Story v (B.sum C) (joint H K) ws (c+d) := by
  induction h generalizing K vs ws d with
  | out p _ ih => exact out_left p (ih k m)
  | done =>
    induction k generalizing ws with
    | out q _ ih => exact out_right q (ih m)
    | done => cases m; rw [joint_bot,add_zero]; exact done
    | buy q _ ih => cases m with
      | right _ r => exact buy_right q (ih r)
  | buy p _ ih =>
    induction k generalizing ws with
    | out q _ ih' => exact out_right q (ih' m)
    | done => cases m with
      | left _ r => exact buy_left p (ih done r)
    | buy q k ih' => cases m with
      | left _ r => exact buy_left p (ih (buy q k) r)
      | right _ r => exact buy_right q (ih' r)
      | pair _ _ r => exact buy_pair p q (ih k r)

end Story

def market (v : S → ℝ) : Market (kit S) where
  sells r us := ∃ (B : Bank S) (c : ℝ), Story v B ⊤ us c ∧ r = B.credit v - c
  gratis U := by
    let B : Bank S := ⟨Empty,Empty.elim⟩
    have p : Know B ⊤ U (fun _ => Classical.ofNonempty) := fun _ _ _ _ _ => agree_refl ..
    refine ⟨B, 0, .buy p ?_, ?_⟩
    · have e (H : Setoid B.Ω) : H = ⊥ :=
        le_bot_iff.mp fun _ _ _ => funext fun i : Empty => i.elim
      rw [e (_ ⊓ _)]
      exact .done
    · simp [credit,B]
  sim := fun ⟨_,_,h,e⟩ a r => ⟨_,_,h.substitute a r, e⟩
  mix := by
    rintro _ _ _ _ _ ⟨B,c,h,rfl⟩ ⟨C,d,k,rfl⟩ m
    exact ⟨_,_,by simpa only [joint_top] using h.mix k m,
      by rw [credit_sum]; abel⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign
