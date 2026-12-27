module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Regularize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Class

/-!
# Extending an old functional

Let a rate on an ambient tensor system agree, on all tensors embedded
from an old system, with an old functional there. Then there is a
functional extending the old while bounded by rate everywhere.
This follows by asserting equality at finitely many tests via
attainment on their product, and compactness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Flat.Envelope

open _root_.Filter Filter Topology

variable {P Q K L : Type} [Field K] [Field L]

namespace Rate

variable {l : LogVal K} {C : Finset P → ℝ} (R : Rate l C)
variable (F : TF Q L) (e : Ten Q L → Ten P K)

theorem preserve
    (em : ∀ t u, e (t*u) = e t * e u)
    (ep : ∀ t (n : ℕ), e (t^n) = (e t)^n)
    (agree : ∀ t r, R.cheap (e t) r ↔ F t ≤ (r : WithBot ℝ)) :
    ∃ G : TF P K, G.logVal = l ∧ (∀ x, G x ≤ R.price x) ∧ ∀ t, G (e t) = F t := by
  classical
  have le (t) : R.price (e t) ≤ F t :=
    le_wb fun _ h => R.price_le ((agree ..).mpr h.le)
  have goal (s : Finset (Ten Q L)) (t : Ten Q L) (ht : t.NZ) :
      ∃ G : TF P K, G.logVal = l ∧ (∀ x, G x ≤ R.price x) ∧
        (∀ x ∈ s, G (e x) = F x) ∧ G (e t) = F t := by
    induction s using Finset.induction_on generalizing t with
    | empty =>
      obtain ⟨G,hG,hb,hw⟩ := R.minorant (e t)
      refine ⟨G,hG,hb,by simp,le_antisymm ((hb _).trans (le t)) ?_⟩
      rw [← F.coe_real ht]
      apply le_wb
      intro r hr
      obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (hw r hr)).exists
      rw [← ep, agree, ← F.coe_real (t := t^n) (by simp [ht]),
        F.real_pow, WithBot.coe_le_coe] at h
      exact WithBot.coe_le_coe.mpr
        ((mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp h)
    | @insert x s _ ih =>
      by_cases hx : x.NZ
      · obtain ⟨G,hG,hb,hs,hxt⟩ := ih (x*t) (hx.mul ht)
        rw [em,G.mul,F.mul] at hxt
        have hx₁ := (hb _).trans (le x)
        have ht₁ := (hb _).trans (le t)
        have hx₂ : F x ≤ G (e x) := by
          apply (WithBot.add_le_add_iff_right ((F.ne_bot_iff t).mpr ht)).mp
          rw [← hxt]
          exact add_le_add le_rfl ht₁
        have ht₂ : F t ≤ G (e t) := by
          apply (WithBot.add_le_add_iff_left ((F.ne_bot_iff x).mpr hx)).mp
          rw [← hxt]
          exact add_le_add hx₁ le_rfl
        exact ⟨G,hG,hb,(Finset.forall_mem_insert ..).mpr ⟨hx₁.antisymm hx₂,hs⟩,ht₁.antisymm ht₂⟩
      · obtain ⟨G,hG,hb,hs,h⟩ := ih t ht
        refine ⟨G,hG,hb,(Finset.forall_mem_insert ..).mpr ⟨?_,hs⟩,h⟩
        exact le_antisymm ((hb _).trans (le x)) (by rw [(F.eq_bot_iff _).mpr hx]; exact bot_le)
  choose g hv hb he _ using fun s => goal s 1 (by simp)
  obtain ⟨G,h⟩ := TF.ultralimit_of_bdd (Ultrafilter.of atTop) g
    (fun x => ⟨_,Eventually.of_forall (fun i => hb i x)⟩)
  refine ⟨G, tendsto_nhds_unique ((TF.continuous_logVal.tendsto _).comp h)
    (tendsto_const_nhds.congr (fun i => (hv i).symm)), ?_, ?_⟩
  · exact fun x => le_of_tendsto' (TF.tendsto_iff.mp h x) (fun i => hb i x)
  · intro t
    apply tendsto_nhds_unique (TF.tendsto_iff.mp h (e t))
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_ge_atTop ({t} : Finset _)).filter_mono (Ultrafilter.of_le _)]
      with i hi
    exact (he i t (hi (by simp))).symm

end Rate

/-- An admissible binary allowance in a finite-width system. -/
structure Allowance (F : TF Q K) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  add {b : Box Q} {x y : b.I → K} {r : ℝ} :
    F (b.tensor x) ≤ (r : WithBot ℝ) → F (b.tensor y) ≤ (r : WithBot ℝ) →
    F (b.tensor (x+y)) ≤ ((r+c : ℝ) : WithBot ℝ)

lemma exists_allowance [Finite Q] (F : TF Q K) : ∃ c, Allowance F c := by
  obtain ⟨d,hd⟩ := F.add_bound (full Q)
  refine ⟨max d 0,le_max_right ..,?_⟩
  exact fun hx hy => (hd _ (Box.on_full _) ..).trans
    (add_le_add (max_le hx hy) (WithBot.coe_le_coe.mpr (le_max_left ..)))

lemma Allowance.pull {F : TF Q K} {c : ℝ} (h : Allowance F c) (f : P → Q) :
    Allowance (F.pull f) c :=
  ⟨h.nonneg,fun {b} => h.add (b := b.push f)⟩

namespace Base

variable {l : LogVal K} (B : Base P l)
variable (F : TF Q K) (ι : Q → P)

/-- Tree-extension principle along point maps.
Exact agreement with F on leaves pushed from old points is
enough, thanks to the binary allowance. -/
theorem preserve_push {c : ℝ} (hc : Allowance F c)
    (agree : ∀ t : Ten Q K, ∀ r, B.leaf (t.push ι) r ↔ F t ≤ (r : WithBot ℝ)) :
    ∃ G : TF P K, G.pull ι = F ∧ ∀ t r, B.leaf t r → G t ≤ (r : WithBot ℝ) := by
  let R := B.rate c hc.nonneg
  have lower (b : Box Q) (x : (b.push ι).I → K) (r)
      (h : B.Tree c (b.push ι) x r) : F (b.tensor x) ≤ (r : WithBot ℝ) := by
    induction h with
    | leaf h => exact (agree ..).mp h
    | mono _ e ih => exact ih.trans (WithBot.coe_le_coe.mpr e)
    | add _ _ ix iy => exact hc.add ix iy
  obtain ⟨G,_,hG,he⟩ := R.preserve F (fun t => t.push ι)
    (fun _ _ => Ten.push_mul ..) (fun _ _ => Ten.push_pow ..)
    (fun t _ => ⟨lower _ _ _,fun h => .leaf ((agree t _).mpr h)⟩)
  exact ⟨G,TF.ext he,fun t _ h => (hG t).trans (R.price_le (.leaf h))⟩

end Base

variable (F : TF Q K)

/-- Resource price extension. This is used for cube capacity. -/
theorem resource {c : ℝ} (hc : Allowance F c)
    (ι : Q → P) (R : Ten P K) (r : ℝ)
    (safe : ∀ X Y : Ten Q K, ∀ k : ℕ,
      F.logVal.Restr (Y.push ι) (X.push ι * R^k) →
      F Y ≤ F X + ((k*r : ℝ) : WithBot ℝ)) :
    ∃ G : TF P K, G.pull ι = F ∧ G R ≤ (r : WithBot ℝ) := by
  let leaf (t : Ten P K) (s : ℝ) : Prop :=
    ∃ X : Ten Q K, ∃ k : ℕ, F.logVal.Restr t (X.push ι * R^k) ∧
      F X + ((k*r : ℝ) : WithBot ℝ) ≤ (s : WithBot ℝ)
  have agree (Y : Ten Q K) (s) : leaf (Y.push ι) s ↔ F Y ≤ (s : WithBot ℝ) := by
    constructor
    · rintro ⟨_,_,h₁,h₂⟩; exact (safe _ _ _ h₁).trans h₂
    · intro h
      exact ⟨Y,0,F.logVal.restrict_iso
        ((((Ten.Iso.refl _).mul (.powZero _)).trans (.mulOne _)).symm),by simpa⟩
  let B : Base P F.logVal := {
    leaf := leaf
    scalar := fun x s => by simpa using agree (Ten.scalar x) s
    restrict := by
      rintro _ _ _ ⟨_,_,h,h'⟩ g
      exact ⟨_,_,g.trans h,h'⟩
    mul := by
      rintro _ _ _ _ ⟨X,k,h,h'⟩ ⟨X',k',g,g'⟩
      refine ⟨X*X',k+k',?_,?_⟩
      · rw [Ten.push_mul]
        exact (h.mul g).trans (F.logVal.restrict_iso ((interchange ..).trans
          ((Ten.Iso.refl _).mul (Ten.Iso.powAdd ..).symm)))
      · rw [F.mul,Nat.cast_add,add_mul,WithBot.coe_add,add_add_add_comm]
        exact add_le_add h' g'
  }
  obtain ⟨G,hG,he⟩ := B.preserve_push F ι hc agree
  refine ⟨G,hG,he _ _ (show leaf R r from ⟨1,1,?_,by simp⟩)⟩
  rw [Ten.push_one]
  exact F.logVal.restrict_iso (((Ten.Iso.oneMul _).trans (.powOne _)).symm)

theorem resource_le [Finite Q] (ι : Q → P) (R : Ten P K) (r : ℝ)
    (safe : ∀ X Y : Ten Q K, ∀ k : ℕ, Y.push ι ≤ X.push ι * R^k →
      F Y ≤ F X + ((k*r : ℝ) : WithBot ℝ)) :
    ∃ G : TF P K, G.pull ι = F ∧ G R ≤ (r : WithBot ℝ) := by
  obtain ⟨_,hc⟩ := exists_allowance F
  apply resource F hc
  rintro X Y k ⟨a,_,h⟩; exact safe X Y k ⟨a,h⟩

/-- Averaging principle for midpoint insertion. -/
theorem interpolate {c : ℝ} (hc : Allowance F c)
    (ι : Q → P) (A B : TF P K) (ha : A.pull ι = F) (hb : B.pull ι = F) :
    ∃ G : TF P K, G.pull ι = F ∧ ∀ p q : P,
      G.dist p q ≤ (A.dist p q + B.dist p q) / 2 := by
  have hla : A.logVal = F.logVal := by rw [← ha]; rfl
  have hlb : B.logVal = F.logVal := by rw [← hb]; rfl
  let leaf (t : Ten P K) (r : ℝ) := A t + B t ≤ ((2*r : ℝ) : WithBot ℝ)
  have agree (t : Ten Q K) (r) : leaf (t.push ι) r ↔ F t ≤ (r : WithBot ℝ) := by
    unfold leaf
    rw [← TF.pull_apply,← TF.pull_apply,ha,hb]
    induction F t
    · simp
    · rw [← WithBot.coe_add,WithBot.coe_le_coe,WithBot.coe_le_coe]
      constructor <;> intro <;> linarith
  let L : Base P F.logVal := {
    leaf := leaf
    scalar := fun x r => by simpa using agree (Ten.scalar x) r
    restrict := fun h g =>
      (add_le_add (A.restrict (by rw [hla]; exact g))
        (B.restrict (by rw [hlb]; exact g))).trans h
    mul := by
      intro _ _ _ _ h g
      unfold leaf
      rw [mul_add,A.mul,B.mul,add_add_add_comm]
      exact add_le_add h g
  }
  obtain ⟨G,hG,he⟩ := L.preserve_push F ι hc agree
  refine ⟨G,hG,fun p q => ?_⟩
  have hlog : 0 < Real.log (Nat.card Bool) := by
    apply Real.log_pos; norm_num [Nat.card_eq_fintype_card]
  apply (mul_le_mul_iff_left₀ hlog).mp
  apply WithBot.coe_le_coe.mp
  rw [← G.wire]
  apply he
  change leaf _ _
  unfold leaf
  rw [A.wire,B.wire,← WithBot.coe_add,WithBot.coe_le_coe]
  exact le_of_eq (by ring)

end BSD.Flat.Envelope

namespace BSD.Flat.ClassTF
open Envelope

/-- The finite midpoint property for arbitrary tensor functionals. -/
theorem all_midpoint (K : Type) [Field K] : (all K).Midpoint := by
  intro P _ F _ x y
  obtain ⟨_,hc⟩ := exists_allowance F
  let A (x : P) : TF (Option P) K := F.pull fun p => p.getD x
  have ha (x : P) : (A x).pull some = F :=
    (F.pull_pull ..).trans F.pull_id
  obtain ⟨G,hG,h⟩ := interpolate F hc some (A x) (A y) (ha x) (ha y)
  exact ⟨G,trivial,hG,by simpa [A] using h (some x) none,
    by simpa [A] using h none (some y)⟩

end BSD.Flat.ClassTF

namespace BSD.Flat.Envelope

open _root_.Filter Filter Topology

variable {P K : Type} [Field K]

/-- Testing on finite points, via a limit. -/
lemma of_finite_limit (F : TF P K) (C : TF P K → Prop)
    (hfin : ∀ (Q : Type) [Finite Q] (f : Q → P) (g : P → Q), C ((F.pull f).pull g))
    (hlim : ∀ (u : Ultrafilter (Finset P)) (H : Finset P → TF P K),
      (∀ s, C (H s)) → Tendsto H ↑u (𝓝 F) → C F) :
    C F := by
  classical
  have approx (s : Finset P) :
      ∃ f : P → P, C (F.pull f) ∧ ∀ x ∈ s, f x = x := by
    cases isEmpty_or_nonempty P
    · refine ⟨id,?_,fun _ _ => rfl⟩
      simpa using hfin _ id id
    · let x : P := Classical.ofNonempty
      let g (y : P) : ↥(insert x s) :=
        if h : y ∈ s then ⟨y,by simp [h]⟩ else ⟨x,by simp⟩
      exact ⟨fun y => g y, by simpa using hfin _ Subtype.val g, fun y hy => by simp [g,hy]⟩
  choose f hC h using approx
  have hd (x) : Tendsto (fun s => F.dist (f s x) (id x)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({x} : Finset P)] with s hs
    simp [h s x (hs (by simp))]
  apply hlim (Ultrafilter.of atTop) (fun s => F.pull (f s)) hC
  simpa using (TF.tendsto_pull tendsto_const_nhds hd).mono_left (Ultrafilter.of_le _)

variable {L : Type} [Field L]

lemma extend_coeff_finite (F : TF P K) (e : K →+* L) (l : LogVal L)
    (hfin : ∀ (Q : Type) [Finite Q] (f : Q → P),
      ∃ G : TF Q L, G.logVal = l ∧ G.pullCoeff e = F.pull f) :
    ∃ G : TF P L, G.logVal = l ∧ G.pullCoeff e = F := by
  apply of_finite_limit F (fun H => ∃ G : TF P L, G.logVal = l ∧ G.pullCoeff e = H)
  · intro Q _ f g
    obtain ⟨G,hG,h⟩ := hfin _ f
    exact ⟨G.pull g,hG,by rw [← h]; ext; rfl⟩
  · intro u H hc ht
    choose g hv he using hc
    have hd (p q) : ∃ y, ∀ᶠ s in (u : Filter _), (g s).dist p q ≤ y := by
      obtain ⟨y,hy⟩ := exists_gt (F.dist p q)
      refine ⟨y,?_⟩
      filter_upwards [(((TF.continuous_dist ..).tendsto _).comp ht).eventually (ge_mem_nhds hy)]
        with s hs
      simpa [← he] using show (H s).dist p q ≤ y from hs
    obtain ⟨G,hG⟩ := TF.ultralimit u g (fun x => ⟨l x,by simp [hv]⟩) hd
    exact ⟨G,tendsto_nhds_unique ((TF.continuous_logVal.tendsto _).comp hG)
        (tendsto_const_nhds.congr (fun s => (hv s).symm)),
      tendsto_nhds_unique (((TF.continuous_pullCoeff e).tendsto _).comp hG)
        (ht.congr (fun s => (he s).symm))⟩

end BSD.Flat.Envelope

end OAI.NumberTheory.BirchSwinnertonDyer
