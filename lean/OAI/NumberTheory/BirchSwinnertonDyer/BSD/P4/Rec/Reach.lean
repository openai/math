module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Watch

/-! # Eventual propagation in fixed-window recurrence scripts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]


open P3.Stars Rope

variable {P : Config}

namespace Scan
variable {X Y Z K L M : C}

def Exact (S : Scan X K) (T : Scan Y L) (f : X ⟶ Y) : Prop :=
  ∀ o, S.Gain T f o 0 0

variable {S : Scan X K} {T : Scan Y L} {U : Scan Z M}
variable {f : X ⟶ Y} {g : Y ⟶ Z} {o d D : ℝ}

lemma Exact.comp_gain (hf : S.Exact T f) (hg : T.Gain U g o d D) :
    S.Gain U (f ≫ g) o d D := by
  simpa using (hf (o-D)).comp hg (by simp) le_rfl

lemma Gain.comp_exact (hf : S.Gain T f o d D) (hg : T.Exact U g) :
    S.Gain U (f ≫ g) o d D := by
  simpa using hf.comp (hg o) (by simp) le_rfl

lemma Exact.mobile (hf : S.Exact T f) : S.Mobile T f := ⟨_,_,_,hf 0⟩

end Scan

namespace Scan

variable {X Y K L : C}

section
variable (S : Scan X K) (T : Scan Y L)
variable (x : BinSum X Y) (a : BinSum S.A T.A) (k : BinSum K L)

/-- Binary sums, with explicit point also for the output. -/
@[instance_reducible]
def duo : Scan x.pt k.pt where
  A := a.pt
  p := x.map a S.p T.p
  section_ := ⟨a.map x S.lift T.lift, by simp [BinSum.map_map]⟩
  tail t := a.map a (S.tail t) (T.tail t)
  meet i j := by simp [BinSum.map_map, Trim.meet]
  germ := {
    j := k.map a S.germ.j T.germ.j
    mono := {
      right_cancellation _ _ h := k.hom_ext
        (by rw [← cancel_mono S.germ.j]; simpa using h =≫ a.fst)
        (by rw [← cancel_mono T.germ.j]; simpa using h =≫ a.snd)
    }
    high t := by simp [BinSum.map_map]
    universal w h := by
      obtain ⟨f,hf⟩ := S.germ.universal (w ≫ a.fst) (fun t => by simpa using h t =≫ a.fst)
      obtain ⟨g,hg⟩ := T.germ.universal (w ≫ a.snd) (fun t => by simpa using h t =≫ a.snd)
      exact ⟨k.lift f g, by simp [BinSum.lift_map, hf, hg]⟩
  }

lemma duo_band (i j : ℝ) :
    (S.duo T x a k).band i j = a.map a (S.band i j) (T.band i j) :=
  (a.map_sub a _ _ _ _).symm

end

/-- A commuting square respecting tails and the given germ inclusions. -/
structure Strict (S : Scan X K) (T : Scan Y L)
    (f : X ⟶ Y) (r : S.A ⟶ T.A) (g : K ⟶ L) : Prop where
  p : f ≫ T.p = S.p ≫ r
  tail (t) : r ≫ T.tail t = S.tail t ≫ r
  germ : g ≫ T.germ.j = S.germ.j ≫ r

namespace Strict
variable {S : Scan X K} {T : Scan Y L}
variable {f : X ⟶ Y} {r : S.A ⟶ T.A} {g : K ⟶ L} (h : S.Strict T f r g)
attribute [reassoc] p tail germ
include h

lemma exact : S.Exact T f := fun _ => {
  le := le_rfl
  band := by
    intro a b _ _ W x hx
    rw [sub_zero, sub_zero] at hx
    have e : r ≫ T.band a b = S.band a b ≫ r := by simp [Trim.band,h.tail]
    rw [h.p_assoc, e, reassoc_of% hx, zero_comp]
  tail := by
    intro a _ W x hx
    rw [sub_zero] at hx
    rw [h.p_assoc, h.tail, reassoc_of% hx, zero_comp]
}

omit [Preadditive C] in
lemma link : S.Link T f g := by
  rintro W x y ⟨a,ha⟩
  exact ⟨a, by simp [h.p_assoc, h.tail, h.germ, reassoc_of% ha]⟩

end Strict

variable (S : Scan X K) (T : Scan Y L)
variable (x : BinSum X Y) (a : BinSum S.A T.A) (k : BinSum K L)

lemma strict_inl : S.Strict (S.duo T x a k) x.inl a.inl k.inl :=
  ⟨x.inl_map .., fun _ => a.inl_map .., k.inl_map ..⟩

lemma strict_inr : T.Strict (S.duo T x a k) x.inr a.inr k.inr :=
  ⟨x.inr_map .., fun _ => a.inr_map .., k.inr_map ..⟩

lemma strict_fst : (S.duo T x a k).Strict S x.fst a.fst k.fst :=
  ⟨(x.map_fst ..).symm, fun _ => (a.map_fst ..).symm, (k.map_fst ..).symm⟩

lemma strict_snd : (S.duo T x a k).Strict T x.snd a.snd k.snd :=
  ⟨(x.map_snd ..).symm, fun _ => (a.map_snd ..).symm, (k.map_snd ..).symm⟩

end Scan

/-! ### Paired terms -/

namespace Scan
variable {R K : ℤ → C} (σ : ∀ n, Scan (R n) (K n)) {o d D : ℝ}
variable (x : Sums R) (a : Sums (fun n => (σ n).A)) (k : Sums K)

abbrev term (i : ℤ) : Scan (x i).pt (k i).pt :=
  duo _ _ (x i) (a i) (k i)

lemma exact_cast {i j} (e : i = j) : (σ i).Exact (σ j) (eqToHom (congrArg R e)) := by
  cases e; exact Gain.id _

lemma link_cast {i j} (e : i = j) :
    (σ i).Link (σ j) (eqToHom (congrArg R e)) (eqToHom (congrArg K e)) := by
  cases e; exact link_id _

lemma term_d {m : Blocks R}
    (h : ∀ t n, (σ n).Gain (σ _) (m.get t n) o d D) (i) :
    (term σ x a k i).Gain (term σ x a k (i+1)) (m.d x i) o d D := by
  refine Gain.add (Gain.comp_exact (Gain.add ?_ ?_) (strict_inl ..).exact)
    (Gain.comp_exact (Gain.add ?_ ?_) (strict_inr ..).exact)
  · exact (strict_fst ..).exact.comp_gain
      ((h .a _).comp_exact (exact_cast σ (by simp)))
  · exact (strict_snd ..).exact.comp_gain
      ((h .p _).comp_exact (exact_cast σ (by simp)))
  · exact (strict_fst ..).exact.comp_gain
      ((h .b _).comp_exact (exact_cast σ (by simp)))
  · exact (strict_snd ..).exact.comp_gain
      ((h .c _).comp_exact (exact_cast σ (by simp)))

lemma term_link {m : Blocks R} {r : Blocks K}
    (h : ∀ t n, (σ n).Link (σ _) (m.get t n) (r.get t n)) (i) :
    (term σ x a k i).Link (term σ x a k (i+1)) (m.d x i) (r.d k i) := by
  refine Link.add (Link.comp (Link.add ?_ ?_) (strict_inl ..).link)
    (Link.comp (Link.add ?_ ?_) (strict_inr ..).link)
  · exact (strict_fst ..).link.comp ((h .a _).comp (link_cast σ (by simp)))
  · exact (strict_snd ..).link.comp ((h .p _).comp (link_cast σ (by simp)))
  · exact (strict_fst ..).link.comp ((h .b _).comp (link_cast σ (by simp)))
  · exact (strict_snd ..).link.comp ((h .c _).comp (link_cast σ (by simp)))

lemma term_d0 (i) :
    (term σ x a k i).Exact (term σ x a k (i+1)) ((Blocks.basic _).d x i) := by
  intro o
  refine term_d σ x a k (fun t n => ?_) i
  cases t <;> first | exact Gain.id .. | exact Gain.zero _ _ le_rfl

end Scan

namespace Transfer.Route
variable {X Y : Sys P C} {T : Transfer X Y} {R K : ℤ → C}
variable {L : Lines X R} {M : Lines Y K} (r : T.Route L M) (s : Script P)
variable (x : Sums R) (a : Sums (fun n => (r.lane n).A)) (k : Sums K)

abbrev term (i) : Scan (x i).pt (k i).pt := Scan.term r.lane x a k i

lemma read (n i) : (T.star _).Link (r.term x a k n)
    (s.read L x n i) (s.read M k n i) := by
  refine Scan.Link.add (Scan.Link.comp ?_ (Scan.strict_inl ..).link)
    (Scan.Link.comp ?_ (Scan.strict_inr ..).link)
  all_goals exact Scan.Link.sum _ fun _ => (T.eval _).comp (r.give _ _)

/-- The propagation input needed here: elementary estimates on a fixed set
of windows, depending only on the scripts witnessing quality at tier zero.
In fact only their `delta`, `readOld`, `readNew` programs are used here.
The spot tier for the descent of residues may be chosen independently. -/
structure Clear (S : Set Window) (o : ℝ) : Prop where
  fine : ∃ c, s.FineAt 0 S c
  step : Sentinel T.star S (o+1)
  law : X.Laws
  support : s.Supports X
  give (n i) : (T.star _).Exact (r.lane n) (L.give n i)
  take (n i) : (r.lane n).Exact (T.star _) (L.take n i)

namespace Clear
variable {r s} {S : Set Window} {o : ℝ}
variable (h : r.Clear s S o)
include h

lemma perturbation (t n) :
    (r.lane n).Gain (r.lane _) ((s.perturbation L).get t n) (o + 7*P.T) 8 (7*P.T) := by
  obtain ⟨c,g⟩ := h.fine
  have := P.large; have := P.le_max; have := P.min_le
  have le : 8 ≤ 7*P.T := by linarith
  rw [Script.perturbation_get]
  refine Scan.Gain.sum _ le fun i => Scan.Gain.sum _ le fun j =>
    (h.take _ _).comp_gain (Scan.Gain.comp_exact ?_ (h.give _ _))
  exact (h.step.run h.law i j (g.delta t n i j) (max_le (by linarith) (by linarith))
    (h.support.delta_post ..)).relax
    (by linarith) (le_max_of_le_right (by linarith)) (by linarith)

lemma delta (n) :
    (r.term x a k n).Gain (r.term x a k (n+1))
      ((s.blocks L).d x n - (Blocks.basic _).d x n) (o + 7*P.T) 8 (7*P.T) := by
  rw [Script.blocks, Blocks.add_d, add_sub_cancel_left]
  exact Scan.term_d _ x a k h.perturbation _

lemma read (n i) :
    (T.star _).Gain (r.term x a k n) (s.read L x n i) (o + 7*P.T) 0 (4*P.T) := by
  obtain ⟨c,g⟩ := h.fine
  have := P.large
  have aux : ∀ {m} (p : Grid P 1 n 0 m),
      Grid.Fine S c n 1 (-0.1) (3*P.T + 0.1) p →
      (∀ j, X.run p i j ≫ X.active 0 _ j = X.run p i j) →
      (T.star _).Gain (r.lane m) (∑ j, X.run p i j ≫ L.give m j) (o + 7*P.T) 0 (4*P.T) := by
    intro m p f post
    refine Scan.Gain.sum _ (by linarith) fun j => Scan.Gain.comp_exact ?_ (h.give _ _)
    exact (h.step.run h.law i j (f i j) (max_le (by linarith) (by linarith)) (post j)).relax
      (by linarith) (le_max_left ..) (by linarith)
  exact ((aux _ (g.readOld _) (h.support.readOld_post _ _)).comp_exact
    (Scan.strict_inl ..).exact).add ((aux _ (g.readNew _)
    (h.support.readNew_post _ _)).comp_exact (Scan.strict_inr ..).exact)

end Clear
end Transfer.Route
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
