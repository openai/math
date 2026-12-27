module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Germ

/-!
# Transport and collar closure
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open scoped RealInnerProductSpace

variable {K : Type} [NontriviallyNormedField K] {A B C : BandAlg K}
variable {D E : Type}

namespace Listener

/-- Moving between two fixed listeners at displacement d. -/
def Moves (d : Plane) (l : Listener D A) (l' : Listener D B) : Prop :=
  ∃ s : Shuttle A B,
    ∀ (x : D → K) (P : Page) (U : Cell) (t : ℝ),
      (∀ q ∈ U, ⟪d, q⟫ ≤ t) →
      s.Rel t (A.pr.proj P U (l x)) (B.pr.proj P U (l' x))

namespace Moves

variable {d e : Plane} {l : Listener D A} {l' : Listener D B} {l'' : Listener D C}
variable {x : D → K} {P : Page} {U : Cell} {a b t : ℝ}

lemma comp (h : Moves d l l') (f : D → E) : Moves d (l.comp f) (l'.comp f) :=
  h.imp fun _ hs x => hs (x ∘ f)

lemma deep (h : Moves d l l') (bound : ∀ q ∈ U, ⟪d, q⟫ ≤ t)
    (hx : Deep b (A.pr.proj P U (l x))) :
    Deep (b-t) (B.pr.proj P U (l' x)) := by
  obtain ⟨s,hs⟩ := h
  exact s.loss (hs x P U t bound) hx

lemma germ_step {q : Plane} {F G : ℝ → Cell → Prop}
    (mono : ∀ c U V, F c U → V ≤ U → F c V)
    (step : ∀ c t U, (∀ q ∈ U, ⟪d, q⟫ ≤ t) → F c U → G (c-t) U)
    (h : ∀ a < b, ∃ U, q ∈ U ∧ F a U) :
    ∀ a < b - ⟪d, q⟫, ∃ U, q ∈ U ∧ G a U := by
  intro a ha
  obtain ⟨t,ht,hlt⟩ := exists_between (show ⟪d,q⟫ < b-a by linarith)
  obtain ⟨v,hv,hv',hn⟩ : ∃ v, ⟪d,q⟫ < v ∧ v ≤ t ∧ v ≠ 0 := by
    by_cases ht' : t = 0
    · obtain ⟨v,hv,hv'⟩ := exists_between ht
      exact ⟨v,hv,hv'.le,ht' ▸ hv'.ne⟩
    exact ⟨t,ht,le_rfl,ht'⟩
  obtain ⟨U,m,f⟩ := h (a+v) (by linarith)
  refine ⟨U ⊓ .cut d v, ⟨m,(Cell.mem_cut hn).mpr hv⟩, ?_⟩
  rw [← add_sub_cancel_right a v]
  exact step _ _ _ (fun _ h => ((Cell.mem_cut hn).mp h.2).le) (mono _ _ _ f inf_le_left)


lemma deepAt {q : Plane} (h : Moves d l l') (hx : A.DeepAt P q b (l x)) :
    B.DeepAt P q (b - ⟪d,q⟫) (l' x) :=
  germ_step (F := fun c V => Deep c (A.pr.proj P V (l x)))
    (fun _ _ _ => BandAlg.deep_mono) (fun _ _ _ => h.deep) hx

lemma collar_step {R : Type} [CommRing R] (r : Prism R) (z : R) (F : R → Prop) (t : ℝ)
    (add : ∀ x y, F x → F y → F (x+y))
    (bound : ∀ q ∈ U, ⟪d+e,q⟫ ≤ b)
    (near : ∀ V ≤ U, ∀ t', (∀ q ∈ V, ⟪d,q⟫ ≤ t') → F (r.proj P V z))
    (far : ∀ V ≤ U, (∀ q ∈ V, ⟪e,q⟫ ≤ t) → F (r.proj P V z)) :
    F (r.proj P U z) := by
  obtain ⟨v,hv⟩ := exists_gt (max 0 (b-t))
  obtain ⟨hv,hv'⟩ := max_lt_iff.mp hv
  rw [← r.proj_cut_add P (r.proj P U z) d hv.ne', r.proj_proj, r.proj_proj]
  refine add _ _ (near _ inf_le_right v ?_) (far _ inf_le_right ?_)
  · exact fun _ h => ((Cell.mem_cut hv.ne').mp h.1).le
  · intro q h
    have hn := (Cell.mem_cut (neg_ne_zero.mpr hv.ne')).mp h.1
    have hb := bound q h.2
    rw [inner_neg_left] at hn
    rw [inner_add_left] at hb
    linarith

lemma zero (h : Moves d l l') (bound : ∀ q ∈ U, ⟪d, q⟫ ≤ t)
    (hx : A.pr.proj P U (l x) = 0) : B.pr.proj P U (l' x) = 0 := by
  apply Deep.eq_zero
  intro a
  rw [← add_sub_cancel_right a t]
  exact h.deep bound (by simp [hx])

lemma zero_collar (h : Moves d l l') (side : Moves e l'' l')
    (bound : ∀ q ∈ U, ⟪d+e,q⟫ ≤ b) (hx : A.pr.proj P U (l x) = 0) :
    B.pr.proj P U (l' x) = 0 := by
  let c := -Real.log ‖l'' x‖
  apply Deep.eq_zero
  intro a
  refine collar_step B.pr _ (Deep a) (c-a) (fun _ _ => Deep.add) bound ?_ ?_
  · intro V le t ht
    rw [h.zero ht (A.pr.proj_zero_mono le hx)]
    exact .zero _
  · intro V le ht
    rw [← sub_sub_cancel c a]
    exact side.deep ht (C.deep_proj _ _ (.of_log _))

end Moves
end Listener

open Font

variable {p : Nat.Primes}

/-- A word probing one Witt digit, at a smaller weight to stay within mod-p precision. -/
structure DigitProbe (x : D → Ink p) (P : Page) (U : Cell) (i : ℕ) (b : ℝ) where
  w : ℝ
  pos : 0 < w
  word : TestWord (CPlus p) D
  support : ∀ {A : BandAlg (CPlus p)} (l : Listener D A),
    A.pr.proj P (U.dilate w) (l.hear word) = l.hear word
  deep : ∀ {A : BandAlg (CPlus p)} {l : Listener D A} {c}, c ≤ b →
    (Deep (w*c) (l.hear word) ↔ Deep c ((A.fontProj P U (l.font x)).digit i))
  refine_cell : ∀ {A : BandAlg (CPlus p)} {l : Listener D A} {c} {V : Cell}, c ≤ b → V ≤ U →
    Depth i c (A.fontProj P U (l.font x)) →
    Depth (i+1) c (A.fontProj P V (l.font x)) →
    Deep (w*c) (A.pr.proj P (V.dilate w) (l.hear word))
  move : ∀ {A B : BandAlg (CPlus p)} {l : Listener D A} {l' : Listener D B} {d : Plane} {c t},
    Listener.Moves d l l' → (∀ q ∈ U, ⟪d,q⟫ ≤ t) →
    Deep (w*c) (l.hear word) → Deep (w*(c-t)) (l'.hear word)


namespace DigitProbe

variable {A : BandAlg (CPlus p)} {l : Listener D A} {x : D → Ink p}
  {P : Page} {U : Cell} {i : ℕ} {b c : ℝ} (z : DigitProbe x P U i b)

def test : TestWord (CPlus p) D := .proj P (U.dilate z.w) z.word

lemma hear_test : l.hear z.test = l.hear z.word := z.support _

lemma force (hc : c ≤ b) (h : Depth i c (A.fontProj P U (l.font x)))
    (g : Deep (z.w*c) (l.hear z.test)) :
    Depth (i+1) c (A.fontProj P U (l.font x)) := by
  rw [hear_test, z.deep hc] at g
  intro k hk
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
  · exact h k lt
  · exact g

lemma germ {q : Plane} (m : q ∈ U) (hc : c ≤ b)
    (h : Depth i c (A.fontProj P U (l.font x)))
    (g : A.GDepth P q (i+1) c (l.font x)) :
    A.DeepAt P (z.w • q) (z.w*c) (l.hear z.word) := by
  intro a ha
  have lt := (div_lt_iff₀' z.pos).mpr ha
  obtain ⟨V,n,d⟩ := g _ lt
  refine ⟨(V ⊓ U).dilate z.w, (Cell.smul_mem_dilate z.pos.ne').mpr ⟨n,m⟩, ?_⟩
  rw [← mul_div_cancel₀ a z.pos.ne']
  exact z.refine_cell (lt.le.trans hc) inf_le_right (h.mono le_rfl lt.le) (d.refine_cell inf_le_left)

end DigitProbe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
