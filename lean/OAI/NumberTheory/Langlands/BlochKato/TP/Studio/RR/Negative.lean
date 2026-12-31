module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pebble.Image

/-!
Transfer of denominator traces and of computations in quotient-by-generated-denominator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open scoped ENNReal

variable {E : Point} {A B C : Type}
  [AddCommGroup A] [Module E.R A] [AddCommGroup B] [Module E.R B]
  [AddCommGroup C] [Module E.R C]
  [Clear E A] [Clear E B] [Clear E C]

namespace Pebble

variable {x y : Pebble E A}

/-- Inclusion for the trace can be tested on raw elements. -/
theorem shade_le_iff (N : Submodule E.R A) :
    shade N x ≤ y ↔ x.sub ⊓ N ≤ y.sub := by
  constructor
  · exact fun h => (inf_le_inf le_rfl (E.le_close N)).trans (sub_le.mpr h)
  · intro h
    apply in_closed
    apply le_trans _ (E.close_mono h)
    rw [sub_shade, E.close_inf]
    exact inf_le_inf (E.le_close _) le_rfl

theorem shade_eq_bot (N : Submodule E.R A) :
    shade N x = ⊥ ↔ x.sub ⊓ N = ⊥ := by
  rw [← le_bot_iff, shade_le_iff, sub_bot, le_bot_iff]

variable {ι : Type*} (u : ι → Pebble E A)

/-- Generated denominator in raw form; applied to shade (or to close). -/
def gen := ⨆ i, (u i).sub

omit [Clear E A] in
theorem le_gen (i) : (u i).sub ≤ gen u := le_iSup (fun j => (u j).sub) i

omit [Clear E A] in
theorem gen_le {N} (h : ∀ i, (u i).sub ≤ N) : gen u ≤ N := iSup_le h

theorem term_le (p : Term ι) : (p.eval u).sub ≤ gen u := by
  induction p with
  | gen i => exact le_gen u i
  | cup p q h k => exact sup_le h k
  | cap p q h _ => exact inf_le_left.trans h

variable [Nonempty ι]

theorem mem_term {a} (h : a ∈ gen u) : ∃ p : Term ι, a ∈ (p.eval u).sub :=
  Submodule.iSup_induction _ (motive := fun b => ∃ p : Term ι, b ∈ (p.eval u).sub) h (fun i _ hi => ⟨.gen i, hi⟩)
    ⟨.gen Classical.ofNonempty, Submodule.zero_mem _⟩ (by
      rintro b c ⟨p,h⟩ ⟨q,k⟩
      exact ⟨.cup p q, Submodule.add_mem _ (Submodule.mem_sup_left h)
        (Submodule.mem_sup_right k)⟩)

theorem shade_gen (x : Pebble E A) :
    shade (gen u) x = ⨆ p : Term ι, x ⊓ p.eval u := by
  let : Nonempty (Term ι) := ⟨.gen Classical.ofNonempty⟩
  have bb : BddAbove (Set.range fun p : Term ι => x ⊓ p.eval u) :=
    ⟨x, by rintro _ ⟨_,rfl⟩; exact inf_le_left⟩
  apply le_antisymm
  · rw [shade_le_iff]
    rintro a ⟨h,k⟩
    obtain ⟨p,ha⟩ := mem_term _ k
    exact (sub_le.mpr (le_ciSup bb p)) ⟨h,ha⟩
  · exact ciSup_le fun p =>
      sub_le.mp (inf_le_inf le_rfl ((term_le u p).trans (E.le_close _)))

end Pebble

open Pebble

variable {ι κ : Type*} {u : ι → Pebble E A} {v : ι → Pebble E B}
  {s : κ → Pebble E A} {t : κ → Pebble E B}
  {x : Pebble E A} {y : Pebble E B}

/-- Denominator-trace pairing condition. -/
def Negative (u : ι → Pebble E A) (v : ι → Pebble E B)
    (N : Submodule E.R A) (P : Submodule E.R B) : Prop :=
  ∀ ⦃x y⦄, Match u v x y → Match u v (shade N x) (shade P y)

theorem negative_gen [Nonempty κ] (h : ∀ j, Match u v (s j) (t j)) :
    Negative u v (gen s) (gen t) := by
  let : Nonempty (Term κ) := ⟨.gen Classical.ofNonempty⟩
  intro x y m
  rw [shade_gen, shade_gen]
  exact Match.join
    ⟨x, by rintro _ ⟨_,rfl⟩; exact inf_le_left⟩
    ⟨y, by rintro _ ⟨_,rfl⟩; exact inf_le_left⟩
    (fun p => m.inf (p.related (fun _ _ _ _ => Match.sup) (fun _ _ _ _ => Match.inf) (fun i _ => h i)))

theorem Negative.close {N P} (h : Negative u v N P) : Negative u v (E.close N) (E.close P) :=
  fun _ _ m => by rw [shade_close,shade_close]; exact h m

variable {D : Type} [AddCommGroup D] [Module E.R D] [Clear E D]
    {f : A →ₗ[E.R] C} {g : B →ₗ[E.R] D}

omit [Clear E C] [Clear E D] in
theorem Negative.lane (h : Negative u v f.ker g.ker) {x' y'}
    (m : Match u v x y) (n : Match u v x' y') :
    Match u v (lane f x x') (lane g y y') :=
  m.inf (n.sup (h (m.sup n)))

theorem Negative.rk_map (h : Negative u v f.ker g.ker) (tw : Twin u v) (m : Match u v x y) :
    rk (send f x) = rk (send g y) := by
  have a := send_rk f x
  rw [tw.rk_eq m, tw.rk_eq (h m), ← send_rk g y] at a
  exact add_right_cancel a

theorem Negative.twin (h : Negative u v f.ker g.ker) (tw : Twin u v)
    (m : ∀ j, Match u v (s j) (t j)) :
    Twin (fun j => send f (s j)) (fun j => send g (t j)) := by
  let R a b := ∃ x y, Match u v x y ∧ a = send f x ∧ b = send g y
  intro p
  have rp : R (p.eval fun j => send f (s j)) (p.eval fun j => send g (t j)) := by
    refine p.related ?_ ?_ fun j _ => ⟨_,_,m j,rfl,rfl⟩
    · rintro _ _ _ _ ⟨_,_,a,rfl,rfl⟩ ⟨_,_,b,rfl,rfl⟩
      exact ⟨_,_,a.sup b,(send_sup ..).symm,(send_sup ..).symm⟩
    · rintro _ _ _ _ ⟨_,_,a,rfl,rfl⟩ ⟨_,_,b,rfl,rfl⟩
      exact ⟨_,_,h.lane a b,(send_lane ..).symm,(send_lane ..).symm⟩
  obtain ⟨x,y,w,e,k⟩ := rp
  rw [e,k]
  exact h.rk_map tw w

theorem Negative.le_iff (h : Negative u v f.ker g.ker) (tw : Twin u v)
    {x' y'} (m : Match u v x y) (n : Match u v x' y') :
    send f x ≤ send f x' ↔ send g y ≤ send g y' := by
  rw [← gap_eq_zero, ← gap_eq_zero (x := send g y), gap_eq, gap_eq, ← send_sup, ← send_sup,
    h.rk_map tw (m.sup n), h.rk_map tw n]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
