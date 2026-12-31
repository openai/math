module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Batch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
Simultaneous expansion of stocks as suprema of stamp products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal

variable {p : ℕ} [Fact p.Prime] {N L I J : Type} [Finite L]
variable {c : LocalScene p N} {K : Kit c.s p N L}
variable {T : Stamp c.s p N L}

namespace Invoice

section

/-- One-sided bound; in exact mode also the reverse. -/
def Bound {D : ProbeData} (exactMode : Prop) (x y : Probe D L) :=
  x ≤ y ∧ (exactMode → y ≤ x)

variable {D : ProbeData} {e : Prop} {x y z : Probe D L}

lemma exact_iff : Bound True x y ↔ x = y := by simp [Bound,le_antisymm_iff]

lemma exact_of (h : x = y) : Bound True x y := exact_iff.mpr h
lemma inexact_of (h : x ≤ y) : Bound False x y := ⟨h,False.elim⟩

lemma Bound.trans (h : Bound e x y) (g : Bound e y z) : Bound e x z :=
  ⟨h.1.trans g.1, fun a => (g.2 a).trans (h.2 a)⟩

lemma Bound.shift (h : Bound e x y) (r : EReal) : Bound e (x.shift r) (y.shift r) :=
  ⟨Probe.shift_mono h.1 le_rfl, fun a => Probe.shift_mono (h.2 a) le_rfl⟩

lemma Bound.iSup {x y : I → Probe D L} (h : ∀ i, Bound e (x i) (y i)) :
    Bound e (⨆ i, x i) (⨆ i, y i) :=
  ⟨iSup_mono fun i => (h i).1, fun a => iSup_mono fun i => (h i).2 a⟩

end

/-- One stock expansion; allowed after any other stock. -/
structure Item (e : Prop) (c : LocalScene p N) (K : Kit c.s p N L)
    (S : Set (Offer c.s p N L)) (f : J → Stamp c.s p N L) (b : ℝ) : Prop where
  legal : K.Legal S
  stamp (j) : (f j).Legal K.osc
  bound {S'} (hg : (K.add S').Good) {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    Bound e (bill c ((K.add S').add S) T)
      ((⨆ j, bill c (K.add S') ((f j).pair T)).shift b)

variable [Process] [Helpers]
variable {f : I → J → Stamp c.s p N L} {s : Finset I}

private def partialPrice (c : LocalScene p N) (K : Kit c.s p N L) (T : Stamp c.s p N L)
    (f : I → J → Stamp c.s p N L) (s : Finset I) :=
  ⨆ g : I → J, bill c K ((packet (fun i => f i (g i)) s).pair T)

private lemma step_price (h : K.Good) (ht : T.Legal K.osc)
    (hf : ∀ i j, (f i j).Legal K.osc) {i} (hi : i ∉ s) :
    partialPrice c K T f (s.cons i hi) = ⨆ j, partialPrice c K ((f i j).pair T) f s := by
  classical
  unfold partialPrice
  have both (g g' : I → J) (j : J) (hj : g i = j) (he : ∀ i ∈ s, g i = g' i) :
      bill c K ((packet (fun i => f i (g i)) (s.cons i hi)).pair T) =
        bill c K ((packet (fun i => f i (g' i)) s).pair ((f i j).pair T)) := by
    rw [← hj,← packet_congr (g := fun i => f i (g' i))
      (fun i h => congrArg (f i) (he i h))]
    exact bill_same h ((legal_packet (fun i _ => hf i (g i))).pair ht)
      (((packet_cons ..).pair (.refl _)).trans ((Stamp.Same.assoc ..).trans (.left_comm ..)))
  refine le_antisymm (iSup_le fun g =>
    le_iSup₂_of_le _ _ (both g g _ rfl (fun _ _ => rfl)).le) (iSup₂_le fun j g =>
    le_iSup_of_le (Function.update g i j) (both _ _ _ (Function.update_self ..)
      (fun i' hi' => Function.update_of_ne (by rintro rfl; exact hi hi') ..)).ge)

variable {e : Prop} {S : I → Set (Offer c.s p N L)} {b : I → ℝ} [Nonempty J]

private lemma parts (h : K.Good) (hs : ∀ i, Item e c K (S i) (f i) (b i))
    (ht : T.Legal K.osc) (s : Finset I) :
    Bound e (bill c (K.add (⋃ i ∈ s, S i)) T) ((partialPrice c K T f s).shift (↑(∑ i ∈ s, b i))) := by
  induction s using Finset.cons_induction generalizing T with
  | empty =>
    have he : partialPrice c K T f ∅ = bill c K T :=
      (iSup_congr (fun _ => (bill_same h ht
        (((packet_empty _).pair (.refl _)).trans (.one_pair _)).symm).symm)).trans iSup_const
    simp [he,Bound]
  | cons i s hi ih =>
    have u : (⋃ j ∈ (s.cons i hi), S j) = (⋃ i ∈ s, S i) ∪ S i := by
      classical
      rw [Finset.cons_eq_insert,Finset.set_biUnion_insert,Set.union_comm]
    have hg : (K.add (⋃ i ∈ s, S i)).Good := by
      refine h.add fun a ha => ?_
      obtain ⟨j,_,ha⟩ := Set.mem_iUnion₂.mp ha
      exact (hs j).legal a ha
    rw [u,← Kit.add_add, step_price h ht (fun i => (hs i).stamp), Finset.sum_cons, add_comm,
      EReal.coe_add,← Probe.shift_shift, Probe.iSup_shift]
    exact ((hs i).bound hg ht).trans
      ((Bound.iSup fun j => ih (((hs i).stamp j).pair ht)).shift _)

variable [Fintype I]

/-- Simultaneous stock expansion. -/
lemma with_context (h : K.Good) (hs : ∀ i, Item e c K (S i) (f i) (b i))
    (ht : T.Legal K.osc) :
    Bound e (bill c (K.add (⋃ i, S i)) T)
      ((⨆ g : I → J, bill c K ((batch (fun i => f i (g i))).pair T)).shift (↑(∑ i, b i))) := by
  have he : partialPrice c K T f Finset.univ =
      ⨆ g : I → J, bill c K ((batch (fun i => f i (g i))).pair T) :=
    iSup_congr (fun g => (bill_same h
      ((legal_batch _ (fun i => (hs i).stamp (g i))).pair ht)
      ((packet_univ _).symm.pair (.refl _))).symm)
  simpa [he] using parts h hs ht Finset.univ

lemma bound (h : K.Good) (hs : ∀ i, Item e c K (S i) (f i) (b i)) :
    Bound e (bill c (K.add (⋃ i, S i)) .one)
      ((⨆ g : I → J, bill c K (batch (fun i => f i (g i)))).shift (↑(∑ i, b i))) := by
  rw [iSup_congr (fun g : I → J => bill_same h
    (legal_batch _ (fun i => (hs i).stamp (g i))) (Stamp.Same.pair_one _).symm)]
  exact with_context h hs Stamp.legal_one

end Invoice

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
