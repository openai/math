module

public import OAI.NumberTheory.Langlands.BlochKato.RadialFire

/-!
# Presentation independence

Price depends only on the thermal reading at each spot and remote points,
not the tray presenting them. This is shown even on literal models (`bill`)
for fixed finite scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam ArithmeticIntersections.Packet Descent Trace _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable {ι : Type} [Fintype ι]

namespace Descent

variable {d : ι → B.D}

def Public (p : Spot B) : Prop := ∀ i w, p.r (B.far i w) = 0

omit [Fintype ι] in
lemma Tray.publicAt (t : Tray d) (p : Spot B) {i} (h : 0 < p.r (d i)) : Public p := by
  intro j w
  apply le_antisymm _ (p.r.nonneg (B.far_nonneg _ _))
  have k : p.r (d i) ⊓ p.r (B.far j w) ≤ 0 := by rw [←map_inf,(t.slot i).separate_far,map_zero]
  exact (inf_le_iff.mp k).resolve_left h.not_ge

omit [Fintype ι] in
lemma Tray.quiet (t : Tray d) (p : Spot B) {i j} (h : 0 < p.r (d i)) (ne : i ≠ j) :
    p.r (d j) = 0 := by
  apply le_antisymm _ (p.r.nonneg (t.slot j).nonneg)
  have k : p.r (d i) ⊓ p.r (d j) ≤ 0 := by rw [←map_inf,t.sep ne,map_zero]
  exact (inf_le_iff.mp k).resolve_left h.not_ge

variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E]
open Classical in
def scan (d : ι → B.D) (x : ι → Score2 E) (p : Spot B) :=
  if h : ∃ i, 0 < p.r (d i) then dilate (p.r (d h.choose)) (x h.choose) else 0

lemma Tray.scan_at (t : Tray d) (x : ι → Score2 E) {p : Spot B} {i} (h : 0 < p.r (d i)) :
    scan d x p = dilate (p.r (d i)) (x i) := by
  have k : ∃ i, 0 < p.r (d i) := ⟨_,h⟩
  have eq : i = k.choose := by_contra fun ne => k.choose_spec.ne' (t.quiet p h ne)
  rw [scan,dite_eq_left k,←eq]

lemma scan_blank (x : ι → Score2 E) {p : Spot B} (h : ∀ i, ¬0 < p.r (d i)) :
    scan d x p = 0 :=
  dite_eq_right (not_exists.mpr h)

lemma scan_ration (t : Tray d) (x : ι → Score2 E) (p : Spot B) (n) :
    scan d (fun i => ration (x i) n) p = ration (scan d x p) n := by
  unfold scan
  split
  · exact (ration_dilate (p.r.nonneg (t.slot _).nonneg) _ _).symm
  · simp

end Descent

namespace Cart.Meter

variable [Scene F] [Gates F] [Fintype B.Bad]
variable {C : Cart F} {d : ι → B.D}
variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
variable (A : C.Meter) (t : Tray d)
variable {x : ι → Score2 C.Ext} {m : Mint F} {s : Set (Spot B)}

include A t

lemma bill_at (fx : Fine x) (hm : Coin m) (i) (h : ∀ p∈s, 0 < p.r (d i)) :
    Agrees s (C.bill d x m) (C.flame (d i) (x i)) :=
  .here ((A.paste t fx hm).here (.inl i) (Finset.mem_univ _)).symm h

lemma bill_remote (fx : Fine x) (hm : Coin m) (j : Bank B)
    (h : ∀ p∈s, 0 < p.r (B.far j.1 j.2)) :
    Agrees s (C.bill d x m) (m j) :=
  .here ((A.paste t fx hm).here (.inr j) (Finset.mem_univ _)).symm h

lemma bill_blank (fx : Fine x) (hm : Coin m) (u : ∀ p∈s, Public p)
    (h : ∀ p∈s, ∀ i, ¬0 < p.r (d i)) :
    Agrees s (C.bill d x m) F.free := by
  refine ⟨_,(A.law t).split.total,(A.paste t fx hm).near.symm,fun p hp => ?_⟩
  rw [map_sum]
  apply Finset.sum_eq_zero
  rintro (i|j) -
  · exact le_antisymm (not_lt.mp (h p hp i)) (p.r.nonneg (t.slot _).nonneg)
  · exact u p hp j.1 j.2

lemma bill_glow (fx : Fine x) (hm : Coin m) (u : ∀ p∈s, Public p)
    {a : B.D} (ha : 0 ≤ a) {b : Score2 C.Ext} (fb : b.FiniteStep)
    (h : ∀ p∈s, scan d x p = dilate (p.r a) b) :
    Agrees s (C.bill d x m) (C.flame a b) := by
  apply Agrees.cases_any (fun i p => 0 < p.r (d i))
  · intro i g gs k
    refine (A.bill_at t fx hm i k).trans (A.flame_agrees (t.slot i).nonneg ha (fx i) fb ?_)
    exact fun p hp => (t.scan_at x (k p hp)).symm.trans (h p (gs hp))
  · intro g gs k
    refine (A.bill_blank t fx hm (fun p hp => u p (gs hp)) k).trans ?_
    rw [← A.flame_nil fb]
    exact A.flame_agrees le_rfl ha fb fb fun p hp => by
      rw [map_zero,zero_dilate,← h p (gs hp),scan_blank x (k p hp)]

lemma bill_unique (fx : Fine x) (hm : Coin m) {M : F.Model}
    (pos : ∀ i s, (∀ p∈s, 0 < p.r (d i)) → Agrees s (C.flame (d i) (x i)) M)
    (blank : ∀ s, (∀ p∈s, Public p) → (∀ p∈s, ∀ i, ¬0 < p.r (d i)) → Agrees s F.free M)
    (far : ∀ (j : Bank B) s, (∀ p∈s, 0 < p.r (B.far j.1 j.2)) → Agrees s (m j) M) :
    C.bill d x m = M := by
  apply Agrees.eq (B := B)
  apply Agrees.cases_any (fun (j : Bank B) p => 0 < p.r (B.far j.1 j.2))
  · exact fun j s _ h => (A.bill_remote t fx hm j h).trans (far j s h)
  intro g _ k
  apply Agrees.cases_any (fun i p => 0 < p.r (d i))
  · exact fun i s _ h => (A.bill_at t fx hm i h).trans (pos i s h)
  intro s sg h
  have u : ∀ p∈s, Public p := fun p hp i w => le_antisymm (not_lt.mp (k p (sg hp) (i,w)))
    (p.r.nonneg (B.far_nonneg i w))
  exact (A.bill_blank t fx hm u h).trans (blank s u h)

variable {κ : Type} [Fintype κ] {e : κ → B.D} (u : Tray e)
variable {y : κ → Score2 C.Ext}
include u

lemma bill_scan (fx : Fine x) (fy : Fine y) (hm : Coin m)
    (h : ∀ p, scan d x p = scan e y p) :
    C.bill d x m = C.bill e y m := by
  apply A.bill_unique t fx hm
  · intro i s k
    exact (A.bill_glow u fy hm (fun p hp => t.publicAt p (k p hp)) (t.slot i).nonneg (fx i)
      fun p hp => (h p).symm.trans (t.scan_at x (k p hp))).symm
  · intro s g k
    rw [← A.flame_zero (d:=0) le_rfl]
    exact (A.bill_glow u fy hm g le_rfl (Score.finiteStep_constant 0) (b:=0) fun p hp => by
      rw [map_zero,zero_dilate,← h,scan_blank x (k p hp)]).symm
  · exact fun j _ k => (A.bill_remote u fy hm j k).symm

omit u
open _root_.Filter

lemma ration_limit (x : ι → Score2 C.Ext) {y : ℕ → Mint F} {z : Money F}
    (hz : Rich z) (h : ∀ n, Coin (y n)) (hy : Tendsto (cash ∘ y) atTop (𝓝 z)) :
    Tendsto (fun n => χ (C.bill d (fun i => ration (x i) n) (y n))) atTop (𝓝 (C.price d x z)) :=
  A.limit t hz (.of_forall fun n => ⟨fun _ => ration_finite ..,h n⟩)
    (tendsto_pi_nhds.mpr (fun _ => ration_tendsto _)) hy

include u

theorem price_scan {z : Money F} (hz : Rich z)
    (h : ∀ p, scan d x p = scan e y p) :
    C.price d x z = C.price e y z := by
  obtain ⟨m,hm,k⟩ := hz.approx
  refine tendsto_nhds_unique_of_eventuallyEq (A.ration_limit t x hz hm k)
    (A.ration_limit u y hz hm k) (.of_forall fun n => ?_)
  exact congrArg χ (A.bill_scan t u (fun _ => ration_finite ..) (fun _ => ration_finite ..)
    (hm n) fun p => by rw [scan_ration t,scan_ration u,h])

end Cart.Meter
end OAI.NumberTheory.Langlands.BlochKato
