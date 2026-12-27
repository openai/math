module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Calibration

/-!
# Tightened window identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open Common.Hodge SharedCat QSlot P2
open scoped ENNReal NNReal Cut
variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I)
local notation "Q[" n "," B "]" => R.apply _ (M.palettePlus n (AxBlock.s B))
set_option quotPrecheck false in
local notation "X[" n "," B "]" => ((M.fplus n).mat B)
local notation "T" => Twist I (RefinedPole p) Seam

open Origin


open TopologicalSpace

structure Tag {S : Type*} [Ring S] (A : WindowActions p S) (s : Set (Phase p)) (e : S) : Prop where
  time {b} (m : MeasurableSet b) (h : ∀ q ∈ s, Phase.time q ∈ b) : A.time b * e = e
  place (V : Clopens (PhasePlace p)) (h : ∀ q ∈ s, Phase.place q ∈ V) : A.place V * e = e

lemma Tag.map {S S' : Type*} [Ring S] [Ring S'] {A : WindowActions p S} {s e}
    (t : Tag A s e) (φ : S →+* S') : Tag (A.map φ) s (φ e) where
  time _ h := by simpa using congrArg φ (t.time ‹_› h)
  place V h := by simpa using congrArg φ (t.place V h)

def Trial (d : Duration p) (s : Set (Phase p)) (f : Poly p) : Prop :=
  ∀ᶠ c in cells p, c.s ⊆ s → ∀ v : ℝ≥0, (∀ q ∈ c.s, v * Phase.period p ≤ d q) →
    ∀ {S : Type} [Ring S] {A : WindowActions p S}, A.Stamp n v →
    ∀ {e}, Tag A c.s e → ∀ κ, eval A κ f * e = 0

def Blaze {S : Type*} [Ring S] (d : Duration p) (E : Events (Phase p) S)
    (A : WindowActions p S) (κ : AInf p →+* S) : Prop :=
  ∀ {s f}, Trial n d s f → eval A κ f * E s = 0

lemma center (i : I) (s) (x) : Commute ((M.flame n B).event i s) x :=
  (TowerEnd.comm_iff ..).mp ((M.phaseSetting n B).comm_single [i]
    ((M.flame_measured n B).event_interlock i s) i (fun _ => .rfl) x)

lemma tag_flick (i : I) (s) :
    Tag (M.flick n B i) s ((M.flame n B).event i s) where
  time m h := by
    rw [← M.time_flick, Events.push_apply _ _ _ m, ← (M.center n B i s _).eq]
    exact Events.mul_of_subset _ (fun q => h q) (m.preimage Phase.measurable_time)
  place V h := by
    rw [← (M.lit n B i).place, ← (M.center n B i s _).eq]
    exact Events.mul_of_subset _ (fun q => h q) (V.isOpen.measurableSet.preimage Phase.measurable_place)

lemma stamp_read (P : Scope X[n,B] Q[n,B]) (v : ℝ≥0) :
    ((M.flick n B P.i).map (P.read (Duration.window p v))).Stamp n v :=
  (M.windowStamp n B P.i).stamp_probe _
    (live_expPin_iff.mp (live_duration (Duration.window p v))) v
    (by rw [← durationPin_window]; exact killed _ List.mem_cons_self) P.t

lemma slot_zero_more {i : I} {a : TowerEnd X[n,B] [expPin p i 1]}
    {d} (h : TowerEnd.slot _ (live_duration d) a = 0)
    {qs} (l : Live X[n,B] [expPin p i 1] qs)
    (k : Killed (QSlot X[n,B] qs) (durationPin i d)) :
    TowerEnd.slot qs l a = 0 := by
  have r : Restr X[n,B] [durationPin i d] qs := by simpa [Restr]
  rw [← _root_.map_zero (TowerEnd.slot qs l)]
  exact TowerEnd.slot_eq_of_res (live_duration d) r (by rw [h, _root_.map_zero])


section
variable {S D : Type*} [Ring S] [Ring D] (φ : S →+* D) {x y : S}

private lemma at_one (e : x = y) {w} (o : φ w = 1) (h : φ (w*x) = 0) : φ y = 0 := by
  rwa [e,map_mul,o,one_mul] at h

private lemma here (d : Duration p) (E : Events (Phase p) S) (A : WindowActions p S)
    (κ : AInf p →+* S) (g : Poly p → S) (eq : ∀ f, eval A κ f = g f)
    (cent : ∀ s y, Commute (E s) y)
    (h : ∀ {s f}, MeasurableSet s → Trial n d s f → φ (E s * g f) = 0) :
    Blaze n d (E.map φ) (A.map φ) (φ.comp κ) := by
  intro s f t
  by_cases hs : MeasurableSet s
  · rw [Events.map_apply, eval_map, eq, ← map_mul, ← (cent s _).eq]
    exact h hs t
  rw [Events.not_measurable _ hs,mul_zero]

end

lemma echo (i : I) (f) : eval (M.flick n B i) (M.cap n B i) f =
    shiftTower i (interp M n B i f) := eval_map (M.windowActs n B i)
      ((CatCenter.tower _ _).comp (M.kappa n B)) (shiftTower i) f


lemma flash [Subsingleton I] (i : I) (d : Cut (Duration p)) {s} (hs : MeasurableSet s)
    {f} (t : Trial n d.val s f) :
    TowerEnd.slot _ (live_expPin_iff.mp (live_duration (Duration.piece s d)))
      (interp M n B i f) = 0 := by
  have k := killed X[n,B] (List.mem_cons_self (a := durationPin i (Duration.piece s d)) (l := []))
  suffices h : TowerEnd.slot _ (live_duration d)
      ((M.flame n B).event i s * eval (M.flick n B i) (M.cap n B i) f) = 0 by
    have h := M.slot_zero_more n B h (live_duration _)
      (k.mono ((durationPin i).monotone' (Duration.piece_le ..)))
    exact at_one (TowerEnd.slot _ (live_duration _)) (M.echo n B i f) (((M.flame n B).shaded i).slot_one hs _ k) h
  refine ((M.setting n B).slot_ext_high ((M.phaseSetting n B).regular_duration _ d)
    (Eventually.of_forall (fun x => ?_))).trans (_root_.map_zero _)
  refine Eq.trans ?_ (_root_.map_zero _).symm
  let P : Scope X[n,B] Q[n,B] := ⟨i,x⟩
  refine (P.clear (M.beacon n B)).vanish (M.flame n B) d
    (eval (M.flick n B P.i) (M.cap n B P.i) f) hs ?_
  filter_upwards [t] with c t sub v le
  rw [(M.center n B P.i _ _).eq, map_mul, ← eval_map]
  exact t sub v le (M.stamp_read n B P v) ((M.tag_flick n B P.i c.s).map _) _

lemma blaze (i : I) (d : Cut (Duration p)) {qs}
    (l : Live X[n,B] [expPin p i 1] qs)
    (k : Killed (QSlot X[n,B] qs) (durationPin i d)) :
    Blaze n d.val (((M.flame n B).event i).map (TowerEnd.slot qs l))
      ((M.flick n B i).map (TowerEnd.slot qs l))
      ((TowerEnd.slot qs l).comp (M.cap n B i)) := by
  apply here _ _ _ _ _ _ (fun f => shiftTower i (interp M n B i f)) (M.echo n B i) (M.center n B i)
  intro s f hs t
  apply M.slot_zero_more n B _ l k
  apply piece_zero _ _ _ hs
  let a : Unit ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  apply M.transfer n a _ (s := interp M n (B.part a) () f)
  · intro u hc; exact M.interp_right n _ _ _ _ _ hc () f
  · exact M.flash n (B.part a) () d hs t

namespace Blaze

variable {n}
variable {S : Type*} [Ring S] {d : Duration p} {E : Events (Phase p) S}
variable {A : WindowActions p S} {κ : AInf p →+* S} (H : Blaze n d E A κ)
open Marker

private def put (k : WindowActions.Key p) : Poly p :=
  FreeRing.of (.inl k)

lemma low_set (v : ℝ) (a : WithTop ℝ) :
    MeasurableSet {t | ↑(v * Real.exp t) ≤ a} := by
  induction a
  · simp
  · simp only [WithTop.coe_le_coe]; exact measurableSet_le
      (measurable_const.mul Real.measurable_exp) measurable_const

include H

lemma depth (a : TiltInt p) (s)
    (h : ∀ᵐ q, q ∈ s → ↑(d q / q.delta) ≤ Tilt.v a.val) :
    A.t (AInf.teich a) * E s = 0 := by
  rw [show A.t (AInf.teich a) = eval A κ (put (.t _)) by
    rw [put,eval_key]; rfl]
  apply H
  filter_upwards [cell_ae h] with c hc sub v le _ _ B st e tag k
  rw [put,eval_key]
  have hit := tag.time (low_set v (Tilt.v a.val)) (by
    intro q hq
    apply le_trans _ (hc q hq (sub hq))
    apply WithTop.coe_le_coe.mpr
    rw [le_div_iff₀ q.delta_pos, Phase.delta, mul_mul_mul_comm, ← Real.exp_add]
    simpa using le q hq)
  rw [← hit, ← mul_assoc]
  exact mul_eq_zero_of_left (st.depth a _ (fun _ h => h)) _

omit H
variable {u : Ori} {L J : NonemptyInterval ℝ}

lemma leap_set (p : Nat.Primes) (n : ℕ) (j : ℤ) (v r : ℝ) (L J : NonemptyInterval ℝ) :
    MeasurableSet {t | Leap n v L J r (Phase.wave p j t)} := by
  have iff x : Leap n v L J r x ↔
      v ≤ n*x ∧ J.length ≤ r ∧ r ≤ x ∧ J.fst ≤ L.fst + x ∧ L.snd + x ≤ J.snd :=
    ⟨fun h => ⟨h.depth,h.width,h.step,h.shift⟩, fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  simp only [iff,_root_.Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_le <;> try unfold Phase.wave
  all_goals fun_prop

variable (p) in
private def forward (u : Ori) (L J : NonemptyInterval ℝ) (a : Qbar) (r : ℝ) (x g : AInf p) :=
  put (.repl u a (u.head r)) * (put (.repl u 1 J) - put (.t x)) * put (.proj u L) * put (.t g)

variable (p) in
private def backward (u : Ori) (L J : NonemptyInterval ℝ) (a : Qbar) (r : ℝ) (x g : AInf p) :=
  put (.repl u.flip a (u.flip.head r)) * (put (.t x) * put (.repl u 1 J) - 1) *
    put (.proj u L) * put (.t g)

private lemma leap_iff (A : WindowActions p S) (κ : AInf p →+* S) (a : Qbar) (r : ℝ)
    (x g : AInf p) (e : S) :
    A.marker.Jump u a L J r (A.t x) (A.t g * e) ↔
    ∀ f ∈ ({forward p u L J a r x g, backward p u L J a r x g} : Set (Poly p)),
      eval A κ f * e = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    forward, backward, map_mul, map_sub, map_one, put, eval_key]
  rw [show ∀ y, A.marker.Jump u a L J r (A.t x) y ↔
    A.marker.tay u a r * (A.marker.repl u 1 J - A.t x) * A.marker.proj u L * y = 0 ∧
    A.marker.tay u.flip a r * (A.t x * A.marker.repl u 1 J - 1) * A.marker.proj u L * y = 0
    from fun _ => ⟨fun h => ⟨h.fwd,h.bwd⟩,fun h => ⟨h.1,h.2⟩⟩,
    ← mul_assoc, ← mul_assoc _ (A.t g)]
  rfl

include H

lemma jump {a : Qbar} {s} {j : ℤ} {r : ℝ} {b z : TiltInt p}
    (ha : PInt p a) (hb : ∀ᵐ q, q ∈ s → q.place.read a = (TiltInt.sharp b : Cp p))
    (hz : TiltInt.sharp z = p) (hi : L ≤ u.span) (hj : J ≤ u.span)
    (h : ∀ᵐ q, q ∈ s → Leap n (d q / Phase.period p) L J r (Phase.wave p j q.time)) :
    A.marker.Jump u a L J r (A.t ((AInf.phi^j) (AInf.teich b)))
      (A.t (jumpFactor n j z) * E s) := by
  rw [leap_iff A κ]
  intro f hf
  apply H
  filter_upwards [cell_ae hb,cell_ae h] with c hb h sub v le _ _ B st e tag k
  refine (leap_iff B k ..).mp ?_ f hf
  let V : Clopens (PhasePlace p) :=
    ⟨_,(PhasePlace.isLocallyConstant_read a).isClopen_fiber (TiltInt.sharp b : Cp p)⟩
  have pt := tag.place V (fun q hq => hb q hq (sub hq))
  have tm := tag.time (leap_set p n j v r L J) (by
    intro q hq
    have h := h q hq (sub hq)
    exact { h with depth := ((le_div_iff₀ (Phase.period_pos p)).mpr (le q hq)).trans h.depth })
  rw [← tm,← pt,← mul_assoc _ (B.place V),← mul_assoc]
  apply Marker.Ops.Jump.mul
  exact st.jump ha (fun _ h => h) hz hi hj (fun _ h => h)

end Blaze
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
