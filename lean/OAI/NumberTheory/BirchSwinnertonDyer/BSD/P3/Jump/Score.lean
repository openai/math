module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Events
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Actor.Low

/-! # Low sound: action of the tilted valuation ring

We glue the notes to an action `Air.tune`. On a zone covered by
a dial at wave j, the note at b gives the action at φ^j(b); these
agree on overlaps by signature-power comparison.

Taking a fast enough wave near any time, we have the loose jump on
any event there, in particular the restricted match (`Beat.Works`).
This lets us sample the scalar action with any wide enough original
marker. Thus our action lands in the late ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker


open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

open Phase Topology

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

namespace Air

variable (A : Air p C) {j i : ℤ} {D E : Dial p} {B : Set ℝ}

/-- Normalize dial readings to index zero. -/
def read (D : Dial p) (j : ℤ) (a) := D.note A.w (phi (-j) a)

private lemma compare_aux (hD : D.Covers i B) (hE : E.Covers j B)
    (hij : i ≤ j) {x} (hx : x ∈ B) (a) {f} (hf : f ∈ reach (A.time B)) :
    A.read D i a ❯ f = A.read E j a ❯ f := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, j = k+i := ⟨(j-i).toNat,by omega⟩
  have he : wave p j x = p^k * wave p i x := by
    rw [hk,wave,zpow_add₀ (prime_pos p).ne',zpow_natCast,mul_assoc]; rfl
  have hk0 : 0 ≤ (p:ℝ)^k := by positivity
  rw [read,show -i = k + -j by omega,phi_add,phi_nat]
  refine (hD.tuned A).compare_pow (hE.tuned A) _ ⟨k,rfl⟩ ?_ ?_ _ hf
  · push_cast
    calc
      _ ≤ p^k * wave p i x := by gcongr; exact (hD.lt hx).1.le
      _ ≤ _ := by linarith [(hE.lt hx).2,E.upper,E.pos]
  · push_cast
    calc
      _ ≤ wave p j x := (hE.lt hx).1.le
      _ ≤ _ := by
        rw [he,mul_left_comm (1.1:ℝ)]
        gcongr
        linarith [(hD.lt hx).2,D.upper,D.pos]


lemma compare (hD : D.Covers i B) (hE : E.Covers j B) (a) :
    A.read D i a * A.time B = A.read E j a * A.time B := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  refine act_ext fun f => ?_
  rw [mul_act,mul_act]
  rcases le_total i j with hij|hji
  · exact A.compare_aux hD hE hij hx a (act_mem_reach ..)
  exact (A.compare_aux hE hD hji hx a (act_mem_reach ..)).symm

lemma test (P : A.Ring → Prop)
    (hz : P 0) (ha : ∀ ⦃a b⦄, P a → P b → P (a+b))
    (h : ∀ ⦃D : Dial p⦄ ⦃B⦄, D.Covers 0 B → P (A.time B)) : P 1 := by
  refine patch_one (p := p) A.time_range P hz ha (fun x _ => ?_)
  have hp := wave_pos p 0 x
  obtain ⟨D,ne,hl,hr,-⟩ := Dial.narrow p seedOri hp hp (lt_add_one _)
  obtain ⟨B,hb,hD⟩ := Dial.covers_nhds ne hl hr
  exact ⟨B,hb,fun _ m hs => h (hD.subset m hs)⟩

def PartialScore (a) (e : A.Ring) :=
  ∃ z, ∀ D : Dial p, ∀ j B, D.Covers j B →
    z * A.time B = A.read D j a * (e * A.time B)

lemma has_score (a) : A.PartialScore a 1 := by
  refine A.test _ ⟨0,fun _ _ _ _ => by simp⟩ ?_ ?_

  · rintro _ _ ⟨z,hz⟩ ⟨y,hy⟩
    exact ⟨z+y,fun D j B h => by rw [add_mul,hz D j B h,hy D j B h,add_mul,mul_add]⟩
  intro D B h
  refine ⟨A.read D 0 a * A.time B,fun E j S h' => ?_⟩
  rw [mul_assoc,← A.time.inter h.meas h'.meas]
  have m := h.meas.inter h'.meas
  exact A.compare (h.subset m inter_subset_left) (h'.subset m inter_subset_right) _

def tone (a) := (A.has_score a).choose

lemma tone_act (h : D.Covers j B)
    (a) {f} (hf : f ∈ reach (A.time B)) :
    A.tone a ❯ f = D.note A.w (phi (-j) a) ❯ f := by
  obtain ⟨y,rfl⟩ := mem_reach.mp hf
  rw [← mul_act,tone,(A.has_score a).choose_spec D j B h,one_mul,mul_act]; rfl

lemma tone_zero_act (h : D.Covers 0 B)
    (a) {f} (hf : f ∈ reach (A.time B)) :
    A.tone a ❯ f = D.note A.w a ❯ f := by
  rw [A.tone_act h a hf,phi,neg_zero,zpow_zero]; rfl

lemma eq {a b : A.Ring}
    (h : ∀ ⦃D : Dial p⦄ ⦃B⦄, D.Covers 0 B →
      ∀ f ∈ reach (A.time B), a ❯ f = b ❯ f) :
    a = b := by
  simpa using A.test (fun e => a*e = b*e) (by simp)
    (fun _ _ hx hy => by rw [mul_add,hx,hy,mul_add])
    (fun _ _ hd => act_ext fun f => by rw [mul_act,mul_act]; exact h hd _ (act_mem_reach ..))


lemma note_time (D : Dial p) (a B) : Commute (D.note A.w a) (A.time B) :=
  (D.note_comm A.w ((A.time_neutral B).deck _) a).symm

def tune : TiltInt p →+* A.Ring where
  toFun := A.tone
  map_zero' := A.eq fun _ _ h _ hf => by rw [A.tone_zero_act h _ hf,Dial.note_zero]
  map_one' := A.eq fun _ _ h _ hf => by rw [A.tone_zero_act h _ hf,Dial.note_one]
  map_add' a b := A.eq fun _ _ h _ hf => by
    rw [A.tone_zero_act h _ hf, add_act,A.tone_zero_act h _ hf,A.tone_zero_act h _ hf]
    exact (h.tuned A).add _ _ hf
  map_mul' a b := A.eq fun D B h _ hf => by
    rw [A.tone_zero_act h _ hf,mul_act,A.tone_zero_act h b hf,A.tone_zero_act h _
      (Sends.reach_of_comm (A.note_time D b B) hf)]
    exact (h.tuned A).mul _ _ hf

lemma tune_act (h : D.Covers j B) (b)
    {f} (hf : f ∈ reach (A.time B)) :
    A.tune (phi j b) ❯ f = D.note A.w b ❯ f := by
  simpa only [phi_cancel] using! A.tone_act h (phi j b) hf

lemma tune_desk (b u) : (A.w.desk u).Central (A.tune b) := by
  intro a ha
  change Commute (A.tone _) _
  refine A.eq fun D B h f hf => ?_
  rw [mul_act,mul_act,A.tone_zero_act h _ hf,
    A.tone_zero_act h _ (((A.time_neutral B).desk u).reach.mem ha hf)]
  exact (D.note_central A.w (by simp) b _ ha).acts f


lemma tune_time (a B) : Commute (A.tune a) (A.time B) :=
  ((A.time_neutral B) _ (Eventually.of_forall (A.tune_desk a))).symm

lemma step (h : D.Covers j B) {lo hi w}
    (hl : lo < D.gain) (hr : D.cost < hi) (hw : w < D.gain - A.w.D)
    (a) :
    A.w.Step (reach (A.time B)) ⊥ (TiltInt.sharp a) (A.tune (phi j a)) lo hi w := by
  intro u I J hi hj hw' hl' hr' f hf
  rw [sub_act,A.tune_act h a (FM.mem_inf.mp hf).1, ← sub_act]
  exact (h.tuned A).step hl hr hw a u hi hj hw' hl' hr' hf



/-- At low coefficients, regarded as an actor. -/
def actor : Actor p A.w.room where
  time := A.time
  scalar := A.tune.comp AInf.red
  range := A.time_range
  countable := A.countable
  comm _ _ := (A.tune_time ..).symm

lemma actor_note (a) : A.actor.note a = A.tune a :=
  congrArg A.tune (AInf.red_teich _)

lemma resonates (u) : A.actor.Resonates (A.w.fixed u) A.w.D where
  time B := ((A.time_neutral B).desk u).constant
  scalar _ := (A.tune_desk _ u).constant
  near {x j lo hi w} hl hr hw := by
    obtain ⟨D,ne,hs,hR,hg,hc⟩ := Dial.narrow p seedOri (wave_pos ..)
      (max_lt hl (lt_sub_iff_add_lt.mp hw)) hr
    obtain ⟨U,hU,h⟩ := Dial.covers_nhds ne hs hR
    obtain ⟨hl,hw⟩ := max_lt_iff.mp hg
    refine ⟨U,hU,fun B mb hs b => ?_⟩
    rw [Actor.residue_zero A.hp,Actor.twist_teich,A.actor_note]
    exact A.step (h.subset mb hs) hl hc (lt_sub_iff_add_lt.mpr hw) b u

open scoped RankMetric

lemma tune_late (a) : A.tune a ∈ A.w.late := by
  refine A.w.mem_late.mpr fun M => ?_
  let R := A.w.stage M
  have h : Actor.Concert (fun _ => A.actor) (A.w.any R.topologicalClosure) A.w.D True := by
    intro m
    obtain ⟨u,hm,hM⟩ := ((eventually_wide m).and (eventually_wide M)).exists
    have ok := ((A.w.desk u).constant_ring.trans (A.w.desk_stage hM)).trans
      R.le_topologicalClosure
    exact ⟨_,fun _ => A.w.fixed u,hm,
      ⟨fun _ => ok ((A.w.fixed u).low_mem _), fun _ => ok ((A.w.fixed u).shift_mem _)⟩,
      fun _ => A.resonates u,fun _ _ => ok ((A.w.fixed u).tay_mem _ _)⟩
  rw [← A.actor_note]
  exact h.low_note (fun _ => A.hp)
    (R.isClosed_topologicalClosure.preimage
      (show Continuous (fun f : Unit → A.Ring => f ()) from continuous_apply ())) trivial a

end Air

lemma Beat.Works.precision {A : Air p C} {b : Beat} {u : Ori} {j : ℕ} {B}
    (h : b.Works A.actor (A.w.fixed u) j B) {f}
    (hf : f ∈ reach (A.time B)) (hd : f ∈ (A.w.desk u).deg b.d)
    (a : TiltInt p) :
    (A.w.desk u).tay (fixedCenter (TiltInt.sharp a)).val 1 ❯
      (A.w.desk u).shift b.dst ❯ f = A.tune (phi j a) ❯ f := by
  rw [← A.actor_note]
  exact h.precise hf hd a

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
