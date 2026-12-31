module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal.Accord

/-!
# Pure integer words in the length box

Lemmas for working with harmonic labels in principal solve families.
For joint liftability it matters that we can detect the box internally,
even though the solve is restricted to data with *short* labels.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open scoped ZoomCalc.KGrow
open Pack Hart
open Classical

set_option genSizeOf false
set_option genInjectivity false
set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom] [Selection] [Limit] [Hart.Theory] [Tied]
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [KIPTheory] [SobTheory]
  [FogTrapTheory] [QuadTheory] [ElemTheory] [GalTheory] [CLogTheory]

variable {T : Troupe}

variable {i : Clr} {w : Word}

theorem halfPair_k (f : Fin 2 → K) :
    halfPair f = (f 0 + f 1) / 2 := by rw [halfPair,smul_eq_mul]; ring

namespace Troupe

def wordLabel (T : Troupe) (w : Word) (c : T.C) : Label :=
  fun k => if k ∈ T.players then w (T.cast c k) else 0

namespace String
variable (hw : T.String w)
include hw

theorem some : ∃ i, w i ≠ 0 := by
  by_contra! z; exact hw.ne (funext z)

theorem vox (hi : w i ≠ 0) : T.vox w = T.line i := by
  have h : ∃ l, ∀ j, w j ≠ 0 → T.line j = l :=
    ⟨_,fun _ hj => hw.same hj hi⟩
  exact (epsilon_spec h i hi).symm

theorem blend (f ψ) :
    T.blend w f ψ = ∑ i, w i * halfPair (fun j => f i j ψ) := by
  refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
  rw [T.mem_plays] at hi
  rw [show w i = 0 by by_contra h; exact hi (hw.play h),zero_mul]

theorem blend_congr {f g : Chorus} {ψ}
    (h : ∀ i, w i ≠ 0 → ∀ j, f i j ψ = g i j ψ) :
    T.blend w f ψ = T.blend w g ψ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · rw [funext (h i hi)]

theorem cast (hi : w i ≠ 0) : T.cast (T.vox w).1 (T.role i) = i := by
  rw [hw.vox hi]; exact (hw.play hi).cast

omit hw in
theorem cap : Loom.L < Selection.params.cap := by
  have h := Tied.lt
  rw [Hart.Theory.cap] at h
  exact h

omit hw in
theorem int_abs {x : K} (h : IntK x) : IntK |x| := by
  rcases abs_choice x with e|e
  · exact e.symm ▸ h
  · exact e.symm ▸ h.neg

theorem lower (hi : w i ≠ 0) : 1 ≤ |w i| := by
  simpa using IntK.zero.add_one_le (int_abs (hw.int i)) (abs_pos.mpr hi)

theorem size (i) : w i ≲ₖ[haze] 1 := by
  have b := (hw.box i).trans (cap.le.trans Hart.Theory.laws.cap)
  kgrow [b,slipRoot_mist,mist_le_haze]

theorem small (c) : Small Selection.params T.primary (T.wordLabel w c) where
  int k := by unfold wordLabel; split; exact hw.int _; exact .zero
  bound k := by
    unfold wordLabel
    split
    · exact (hw.box _).trans cap.le
    · simpa using (Loom.L_pos.trans cap).le
  off k hk := ite_eq_right fun h => hk (T.hi h)

theorem letter {k}
    (h : T.wordLabel w (T.vox w).1 k ≠ 0) :
    k ∈ T.players ∧ k.side = (T.vox w).2 := by
  unfold wordLabel at h
  split at h
  · next e => exact ⟨e,(congrArg Prod.snd ((T.line_cast _ e).symm.trans (hw.vox h).symm))⟩
  · contradiction

theorem noncarrier (harm : Harm w) (k) :
    T.wordLabel w (T.vox w).1 ≠ Pi.single k 1 := by
  intro e
  have h : T.wordLabel w (T.vox w).1 k = 1 := by rw [e,Pi.single_eq_same]
  have hk := (hw.letter (h.symm ▸ one_ne_zero)).1
  rw [wordLabel,ite_eq_left hk] at h
  apply harm (T.cast (T.vox w).1 k)
  funext i
  by_cases c : i = T.cast (T.vox w).1 k
  · rw [c,Stem.car,Pi.single_eq_same,h]
  rw [Stem.car,Pi.single_eq_of_ne c]
  symm; by_contra hi
  have dk : T.role i ≠ k := by rintro rfl; exact c (hw.cast hi).symm
  have z := congrFun e (T.role i)
  rw [wordLabel,ite_eq_left (hw.play hi).player,hw.cast hi,Pi.single_eq_of_ne dk] at z
  contradiction

theorem reindex (F : Clr → K) (G : Species → K)
    (he : ∀ k, T.wordLabel w (T.vox w).1 k ≠ 0 → F (T.cast (T.vox w).1 k) = G k) :
    (∑ i, w i * F i) = ∑ k, T.wordLabel w (T.vox w).1 k * G k := by
  let c := (T.vox w).1
  have e (k) (hk : k ∈ T.players) :
      T.wordLabel w c k * G k = w (T.cast c k) * F (T.cast c k) := by
    rw [←show T.wordLabel w c k = w (T.cast c k) from ite_eq_left hk]
    by_cases z : T.wordLabel w c k = 0
    · simp [z]
    · rw [he k z]
  symm; apply Finset.sum_bij_ne_zero (fun k _ _ => T.cast c k)
  · exact fun _ _ _ => Finset.mem_univ _
  · intro k _ hk j _ hj
    exact fun f => (T.inj (hw.letter (left_ne_zero_of_mul hk)).1
      (hw.letter (left_ne_zero_of_mul hj)).1 f).2
  · intro i _ h
    have hi := left_ne_zero_of_mul h
    refine ⟨T.role i,Finset.mem_univ _,?_,hw.cast hi⟩
    rw [e _ (hw.play hi).player,hw.cast hi]
    exact h
  exact fun k _ hk => e k (hw.letter (left_ne_zero_of_mul hk)).1

end String

theorem blend_add (T : Troupe) (w) (f g) (ψ) :
    T.blend w (f+g) ψ = T.blend w f ψ + T.blend w g ψ := by
  rw [blend,blend,blend,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [halfPair_k,Pi.add_apply]; ring

end Troupe

namespace Camp
variable (p : Camp T)

/-- Frequency with angular oscillations removed. -/
def rootNote (w : Word) := ∑ i ∈ T.plays, w i * p.F i

theorem tone_eq (w ψ) : p.tone w ψ = ∑ i ∈ T.plays, w i * p.f i ψ := by
  unfold tone Troupe.blend
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [halfPair_k]; unfold ff; ring

theorem tone_sum (hw : T.String w) (ψ) : p.tone w ψ = ∑ i, w i * p.f i ψ := by
  rw [tone,hw.blend]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [halfPair_k]; unfold ff; ring

theorem tone_pair (hw : T.String w) (ψ) :
    p.tone w ψ = (p.pair (T.vox w).1).freq (T.wordLabel w (T.vox w).1) ψ := by
  rw [p.tone_sum hw]
  exact hw.reindex _ _ fun k hk => congrFun (p.f_cast _ (hw.letter hk).1) ψ

theorem fan_eq (z w ψ) : p.fan z w ψ = p.tone w ψ + T.blend w z.f ψ :=
  T.blend_add _ _ _ _

namespace Standard
variable {p} (a : p.Standard) (hw : T.String w)
include a hw

theorem tone_gap (hi : w i ≠ 0) (ψ) :
    p.F i ≲ₖ[haze] p.tone w ψ := by
  rw [p.tone_pair hw]
  let c := (T.vox w).1
  have g := Hart.Theory.laws.freq (a.allowed c) (hw.small c) ψ
  have h : slipRoot * |T.wordLabel w c (T.role i) * (p.pair c).f (T.role i) ψ| ≤
      |(p.pair c).freq (T.wordLabel w c) ψ| :=
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => abs_nonneg (T.wordLabel w c k * (p.pair c).f k ψ))
        (Finset.mem_univ _)) slipRoot_pos.le).trans g
  rw [←p.f_cast _ (hw.play hi).player,
    show T.wordLabel w c (T.role i) = _ from ite_eq_left (hw.play hi).player,hw.cast hi] at h
  kgrow [h,a.freq (hw.play hi) ψ,hw.lower hi,slipRoot_pos,slipRoot_mist,mist_le_haze]

theorem depth_pos : 0 < p.depth w := by
  unfold Camp.depth; split; exact one_pos; next e => exact a.Fpos (hw.play e)

theorem depth_ge : 1 ≲ₖ[haze] p.depth w := by
  unfold Camp.depth; split; exact .rfl; next e => exact a.F_lo (hw.play e)

theorem depth_covers (hi : w i ≠ 0) : p.F i ≲ₖ[haze] p.depth w := by
  by_cases z : i = 0
  · subst i; rw [Camp.depth,ite_eq_right hi]
  exact (a.F_live ⟨hw.play hi,z⟩).1.trans (a.depth_ge hw)

theorem tone (ψ) : p.tone w ψ ≐ₖ[haze] p.depth w := by
  constructor
  · rw [p.tone_eq]
    refine .sum fun i _ => ?_
    by_cases z : w i = 0
    · rw [z,zero_mul]; exact .zero
    kgrow [a.freq (hw.play z) ψ,a.depth_covers hw z,hw.size i]
  unfold Camp.depth; split
  · obtain ⟨_,hi⟩ := hw.some
    exact (a.F_lo (hw.play hi)).trans (a.tone_gap hw hi ψ)
  · next e => exact a.tone_gap hw e ψ

theorem tone_dev (ψ) :
    p.tone w ψ - p.rootNote w ≲ₖ[haze] p.eps * p.depth w := by
  rw [p.tone_eq,rootNote,←Finset.sum_sub_distrib]
  refine .sum fun i _ => ?_
  rw [←mul_sub]
  by_cases z : w i = 0
  · rw [z,zero_mul]; exact .zero
  kgrow [a.f_dev (hw.play z) ψ,a.depth_covers hw z,hw.size i]

theorem tone_ne (ψ) : p.tone w ψ ≠ 0 := by kgrow [a.tone hw ψ,a.depth_pos hw]

theorem tone_sign (ψ) : 0 < p.tone w ψ ↔ 0 < p.rootNote w := by
  constructor <;> intro h <;>
    kgrow [h,a.tone hw ψ,a.depth_pos hw,a.tone_dev hw ψ,a.eps]

omit hw in
theorem tone_pos (hq : p.Cue w) (ψ) : 0 < p.tone w ψ :=
  (a.tone_sign hq.toString ψ).mpr ((a.tone_sign hq.toString 0).mp hq.pos)

omit hw in
theorem test (hq : p.Cue w) (ψ) :
    Hart.Test Selection.params T.primary (p.pair (T.vox w).1)
      (T.vox w).2 (T.wordLabel w (T.vox w).1) ψ where
  small := hq.small _
  pos := p.tone_pair hq.toString ψ ▸ a.tone_pos hq ψ
  side i hi := by by_contra h; exact hi (hq.letter h).2
  noncarrier := hq.noncarrier hq.harm

omit hw in
theorem cue_congr {p' : Camp T} (a' : p'.Standard)
    (e : ∀ i, T.Play i → p.F i = p'.F i) :
    p.Cue w ↔ p'.Cue w := by
  have g : p.rootNote w = p'.rootNote w :=
    Finset.sum_congr rfl fun i hi => by rw [e i ((T.mem_plays i).mp hi)]
  constructor <;> rintro ⟨h,p0,H⟩ <;> refine ⟨h,?_,H⟩
  · rw [a'.tone_sign h,←g,←a.tone_sign h 0]; exact p0
  · rw [a.tone_sign h,g,←a'.tone_sign h 0]; exact p0

end Standard

/-! ## Geometric placement -/

namespace Layout
variable {p} {s : Seat} (a : p.Layout s) (hw : T.String w)
include a

theorem active : s.Active i ↔ T.Play i := a.play _

include hw

theorem base_tone (he : s.ell ≠ 0) (ψ) :
    s.ell^2 * s.board.F w ψ = p.tone w ψ := by
  rw [p.tone_sum hw,Canopy.F,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases z : w i = 0
  · simp [z]
  change _ * (_ * ((_ + _) / 2 / _)) = _
  rw [a.f (hw.play z),a.f (hw.play z)]
  field_simp; ring

theorem bowlH_f (he : s.ell ≠ 0) (z) : (s.bowlH (s.atZ z) w).f = p.fan z w := by
  funext ψ
  change s.ell^2 * (s.can (s.atZ z)).F w ψ = _
  rw [fan, hw.blend, Canopy.F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases zw : w i = 0
  · simp [zw]
  simp only [Menu.can,Seat.atZ,Vars.add_f,Pi.add_apply,a.f (hw.play zw),halfPair_k,note,ff]
  field_simp

omit a in
theorem avg {f : Clr → K} {x : K} (h : ∀ i, w i ≠ 0 → f i = x) :
    Canopy.avg w f = x := by
  obtain ⟨i,hi⟩ := hw.some
  have hp : 0 < ∑ i, |w i| :=
    Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨_,Finset.mem_univ i,abs_pos.mpr hi⟩
  rw [Canopy.avg,div_eq_iff hp.ne',mul_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases z : w k = 0
  · simp [z]
  rw [h k z]

theorem lineH (hi : w i ≠ 0) : s.lineH w = s.line i := by
  rw [Menu.lineH,Menu.line]
  congr 1
  · exact avg hw fun k hk => a.time (hw.play hk) (hw.play hi) (hw.same hk hi)
  · refine avg hw fun k hk => ?_
    rw [a.beta (hw.play hk),a.beta (hw.play hi)]
    change T.sign (T.line k) * T.R (T.line k).1 = _
    rw [hw.same hk hi]; rfl

theorem bowlH (he : s.ell ≠ 0) (hi : w i ≠ 0) (z) :
    s.bowlH (s.atZ z) w = ⟨s.τ i,s.β i,p.fan z w⟩ := by
  rw [←a.bowlH_f hw he]
  unfold Menu.bowlH; rw [a.lineH hw hi]; rfl

omit hw in
theorem cue (he : s.ell ≠ 0)
    (harm : Harm w) (hp : s.board.Positive w) (hq : s.board.Pure w) :
    p.Cue w := by
  obtain ⟨⟨short,i,hi,active,_⟩,pos⟩ := hp
  have play {k} (hk : w k ≠ 0) : T.Play k := by
    apply (a.play k).mp
    exact ne_of_eq_of_ne (hq _ _ hk hi) active
  have g : T.String w := {
    int := short.int
    box i := (short.lt i).le
    ne := by rintro rfl; exact hi rfl
    play := play
    same := fun h h' => (a.line (play h) (play h')).mp (hq _ _ h h') }
  exact ⟨g,a.base_tone g he 0 ▸ mul_pos (sq_pos_of_ne_zero he) pos,harm⟩

end Layout

theorem Accord.cue {p : Camp T} {s : Seat} {M : Meter} (a : p.Accord s M)
    {z : Vars} {r v q} (hz : (s.venue r v q).Shape z) (hw : z.harm w ≠ 0) :
    p.Cue w := by
  obtain ⟨h,_,p0,q0⟩ := hz.shot hw
  exact a.toLayout.cue a.sturdy.ell_pos.ne' h p0 q0

end Camp

/-! ## Joint liftability at varying labels -/

variable {P R : Type} [Reps P R]

private structure Bit (U : Set P) (p : P → Prop) : Prop where
  yes : DetectOn U p
  no : DetectOn U (fun x => ¬p x)

namespace Bit

variable {U : Set P} {p q : P → Prop}

private theorem congr (h : Bit U p) (e : ∀ x ∈ U, p x ↔ q x) : Bit U q :=
  ⟨h.yes.congr e,h.no.congr fun x hx => (e x hx).not⟩

private theorem const (p : Prop) : Bit U (fun _ => p) := ⟨.const _,.const _⟩

private theorem and_then (h : Bit U p) (g : Bit {x ∈ U | p x} q) :
    Bit U (fun x => p x ∧ q x) :=
  ⟨h.yes.and_then g.yes,(h.no.or (h.yes.and_then g.no)).congr (by intros; tauto)⟩

private theorem and (h : Bit U p) (g : Bit U q) : Bit U (fun x => p x ∧ q x) :=
  h.and_then ⟨g.yes.mono (fun _ h => h.1),g.no.mono (fun _ h => h.1)⟩

private theorem neg (h : Bit U p) : Bit U (fun x => ¬p x) :=
  ⟨h.no,h.yes.congr fun _ _ => not_not.symm⟩

private theorem imp (h : Bit U p) (g : Bit U q) : Bit U (fun x => p x → q x) :=
  (h.and g.neg).neg.congr fun _ _ => by simp

private theorem all {I : Type} [Finite I] {p : I → P → Prop}
    (h : ∀ i, Bit U (p i)) : Bit U (fun x => ∀ i, p i x) :=
  ⟨.forall_finite (fun i => (h i).yes),
    (DetectOn.exists_countable (fun i => (h i).no)).congr fun _ _ => not_forall.symm⟩

private theorem int_le {f : P → K} (l : LiftsOn f U) (i : ∀ x ∈ U, IntK (f x)) (k : K) :
    Bit U (fun x => f x ≤ k) := by
  refine ⟨(DetectOn.lt l (.const (k.floor + 1))).congr ?_,
    (DetectOn.lt (.const k) l).congr fun _ _ => not_le.symm⟩
  intro x hx
  rw [←(i x hx).le_floor_iff]
  exact ⟨fun h => not_lt.mp fun g => h.not_ge ((IntK.floor k).add_one_le (i x hx) g),
    fun h => h.trans_lt (lt_add_one _)⟩

private theorem int_eq {f : P → K} (l : LiftsOn f U) (i : ∀ x ∈ U, IntK (f x)) (k : K) :
    Bit U (fun x => f x = k) :=
  ((int_le l i k).and (int_le l.neg (fun x hx => (i x hx).neg) (-k))).congr fun _ _ =>
    by rw [neg_le_neg_iff,le_antisymm_iff]

variable {w : P → Word} (l : LiftsOn w U) (h : ∀ x ∈ U, IntWord (w x))
include l h

private theorem eq (v : Word) : Bit U (fun x => w x = v) :=
  (all (fun i => int_eq (l.apply i) (fun x hx => h x hx i) (v i))).congr fun _ _ =>
    funext_iff.symm

private theorem nz (i) : Bit U (fun x => w x i ≠ 0) :=
  (int_eq (l.apply i) (fun x hx => h x hx i) 0).neg

private theorem string (T : Troupe) : Bit U (fun x => T.String (w x)) := by
  have b := all (fun i => int_le (l.apply i).abs
    (fun x hx => Troupe.String.int_abs (h x hx i)) Loom.L)
  have g := all (fun i => (nz l h i).imp (.const (T.Play i)))
  have s := all (fun i => all (fun k => (nz l h i).imp
    ((nz l h k).imp (.const (T.line i = T.line k)))))
  exact (((eq l h 0).neg.and b).and (g.and s)).congr fun x hx =>
    ⟨fun ⟨⟨z,b⟩,g,s⟩ => ⟨h x hx,b,z,g _,s _ _⟩,
      fun ⟨_,b,z,g,s⟩ => ⟨⟨z,b⟩,fun _ => g,fun _ _ => s⟩⟩

private theorem cue {p : P → Camp T} (a : ∀ x ∈ U, (p x).Standard)
    (f : ∀ i, T.Play i → LiftsOn (fun x => (p x).f i 0) U) :
    Bit U (fun x => (p x).Cue (w x)) := by
  have H : Bit U (fun x => Harm (w x)) :=
    all (fun i => (eq l h (Stem.car i)).neg.congr fun _ _ => ne_comm)
  have t : LiftsOn (fun x => (p x).tone (w x) 0) U := by
    simp only [Camp.tone_eq]
    exact .sum fun i hi => (l.apply i).mul (f i ((T.mem_plays i).mp hi))
  have pos : Bit {x ∈ U | T.String (w x)} (fun x => 0 < (p x).tone (w x) 0) :=
    ⟨(DetectOn.lt (.const 0) t).mono (fun _ h => h.1),
      ((DetectOn.lt t (.const 0)).mono (fun _ h => h.1)).congr
        fun x hx => by rw [not_lt,le_iff_lt_or_eq,or_iff_left ((a x hx.1).tone_ne hx.2 0)]⟩
  exact (((string l h T).and_then pos).and H).congr fun _ _ =>
    ⟨fun ⟨⟨s,p0⟩,hh⟩ => ⟨s,p0,hh⟩,fun ⟨s,p0,hh⟩ => ⟨⟨s,p0⟩,hh⟩⟩

end Bit

/-- Liftable family of harmonic labels, with support fixed. -/
structure Motif (p : P → Camp T) (w : P → Word) : Prop where
  lifts : Lifts w
  cue (x) : (p x).Cue (w x)
  zero (x y : P) (i) : w x i = 0 ↔ w y i = 0

variable {p : P → Camp T} {w : P → Word}
namespace Motif
variable (m : Motif p w)
include m

theorem vox (x y) : T.vox (w x) = T.vox (w y) := by
  obtain ⟨_,hi⟩ := (m.cue x).some
  rw [(m.cue x).vox hi,(m.cue y).vox ((m.zero x y _).not.mp hi)]

theorem pw (v : Venue) (x y) : v.pw (w x) = v.pw (w y) := by
  simp [Venue.pw,m.zero x y]

theorem ew (v : Venue) (x y) : v.ew (w x) = v.ew (w y) := by
  simp [Venue.ew,m.zero x y]

theorem int (x) : IntWord (w x) := (m.cue x).int

theorem label (c) : Lifts (fun x => T.wordLabel (w x) c) := by
  refine .pi (fun k => ?_)
  unfold Troupe.wordLabel
  split
  · exact m.lifts.apply _
  · exact .const _

end Motif

theorem motif_const {u : Word} (h : ∀ x, (p x).Cue u) :
    Motif p (fun _ => u) :=
  ⟨.const _,h,fun _ _ _ => .rfl⟩

theorem lift_motif {U : Set P} {f : P → KC}
    (l : LiftsOn w U) (i : ∀ x ∈ U, IntWord (w x))
    (a : ∀ x ∈ U, (p x).Standard)
    (b : ∀ j, T.Play j → LiftsOn (fun x => (p x).f j 0) U)
    (zero : ∀ x ∈ U, ¬(p x).Cue (w x) → f x = 0)
    (hit : ∀ r : Test U, Motif (fun x => p (r.app x)) (fun x => w (r.app x)) →
      Lifts (fun x => f (r.app x))) :
    LiftsOn f U := by
  let c := Bit.cue l i a b
  refine .glue₂ c.yes c.no (fun _ _ => Classical.em _) ?_
    ((LiftsOn.const 0).congr fun x hx => (zero x hx.1 hx.2).symm)
  refine .glue (fun S : Finset Clr => fun x => ∀ j, (w x j = 0 ↔ j ∈ S)) ?_ ?_ ?_
  · intro S; apply DetectOn.forall_finite; intro j
    have h := Bit.int_eq (l.apply j) (fun x hx => i x hx j) 0
    by_cases g : j ∈ S
    · simp only [g,iff_true]; exact h.yes.mono (fun _ h => h.1)
    · simp only [g,iff_false]; exact h.no.mono (fun _ h => h.1)
  · intro x _
    exact ⟨Finset.univ.filter (fun j => w x j = 0),fun _ => by simp⟩
  intro _
  refine test_single fun r => ?_
  exact hit ⟨_,_,r.x,_,r.lifts, fun x => (r.maps x).1.1⟩
    ⟨l.comp r.lifts (fun x _ => (r.maps x).1.1),
      fun x => (r.maps x).1.2,fun x y j => ((r.maps x).2 j).trans ((r.maps y).2 j).symm⟩

/-- A motif on a spot, bounded tokens. -/
structure Riff (s : Spot P) (p : P → Camp T) (w : P → Word) : Prop extends Motif p w where
  note (i : Clr) : Token s 1 (fun x => w x i)

variable {s : Spot P}

theorem Motif.skid (m : Motif p w) (k : Skid P) : Riff k.spot p w :=
  ⟨m,fun i => skid_token k (m.lifts.apply i) (((m.cue _).size i).mono k.hb)⟩

theorem riff_const {u : Word} (h : ∀ x, (p x).Cue u) : Riff s p (fun _ => u) :=
  ⟨motif_const h, fun i => Gem.const (by rw [Cart.size_k]; kgrow [(h s.eye).size i,s.hb])⟩

theorem Riff.blend (m : Riff s p w) {f : P → Chorus} {B}
    (g : ∀ i, w s.eye i ≠ 0 → ∀ j, Gem s B (fun x => f x i j)) :
    Gem s B (fun x => T.blend (w x) (f x)) := by
  refine .sum fun i _ => ?_
  by_cases z : w s.eye i = 0
  · simp only [fun x => (m.zero _ x _).mp z,zero_mul]
    exact Gem.zero
  unfold halfPair
  exact ((m.note i).mul
    ((Gem.const (M := 1) (by rw [Cart.size_k]; kgrow [])).mul
      ((g i z 0).add (g i z 1)))).mono (by rw [one_mul,one_mul])

namespace Shade
variable (a : Shade s p)
include a

theorem depth_eq (m : Motif p w) (b) {t} (ht : t ∈ delta) :
    (p (s.see b t)).depth (w (s.see b t)) = (p s.eye).depth (w s.eye) := by
  simp only [Camp.depth,m.zero (s.see b t) s.eye]
  split
  · rfl
  · next e => exact a.mean_eq ((m.cue s.eye).play e) b t ht

theorem cue (u) (b) {t} (ht : t ∈ delta) :
    (p (s.see b t)).Cue u ↔ (p s.eye).Cue u :=
  (a.std _).cue_congr a.eye fun _ hi => a.mean_eq hi b t ht

theorem tone (m : Riff s p w) :
    Rich s ((p s.eye).depth (w s.eye)) (fun x => (p x).tone (w x)) where
  toGem := m.blend fun i h _ => (a.f_gem ((m.cue _).play h)).mono
    ((a.eye.depth_covers (m.cue _).toString h).mono s.hb)
  nz x _ := (a.std _).tone_ne (m.cue _).toString _
  cover b _ := by
    rw [←a.depth_eq m.toMotif b zero_mem_delta]
    exact ((a.std _).tone (m.cue _).toString _).2.mono s.hb

end Shade

namespace Camp
variable {θ : K → K} {e} {he : e ≲ₖ[thin] 1}

theorem screenTime_delta (d : Dial) : screenTime d ∈ delta := by
  unfold screenTime Dial.time
  split_ifs <;> first | assumption | exact zero_mem_delta

@[simp] theorem screenTime_left (t) :
    screenTime ((screen θ he).see false t) = 0 := rfl

@[simp] theorem screenTime_eye : screenTime (screen θ he).eye = 0 := rfl

theorem screenTime_right {t} (ht : t ∈ delta) :
    screenTime ((screen θ he).see true t) = t := ite_eq_left ht

theorem screen_cue {p : K → Camp T}
    (a : Shade (screen θ he) (fun d => p (screenTime d)))
    (u) {t} (ht : t ∈ delta) : (p t).Cue u ↔ (p 0).Cue u := by
  simpa only [screenTime_eye,screenTime_right ht] using a.cue u true ht

end Camp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Principal
