module

public import OAI.NumberTheory.Langlands.BlochKato.Fusion
public import OAI.NumberTheory.Langlands.BlochKato.AssemblyReplica
import OAI.NumberTheory.Langlands.EN.DispAlg

/-!
# Rig restoration

Endgame of SR §§20–22.

First restore rigs. Key trick via `diffSeat`: to restore a new one-sided component y
in place of zero, one can passively insert a copy and fuse as for tones. In
difference coordinates d=b−a the rig 0⊠y need not already be split (in these
coordinates). But (a,b)↦(d,b) still preserves this rig by y emitting zero;
the remaining gate b←b−d over the base d preserves it after warming that
base by capping, exactly what Slide needs.

Then the main assembly (`chorus`): use `chord_induction` adding one price
at a time, in the coordinates of a common tray (`Chord.grid`). Lowers
joint price via `fuse`: active insertion, reshape spare masking (`peel`), share
via difference grading, erase passively. Finally fee via `surcharge`.
-/

@[expose] public noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}
  {L : Type} {S : Stencil G L}
  {f : ι → Age G}

lemma rig_slide {X : Geo finiteKit} {y : State X Y.lab} (h : EmitsPos Y y) :
    Remote.Slide (push (diffSeat Y) (0 ⊗ₑ y)) 0 y := by
  let s := shear Y (.id _)
  refine ⟨s.symm, fun _ => rfl, ?_, ?_⟩
  · let n : Gate Y.lab Y.lab := ⟨Equiv.neg Y, trivial⟩
    have e : (diffSeat Y).trans s =
        ((Gate.swap _ _).trans (diffSeat Y)).trans (n.prod (.refl _)) := by
      apply Gate.ext
      rintro ⟨a, b⟩
      simp only [diffSeat, Gate.trans_apply, s, shear_apply, shear_symm_apply]
      change ((b : Y) - a, (a : Y) + ((b : Y) - a)) = (-((a : Y) - b), b)
      rw [neg_sub, add_comm, sub_add_cancel]
    have r := congrArg (fun g => push g ((0 : State X Y.lab) ⊗ₑ y)) e
    simp only [push_trans, push_swap, diffSeat_emits h.nonneg, push_prod, push_zero, push_refl] at r
    exact (congrArg (push s.symm) r.symm).trans (push_symm_push ..)
  · obtain ⟨l, u, c⟩ := h.capped
    filter_upwards [eventually_ge_atTop u] with T t
    exact (congrArg (push s.symm) (c.high.reg_mono t).symm).trans (push_symm_push ..)

namespace Engine.Flow

variable (k : E.Flow) (b : E.Insertion S)
  {t u : ι → Tone Y.lab} {x y q : E.remote.Refs Y.lab}
include k b

lemma share_sing (hf : Pitched B f)
    (ct : ∀ j, Tone.Chime Y (t j)) (cu : ∀ j, Tone.Chime Y (u j))
    (cover : ∀ j (a : Y), ∃ w, t j (0 : Y) w = 0 ∧ u j a w = 0)
    {w i} (s : E.remote.OneSide i w)
    (rig : ∀ l p, Remote.Slide (EN.push (diffSeat Y) (x l p ⊗ₑ y l p)) (w l p) (q l p)) :
    E.sing f (fun j => (t j).product (u j)) (E.remote.tens x y) ≤ E.sing f (t ⊔ u) q :=
  (k.share (hf.tray_good fun j => (ct j).good) ct cu cover rig).trans_eq
    (b.passive hf (t := t ⊔ u) (fun j => ((ct j).sup (cu j)).good) q s)

lemma rig_step (hf : Pitched B f) (ct : ∀ j, Tone.Chime Y (t j))
    {i} (s : E.remote.OneSide i y)
    (parts : ∀ l p,
      (x l p = q l p ∧ y l p = 0 ∧ Emits Y (q l p) 0) ∨
      (x l p = 0 ∧ y l p = q l p ∧ EmitsPos Y (q l p))) :
    E.sing f t x ≤ E.sing f t q := by
  have pos : 0 ≤ t := fun j a d => (ct j).positive a d
  rw [← b.passive hf (fun j => (ct j).good) x s]
  have w : E.remote.OneSide i (0 : E.remote.Refs Y.lab) := fun _ => rfl
  refine (k.share_sing b hf ct (u := 0) (fun _ => .zero)
    (fun j _ => ⟨_, (ct j).self _, rfl⟩) w (q := q) ?_).trans_eq (by rw [sup_eq_left.mpr pos])
  intro l p
  rcases parts l p with ⟨a, d, e⟩|⟨a, d, e⟩
  · rw [a, d, diffSeat_emits e]; exact Remote.slide_self ..
  · rw [a, d]; exact rig_slide e

lemma rig_sing (hf : Pitched B f) (ct : ∀ j, Tone.Chime Y (t j))
    (h : E.remote.Positive Y q) :
    E.sing f t 0 ≤ E.sing f t q := by
  have w i : E.remote.OneSide i (E.remote.slice i q) := by
    cases i <;> intro <;> rfl
  refine le_trans (b := E.sing f t (E.remote.slice false q))
    (k.rig_step b hf ct (w false) ?_) (k.rig_step b hf ct (w true) ?_)
  · rintro (_|_) p
    · exact .inr ⟨rfl, rfl, h false p⟩
    · refine .inl ⟨rfl, rfl, show Emits Y (0 : State _ _) 0 from ?_⟩
      simp [Emits, Emit]
  · rintro (_|_) p
    · exact .inl ⟨rfl, rfl, (h false p).nonneg⟩
    · exact .inr ⟨rfl, rfl, h true p⟩

lemma law : E.PayLaw where
  pay_zero := k.pay_zero
  push := k.push
  pad := k.pad
  axes := k.axes
  fresh := k.fresh
  kernel := k.kernel
  rig := by
    intro Y s q hs ps hr h
    obtain ⟨ι, _, d, t, c, rfl⟩ := hs.clear
    choose f nn sh e using c.relative hr
    have hf : Pitched B f := by
      refine ⟨nn, sh, ?_⟩
      intro i j a
      have eq : B.rel (f i ⊓ f j) = 0 :=
        (B.rel.map_inf' ..).trans (show B.rel _ ⊓ B.rel _ = _ by rw [← e, ← e]; exact c.sep a)
      simpa using congrArg B.age eq
    have ct := c.chime ps
    rw [funext e]
    exact k.rig_sing b hf ct h

end Engine.Flow
end OAI.NumberTheory.Langlands.BlochKato

/-!
## Chord assembly
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}
  {L : Type} {S : Stencil G L}
  {f : ι → Age G}

namespace Remote

variable {X : Geo finiteKit} (R : Remote B X)

def padRef (x : R.Refs A) (V : Lab finiteKit) := R.tens x (A' := V) 0

lemma one_slice (x : R.Refs A) (i) : R.OneSide i (R.slice i x) := by
  cases i <;> intro <;> rfl

variable {R}

lemma OneSide.pad {x : R.Refs A} {i} (h : R.OneSide i x) (V : Lab finiteKit) :
    R.OneSide i (R.padRef x V) := by
  intro p
  change x (!i) p ⊗ₑ 0 = _
  simp [h p]

lemma pad_emits {x y : R.Refs Y.lab} {i p}
    (h : Emits Y (x i p) (y i p)) (C : ALab finiteKit) :
    Emits (Y.prod C) (R.padRef x C.lab i p) (R.padRef y C.lab i p) :=
  Emit.prod h (show Emits C 0 0 by simp [Emits, Emit])

lemma Positive.share {x : R.Refs Y.lab} (h : R.Positive Y x) (o i p) :
    Emits Y (x i p) (R.slice o x i p) := by
  cases o <;> cases i
  · exact (h _ _).emits
  · exact (h _ _).nonneg
  · exact (h _ _).nonneg
  · exact (h _ _).emits

end Remote

namespace Engine.Flow

variable (k : E.Flow) (b : E.Insertion S)
include k b

lemma fuse (hf : Pitched B f) (coarse : ∀ j, S.Coarse (f j))
    {q} (h : E.remote.Positive Y q)
    {t : ι → Tone (Y.prod C).lab} (ct : ∀ j, Tone.Chime (Y.prod C) (t j))
    (r : ι → Y →+ Z) {ν : C →+ Z} (hn : Function.Surjective ν)
    {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) (o : Bool) :
    let x := E.remote.padRef q C.lab
    let w := E.remote.padRef (E.remote.slice o q) Z.lab
    let v j : Tone (Y.prod C).lab := Tone.single ((r j).coprod ν) (c j)
    let u j : Tone (Y.prod Z).lab := Tone.single ((r j).coprod (.id Z)) (c j)
    (∀ j (a : Y.prod C), ∃ w, t j (0 : Y.prod C) w = 0 ∧ v j a w = 0) →
      E.sing f t x + E.sing f u w ≤ E.sing f (t ⊔ v) x := by
  intro x w v u cover
  have cv (j) : Tone.Chime (Y.prod C) (v j) := .single _ (hc j)
  have cu (j) : Tone.Chime (Y.prod Z) (u j) := .single _ (hc j)
  have s := E.remote.one_slice q o
  have a := b.active (Z := Z.lab) hf coarse (fun j => (ct j).good) x s
    (fun j y => @Equiv.addLeft Z _ (r j y)) hc
  have l : E.sing f u w ≤ E.sing f (fun j => (t j).product (u j)) (E.remote.tens x w)
      - E.sing f t x := a.1
  have m := k.peel hn (hf.tray_good fun j => (ct j).good) ct cu cv
    (fun _ _ _ _ _ => rfl) x (E.remote.slice o q)
  refine (le_sub_iff_add_le'.mp l).trans (m.ge.trans ?_)
  exact k.share_sing b hf ct cv cover (s.pad C.lab)
    (fun i p => by
      erw [diffSeat_emits (Remote.pad_emits (h.share o i p) C)]
      exact Remote.slide_self ..)

lemma fuse_base (hf : Pitched B f) {q} (h : E.remote.Positive Y q) (C : ALab finiteKit) :
    0 ≤ E.sing f 0 (E.remote.padRef q C.lab) := by
  have ct (j) : Tone.Chime Y ((0 : ι → Tone Y.lab) j) := .zero
  have p := k.spacer (hf.tray_good fun j => (ct j).good) q C.lab
  rw [show (fun j : ι => ((0 : ι → Tone Y.lab) j).product (0 : Tone C.lab)) = 0 from
    funext fun _ => Tone.product_zero_zero] at p
  refine le_trans ?_ ((k.rig_sing b hf ct h).trans p.ge)
  rw [sing, Script.chart_blank]
  exact (k.pay_zero _).ge

open Stencil

lemma chorus [Fintype L] {Z : ι → ALab finiteKit}
    {p : (j : ι) → Pulse G L Y (Z j)} (hp : S.Chord p) (o : ι → Bool)
    {ν : (j : ι) → C →+ Z j} (hν : Function.Surjective (fun c j => ν j c))
    {q : E.remote.Refs Y.lab} (hq : E.remote.Positive Y q) :
    ∑ i, E.priceMask S (p i) (E.remote.slice (o i) q) ≤ E.pay
      ⟨S.chord B (fun i => (p i).maskWith (ν i)), E.remote.padRef q C.lab⟩ := by
  obtain ⟨κ, _, f, c, l, nn, sh, sep, coarse, hc, pack⟩ := hp.grid B
  have hf : Pitched B f := ⟨nn, sh, sep⟩
  let d j := B.rel (f j)
  let r i j := (p i).read (l j)
  let v {W : ALab finiteKit} i (e : W →+ Z i) j : Tone (Y.prod W).lab :=
    Tone.single ((r i j).coprod e) (c i j)
  have chart {W : ALab finiteKit} i (e : W →+ Z i) :
      S.ink B ((p i).maskWith e) = Script.chart d (v i e) := by
    refine (pack _ i).trans (congrArg _ ?_)
    funext j x y
    change c i j * Tone.single ((r i j).coprod e) 1 x y =
      Tone.single ((r i j).coprod e) (c i j) x y
    unfold Tone.single; split <;> simp
  let u i := v i (ν i)
  have blank : Script.Good d (0 : κ → Tone (Y.prod C).lab) :=
    hf.tray_good (fun _ => Tone.good_zero)
  have script : S.chord B (fun i => (p i).maskWith (ν i)) = Script.chart d (peak u) := by
    rw [chord_peak, map_peak _ blank.chart_join (Script.chart_blank ..)]
    exact congrArg peak (funext fun i => chart i (ν i))
  rw [script]
  refine chord_induction (pay := fun t => E.sing f t (E.remote.padRef q C.lab))
    (u := u) (fun i j => .single _ (hc i j))
    (fun i j => joint_mask (fun k => r k j) hν (fun k => c k j) i)
    (k.fuse_base b hf hq C) ?_
  intro t ct i cover
  have hn : Function.Surjective (ν i) := by
    classical
    intro z
    obtain ⟨a, h⟩ := hν (Pi.single i z)
    exact ⟨a, (congrFun h i).trans (by simp)⟩
  rw [priceMask, Pulse.mask, chart]
  exact k.fuse b hf coarse hq ct (r i) hn (hc i) (o i) cover

end Engine.Flow
end OAI.NumberTheory.Langlands.BlochKato

/-!
## One-sided fee
-/

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}
  {ι : Type} [Fintype ι]
  {A U V : Lab finiteKit}
  {Y Z C : ALab finiteKit}
  {d : ι → B.D} {E : Engine B}
  {L : Type} {S : Stencil G L}
  {f : ι → Age G}

lemma Pitched.clip_short {f g : Age G} (h : Surface.Short f)
    (hg : 0 ≤ g) (l : g ≤ f) : Surface.Short g := by
  obtain ⟨a, b, r, p⟩ := h
  exact ⟨a, b, r, p.of_le hg l⟩

namespace Stencil

lemma pitched (S : Stencil G L) (B : Surface G) {f : Age G} (h : 0 ≤ f)
    (s : Surface.Short f) :
    Pitched B (fun l => f.mask (S.clopen l)) where
  nonneg _ := f.mask_nonneg h _
  short _ := Pitched.clip_short s (f.mask_nonneg h _) (f.mask_le h _)
  sep := by
    intro a b n
    refine le_antisymm ?_ (le_inf (f.mask_nonneg h _) (f.mask_nonneg h _))
    intro z
    change min (f.mask (S.clopen a) z) (f.mask (S.clopen b) z) ≤ 0
    by_cases e : S.label z.2 = a
    · simp [Age.mask_apply, e, n]
    · simp [Age.mask_apply, e]

lemma sum_texture [Fintype L] (S : Stencil G L) (f : Age G) :
    ∑ l, f.mask (S.clopen l) = f := by
  ext z
  rw [Age.sum_apply, Finset.sum_eq_single (S.label z.2)]
  · simp [Age.mask_apply]
  · intro l _ n; simp [Age.mask_apply, n.symm]
  · simp

end Stencil

namespace Remote

variable {X : Geo finiteKit} (R : Remote B X)

lemma bill_pad (x : R.Refs A) (V : Lab finiteKit) (i) :
    R.bill i (R.padRef x V) = R.bill i x := by
  simp [bill, padRef, tens, lon_tens]

lemma bill_slice_eq (x : R.Refs A) (i) :
    R.bill i (R.slice i x) = R.bill i x := by simp [bill, slice]

lemma bill_slice_ne (x : R.Refs A) {i j} (ne : i ≠ j) :
    R.bill i (R.slice j x) = 0 := by simp [bill, slice, ne]

lemma padRef_zero (A V : Lab finiteKit) :
    R.padRef (0 : R.Refs A) V = 0 := by
  funext i p; simp [padRef, tens]

end Remote

lemma Engine.Flow.fee [Fintype L] (k : E.Flow) (b : E.Insertion S)
    {p : Pulse G L Y Z} (hp : S.Slot p.age)
    (i : Bool) {q : E.remote.Refs Y.lab} (hq : E.remote.Positive Y q) :
    E.priceMask S p (E.remote.slice i q) ≤
      E.priceMask S p 0 + Surface.moment p.age (!i) * E.remote.bill i q := by
  have hf := S.pitched B hp.nonneg hp.narrow
  let v := E.remote.padRef (E.remote.slice i q) Z.lab
  have em (j l) : Emits (Y.prod Z) (v j l) 0 := by
    have e : Emits Y (E.remote.slice i q j l) ((0 : E.remote.Refs Y.lab) j l) := by
      by_cases n : j = i
      · simpa [Remote.slice, n] using (hq j l).nonneg
      · simp [Remote.slice, n, Emits, Emit]
    have t := Remote.pad_emits e Z
    rw [Remote.padRef_zero] at t
    exact t
  have c := p.mask.tone_chime
  have good := fun j => (c j).good
  have l := k.surcharge (hf.tray_good good) c
    (fun j a b => by unfold Pulse.tone Tone.single; split <;> simp) em
    (b.passive hf good 0 ((E.remote.one_slice q i).pad Z.lab))
  rw [← map_sum, S.sum_texture, B.deg_rel, Finset.sum_eq_single i,
    show E.remote.bill i v = _ from
      (E.remote.bill_pad ..).trans (E.remote.bill_slice_eq q i)] at l
  · unfold priceMask
    rw [show E.remote.tens (0 : E.remote.Refs Y.lab) (A' := Z.lab) 0 = 0 from
      E.remote.padRef_zero ..]
    exact l
  · intro j _ ne
    rw [show E.remote.bill j v = 0 from
      (E.remote.bill_pad ..).trans (E.remote.bill_slice_ne q ne), mul_zero]
  · simp

end OAI.NumberTheory.Langlands.BlochKato
