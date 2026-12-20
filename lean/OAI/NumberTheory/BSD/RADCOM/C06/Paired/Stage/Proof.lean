module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Two
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory

import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Series
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Fee
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Functor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Quotient.Basic

/-!
# Neutral display of chamber readings

At each good shrinking stage:
* work with the tape pen over physical widths;
  over the event zone transport the generic slot event cut to tape;
* pull the tape and cut back by width expansion, to normalized high
  widths. This is an exact linear pen in neutral bundles with a
  generic flat cut, giving exactly the readings as normalized
  quotient ranks.

This system satisfies the clearance criterion by the cheap rectangle
approximations. Thus we obtain a *single* neutral display for the
limits across all high widths. Along with the series laws this is the
stage service for the paired test.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired.Stage
open SF HMat Cones Sheet Filter OAI.NumberTheory.HeckeWeil.AR

lemma high_split {p : Finset Pos} {A : HMat ℕ} (ha : A ∈ high p) :
    ∃ B C, Split p B C ∧ B+C ∈ high p ∧ A ≤ B+C := by
  obtain ⟨q, _, le⟩ := Pen.bound_diag ((high_domain p).width ha).on
  have high := (high_domain p).upper ha ((Width.diagId _).rat_smul q) le
  obtain ⟨B,C,f,e⟩ := (fit_of_high high ((Diagonal.diagId _).rat_smul q)).split
  exact ⟨B,C,f,e ▸ high,e ▸ le⟩

section
variable {T : Tower} {h : Color} {W : Coh} {P : GoodSet}
  [W.Coords] [W.RRegular P] {v : VMark T h W P} {K : ℝ}
  [T.Laws] [T.Levels] [T.Bridge]
  {k : Chamber} {p : Finset Pos} {A : HMat ℕ}
  {r : Nat.Primes}

section
variable (v k p r)

abbrev base :=
  v.vertex (zAxes p) (.tape k.B.mass)

abbrev tape :=
  (base v k p).over (zone v k p p)

abbrev shadow (A : HMat ℕ) :=
  (shine k r (family v p A)).comap (kernel v k p p A)

abbrev expanded :=
  (tape v k p).pull (marks p) (k.frame p) 0

abbrev finalTape :=
  (expanded v k p).over (high p)

def finalShadow (A : HMat ℕ) :=
  shadow v k p r (k.expand p A + 0)
end

omit [T.Laws] [T.Levels] in
lemma tape_obj (v : VMark T h W P) (k : Chamber) (p A) :
    (finalTape v k p).obj A = (family v p (k.expand p A)).T k.B.mass := by
  change (family v p (_+0)).T _ = _
  rw [add_zero]; rfl

variable [W.TorComplete] [VMark.PECTheory] [VMark.JointTheory]
  (S : Session v p K)
include S

lemma tape_sound (k : Chamber) :
    (tape v k p).Sound W.Neutral := by
  have h := pec S (Finset.Subset.refl p) k
  have f := (jointLaw S).vertex_pd (.tape k.B.mass)
  have good : (base v k p).Fine :=
    ⟨f.toEx, f.toLinear, h.sound.nonempty.mono h.subset⟩
  exact (good.sound (fun _ _ => W.neutral_tape ..)).over h.subset
    h.sound.domain h.sound.nonempty

variable [SlotTheory]

omit [VMark.JointTheory] in
lemma shadow_flat (g : k.Good) (hr : r ∈ P) :
    (tape v k p).gen.FlatCut (shadow v k p r) := by
  refine (pec S (Finset.Subset.refl p) k).flat.comap_iso (fun _ => id)
    ⟨⟨fun _ => shine_on (isRF ..).valid _ _, ?_⟩,
      fun _ => shine_iso g hr (isRF ..)⟩
  intro A C x _ _ _
  have raw := (W.rack P).isHom_raw_of_on ((v.joint (zAxes p)).map_on A C x)
  exact shine_nat (isRF ..).valid (isRF ..).valid raw k r

lemma forClear (g : k.Good) (hr : r ∈ P) :
    ForClear (marks p) (high p) (finalTape v k p) (finalShadow v k p r) := by
  have fits : Pen.FitsPull (marks p) (tape v k p).supp (k.frame p) := by
    change Pen.FitsPull _ (v.y ∪ zAxes p) _
    rw [S.y_eq, ← marks_eq]
    exact ⟨k.frame_allowed p, fun ha => k.expand_width ha⟩
  have sub : high p ⊆ (expanded v k p).dom := fun _ ha =>
    ⟨(high_domain p).width ha, by
      rw [add_zero]
      exact zone_mem S g (Finset.Subset.refl p) (high_subset_arena p ha)⟩
  have ne : (high p).Nonempty :=
    ⟨_, mem_high_diagId p (r := 101) (by norm_num)⟩
  refine ⟨?_, rfl, rfl, ?_⟩
  · exact ((tape_sound S k).pull fits (ne.mono sub)).over sub (high_domain p) ne
  · exact ((shadow_flat S g hr).pull (marks p) fits.allowed 0).over sub

omit [VMark.JointTheory] in
lemma shadow_read (g : k.Good) (hr : r ∈ P) (ha : A ∈ high p) :
    (W.r ((finalTape v k p).obj A) - len (finalShadow v k p r A)) / k.unit p =
      (k.readings v p).whole A := by
  have ar := high_subset_arena p ha
  have f := isRF v p (k.expand p A)
  have t := shine_on f.valid k r
  have e := Ob.codim_comap_epi (shine_iso g hr f).epi
    (U := kernel v k p p (k.expand p A)) (by
      rw [t.2]
      exact kernel_le S g (Finset.Subset.refl p) ar)
  rw [t.1, t.2] at e
  rw [tape_obj, finalShadow, add_zero]
  exact (congrArg (· / k.unit p) e).trans
    (measure_eq S g (Finset.Subset.refl p) ar).symm

variable [Coh.HorizontalAPI] [Pen.Steps]
  [Coh.HJetAPI] [JetLaw] [LoomTheory] [PacketRF.Pricing] [PairedThm.{0,1}]
  {k : ℕ → Chamber}

lemma clearing {L : Filter ℕ} (w : Chamber.Shrinks L k) (hr : r ∈ P) :
    Clearing L (fun i => (k i).unit p) (marks p) (high p)
      (fun i => finalTape v (k i) p) (fun i => finalShadow v (k i) p r) where
  pos := w.good.mono fun _ g => g.unit_pos p
  stage := w.good.mono fun _ g => forClear S g hr
  bound ha := by
    obtain ⟨B,C,f,high,le⟩ := high_split ha
    refine ⟨volume p (B+C), ?_⟩
    rw [eventually_map]
    filter_upwards [w.good] with i g
    rw [div_le_iff₀' (g.unit_pos p), ← tape_rank S g f, ← tape_obj]
    exact (forClear S g hr).sound.ex.gen.toSeparated.rank_mono
      (Pen.isLocal_loc _) ha high le
  cheap := by
    obtain ⟨B,C,f,high,_⟩ := high_split (mem_high_diagId p (r := 101) (by norm_num))
    refine ⟨_, high, ?_⟩
    simp_rw [tape_obj]
    apply (tape_clear S f w hr).congr
    filter_upwards [w.good] with i g
    rw [finalShadow, add_zero, shadow, kernel_split S g (Finset.Subset.refl p) f]

lemma displays [W.Dense] [W.Trimmed] [W.Monster] [W.Scaled] [ClearTheory]
    {U : Ultrafilter ℕ} [FreeUl U] (w : Chamber.Shrinks U k) :
    ∃ F : Pen T W.N, Displays (fun i => (k i).readings v p) U F := by
  obtain ⟨r,hr⟩ := P.infinite.nonempty
  obtain ⟨F,f,s,d,t⟩ := ClearTheory.shows (clearing S w hr)
  refine ⟨F, f.ex, f.linear, s, d, fun ha => (t _ ha).congr' ?_⟩
  filter_upwards [w.good] with i g
  exact shadow_read S g hr ha

end

public theorem proveTheory
    [VMark.JointTheory] [VMark.PECTheory] [VMark.TwoPair]
    [LoomTheory] [PairedThm.{0,1}] [Coh.HorizontalAPI] [Coh.HJetAPI] [JetLaw]
    [SlotTheory] [PacketRF.Pricing] [Pen.Steps] [ClearTheory] :
    StageTheory where
  stage S w := ⟨series S w, displays S w⟩

end OAI.NumberTheory.BSD.RADCOM.Paired.Stage
