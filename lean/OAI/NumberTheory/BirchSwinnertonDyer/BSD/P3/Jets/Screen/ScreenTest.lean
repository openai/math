module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.ConsoleGauss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealFactorial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealTrained
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Theatre.Trained.TrainedLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FitGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Arithmetic stamp cuts

Blending, compatibility, and measurement of intersection lengths.
-/

@[expose] public section
noncomputable section

/-!
## Size transfer for a finite set of elementary tests

The Laurent cut for a stamp is a blend of the jet flags and depth flag.
This recipe is compatible with partition along the places of a level.
Given finitely many stamps, we measure their intersection at any duration:
partition at sufficiently high level and apply local jet comparison on
each piece, reducing to the literal calculation.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open TopologicalSpace
open SharedCat P2 Marker Common.Hodge

open Jump Filter
namespace Screen

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (S : Screen R p) {D d : ℝ}

open Subobject
variable {ι α : Type}

lemma jet_induct {u : Ori} {a t D} {X : Subobject (S.V D)}
    (h : ∀ q, S.sect.At q S.h →
      (S.T.jet q (u.index a) t).push (S.read D q) ≤ X) :
    S.jet D u a t ≤ X := by
  have s := S.sect.at_pole S.h
  have E := (S.regular u a).iSup_read (fun w => s.widen w)
    (S.sect.widen_mono _).directed_le (fun w => ⟨w,by simp⟩) t (lapse p D)
  exact E.ge.trans (iSup_le fun w => h _ (s.widen w))

lemma project_read (D) {q U} (hq : S.sect.At q S.h) (h : U ≤ S.U) :
    S.read D q ≫ S.project D U = (S.sub U).read D q :=
  Pane.read_move S.T.binary (S.canMove D h) (hq.below.pane _)

lemma project_jet (D) {U} (h : U ≤ S.U) (u c t) :
    (S.jet D u c t).push (S.project D U) ≤ (S.sub U).jet D u c t := by
  refine push_le_iff_le_pull.mpr (S.jet_induct fun q hq => ?_)
  have hb : (S.sub U).sect.At q S.h := fun w hw => hq w (h hw)
  rw [← push_le_iff_le_pull, ← push_comp, S.project_read _ hq h]
  exact ((S.sub U).regular u c).read_jet hb.below ..

lemma size_jet (D u c t) :
    size (S.jet D u c t) =
      max 0 (1 - max t 0 / u.aperture) * len (S.V D) :=
  (S.regular u c).size_image_laurent ..


abbrev van (u : Ori) (c) := S.T.laurent S.sect S.h (u.index c)

def cut (a : ι → Ori) (s : Stamp p ι) :=
  blend (radius s.g) (fun i => S.van (s.ori a i) (s.c i)) (S.run.tail S.h)
    s.l (s.cost a)

/-- Assemble the elementary recipe on the slot itself.
Depth argument inside blend in global units. -/
def patch (D) (a : ι → Ori) (s : Stamp p ι) :=
  blend (radius s.g) (fun i => S.jet D (s.ori a i) (s.c i))
    (fun t => S.image D (S.run.tail S.h t)) s.l (s.cost a)

lemma van_top (u c) {t} (ht : t ≤ 0) : S.van u c t = ⊤ :=
  ((S.regular u c).jet _).van_top _ ht

theorem tail_cut_le {a : ι → Ori} {s : Stamp p ι} {d} (hd : s.cost a ≤ d) :
    S.run.tail S.h d ≤ S.cut a s :=
  (S.run.tail_anti _ hd).trans
    (Run.tail_blend (fun _ => S.van_top _ _) s.queue.pos _)

theorem image_cut {a : ι → Ori} {s : Stamp p ι} (hD : s.cost a ≤ lapse p D) :
    S.image D (S.cut a s) = S.patch D a s :=
  Run.image_blend (fun _ => S.van_top _ _) s.queue.pos hD

theorem image_iInf_cut (a : ι → Ori) (s : α → Stamp p ι)
    (hD : ∀ t, (s t).cost a ≤ lapse p D) :
    S.image D (⨅ t, S.cut a (s t)) = ⨅ t, S.patch D a (s t) :=
  (S.run.image_iInf_of_le _ (fun t => S.tail_cut_le (hD t))).trans
    (iInf_congr fun t => S.image_cut (hD t))

theorem lapse_onto (p : Nat.Primes) : Function.Surjective (lapse p) :=
  fun y => ⟨_, div_mul_cancel₀ y (log_pos p).ne'⟩

theorem taller [Finite α] (a : ι → Ori) (s : α → Stamp p ι) (d : ℝ) :
    ∃ D ≥ d, ∀ t, (s t).cost a ≤ lapse p D := by
  obtain ⟨r,hr⟩ := (Set.finite_range fun t => (s t).cost a).bddAbove
  obtain ⟨d',rfl⟩ := lapse_onto p r
  exact ⟨_, le_max_left d d', fun t => (hr ⟨t,rfl⟩).trans (lapse_mono p (le_max_right ..))⟩

section Partition

variable {F : Level} (hs : S.sect.pole.AtLevel F)
include hs

lemma impose_kernel (f : S.V D ⟶ S.V d)
    (g : ∀ z, (S.piece F z).V D ⟶ (S.piece F z).V d)
    (sq : ∀ z, f ≫ S.projectPiece d F z = S.projectPiece D F z ≫ g z) :
    impose (S.projectPiece D F) (fun z => kernelSubobject (g z)) =
      kernelSubobject f := by
  simpa only [(S.partition d hs).impose_bot, Subobject.pull_bot]
    using (pull_impose f g sq (fun _ => ⊥)).symm

lemma impose_jet (D u c t) :
    impose (S.projectPiece D F) (fun z => (S.piece F z).jet D u c t) =
      S.jet D u c t := by
  symm
  refine eq_of_le_of_size_eq (le_impose.mpr fun z =>
    S.project_jet D (S.sect.piece_sub hs z) u c t) ?_
  rw [(S.partition D hs).impose_size, S.size_jet, (S.partition D hs).full]
  simp only [size_jet, Finset.mul_sum]

lemma impose_tail (D d) :
    impose (S.projectPiece D F) (fun z => (S.piece F z).tail D d) =
      S.tail D d := by
  rcases le_total D d with h|h
  · simp only [tail_bot _ h, (S.partition D hs).impose_bot]
  · simp only [tail_eq _ h]
    exact S.impose_kernel hs _ _ (fun z =>
      (S.project_short h (S.sect.piece_sub hs z)).symm)

lemma impose_patch (D a) (s : Stamp p ι) :
    impose (S.projectPiece D F) (fun z => (S.piece F z).patch D a s) =
      S.patch D a s := by
  unfold patch
  refine impose_blend (S.partition D hs).survey _ _
    (fun i t => S.impose_jet hs _ _ _ _) ?_ _ _
  intro t
  obtain ⟨d,rfl⟩ := lapse_onto p t
  exact S.impose_tail hs D d

omit hs in
lemma short_image (h : d ≤ D) (X) :
    (S.image D X).push (S.short h) = S.image d X :=
  S.run.image_short _ _

lemma impose_image [Finite α] (d a) (s : α → Stamp p ι) :
    impose (S.projectPiece d F)
      (fun z => (S.piece F z).image d (⨅ t, (S.piece F z).cut a (s t))) =
      S.image d (⨅ t, S.cut a (s t)) := by
  obtain ⟨D,h,hD⟩ := taller a s d
  simp_rw [← short_image _ h, image_iInf_cut _ a s hD]
  rw [← (S.partition D hs).push_impose (S.partition d hs) (S.short h) _
    (fun z => (S.project_short h (S.sect.piece_sub hs z)).symm), impose_iInf]
  simp only [impose_patch S hs]

lemma sum_wt :
    ∑ z, (S.piece F z).wt = S.wt := by
  simpa only [len_V, posPart_eq_self.mpr zero_le_one, one_mul] using (S.partition 1 hs).full.symm

end Partition

section Place

def Near (s : Stamp p ι) :=
  ∀ i (w : PhasePlace p), w ∈ S.U → (s.g.disc i).Near (w.read (s.c i))

private lemma integral {d : Disc p} {c} (h : d.Near c) : ‖c‖ ≤ 1 := by
  have hi : ↑(0:ℝ) ≤ valp p d.c := (valp_nonneg p).mpr d.integral
  rw [← valp_nonneg p, ← sub_add_cancel c d.c]
  exact (le_min ((WithTop.coe_le_coe.mpr d.nn).trans h.le) hi).trans ((valp p).map_add ..)

def Spells (a : ι → Ori) (s : Stamp p ι) (F : Level) : Prop :=
  ∀ i, s.c i ∈ F.toIntermediateField ∧
    Pencil.line.GoodPoint ((s.ori a i).point (s.c i)) F ∧
    Pencil.line.GoodPoint ((s.ori a i).flip.point 0) F

lemma spells [Finite ι] (a : ι → Ori) (s : Stamp p ι) :
    ∀ᶠ F in atTop, Spells a s F :=
  letI := ((Pencil.fit_iff _).mp Pencil.line_fit).radical.isArith
  eventually_all.mpr fun _ => (Level.eventually_mem _).and
    ((Pencil.line.eventually_goodPoint _).and (Pencil.line.eventually_goodPoint _))

variable {F : Level}

lemma read_place (w : PhasePlace p) (z : Place F) (hw : w.val.res F = z) :
    ∃ e : z.Completion →+* Cp p,
      (∀ x, ‖e x‖ = ‖x‖) ∧ ∀ x ∈ F.toIntermediateField,
        e (Count.localize F z x) = w.read x := by
  let j := w.read.comp (algebraMap F Qbar)
  have h x : ‖j x‖ = z.abs x := by
    simp [j, ← hw]
    exact w.val.abs_coe x
  refine ⟨z.extend j h, z.norm_extend j h, fun x hx => ?_⟩
  erw [Count.localize_coe F z ⟨x,hx⟩, z.extend_algebraMap]; rfl

lemma size_piece [Fintype ι] [Finite α] {a : ι → Ori} (ha : Independent a)
    (d) (s : α → Stamp p ι) (hn : ∀ t, S.Near (s t))
    (hs : ∀ t, Spells a (s t) F)
    (z : S.sect.places F) :
    size ((S.piece F z).image d (⨅ t, (S.piece F z).cut a (s t))) =
      limitMass (scales R.factorial) a d (gaussLat fun t => (s t).g) * (S.piece F z).wt := by
  classical
  obtain ⟨_|_, hz⟩ := z
  case infinite => exact False.elim (by cases S.sect.places_below hz)
  rename_i v
  let P := S.piece F ⟨_,hz⟩
  let C : Console ι := ⟨a,ha,R.factorial,F,v⟩
  obtain ⟨w,hU,hw⟩ := id hz
  change PhasePlace p at w
  obtain ⟨e,he,hw'⟩ := read_place w _ hw
  have ee t i : e (C.loc (s t).c i) = w.read ((s t).c i) :=
    hw' _ (hs t i).1
  have hf (t) : C.Fits (s t) := ⟨fun i => (hs t i).1, fun i => (hs t i).2.1,
    fun i => (hs t i).2.2, fun i => by
      erw [← he, ee]
      exact integral (hn t i w hU)⟩
  let W := (R.trained S.x S.m).local C.prog (S.sect.places_below hz)
  have pair (t) : (W.cuts S.h).pair (C.cut S.h (s t) (hf t)) (P.cut a (s t)) := by
    unfold Console.cut cut
    refine (W.cuts S.h).level ((W.cuts S.h).blend_flags ?_ (W.depth _) (s t).queue.pos) _
    intro i
    exact (W.jet _ _ ((hf t).good i)
      (P.regular ((s t).ori a i) _)).flags S.h
  have wt : P.wt = W.scale * (Real.log p.val * C.run.weight) := by
    rw [Screen.wt, show P.run.weight = W.scale * C.run.weight from W.weight_eq]
    ring
  refine (W.size_image ((W.cuts S.h).iInf pair) (lapse p d)).trans ?_
  have hc := C.size_cut e he s hf (fun t i => ee t i ▸ hn t i w hU) S.h d
  refine (congrArg (W.scale * ·) hc).trans ?_
  rw [mul_left_comm, ← wt]

end Place

/-- Size transfer. -/
theorem size_cut [Fintype ι] [Finite α] {a : ι → Ori} (ha : Independent a)
    (d) (s : α → Stamp p ι) (hn : ∀ t, S.Near (s t)) :
    size (S.image d (⨅ t, S.cut a (s t))) =
      limitMass (scales R.factorial) a d (gaussLat fun t => (s t).g) * S.wt := by
  obtain ⟨F, hs, hf⟩ := (S.sect.pole.eventually_atLevel.and
    (eventually_all.mpr fun t => spells a (s t))).exists
  rw [← S.impose_image hs, (S.partition d hs).impose_size]
  simp only [S.size_piece ha d s hn hf, ← Finset.mul_sum, S.sum_wt hs]

/-! ## Compatibility -/

variable {T : Screen R p}

structure Along (f : ∀ D, S.V D ⟶ T.V D) : Prop where
  short {d D : ℝ} (h : d ≤ D) : S.short h ≫ f d = f D ≫ T.short h
  jet (D u c t) : (S.jet D u c t).push (f D) ≤ T.jet D u c t

theorem along_project {U} (h : U ≤ S.U) : S.Along (fun D => S.project D U) where
  short h' := (S.project_short h' h).symm
  jet D := S.project_jet D h

namespace Along

variable {S} {f : ∀ D, S.V D ⟶ T.V D} (H : S.Along f)
include H

lemma tail (D d) : (S.tail D d).push (f D) ≤ T.tail D d := by
  rcases le_total D d with h|h
  · rw [S.tail_bot h, push_bot]
    exact bot_le
  rw [S.tail_eq h, T.tail_eq h, push_le_iff_le_pull, ← kernel_comp,
    ← H.short, kernel_comp]
  exact kernel_le_pull _ _

lemma cut (a : ι → Ori) (s : Stamp p ι) (d) :
    (S.image d (S.cut a s)).push (f d) ≤ T.image d (T.cut a s) := by
  obtain ⟨D,h,g⟩ := taller a (fun _ : Unit => s) d
  rw [← S.short_image h, ← T.short_image h, ← push_comp, H.short, push_comp,
    S.image_cut (g ()), T.image_cut (g ())]
  refine push_mono _ (push_blend _ _ _ (fun _ _ => H.jet ..) ?_ _ _)
  intro t
  obtain ⟨d,rfl⟩ := lapse_onto p t
  exact H.tail ..

end Along
end Screen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets
