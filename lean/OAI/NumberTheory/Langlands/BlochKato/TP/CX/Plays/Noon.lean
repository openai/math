module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dawn
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.SampleDial
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Hull.Burst

/-!
# Burst and detection on a rectangle
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}


variable {p : Panel K} {X : Hull E I K} {x y : ℕ} {k a A : HP I K}
variable {D ι : Type} [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι]
variable {q : ℕ} [Fact q.Prime]
variable {l : LieQuotient K} {r : Rotor K q (D × ι)}
variable {dial : Dial X.F} {G : HS I K}
variable {g : Matrix (D × ι) (D × ι) (X.F.Op X.F {seam x y G} (mark x k))}
variable {d : HD I K}

namespace Plays

local notation "S" => insert (mark x a) (∅ : Set (HD I K))
local notation "L" => insert (mark x A) (∅ : Set (HD I K))
local notation "T" => seam x y G
local notation "fee" => mark x k
local notation "W" => Bed.w (p.bed I)

variable (h : Plays (X := X) p dial l r x y k G g)
    (bp : p.OK) (st : X.Stirring g) (hk : Laid I.all k)
    (tuned : X.spin.Tuned) (sx : Sticker p.P p.b X) (hd : Laid I.all d)

section
variable (north : North r a) (c : Chop I.oneBlock A a)
include h bp north c

local notation "tail" => (mark x A - mark x a)

private theorem burst_piece (z : Dawn p d y)
    (le : HP.width A ≤ W d x) :
    Surjective (Op.mpop (Rotor.gCount g) S (d-tail) 1) := by
  have sm := HP.width_mono c.smaller
  have nn : 0 ≤ HP.width a := by simpa using HP.width_mono c.nonneg
  obtain ⟨b,hb,w,bw⟩ := h.use.loom.ok.fresh _ _ c.nonneg (sub_nonneg.mpr le)
  change HP.width b = _ at bw
  let u := A - a + b
  have uw : HP.width u = W d x - HP.width a := by simp [u,bw]
  let e := d - mark x u
  have zz : Dawn p e y := z.sub h.ne.symm
    (by rw [uw]; exact sub_nonneg.mpr (sm.trans le))
    (by rw [uw]; exact sub_le_self _ nn)
  have cradle : Cradle p e x y a (-(W e y)) :=
    ⟨bp,h.ne,zz.rect,zz.high,zz.low,by simp [e,Bed.w_sub,uw],
      ⟨_,c,(z.low x).mono le le_rfl⟩, by simp, zz.cold, zz.enough⟩
  have free : X.F.Waive S (mark x b) := by
    simpa using (h.use.loom.covered x w).waive
  have eq : d-tail = e + mark x b := by simp only [e,u,map_add,map_sub]; abel
  have ed := (le_add_of_nonneg_right free.nonneg).trans eq.ge
  have mono : X.F.Monic S T := by simpa using h.mono north
  apply X.mpop_up _ mono ed (free.high ed eq.le _).2
  rw [show S = {mark x a} by simp]
  exact h.generate north cradle

private theorem loud_piece (z : Dawn p d x) (len : Enough (HP.width A)) :
    Injective (X.whistle (Rotor.dCount g) S d 0) := by
  have nn : 0 ≤ HP.width a := by simpa using HP.width_mono c.nonneg
  obtain ⟨b,hb,w,bw⟩ := h.use.loom.ok.fresh _ _ c.nonneg (add_nonneg z.cold nn)
  change HP.width b = _ at bw
  let e := d + mark x b
  have ew : W e x = HP.width a := by simp [e,Bed.w_add,bw]
  have high (i) : 0 ≤ W e i := by
    by_cases hi : x = i
    · subst i; rwa [ew]
    simpa [e,Bed.w_add,hi] using z.high i hi
  have low (i) : Enough (W e i) := by
    by_cases hi : x = i
    · subst i; rw [ew]; exact len.mono (HP.width_mono c.smaller) le_rfl
    simpa [e,Bed.w_add,hi] using z.low i
  have pocket := Pocket.from_chop bp c len (by simp [e,z.rect]) high low ew
  have free : X.F.Waive S (mark x b) := by
    simpa using (h.use.loom.covered x w).waive
  have de : d ≤ e := le_add_of_nonneg_right free.nonneg
  apply X.whistle_up _ (seam_nonneg h.sample.nonneg) de (free.high de le_rfl _).1
  rw [show S = {mark x a} by simp]
  exact h.detect north pocket ew (low y)

omit bp north in
private theorem crt : X.F.CRT (mark x a) tail := by
  rw [← map_sub]
  exact h.use.loom.covered x c.apart

include st hk tuned hd

omit north c bp st hk tuned hd in
private theorem laidT : Laid I.oneBlock.ν (T : HD I K) :=
  (Laid.seam (a := G) h.sample.flat x y).of_all _

omit north c bp st hk tuned hd in
private theorem safe (n : 0 ≤ A) : SafeCuts T (mark x A) :=
  .seam_mark h.ne h.sample.nonneg n h.sample.short

private theorem burst_mark (z : Dawn p d y) (le : HP.width A ≤ W d x) :
    X.Burst (Rotor.gCount g) L d 1 := by
  apply X.burst_chop _ _ tuned c (h.crt c) .empty (hd.of_all _) h.laidT
    ((hk.mark x).of_all _) _ _ (h.burst_piece bp north c z le)
  · exact fun _ _ _ => st _ _ _
  · simpa using h.mono north
  · simpa using h.use.monic (h.safe (c.nonneg.trans c.smaller))

private theorem loud_mark (z : Dawn p d x) (len : Enough (HP.width A)) :
    X.Loud (Rotor.dCount g) L d 0 := by
  apply X.loud_chop _ _ (seam_nonneg h.sample.nonneg) tuned c (h.crt c) .empty
    (hd.of_all _) h.laidT ((hk.mark x).of_all _) (h.loud_piece bp north c z len)
  exact fun _ _ _ => st _ _ _

end

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
private theorem foldW (hd : Laid I.all d) : Laid I.all (W d x) :=
  hd.image (fun z => Bed.w (p.P.bed p.b) z x) ((draw d).w p.P p.b x)

variable {π : I.Blocks} (long : LongBlocks π)

include h bp st hk tuned hd sx long

theorem loud (z : Dawn p d x) (ge : slack ≤ -(W d x))
    (gone : ∀ A : HP I K, 0 ≤ A → HP.width A = -(W d x) - slack →
      (X.F.slot {T} (d + mark x A + fee)).Van 0) :
    X.Loud (Rotor.dCount g) ∅ d 1 := by
  obtain ⟨A,a,w,_,north,c⟩ := exists_North h.clean h.lesser long (sub_nonneg.mpr ge)
    (((foldW hd).neg).sub slack_laid)
    (z.enough.mono (sub_le_self _ slack_nonneg) le_rfl)
  have n := c.nonneg.trans c.smaller
  have nw : 0 ≤ HP.width A := by simpa using HP.width_mono n
  have le := w.trans_le (sub_le_self _ slack_nonneg)
  have la : Laid I.all A := by simpa using c.laid
  have mon : X.F.Monic (insert T ∅) (mark x A) := by
    simpa using h.use.monic (h.safe n).symm
  refine X.loud_delta _ (X.F.monic_empty (mark_nonneg.mpr n)).pierce rfl mon rfl
    (z.lift bp h.use sx n w) ?_ (h.loud_mark bp st hk tuned (hd.add (la.mark x)) north c
      (z.add nw le) (z.enough.mono le le_rfl))
  rw [Set.insert_comm T (mark x A)]
  apply (mon.pierce.row (add_right_comm ..)).delta_inj rfl
  simpa using gone A n w

theorem burst (z : Dawn p d y) (ge : slack ≤ W d x)
    (gone : ∀ A : HP I K, 0 ≤ A → HP.width A = W d x - slack →
      (X.F.slot {T} (d - fee + T - mark x A)).Van 1) :
    X.Burst (Rotor.gCount g) ∅ d 1 := by
  obtain ⟨A,a,w,_,north,c⟩ := exists_North h.clean h.lesser long (sub_nonneg.mpr ge)
    ((foldW hd).sub slack_laid) ((z.low x).mono (sub_le_self _ slack_nonneg) le_rfl)
  have n := c.nonneg.trans c.smaller
  have le := w.trans_le (sub_le_self _ slack_nonneg)
  have s := h.safe n
  refine X.burst_cut _ (fun _ _ _ => st _ _ _) (X.F.monic_empty s.left) ?_ (Set.subset_insert ..)
    (z.mono bp h.use sx n h.ne.symm w) ?_ (h.burst_mark bp st hk tuned hd north c z le)
  · simpa using h.use.monic s
  · have p : X.F.Pierce (insert T ∅) (insert T (insert (mark x A) ∅)) (mark x A) :=
      ⟨by simpa using h.use.monic s.symm, Set.insert_comm ..⟩
    have v : (X.F.slot (insert T ∅) (d - fee + T - mark x A)).Van 1 := by
      simpa using gone A n w
    exact fun z => ((p.sub_row _).exact_res_delta
      (show (1:ℤ)-1+1=1 by norm_num) z).mp (v.elim ..)

end Plays
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
