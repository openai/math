module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Orient
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bridge
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ActBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Density
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic

/-!
# Wall exchange for horizontal rectangle kernel

Reduced category, positive duration. Step by a horizontal wall. If
it doesn't match a rectangle but some parallel wall does match,
prove a switch certificate: through any spectator, preimage by wall
equals joint preimage by markers.

We assume sufficient room below the target diagonal width for these
steps.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired.Switch
open Coh LitMult Sheet Sheet.Arr

variable (W : Coh) [W.Coords] {E : Curve} {a : Color} {s : Finset ℕ}
  {A : HMat ℕ} {p : Nat.Primes} {b : ℝ}
  {v : QRow ℕ} {r : ℚ}

local notation "d" => r • v.sq
local notation "f" => W.actAt E p b
local notation "wall(" j ")" => wall E a v j r

private lemma up (ray : v.HorizontalRay a s) (nr : 0 ≤ r)
    (room : (A - d).PD s) : A.PD s := by
  simpa using ray.add_pd room nr

structure Buffer (s t : Finset ℕ) (A : HMat ℕ) (v : QRow ℕ) (r : ℚ) : Prop where
  dp : A.DP s
  big : ∀ i ∈ t, (r : ℝ) < A.diagonal i
  room : (A - r • v.sq - r • v.sq - r • v.sq).PD s
  room_axis : ∀ i ∈ t, (A - r • HMat.diagId {i} - r • v.sq - r • v.sq).PD s

section Wall

variable [HWallsAPI] (good : E.Good p) (pos : 0 < b)
  (ray : v.HorizontalRay a s) (nr : 0 ≤ r)
  {j j' : (a.curve E).dyadic} (ne : j ≠ j')

include good pos ray nr ne

private lemma cover (room : (A - d - d).PD s) :
    (f (A-d) A wall(j)).im ⊔ (f (A-d) A wall(j')).im = ((W.place p).red b (W.horiz E A)).full := by
  have h := W.hwallsAt_det E a s good pos.le
  have nz := (h.nonzero room.width).mpr ⟨pos.ne', room.pd⟩
  have c := h.cover room.width (WallDom.step_mk j' ray nr)
    (WallDom.step_mk j ray nr) ⟨rfl, ne.symm⟩ nz
  have B := up ray nr room
  simp only [Wall.wt_rat, sub_add_cancel] at c
  rw [W.hwallsAt_d_mk _ _ _ _ _ _ _ _ B, sub_add_cancel,
    W.hwallsAt_d_mk _ _ _ _ _ _ _ _ B, sub_add_cancel,
    W.hwallsAt_X _ _ _ _ _ (up ray nr B)] at c
  exact c

private lemma cleans [WallDetTheory] (room : (A - d - d).PD s) :
    (f (A-d) A wall(j)).comap (f (A-d) A wall(j')).im =
      (f (A-d-d) (A-d) wall(j')).im := by
  have h := W.hwallsAt_det E a s good pos.le
  have B := up ray nr room
  have c := h.cleans (WallDom.horizontal_on a s)
    (WallDom.step_mk j ray nr) (WallDom.step_mk j' ray nr) (Or.inl ⟨rfl, ne⟩)
    (up ray nr B).width
  rw [WallRep.into, Wall.wt_rat,
    W.hwallsAt_d_mk _ _ _ _ _ _ _ _ B, sub_add_cancel,
    W.hwallsAt_im_mk _ _ _ _ _ _ B, W.hwallsAt_im_mk _ _ _ _ _ _ room] at c
  exact c

variable [HorizontalAPI] [Arithmetic]

private lemma filled_of_adm {m e : LitMult E} {D : HMat ℕ}
    (room : (A - D - d - d).PD s)
    (B : (A-d).PD s)
    (adm : Adm d m) (he : Adm D e) :
    Filled (f (A-d) A wall(j)) (f (A-d) A wall(j')) (f (A-d) A m)
      (f (A-D) A e).im := by
  have C := up ray nr room
  have c {x : LitMult E} (hx : Adm d x) :
      f (A-d) A x ⊚ f (A-D-d) (A-d) e =
        f (A-D) A e ⊚ f (A-D-d) (A-D) x :=
    W.actAt_central p pos.le C B (up ray nr C) (up ray nr B)
      (by abel) ((show D = A-d-(A-D-d) by abel) ▸ he) (by simpa)
  have hj (j : (a.curve E).dyadic) :=
    ray.adm ((a.curve E).dyadic_le_tors j.property) nr
  exact Filled.of_cover (W.src_actAt ..) (by wt) (cover W good pos ray nr ne room)
    (c (hj j)) (c (hj j')) (c adm)

variable [HJetAPI]

private lemma filled {m : LitMult E} {i : ℕ} {cd : ℚ}
    (ha : A.DP s) (hi : i ∈ s) (col : color i = a)
    (cap : (cd : ℝ) < A.diagonal i)
    (room : (A - cd • HMat.diagId {i} - d - d).PD s)
    (B : (A-d).PD s)
    (adm : Adm d m) (g : (a.curve E).dyadic) (x : ℝ) (hx : 0 ≤ x) (cx : x ≤ cd) :
    Filled (f (A-d) A wall(j)) (f (A-d) A wall(j')) (f (A-d) A m)
      (W.hdyAt E a p b A i g x) := by
  have fam := W.fam_hdyAt E good pos.le ha
    (Finset.singleton_subset_iff.mpr hi) (by simpa using col)
  have fan := fam.fan (Finset.mem_singleton_self i)
  have strict := ((W.place p).tor_red pos.le (W.horiz E A)).strict
  let D := {q : ℚ // x ≤ q ∧ q ≤ cd}
  refine Filled.of_generated (P := fun q : D => W.hdyAt E a p b A i g q.val)
    (fun q => fan.anti g q.property.1) ?_ ?_
  · intro L h
    apply fan.packet_le_of_rat (strict.isStrictOn bot_le) bot_le
    rintro _ _ ⟨q,rfl⟩ lt
    rcases le_total q cd with l|l
    · exact h ⟨q,lt.le,l⟩
    · exact (fan.anti g (Rat.cast_le.mpr l)).trans (h ⟨cd,cx,le_rfl⟩)
  · rintro ⟨q,l,u⟩
    have nq := Rat.cast_nonneg.mp (hx.trans l)
    rw [hdyAt, ← W.actAt_axis_im E good pos.le ha hi col g.property nq
      ((Rat.cast_le.mpr u).trans_lt cap)]
    apply filled_of_adm W good pos ray nr ne _ B adm
    · rw [← QMat.sq_unitRow]
      exact (QMat.HorizontalRay.unitRow hi col).adm
        ((a.curve E).dyadic_le_tors g.property) nq
    · have h := room.step hi (sub_nonneg.mpr u)
      rw [_root_.sub_smul, show ∀ (x y z t : HMat ℕ), x-y-t-t+(y-z) = x-z-t-t from
        fun _ _ _ _ => by abel] at h
      exact h

omit ray nr in
private lemma orient_of_cover [WallDetTheory]
    {t : Finset ℕ} {g : ℕ → (a.curve E).dyadic} {x : ℕ → ℝ} {m n : LitMult E}
    (buf : Buffer s t A v r)
    (mat : MatchedWall E a s t v j' r (fun i => g i) x)
    (hm : Adm d m) (hn : Adm d n)
    (cov : (f (A-d) A m).im ⊔ (f (A-d) A n).im = ((W.place p).red b (W.horiz E A)).full) :
    Orients ((W.place p).red b (W.horiz E (A-d))) ((W.place p).red b (W.horiz E A))
      (f (A-d) A wall(j)) (f (A-d) A m) (f (A-d) A n)
      (t.sup fun i => W.hdyAt E a p b A i (g i) (x i)) := by
  have ray := mat.ray.mono mat.sub
  have nr := mat.nonneg
  have C := up ray nr buf.room
  have B := up ray nr C
  have hj (j : (a.curve E).dyadic) :=
    ray.adm ((a.curve E).dyadic_le_tors j.property) nr
  have c {m n : LitMult E} (hm : Adm d m) (hn : Adm d n) :
      f (A-d) A m ⊚ f (A-d-d) (A-d) n =
        f (A-d) A n ⊚ f (A-d-d) (A-d) m := by
    apply W.actAt_central p pos.le C B B buf.dp.toPD (by abel) <;> simpa
  let K := fun i => W.hdyAt E a p b A i (g i) (x i)
  have fill {m : LitMult E} (hm : Adm d m) :
      Filled (f (A-d) A wall(j)) (f (A-d) A wall(j')) (f (A-d) A m) (t.sup K) :=
    Filled.of_generated (P := fun i : t => K i) (fun i => Finset.le_sup i.property)
      (fun _ h => Finset.sup_le fun i hi => h ⟨i,hi⟩) fun ⟨i,hi⟩ =>
        filled W good pos ray nr ne buf.dp (mat.sub hi) (mat.axes i hi) (buf.big i hi)
          (buf.room_axis i hi) B hm _ _ (mat.depths i hi)
          ((Finset.single_le_sum mat.depths hi).trans mat.total)
  refine Orients.of_filled (W.actAt_on ..) (W.actAt_on ..) (W.actAt_on ..)
    (cover W good pos ray nr ne C) (cover W good pos ray nr ne buf.room)
    cov (c (hj j) (hj j')) (c hm (hj j)) (c hn (hj j))
    (c hm (hj j')) (c hn (hj j')) (c hm hn)
    (cleans W good pos ray nr ne C).le ?_ (W.actAt_wall_matched E good pos.le buf.dp B mat)
    (fill hm) (fill hn)
  have fam := W.fam_hdyAt E good pos.le buf.dp mat.sub mat.axes
  exact Finset.sup_le fun _ hi => (fam.fan hi).le_hi ..

end Wall

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge] [MarkerAPI]

private lemma mark_cover {D : HMat ℕ} {u z : T.A}
    (room : (A-D-D).PD s) (on : D.On s) (step : D.Step) (pen : T.Pencil D u z) :
    ((W.place p).redArr b (W.mark T (A-D) A u)).im ⊔
      ((W.place p).redArr b (W.mark T (A-D) A z)).im =
      ((W.place p).red b (W.horiz T.E A)).full := by
  have pd := W.marker_pd T s
  have c := (pd.epi (pd.mem room) on step pen).im
  rwₒ [Pen.row, sub_add_cancel, sub_add_cancel, W.marker_map, im_copair, im_neg,
    tgt_copair, tgt_neg, W.tgt_mark, sup_comm] at c
  rwₒ [(W.place p).im_redArr _ (W.tgt_mark ..), (W.place p).im_redArr _ (W.tgt_mark ..),
    ← Arr.map_sup, c, map_full, ((W.place p).epi_reduce ..).im, Place.tgt_reduce]

private lemma eq_mark {D : HMat ℕ} {u : T.A}
    (pos : 0 ≤ b) (B : (A-D).PD s) (ha : A.PD s) (hu : u ∈ T.H D) :
    (W.place p).redArr b (W.mark T (A-D) A u) =
      W.actAt T.E p b (A-D) A (T.baseMult D u) := by
  have c := ((W.place p).specializes_arr pos (W.neutral_horiz T.E B).bundle
    (W.neutral_horiz T.E ha).bundle (W.mark_on T _ _ u)).shadow
  rw [← c, W.eta_mark T B ha (by simpa), sub_sub_cancel]; rfl

variable [Arithmetic] [Tower.BaseMultAPI] [HWallsAPI] [HJetAPI] [WallDetTheory]

theorem orients (good : T.E.Good p) (pos : 0 < b)
    {t : Finset ℕ} {g : ℕ → (a.curve T.E).dyadic} {x : ℕ → ℝ}
    {j j' : (a.curve T.E).dyadic} {u z : T.A}
    (buf : Buffer s t A v r)
    (mat : MatchedWall T.E a s t v j' r (fun i => g i) x)
    (ne : j ≠ j') (pen : T.Pencil d u z) :
    Orients ((W.place p).red b (W.horiz T.E (A-d))) ((W.place p).red b (W.horiz T.E A))
      (W.actAt T.E p b (A-d) A (wall T.E a v j r))
      ((W.place p).redArr b (W.mark T (A-d) A u))
      ((W.place p).redArr b (W.mark T (A-d) A z))
      (t.sup fun i => W.hdyAt T.E a p b A i (g i) (x i)) := by
  have ray := mat.ray.mono mat.sub
  have C := up ray mat.nonneg buf.room
  have B := up ray mat.nonneg C
  have wd := ray.width.rat_smul r
  have step := (HMat.Step.sq ray.integral.coeff).rat_smul mat.nonneg
  have cov := mark_cover W (p := p) (b := b) C wd.on step pen
  rw [eq_mark W pos.le B buf.dp.toPD pen.left, eq_mark W pos.le B buf.dp.toPD pen.right]
    at cov ⊢
  exact orient_of_cover W good pos ne buf mat
    (T.adm_baseMult wd.allowed pen.left) (T.adm_baseMult wd.allowed pen.right) cov

end OAI.NumberTheory.BSD.RADCOM.Paired.Switch
