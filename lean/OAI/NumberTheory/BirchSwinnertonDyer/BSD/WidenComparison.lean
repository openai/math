module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.LocalComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jets.Couple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealStage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Classified
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Training
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.JetBound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.Privacy.Limit

/-!
# Local comparison by widening

Take a sector with a fixed pole there and widen away from it.
This gives capture on a synthetic ladder (for regular jets).
For a sector specified by a place of a level, do the same on the
literal side. There, the generated global views are contained
in the literal Laurent jet by construction, and capture follows
by the increments argument and the global reference size law.

Thus global comparison on this widening gives comparison on the
Laurent objects.

Similarly we obtain classification of depth-modified jets pulled
to a wire in the concrete synthetic model, using the fact that the
global thickening flags are realized by privacy fields and this
persists under both intersection and increasing union.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Jets
open BSD.P2 BSD.SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {h : ℝ}

/-- Widening sequence at a nonempty sector. -/
structure Sweep (S : Sector) (h : ℝ) where
  p : ℕ → Pole
  at_p (n) : S.At (p n) h
  nonempty : S.U ≠ ⊥
  mono : Monotone p
  wide (w : ℝ) : ∃ n, w ≤ (p n).width

variable {S : Sector}

namespace Sweep

@[expose] def start {p : Pole} (a : S.At p h) (hne : S.U ≠ ⊥) : Sweep S h where
  p n := S.widen p (p.width + n)
  at_p n := a.widen _
  nonempty := hne
  mono := fun _ _ le => S.widen_mono p (by gcongr)
  wide w := by
    obtain ⟨n,hn⟩ := exists_nat_gt (w-p.width)
    exact ⟨n, by rw [S.widen_width]; linarith⟩

lemma le_start {p : Pole} (a : S.At p h) (hne : S.U ≠ ⊥) (n) :
    p ≤ (start a hne).p n := by
  have e : (start a hne).p 0 = p := by simp [start]
  exact e.ge.trans ((start a hne).mono (Nat.zero_le _))

end Sweep

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {K : ProCompletion C}

namespace Theatre
variable (T : Theatre K) (s : Sweep S h)

@[expose]
def ladder : Ladder (T.run S) h where
  wire n := T.W.obj (s.p n)
  emb n := T.eval S h (s.p n)
  mono n := T.mono_eval s.nonempty (s.at_p n).below
  wider := by
    intro i j le
    dsimp only
    rw [← T.incl_eval (s.mono le) (s.at_p j).below]
    exact imageSubobject_comp_le ..
  read n d := T.read S h d (s.p n)
  comm n d := T.eval_π (s.at_p n).below d
  dense d := by
    obtain ⟨n,le⟩ := s.wide (d⁺ * S.width)
    exact ⟨n,T.epi_read (s.at_p n) le⟩

lemma ladder_depth (n) :
    (T.ladder s).depth n = (fun t => T.W.cut (rebate (s.p n) S.pole_nonneg t)) :=
  funext fun t => T.kernel_read (s.at_p n) t

variable [Length.Complete C] {T} {j : JetIndex}

lemma Regular.captures (r : T.Regular j) :
    (T.ladder s).Captures (fun n => T.jet (s.p n) j) ((r.jet S).van h) where
  left := (r.jet S).left_van h
  anti _ := T.jet_anti _ _
  low := ⟨0, fun _ => T.jet_zero _ _⟩
  grows _ _ _ le := T.view_jet_mono (s.mono le) (s.at_p _).below ..
  le t := (r.iSup_view s.at_p s.mono.directed_le s.wide t).le
  cover le := ((r.jet S).van_anti h le.le).trans (r.iSup_view s.at_p s.mono.directed_le s.wide _).ge

/-- Thickening on individual wires of the sweep. -/
@[expose] def ladderThick (T : Theatre K) (s : Sweep S h) (j : JetIndex)
    (a d : ℝ) (n : ℕ) : ℝ → Subobject (T.W.obj (s.p n)) :=
  combine (fun t => T.jet (s.p n) j (a*t)) (fun t => (T.ladder s).depth n (d*t))

/-- Computing modified jets on an initial wire, via widening flags.
The global thickened cuts pull back to increasing sequences. -/
lemma Regular.pull_mod (r : T.Regular j) {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {p : Pole} (hp : S.Below p h) (le : ∀ n, p ≤ s.p n) :
    (∀ t, Monotone fun n =>
      (T.ladderThick s j a d n t).pull (T.W.incl (le n))) ∧
    ((T.run S).image d ((r.jet S).modJet h a d)).pull (T.read S h d p) =
      ⨅ t : Set.Iio (1:ℝ), ⨆ n, (T.ladderThick s j a d n t).pull (T.W.incl (le n)) := by
  let W := T.ladder s
  have c := (r.captures s).scale ha
  have c' := W.captures_depth.scale hd
  have b : W.Tailed (fun n t => W.depth n (d*t)) := fun _ => W.tailed_depth _
  have cap := c.conv c' b
  have sq (n) : K.i.map (T.W.incl (le n)) ≫ W.emb n = T.eval S h p :=
    T.incl_eval _ (s.at_p n).below
  have : Mono (T.eval S h p) := T.mono_eval s.nonempty hp
  exact ⟨fun t => W.pull_mono_of_grows _ sq (cap.grows t),
    W.pull_image_flag _ sq cap (c.conv_tailed c' b)
      ((r.jet S).tail_le_mod h a ha.le hd.le) (T.eval_π hp d)⟩

end Theatre

variable {F : Level} {z : Place F} {v : Place ℚ}
lemma Sector.down_eq (hz : z.below ℚ = v) {p : Pole}
    (hp : p.Valid F)
    (a : (Sector.ofPlace F z v).At p h) :
    p.down F z = h := by
  let x : PlaceOver v := ⟨F.above z, by simp [hz]⟩
  exact (ofPlace_at z v hp.2 x (F.res_above _)).symm.trans (a x (F.res_above _))

lemma Sector.valid_widen {p : Pole} (hp : p.Valid F) (S : Sector) (w) :
    (S.widen p w).Valid F :=
  hp.add (Pole.Valid.smul ⟨Pole.isPin_atBase _,Pole.atLevel_atBase ..⟩ _)

lemma Sector.valid_pole (hz : z.below ℚ = v) : (ofPlace F z v).pole.Valid F := by
  rw [ofPlace_pole hz]; exact Pole.Valid.place ..

namespace Program
open Count CountCat

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (A : Program ι) (u : Factorial)

lemma pull_jet {p q : Pole} (hp : p.Valid F) (hq : q.Valid F) (le : p ≤ q)
    (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) (t) :
    (A.jet u F q i b t).pull (roomIncl (A.coords u F) F p q) = A.jet u F p i b t := by
  have := A.arith i
  apply eq_of_in
  intro I x
  obtain ⟨y,hy,rfl⟩ := roomRead_surj hp x
  rw [in_pull, roomIncl_read hp hq le hy]
  exact ((A.canvas u F).in_jetScore hq hb (hy.mono le) _).trans
    ((A.canvas u F).in_jetScore hp hb hy _).symm

lemma size_jet {p : Pole} (hp : p.Valid F)
    (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) (t) :
    size (A.jet u F p i b t) =
      reference u A.P A.a p.width (.atom (.jet i b)) t :=
  A.size_eval u hp (.atom (.jet i b)) (by simpa [P2.Marker.AtLevel] using hb) t

@[expose] def jetView (z : Place F) (h : ℝ) (p : Pole) (i : ι) (b : (A.P i).Point) (t : ℝ) :
    Subobject ((A.run u F z).L h) :=
  ((A.jet u F p i b t).fmap _).push ((A.coords u F).eval F p z h)

lemma view_mono {p q : Pole} (hp : p.Valid F) (hq : q.Valid F) (le : p ≤ q)
    (a : q.down F z ≤ h)
    (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) (t) :
    A.jetView u z h p i b t ≤ A.jetView u z h q i b t := by
  rw [jetView, jetView, ← A.pull_jet u hp hq le i b hb,
    ← Coords.incl_eval _ hp hq le a,
    Subobject.push_comp, ← Subobject.fmap_push, Subobject.push_pull]
  exact Subobject.push_mono _ (Subobject.fmap_mono _ inf_le_right)

lemma size_view {p : Pole} (hp : p.Valid F) (a : p.down F z = h)
    (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) (t d) :
    size ((A.run u F z).image d (A.jetView u z h p i b t)) =
      reference u A.P A.a p.width (.atom (.jet i b)) t -
      reference u A.P A.a (p.width - d⁺ * F.mass z) (.atom (.jet i b)) t := by
  let q := p - d⁺ • (Cell.place F z).pole
  have hq : q.Valid F := hp.sub ((Pole.Valid.place ..).smul _)
  have le : q ≤ p := sub_le_self _ (smul_nonneg (posPart_nonneg d) (Cell.pole_nonneg _))
  rw [show p.width - d⁺ * F.mass z = q.width by simp [q],
    ← A.size_jet u hp i b hb, ← A.size_jet u hq i b hb]
  have : Mono (roomIncl (A.coords u F) F q p) := roomIncl_mono hq hp le
  rw [← size_push_of_mono (roomIncl (A.coords u F) F q p),
    ← A.pull_jet u hq hp le i b hb, Subobject.push_pull, jetView,
    Coords.eval_image _ hp a.le, size_push_eq_dirDist,
    kernel_evalSlot hp a.le (show _ = d⁺ by rw [a, sub_sub_cancel]),
    dirDist, inf_comm]
  rfl

variable (hz : z.below ℚ = v)
variable (s : Sweep (Sector.ofPlace F z v) h) (hp : ∀ n, (s.p n).Valid F)
include hz hp

lemma join_view (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) (t) :
    (⨆ n, A.jetView u z h (s.p n) i b t) =
      (A.localJet u F z i b hb).van h t := by
  have := A.arith
  have down (n) := Sector.down_eq hz (hp n) (s.at_p n)
  have le : (⨆ n, A.jetView u z h (s.p n) i b t) ≤ (A.localJet u F z i b hb).van h t :=
    iSup_le fun n => (A.canvas u F).eval_localJet A.P A.a z i b A.pos hb (hp n) (down n).le t
  refine (A.run u F z).eq_of_size le fun d => le_antisymm
    (size_mono ((A.run u F z).image_mono d le)) ?_
  rw [Run.Jet.size_van, Run.len_slot, run_weight]
  let q := max 0 (1 - max t 0 / (A.a i : ℝ))
  let f (x) := reference u A.P A.a x (.atom (.jet i b)) t
  let δ := d⁺ * F.mass z
  let D (x) := f x - f (x-δ)
  have mono : Monotone D := by
    let S := Sector.ofPlace F z v
    let p := S.widen (s.p 0)
    have vp (x) : (p x).Valid F := Sector.valid_widen (hp 0) _ x
    have ap (x) : (p x).down F z = h :=
      Sector.down_eq hz (vp x) ((s.at_p 0).widen x)
    have formula (x) : size ((A.run u F z).image d (A.jetView u z h (p x) i b t)) = D x := by
      rw [A.size_view u (vp x) (ap x) i b hb, S.widen_width]
    intro x y hxy
    rw [← formula, ← formula]
    exact size_mono ((A.run u F z).image_mono d (A.view_mono u (vp x) (vp y)
      (S.widen_mono _ hxy) (ap y).le i b hb t))
  have lub : IsLUB (Set.range D) (q*δ) := by
    obtain ⟨B,hB⟩ := reference_jet_bound u A.P A.pos i b
    refine increments (M := B) (mul_nonneg (posPart_nonneg d) (F.mass_pos z).le) mono ?_
    intro x hx; have := hB x t
    rwa [posPart_of_nonneg hx] at this
  apply lub.2
  rintro _ ⟨w,rfl⟩
  obtain ⟨n,hn⟩ := s.wide w
  exact (mono hn).trans ((A.size_view u (hp n) (down n) i b hb t d).ge.trans
    (size_mono ((A.run u F z).image_mono d (le_iSup (fun n => A.jetView u z h (s.p n) i b t) n))))

@[expose]
def ladder : Ladder (A.run u F z) h where
  wire n := A.obj u F (s.p n)
  emb n := (A.coords u F).eval F (s.p n) z h
  mono n := Coords.mono_eval _ (hp n) (Sector.down_eq hz (hp n) (s.at_p n)).le
  wider := by
    intro i j le
    dsimp only
    rw [← Coords.incl_eval _ (hp i) (hp j) (s.mono le) (Sector.down_eq hz (hp j) (s.at_p j)).le]
    exact imageSubobject_comp_le ..
  read n d := evalSlot (A.coords u F) F (s.p n) z h d
  comm n d := Coords.eval_π _ (hp n) (Sector.down_eq hz (hp n) (s.at_p n)).le d
  dense d := by
    obtain ⟨n,hn⟩ := s.wide (d⁺ * F.mass z)
    have := epi_evalSlot_at (c := A.coords u F) (hp n) (hn.trans (le_posPart _))
    rw [Sector.down_eq hz (hp n) (s.at_p n)] at this
    exact ⟨n,this⟩

lemma ladder_depth (n) :
    (A.ladder u hz s hp).depth n =
      (fun t => roomCut (A.coords u F) F (s.p n) (s.p n - t⁺ • (Sector.ofPlace F z v).pole)) := by
  funext t
  have down := Sector.down_eq hz (hp n) (s.at_p n)
  rw [Sector.ofPlace_pole hz]
  exact kernel_evalSlot (hp n) down.le (by rw [down, sub_sub_cancel])

lemma captures (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F) :
    (A.ladder u hz s hp).Captures (fun n => A.jet u F (s.p n) i b)
      ((A.localJet u F z i b hb).van h) where
  left := (A.localJet u F z i b hb).left_van h
  anti _ := Score.antitone _
  low := by
    have := A.arith i
    exact ⟨0, fun n => (A.canvas u F).jetScore_zero (hp n) hb⟩
  grows t n m le := A.view_mono u (hp n) (hp m) (s.mono le)
    (Sector.down_eq hz (hp m) (s.at_p m)).le i b hb t
  le t := (A.join_view u hz s hp i b hb t).le
  cover le := ((A.localJet u F z i b hb).van_anti h le.le).trans
    (A.join_view u hz s hp i b hb _).ge

end Program

namespace Theatre.Trained

variable [Length.Complete C] {T : Theatre K} {u : Factorial}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (g : T.Trained u) (A : Program ι) (hz : z.below ℚ = v)

section

variable (s : Sweep (Sector.ofPlace F z v) h) (hp : ∀ n, (s.p n).Valid F)

@[expose]
def couple : Couple (A.ladder u hz s hp) (T.ladder s) where
  scale := T.factor
  comp n := (g.global A (hp n) rfl).toCorrespondence
  size_eq n := (g.global A (hp n) rfl).size_eq
  depth n := by
    rw [Program.ladder_depth, Theatre.ladder_depth]
    have pos : 0 < (Sector.ofPlace F z v).pole := by
      rw [Sector.ofPlace_pole hz]; exact Cell.pole_pos _
    exact (g.global A (hp n) rfl).pin _ (Sector.valid_pole hz) pos

lemma couple_jet (i : ι) (b : (A.P i).Point) (hb : (A.P i).GoodPoint b F)
    (r : T.Regular (A.index i b)) :
    (g.couple A hz s hp).cuts.flags ((A.localJet u F z i b hb).van h)
      ((r.jet (Sector.ofPlace F z v)).van h) :=
  (g.couple A hz s hp).of_captures (A.captures u hz s hp i b hb) (r.captures s)
    (fun n => (g.global A (hp n) rfl).jet i b hb)

end

def localImpl : T.LocalComparison u A F z v :=
  let S := Sector.ofPlace F z v
  let s (h) := Sweep.start (S.at_pole h) (Sector.ofPlace_nonempty hz)
  have hp (h n) : ((s h).p n).Valid F :=
    Sector.valid_widen ((Sector.valid_pole hz).smul _) _ _
  let c (h) := g.couple A hz (s h) (hp h)
  { scale := T.factor
    scale_nonneg := T.factor_nonneg
    weight_eq := by
      rw [Theatre.run_weight, Sector.ofPlace_width hz, Program.run_weight, mul_comm]
    cuts h := (c h).cuts
    depth h := (c h).cuts_depth
    size_image {h _ _} hx := (c h).size_image hx
    scale_eq := rfl
    jet i b hb r :=
      ⟨rfl,fun h => g.couple_jet A hz (s h) (hp h) i b hb r⟩ }

end Theatre.Trained
end BSD.P3.Jets

namespace BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory BSD.SharedCat Probe Probe.Stone
open BSD.P3.Jets Box

lemma Classified.iSup {R : Realization} {D : R.Rect}
    {ι : Sort*} [Nonempty ι] {X : ι → R.BitCuts D}
    (h : ∀ i, R.Classified D (X i)) (d : Directed (· ≤ ·) (fun i => X i 2)) :
    R.Classified D (fun m _ => ⨆ i, X i m) := by
  have dir : Directed (· ≤ ·) (fun i => (h i).key) := by
    intro i j; obtain ⟨k,a,b⟩ := d i j
    exact ⟨k,((h i).spec.le_iff (h k).spec).mpr a,((h j).spec.le_iff (h k).spec).mpr b⟩
  refine ⟨⨆ i, (h i).key, le_iSup_of_le _ (h (Classical.arbitrary _)).low,
    iSup_le fun i => (h i).high, fun m _ => ?_⟩
  rw [Privacy.group_iSup dir, bitPut, map_iSup, Subobject.push_iSup]
  exact iSup_congr fun i => (h i).put m

variable (R : Realization) [R.World]
variable {S : Sector} {h : ℝ}

lemma classified_ladderThick (x : ℝ) (s : Sweep S h) (j : JetIndex)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (n t) :
    R.Classified (single x (s.p n))
      (fun m _ => (R.theatre x m).ladderThick s j a d n t) := by
  have pos : 0 < S.pole := by
    refine S.pole_nonneg.lt_of_ne fun e => ?_
    have := S.width_pos s.nonempty
    simp [Sector.width, ← e] at this
  apply (R.classified_thick .base x (s.p n) j pos ha hd t).congr
  intro m _
  rw [Theatre.ladderThick, Theatre.ladder_depth]
  rfl

lemma classified_mod_impl (x : ℝ) (j : JetIndex)
    (r : ∀ m [NeZero m], (R.theatre x m).Regular j)
    {a d : ℝ} {p : Pole}
    (ha : 0 < a) (hd : 0 < d) (hp : S.At p h) :
    R.Classified (single x p) (fun m _ =>
      (((R.theatre x m).run S).image d (((r m).jet S).modJet h a d)).pull
        ((R.theatre x m).read S h d p)) := by
  by_cases hn : S.U = ⊥
  · apply Classified.top.congr
    intro m _
    have e (X : Subobject (((R.theatre x m).run S).slot h d)) : X = ⊤ := by
      apply eq_of_le_of_size_le le_top
      rw [size_top, Run.len_slot, Theatre.run_weight, Sector.width, Sector.pole, hn, Pole.sector_bot]
      simpa using size_nonneg X
    exact ((congrArg (Subobject.pull ((R.theatre x m).read S h d p)) (e _)).trans
      (Subobject.pull_top _)).symm
  let s := Sweep.start hp hn
  have le (n) : p ≤ s.p n := Sweep.le_start hp hn n
  let X (t : Set.Iio (1:ℝ)) (n : ℕ) : R.BitCuts (single x p) := fun m _ =>
    ((R.theatre x m).ladderThick s j a d n t).pull ((R.theatre x m).W.incl (le n))
  have hx (t n) : R.Classified _ (X t n) :=
    (R.classified_ladderThick x s j ha hd n t).pull (update_le_update_iff.mpr (le n))
  have inc (t) : Monotone (fun n => X t n 2) := ((r 2).pull_mod s ha hd hp.below le).1 t
  exact (Classified.iInf (fun t => Classified.iSup (hx t) (inc t).directed_le)).congr
    (fun m _ => ((r m).pull_mod s ha hd hp.below le).2.symm)

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
