module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig.Tapes

/-!
# Scheduling a row family: making an entire join

On a target face of size s (in block of size n):
* translations range over [L+sR,U+(2n−s)R] to give room on both sides
  (optional left extension for singleton target rows);
* collar is seed + (n−s)gap where gap pays for the root change;
* all grids use one rim width.

We also give simple inequalities to compare joins.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig

open SharedCat Real Filter

variable {ι G : Type} [Group G]
variable {p : Aster ι G → Prop} {ℓ : ℝ} {bw : ι → ℝ} {A B B' : Sample p}


open Pattern (spill)

/-- A schedule for a whole join. -/
structure Plan (T : Sail A) (B : Sample p) where
  R : ℝ
  H : ℝ
  Rp : 0 ≤ R
  Hp : 0 ≤ H
  bound : B.test.val.Bounded R H
  L : ℝ
  U : ℝ
  le : L ≤ U
  extra : ℝ
  extra_nonneg : 0 ≤ extra
  rim : ℝ
  rim_pos : 0 < rim
  gap : ℝ
  margin : 3 * rim ≤ gap
  pay : spill T R H L ≤ gap
  seed : ℝ
  seed_least : rim ≤ seed
  cap : seed + B.block.card * gap ≤ T.room

lemma spill_anti (T : Sail A) (R : ℝ) {H : ℝ} (h : 0 ≤ H) :
    Antitone (spill T R H) :=
  fun _ _ l => mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sub_le_sub le_rfl l)) h

def Seat.row [LinearOrder ι] (A B : Sample p) (a : FaceIx B.block) : Seat A where
  star := B.stars.obj a
  J := A.block \ a.val
  sub := Finset.sdiff_subset
  dj := Finset.disjoint_left.mpr fun _ hi hs =>
    (Finset.mem_sdiff.mp hs).2 ((B.test.val.face a).le hi)

namespace Plan

section

variable {T : Sail A} (f : Plan T B)

lemma gap_nonneg : 0 ≤ f.gap := by linarith only [f.rim_pos,f.margin]

def ceiling := f.seed + B.block.card * f.gap
def endLo := f.L + B.block.card * f.R
def endHi := f.U + 2*B.block.card * f.R

lemma seed_le : f.seed ≤ f.ceiling :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) f.gap_nonneg)

section Row

variable (a : FaceIx B.block)

-- Pad on left at a singleton
def pad := if a.val.card = 1 then f.extra else 0

lemma pad_nonneg : 0 ≤ f.pad a := by unfold pad; split; exact f.extra_nonneg; exact le_rfl

omit [Group G] in
private lemma weight_le {J : Finset ι} (a : FaceIx J) {x : ℝ} (p : 0 ≤ x) :
    a.val.card * x ≤ J.card * x :=
  mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card a.property.1)) p

def grid : Grid where
  lo := f.L + a.val.card * f.R - f.pad a
  hi := f.endHi - a.val.card * f.R
  le := by unfold endHi; linarith only [f.le, weight_le a f.Rp, f.pad_nonneg a]
  rim := f.rim
  pos := f.rim_pos

lemma lo_le : (f.grid a).lo ≤ f.endLo :=
  (sub_le_self _ (f.pad_nonneg a)).trans (add_le_add le_rfl (weight_le a f.Rp))

lemma le_lo (p : f.pad a = 0) : f.L ≤ (f.grid a).lo := by
  simp only [grid,p,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) f.Rp)

lemma hi_le : (f.grid a).hi ≤ f.endHi :=
  sub_le_self _ (mul_nonneg (by positivity) f.Rp)

lemma le_hi : f.U ≤ (f.grid a).hi := by
  simp only [grid,endHi]
  have p : 0 ≤ B.block.card * f.R := mul_nonneg (by positivity) f.Rp
  linarith only [weight_le a f.Rp,p]

def collar := f.ceiling - a.val.card * f.gap

lemma collar_le : f.collar a ≤ f.ceiling :=
  sub_le_self _ (mul_nonneg (by positivity) f.gap_nonneg)

lemma seed_le_collar : f.seed ≤ f.collar a :=
  le_sub_iff_add_le.mpr (add_le_add le_rfl (weight_le a f.gap_nonneg))

def row : Pattern T where
  grid := f.grid a
  collar := f.collar a
  rim_le := f.seed_least.trans (f.seed_le_collar a)
  room := (f.collar_le a).trans f.cap

end Row

lemma reaches {a b : FaceIx B.block} (lt : a < b) :
    (f.row a).Reaches (f.row b) f.R f.H := by
  have ac := Finset.card_pos.mpr a.property.2
  have bc : a.val.card < b.val.card := Finset.card_lt_card lt
  have w (x : ℝ) (p : 0 ≤ x) : a.val.card * x + x ≤ b.val.card * x := by
    have l : (a.val.card : ℝ) + 1 ≤ b.val.card := by exact_mod_cast bc
    linarith only [mul_le_mul_of_nonneg_right l p]
  have pad : f.pad b = 0 := _root_.ite_eq_right (by omega)
  have sep : f.gap ≤ f.collar a - f.collar b := by
    unfold collar
    linarith only [w _ f.gap_nonneg]
  constructor
  · simp only [row,grid,pad]
    linarith only [w _ f.Rp,f.pad_nonneg a]
  · simp only [row,grid]
    linarith only [w _ f.Rp]
  · simp only [row,grid]
    linarith only [sep,f.margin]
  · exact (spill_anti _ _ f.Hp (f.le_lo _ pad)).trans (f.pay.trans sep)

variable [LinearOrder ι] [T.Law]

def tape (a : FaceIx B.block) : Tape (B.stars.obj a) (A.block \ a.val) :=
  (f.row a).tape (.row A B a)

def art (x : Mix A.block B.block) : Thread p :=
  if h : x.tgt.Nonempty then
    (f.tape ⟨x.tgt,x.tgt_sub,h⟩).thread ⟨x.src,fun _ hi =>
      Finset.mem_sdiff.mpr ⟨x.src_sub hi,Finset.disjoint_left.mp x.disjoint hi⟩⟩
  else
    Thread.const 0 (A.stars.obj ⟨x.src,x.src_sub,by
      simpa [Finset.not_nonempty_iff_eq_empty.mp h] using x.nonempty⟩)

lemma art_source (s) : f.art (Mix.source _ _ s) = Thread.const 0 (A.stars.obj s) :=
  _root_.dite_eq_right Finset.not_nonempty_empty

lemma art_row (a s) : f.art (Mix.row _ a s) = (f.tape a).thread s :=
  _root_.dite_eq_left a.property.2

lemma guides {x y} (l : x ≤ y) : Thread.Guides f.rim (f.art x) (f.art y) := by
  induction y using Join.casesMix with
  | source t =>
    obtain ⟨s,rfl⟩ := Mix.lower_source l ⟨t,rfl⟩
    rw [art_source,art_source]
    exact .of_direct fun _ => ⟨0,A.test.val.mono (show s ≤ t from l.1)⟩
  | row b t =>
    induction x using Join.casesMix with
    | source d =>
      rw [art_source,art_row]
      exact .of_direct fun k =>
        ⟨0,(f.row b).source (.row A B b) d t k l.1⟩
    | row a s =>
      rw [art_row,art_row]
      rcases (show a ≤ b from l.2).eq_or_lt with rfl|h
      · exact .of_direct fun k => ⟨k,CategoryTheory.leOfHom
          (((f.tape a).rail.piece k).map (CategoryTheory.homOfLE (show s ≤ t from l.1)))⟩
      · exact (f.reaches h).guides
          (a:=.row A B a) (a':=.row A B b) (s:=s) (s':=t)
          (B.test.val.mono h.le) l.1 f.Rp (fun _ => f.bound b)

def join : Join A B where
  tape := f.tape
  art := f.art
  art_source := f.art_source
  art_row := f.art_row
  mono _ _ l := (f.guides l).le f.rim_pos

omit [LinearOrder ι] [T.Law] in
lemma unpad (e : f.extra = 0) (a) : f.pad a = 0 := by simp [pad,e]

lemma forward (e : f.extra = 0) {d} (ld : d ≤ -T.bound + f.L) :
    f.join.Forward d := by
  intro x y l hx hy
  obtain ⟨s,rfl⟩ := Mix.mem_range_source.mpr hx
  induction y using Join.casesMix with
  | source _ => exact (hy rfl).elim
  | row a t =>
    rw [Join.art_source, Join.art_row]
    exact fun z hz => (ld.trans (add_le_add le_rfl (f.le_lo a (f.unpad e a)))).trans
      ((f.row a).source_delay (.row A B a) s t l.1 z hz)

/-- Coarse criterion for restriction (we may expand the ranges arbitrarily). -/
lemma arrow (g : Plan T B') (h : B.Arrow B') (e : g.extra = 0)
    (l : f.endLo ≤ g.L - g.R)
    (u : g.endHi + g.R ≤ f.U)
    (sep : g.ceiling + g.rim + 2*f.rim ≤ f.seed)
    (pay : spill T g.R g.H g.L ≤ f.seed - g.ceiling) :
    f.join.Arrow g.join := by
  refine ⟨Sample.arrow le_rfl,h,fun x => ?_⟩
  induction x using Join.casesMix with
  | source s =>
    change f.art (Mix.source _ _ s) ≤ g.art (Mix.source _ _ s)
    rw [art_source,art_source]
  | row b s =>
    let a := liftFace h.sub b
    have reach : (f.row a).Reaches (g.row b) g.R g.H := by
      have low := g.le_lo b (g.unpad e b)
      constructor
      · exact (f.lo_le a).trans (l.trans (sub_le_sub low le_rfl))
      · exact (add_le_add (g.hi_le b) le_rfl).trans (u.trans (f.le_hi a))
      · exact (add_le_add (add_le_add (g.collar_le b) le_rfl) le_rfl).trans
          (sep.trans (f.seed_le_collar a))
      · exact (spill_anti T g.R g.Hp low).trans
          (pay.trans (sub_le_sub (f.seed_le_collar a) (g.collar_le b)))
    change f.art (Mix.row _ a s) ≤ g.art _
    rw [art_row,art_row]
    exact (reach.guides
      (a:=.row A B a) (a':=.row A B' b) (s:=s) (s':=s)
      (h.le b) le_rfl g.Rp (fun _ => g.bound b)).le f.rim_pos

/-- Tighter criterion (range containment) for direct arrows with roots fixed. -/
lemma direct (g : Plan T B) (pad : f.extra = g.extra)
    (r : f.R = g.R) (l : f.L ≤ g.L) (u : g.U ≤ f.U)
    (sep : g.ceiling + g.rim + 2*f.rim ≤ f.seed) (x) :
    ∀ k, ∃ i, (f.join.art x).piece i ≤ (g.join.art x).piece k := by
  induction x using Join.casesMix with
  | source s =>
    rw [Join.art_source,Join.art_source]
    exact fun _ => ⟨0,le_rfl⟩
  | row a s =>
    have m : g.collar a + g.rim + 2*f.rim ≤ f.collar a :=
      (add_le_add (add_le_add (g.collar_le a) le_rfl) le_rfl).trans
        (sep.trans (f.seed_le_collar a))
    have reach : (f.row a).Reaches (g.row a) 0 0 := by
      constructor
      · simp only [row,grid,r,Plan.pad,pad,sub_zero]
        gcongr
      · simp only [row,grid,endHi,r,add_zero]
        gcongr
      · exact m
      · simp only [row,spill,mul_zero]
        linarith only [m,g.rim_pos,f.rim_pos]
    rw [Join.art_row,Join.art_row]
    exact (reach.guides (a:=.row A B a) (a':=.row A B a) (s:=s) (s':=s)
      le_rfl le_rfl le_rfl (fun n => (n rfl).elim)).direct rfl f.rim_pos

end

variable [LinearOrder ι] {T : Template A ℓ bw} (f : Plan T.sail B)

lemma large : f.join.Large ℓ bw :=
  fun a => (f.row a).large (.row A B a)

lemma fade (g : Plan T.sail B)
    (e : ∀ a, f.grid a = g.grid a)
    (gap : f.gap = g.gap)
    (sep : g.seed + 3*f.rim ≤ f.seed) :
    f.join.Fade g.join := by
  intro a
  refine (f.row a).fade (.row A B a) (g.row a) (e a) ?_
  simp only [row,collar,ceiling,grid,gap]
  linarith only [sep]

/-- For the bottom degree: in an enlarged singleton-target row one piece
is aligned with the original tile. There, source and target together
fit the tile (moving target depth into source). -/
lemma aligned (f : Plan T.sail A)
    (low : f.endLo - f.extra ≤ -T.bound) (high : T.bound ≤ f.U) :
    f.join.Aligned := by
  intro a s ha _
  let j := (A.stars.obj a).val.root
  have hj : j ∈ a.val := (A.test.val.face a).le (A.stars.obj a).val.root_mem
  have m := a.property.1 hj
  have tl := (T.times j m).1
  have tu := (T.times j m).2
  obtain ⟨l,u,_⟩ := T.inset j m
  let z := -(T.core j).lo
  have p := T.pos
  have w := (T.core j).lt
  have pad : f.pad a = f.extra := _root_.ite_eq_left ha
  have bot : (f.grid a).lo ≤ -T.bound := by
    simp only [grid,pad]
    exact (sub_le_sub (add_le_add le_rfl (weight_le a f.Rp)) le_rfl).trans low
  obtain ⟨k,e⟩ := (f.grid a).approx (x:=z)
    (bot.trans (by unfold z; linarith only [p,w,u,tu]))
    (le_trans (by unfold z; linarith only [tl,l,p]) (high.trans (f.le_hi a)))
  obtain ⟨k₁,k₂⟩ := abs_le.mp e
  have time : -(f.grid a).atPt k ∈ (T.bar j).times := by
    have h : (f.grid a).rim ≤ T.room := (f.row a).rim_room
    unfold z at k₁ k₂
    exact ⟨by linarith only [k₂,l,p,h],by linarith only [k₁,u,w,p,h]⟩
  refine ⟨k,(f.row a).via_tile (.row A A a) _ s k ?_⟩
  intro i hi
  rw [Mix.fold_val,Mix.row_label,Finset.mem_union] at hi
  rcases hi with h|h
  · exact .inl h
  have eq : i = j := Finset.card_le_one.mp ha.le _ h _ hj
  subst i
  exact .inr ⟨rfl,time⟩

end Plan

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig
