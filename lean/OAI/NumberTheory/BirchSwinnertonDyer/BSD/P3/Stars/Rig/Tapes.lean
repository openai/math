module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Thread.Guides

/-!
# The tape of a pattern. Guiding criteria.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig

open SharedCat Real Filter

variable {ι G : Type} [Group G]
variable {p : Aster ι G → Prop} {ℓ : ℝ} {bw : ι → ℝ} {A B B' : Sample p}


structure Seat (A : Sample p) where
  star : Subtype p
  J : Finset ι
  sub : J ⊆ A.block
  dj : Disjoint star.val.face J

namespace Pattern

section

variable {T : Sail A} [T.Law]

variable (r : Pattern T) (a : Seat A)

lemma good (l : r.grid.Loc) (ord : l.Ordinary) (s) (h : s ⊆ a.J) :
    p (a.star.val.put (r.wind l) s) :=
  Sail.Law.append r l ord a.star s (h.trans a.sub)

lemma trim_left (s) (k : Fin r.grid.len) :
    Trim (a.star.val.put (r.wind (r.grid.pt k.castSucc)) s)
      (a.star.val.put (r.wind (r.grid.ov k)) s) :=
  Aster.put_trim _ (fun _ _ _ _ => by unfold wind; rw [Sail.Law.ov_min]; exact min_le_left ..)

lemma trim_right (s) (k : Fin r.grid.len) :
    Trim (a.star.val.put (r.wind (r.grid.pt k.succ)) s)
      (a.star.val.put (r.wind (r.grid.ov k)) s) :=
  Aster.put_trim _ (fun _ _ _ _ => by unfold wind; rw [Sail.Law.ov_min]; exact min_le_right ..)

omit [T.Law] in
lemma inter (l l' l'') (f : ∀ i g t, min (r.wind l i g t) (r.wind l' i g t) ≤ r.wind l'' i g t)
    (s) (h : s ⊆ a.J) :
    (a.star.val.put (r.wind l) s).mask ∩ (a.star.val.put (r.wind l') s).mask ⊆
      (a.star.val.put (r.wind l'') s).mask := by
  intro z
  simp only [Set.mem_inter_iff,Aster.mask_put (a.dj.mono_right h)]
  rintro ⟨⟨hz,x⟩,_,y⟩
  exact ⟨hz,fun i hi => ⟨(x i hi).1,(lt_min (x i hi).2 (y i hi).2).trans_le (f ..)⟩⟩

/-- The tape, point-windows and neighbor overlaps. -/
def tape : Tape a.star a.J where
  len := r.grid.len
  w k := r.wind (r.grid.pt k)
  v k := r.wind (r.grid.ov k)
  disjoint := a.dj
  good_piece k := r.good a _ (r.grid.ord_pt k)
  good_overlap k := r.good a _ (r.grid.ord_ov k)
  left k s _ := (r.trim_left a s k).le
  right k s _ := (r.trim_right a s k).le
  inter k := r.inter a _ _ _ (fun i _ t => (Sail.Law.ov_min r k i t).ge)
  consecutive _ _ _ x y := r.inter a _ _ _ (fun _ _ _ => Sail.Law.between r x y _ _)

/-- Spill: if the root changes in the target part, contribution of the old
root depth at an inserted leaf. The time difference from leaf to new root is
at least L−bound and the two root times differ by at most R.
-/
def spill (T : Sail A) (R H L : ℝ) :=
  exp (R+T.bound-L) * H

section Events

structure At (s : Subsets a.J) (k : Fin (r.grid.len+1)) (x : Box ι G) : Prop where
  here : x ∈ a.star.val.mask
  edge : ∀ i ∈ s.val, 0 < x.a i ∧
    x.a i + exp (x.t a.star.val.root - x.t i) * x.a a.star.val.root <
      r.window (r.grid.pt k) i (x.t i - x.t a.star.val.root)

lemma at_iff (s k x) : x ∈ (((r.tape a).thread s).piece k).val.mask ↔ r.At a s k x :=
  (Aster.mask_put (w:=r.wind (r.grid.pt k)) (a.dj.mono_right s.property)).trans
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.here,h.edge⟩⟩

namespace At

variable {r a} {s k x} (e : r.At a s k x) {i : ι}

include e

omit [T.Law] in
lemma root_pos : 0 < x.a a.star.val.root := e.here.1 _ a.star.val.root_mem

omit [T.Law] in
lemma depth (hi : i ∈ s.val) :
    x.a i < r.window (r.grid.pt k) i (x.t i - x.t a.star.val.root) :=
  (lt_add_of_pos_right _ (mul_pos (exp_pos _) e.root_pos)).trans (e.edge i hi).2

omit [T.Law] in
lemma pos (hi : i ∈ s.val) : 0 < r.window (r.grid.pt k) i (x.t i - x.t a.star.val.root) :=
  (e.edge i hi).1.trans (e.depth hi)

lemma late (hi : i ∈ s.val) : -T.bound + r.grid.lo ≤ x.t i - x.t a.star.val.root :=
  Sail.Law.late r _ (a.sub (s.property hi)) (e.pos hi)

end At
end Events

lemma source (d : FaceIx A.block) (s : Subsets a.J) (k) (sub : d.val ⊆ s.val) :
    A.stars.obj d ≤ ((r.tape a).thread s).piece k := by
  refine ⟨fun _ hi => (Aster.mem_put ..).mpr (.inr (sub ((A.test.val.face d).le hi))),
    fun x hx => ?_⟩
  have e := (r.at_iff a s k x).mp hx
  exact Sail.Law.tile r d k x _ (fun _ hi => ⟨(e.edge _ (sub hi)).1,e.depth (sub hi)⟩)

lemma source_delay (d : FaceIx A.block) (s : Subsets a.J) (sub : d.val ⊆ s.val)
    (x : Box ι G) (hx : x ∈ ((r.tape a).thread s).mask) :
    -T.bound + r.grid.lo ≤ x.t (A.stars.obj d).val.root - x.t a.star.val.root :=
  let ⟨_,m⟩ := hx
  ((r.at_iff a s _ x).mp m).late (sub ((A.test.val.face d).le (A.stars.obj d).val.root_mem))

/-- Allowance for root changes:
* `lo,hi` ensure a suitably shifted translation is in range;
* `gap` covers the time error and taper width;
* `pay` covers the contribution from depth at old root.
-/
structure Reaches (r' : Pattern T) (R H : ℝ) : Prop where
  lo : r.grid.lo ≤ r'.grid.lo - R
  hi : r'.grid.hi + R ≤ r.grid.hi
  gap : r'.collar + r'.grid.rim + 2*r.grid.rim ≤ r.collar
  pay : spill T R H r'.grid.lo ≤ r.collar - r'.collar

namespace Reaches

variable {r a} {r' : Pattern T} {R H : ℝ} (g : r.Reaches r' R H)

include g

omit [T.Law] in
lemma adjust (k') {w : ℝ} (h : |w| ≤ R) :
    ∃ k, |r.grid.atPt k - (r'.grid.atPt k' - w)| ≤ r.grid.rim := by
  obtain ⟨l,u⟩ := abs_le.mp h
  exact r.grid.approx
    (by linarith only [u,r'.grid.lo_le k',g.lo])
    (by linarith only [l,r'.grid.le_hi k',g.hi])

variable {a' : Seat A} {s : Subsets a.J} {s' : Subsets a'.J}

/-- Transfer one piece-event if the center is well adjusted here. -/
lemma accept (h : a.star ≤ a'.star) (hs : s.val ⊆ s'.val)
    {x k k'} (e : r'.At a' s' k' x)
    (time : |x.t a.star.val.root - x.t a'.star.val.root| ≤ R)
    (depth : a.star.val.root ≠ a'.star.val.root → x.a a.star.val.root ≤ H)
    (near : |r.grid.atPt k - (r'.grid.atPt k' -
      (x.t a.star.val.root - x.t a'.star.val.root))| ≤ 2*r.grid.rim) :
    r.At a s k x := by
  have here := h.2 e.here
  refine ⟨here,fun i hi => ⟨(e.edge i (hs hi)).1,?_⟩⟩
  have l := hs hi
  refine lt_of_lt_of_le ?_ (Sail.Law.nest r r' g.gap (a.sub (s.property hi)) (e.pos l)
    (by convert near using 1; rw [← abs_neg]; congr 1; ring))
  rcases eq_or_ne a.star.val.root a'.star.val.root with eq|ne
  · rw [eq]
    exact (e.edge i l).2.trans_le (le_add_of_nonneg_right
      (by linarith only [g.gap,r'.grid.pos,r.grid.pos]))
  have spill_le : exp (x.t a.star.val.root - x.t i) * x.a a.star.val.root ≤
      spill T R H r'.grid.lo :=
    mul_le_mul (exp_le_exp.mpr
      (by linarith only [e.late l, (abs_le.mp time).2]))
      (depth ne) (here.1 _ a.star.val.root_mem).le (exp_pos _).le
  exact add_lt_add_of_lt_of_le (e.depth l) (spill_le.trans g.pay)

lemma guides (h : a.star ≤ a'.star) (hs : s.val ⊆ s'.val) (nn : 0 ≤ R)
    (bound : a.star.val.root ≠ a'.star.val.root → a'.star.val.Bounded R H) :
    Thread.Guides r.grid.rim ((r.tape a).thread s) ((r'.tape a').thread s') := by
  classical
  have j := h.1 a.star.val.root_mem
  have j' := a'.star.val.root_mem
  refine ⟨?_,fun k' S sub fine => ?_⟩
  · rw [Tape.thread_face,Tape.thread_face]
    exact Finset.union_subset_union h.1 hs
  rcases S.eq_empty_or_nonempty with he|⟨y,hy⟩
  · exact ⟨0,he ▸ Set.empty_subset _⟩
  have e x (hx : x ∈ S) := (r'.at_iff ..).mp (sub hx)
  have t x (hx : x ∈ S) : |x.t a.star.val.root - x.t a'.star.val.root| ≤ R := by
    rcases eq_or_ne a.star.val.root a'.star.val.root with eq|ne
    · simpa [eq]
    exact (bound ne x (e x hx).here).1 _ j _ j'
  obtain ⟨k,m⟩ := g.adjust k' (t y hy)

  refine ⟨k,fun x hx => (r.at_iff ..).mpr (g.accept h hs (e x hx) (t x hx)
    (fun ne => (bound ne x (e x hx).here).2 _ j _ j' ne) ?_)⟩
  rw [Tape.thread_root,Tape.thread_root] at fine
  obtain ⟨f₁,f₂⟩ := abs_lt.mp (fine x hx y hy)
  obtain ⟨m₁,m₂⟩ := abs_le.mp m
  exact abs_le.mpr ⟨by linarith only [f₁,m₁],by linarith only [f₂,m₂]⟩

end Reaches

end

variable {T : Template A ℓ bw} (r : Pattern T.sail) (a : Seat A)

lemma large : (r.tape a).Large ℓ bw where
  piece k _ h := r.big _ (r.grid.ord_pt k) (a.sub h)
  overlap k _ h := r.big _ (r.grid.ord_ov k) (a.sub h)

/-- Tile membership with a possible heavy coordinate j. -/
private lemma fits (T : Template A ℓ bw) (d : FaceIx A.block) (x : Box ι G)
    (j : ι) (p : 0 < x.a j) (z : ℝ)
    (pos : x.Pos d.val)
    (fit : ∀ i ∈ d.val, x.t i - x.t j - z ∈ (T.bar i).times ∧
      (i ≠ j → x.a i + exp (x.t j - x.t i) * x.a j < (T.bar i).height)) :
    x ∈ (A.test.val.star d).mask := by
  classical
  -- Move j-depth into every other coordinate (and translate times).
  let b (i : ι) :=
    if i = j then (T.bar i).height / 2 else x.a i + exp (x.t j - x.t i) * x.a j
  let y : Box ι G := ⟨fun i => x.t i - x.t j - z,b,x.g⟩
  have m := T.tile.2 d y fun i hi => by
    refine ⟨(fit i hi).1,show b i ∈ Set.Ioo _ _ from ?_⟩
    unfold b
    split
    · exact ⟨half_pos (T.bar i).pos,half_lt_self (T.bar i).pos⟩
    · exact ⟨add_pos (pos i hi) (mul_pos (exp_pos _) p),(fit i hi).2 ‹_›⟩
  have td (i k) : y.t i - y.t k = x.t i - x.t k := by simp [y]
  have gain (i k) (ne : i ≠ k) :
      x.a i + exp (x.t k - x.t i) * x.a k ≤ b i + exp (x.t k - x.t i) * b k := by
    unfold b
    split
    · subst i
      rw [_root_.ite_eq_right ne.symm,mul_add,← mul_assoc,← exp_add]
      rw [show x.t k-x.t j+(x.t j-x.t k)=0 by ring,exp_zero]
      linarith only [(T.bar j).pos]
    split
    · subst k
      exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (half_pos (T.bar j).pos).le)
    exact add_le_add (le_add_of_nonneg_right (by positivity))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (exp_pos _).le)
  refine ⟨fun i hi => pos i ((A.test.val.face d).le hi),fun i hi => ?_⟩
  have g := m.2 i hi
  rw [td,td] at g
  exact (gain _ _ hi.2).trans_lt g

/-- Source restriction by the tile; this includes the aligned row. -/
lemma via_tile (d : FaceIx A.block) (s : Subsets a.J) (k)
    (sub : ∀ i ∈ d.val, i ∈ s.val ∨
      (i = a.star.val.root ∧ -r.grid.atPt k ∈ (T.bar i).times)) :
    A.stars.obj d ≤ ((r.tape a).thread s).piece k := by
  let P := (((r.tape a).thread s).piece k).val
  have l : d.val ⊆ P.face := by
    intro i hi
    rcases sub i hi with h|⟨rfl,_⟩
    · exact (Aster.mem_put ..).mpr (.inr h)
    · exact P.root_mem
  refine ⟨(A.test.val.face d).le.trans l, fun x hx => ?_⟩
  have e := (r.at_iff a s k x).mp hx
  refine fits T d x _ e.root_pos (r.grid.atPt k) (fun i hi => hx.1 i (l hi)) ?_
  intro i hi
  rcases sub i hi with h|⟨rfl,time⟩
  · have m := d.property.1 hi
    exact ⟨r.tile_time m _ (e.pos h),fun _ => (e.edge i h).2.trans_le
      (((r.wing _ i).bound _).trans (r.ht_le _ m))⟩
  · simpa

def band (l : r.grid.Loc) (i : ι) : SwatchBand where
  lo := (r.wing l i).lo - r.grid.rim
  hi := (r.wing l i).hi + r.grid.rim
  lt := by linarith only [(r.wing l i).lt,r.grid.pos]
  margin := r.grid.rim
  margin_pos := r.grid.pos

def swatch (l : r.grid.Loc) (s : Finset ι) : Swatch ι := ⟨s,r.band l⟩

lemma inside (l) (s) :
    (r.swatch l s).Inside (a.star.val.put (r.wind l) s) := by
  classical
  intro i hi g t pos
  rw [Aster.put_wind,_root_.ite_eq_left (show i ∈ s from hi)] at pos
  exact Set.Ioo_subset_Icc_self ((r.wing l i).pos_iff.mp pos)

/-- Equivariant-geometry input: shrink collar, keep same grid.
At each sending overlap use bands containing the new overlap windows. -/
lemma fade (r' : Pattern T.sail) (e : r.grid = r'.grid)
    (gap : r'.collar + 3*r.grid.rim ≤ r.collar) (s : Subsets a.J) :
    ((r.tape a).thread s).Fade ((r'.tape a).thread s) := by
  classical
  -- Work with definitionally synchronized grid
  obtain ⟨g',c,h,h'⟩ := r'
  change r.grid = g' at e
  subst g'
  let r' : Pattern T.sail := ⟨r.grid,c,h,h'⟩
  change r'.collar + 3*r.grid.rim ≤ r.collar at gap
  have le : r'.collar ≤ r.collar := by linarith only [gap,r.grid.pos]
  have trim (l) : Trim (a.star.val.put (r.wind l) s.val)
      (a.star.val.put (r'.wind l) s.val) := by
    refine Aster.put_trim _ fun i _ _ => (r'.wing l i).mono (r.wing l i) rfl ?_ ?_ ?_
    · exact add_le_add le_rfl le
    · exact add_le_add (sub_le_sub le_rfl le) le_rfl
    · exact add_le_add (add_le_add le_rfl le) le_rfl
  refine ⟨rfl,fun _ => trim _,fun _ => trim _,r'.trim_left a _,r'.trim_right a _,fun k => ?_⟩
  let l := r.grid.ov k
  have dj := a.dj.mono_right s.property
  refine ⟨r'.swatch l s.val,fun _ hi => Aster.leaf_put dj _ hi,r'.inside a l _,
    r.grid.rim,r.grid.pos,?_⟩
  intro n X t short
  refine or_iff_not_imp_right.mpr fun miss => ?_
  let m := r.grid.pt n
  change Trim (a.star.val.put (r'.wind m) s.val) X at t
  change Trim (a.star.val.put (r.wind l) s.val) X
  refine ⟨t.face,t.root,fun i hi => ?_⟩
  have w := t.wind i hi
  rw [Aster.put_wind] at w ⊢
  by_cases hs : i ∈ s.val
  swap
  · simpa only [_root_.ite_eq_right hs] using w
  rw [_root_.ite_eq_left hs] at w ⊢
  obtain ⟨u,v,dia,f⟩ := short i ((t.leaf i).mp hi)
  obtain ⟨γ,y,pos,hit⟩ :
      ∃ γ y, 0 < X.wind i γ y ∧ y ∈ (r'.band l i).outer := by
    by_contra! no
    exact miss ⟨i,hs,no⟩
  change (r'.wing l i).lo - r.grid.rim - r.grid.rim < y ∧
    y < (r'.wing l i).hi + r.grid.rim + r.grid.rim at hit
  intro δ x
  rcases le_or_gt (X.wind i δ x) 0 with z|z
  · exact z.trans (Window.nonneg ..)
  have in_core : x ∈ Set.Icc (r.wing l i).lo (r.wing l i).hi := by
    obtain ⟨yl,yu⟩ := f γ y pos
    obtain ⟨xl,xu⟩ := f δ x z
    rw [lo,Pattern.hi] at hit ⊢
    exact ⟨by linarith only [hit.1,yu,xl,dia,gap],
      by linarith only [hit.2,yl,xu,dia,gap]⟩
  exact (((w δ x).trans ((r'.wing m i).bound x)).trans
    (show (r'.wing m i).height ≤ (r.wing l i).height from add_le_add le_rfl le)).trans
      ((r.wing l i).core in_core).ge

end Pattern

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig
