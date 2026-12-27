module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Strict


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
open Stars Finset
open scoped Classical

section

open _root_.CategoryTheory CategoryTheory
universe v u

namespace Arena

variable {N : Type u} [Category.{v} N] [Abelian N] [SharedCat.PartialLength N] {Y : Yard} {f : ℝ}
  (a : Arena N (Y.fielding f))
  {T : Shape} {i : ℝ} {d : ℝ} {x : a.E T.face}

/-- To read an ink slot, it suffices to detect fine subslots at depth
increased by an explicit resolution cost (or more). -/
theorem detect_fine
    (rd : (Y.fielding f).Ready T d)
    (fee : 0 ≤ f)
    (ink : ∀ i ∈ T.leaves, T.w i ∈ Y.ink)
    (e : ℝ) (depth : d + Y.chip f ≤ e)
    (detect : ∀ w, T.Over w → (∀ i ∈ T.leaves, Y.Doll 0 (w i)) →
      (Y.fielding f).Ready ⟨T.face,T.root,w⟩ e →
      a.read ⟨T.face,T.root,w⟩ e x = 0) :
    a.read T d x = 0 := by
  have aux (k : ℕ) (u : ℝ) (lo : d ≤ u) (hi : u + k*f ≤ e)
      (w : ℝ → Window) (sub : T.Over w)
      (c : ℝ → ℕ) (cost : ∑ i ∈ T.leaves, c i = k)
      (dolls : ∀ i ∈ T.leaves, Y.Doll (c i) (w i)) :
      a.read (T.atW w) u x = 0 := by
    induction k generalizing w c u with
    | zero =>
      have el : (u : WithTop ℝ) ≤ ↑e := WithTop.coe_le_coe.mpr (by simpa using hi)
      have cc (i) (h : i ∈ T.leaves) : c i = 0 :=
        Nat.eq_zero_of_le_zero ((single_le_sum (f := c) (fun _ _ => Nat.zero_le _) h).trans cost.le)
      have rwSlot := (rd.rise (WithTop.coe_le_coe.mpr lo)).shrink sub
        (fun _ i h => (dolls i h).mem)
      exact a.cut_zero rwSlot.ok el (detect w sub
        (fun i h => cc i h ▸ dolls i h) (rwSlot.rise el))
    | succ k ih =>
      obtain ⟨i,h,pos⟩ : ∃ i ∈ T.leaves, 0 < c i := by
        by_contra! hn
        have : ∑ i ∈ T.leaves, c i = 0 := sum_eq_zero (fun i hi =>
          Nat.eq_zero_of_le_zero (hn i hi))
        omega
      obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have doll := dolls i h
      rw [eq] at doll
      obtain ⟨m,pool,l,r,shape,sep,dl,dr⟩ := doll.split
      have dec : ∑ t ∈ T.leaves, Function.update c i j t = k := by
        rw [←add_sum_erase _ _ h,Function.update_self,
          sum_congr rfl (g := c) (fun t ht => Function.update_of_ne (mem_erase.mp ht).1 ..)]
        rw [←add_sum_erase _ _ h,eq,Nat.succ_add] at cost
        exact Nat.succ.inj cost
      have wing (v) (le : v ≤ w i) (dv : Y.Doll j v) :
          a.read ((T.atW w).set i v) (↑u + ↑f) x = 0 := by
        rw [← WithTop.coe_add]
        refine ih _ (lo.trans (le_add_of_nonneg_right fee)) ?_ (Function.update w i v)
          (sub.trans (Shape.over_set le)) _ dec ?_
        · push_cast at hi
          linarith only [hi]
        intro t ht
        obtain e|ne := eq_or_ne t i
        · simpa [e] using dv
        · simpa [ne] using dolls t ht
      have ok : (Y.fielding f).Ok (T.atW w) u :=
        (rd.ok.grow (WithTop.coe_le_coe.mpr lo)).shrink sub (fun _ i h => (dolls i h).mem)
      refine a.split ok h m l r sep shape (fun _ => ⟨dl.mem,dr.mem,pool⟩) x
        (wing _ ?_ dl) (wing _ ?_ dr)
      · rw [shape]
        exact fun t => le_add_of_nonneg_right (r.nonneg t)
      · rw [shape,add_right_comm]
        exact fun t => le_add_of_nonneg_right (l.nonneg t)
  refine aux (T.leaves.card * Y.Dolls) _ le_rfl ?_ _ T.over_self (fun _ => Y.Dolls)
    (by simp) (fun i h => Y.ink_doll (ink i h))
  push_cast
  refine le_trans (add_le_add le_rfl ?_) depth
  refine le_trans ?_ (Y.chip_cost f)
  unfold Yard.size
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by exact_mod_cast card_le_card ((erase_subset _ _).trans rd.sub))
      Y.toll_dolls (by positivity) (by positivity)) fee

end Arena

end

section

open _root_.CategoryTheory CategoryTheory
universe v u

namespace Yard

variable {Y : Yard}

/-- Finely localized within a recipient. -/
def Tiny (Y : Yard) (s : Finset ℝ) (t u : ℝ → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, |(u i - u j) - (t i - t j)| ≤ 16 / Y.R

variable {s : Finset ℝ} {t u : ℝ → ℝ}

theorem Tiny.near (h : Y.Tiny s t u) : Near s t Y.box u := by
  have l : 16 / Y.R ≤ Y.σ := by
    rw [div_le_iff₀ Y.R_pos]
    linarith only [(div_le_iff₀ Y.σ_pos).mp Y.R_ge]
  exact fun i hi j hj => (h i hi j hj).trans_lt (by linarith only [l,Y.gaps])

theorem Tiny.x (h : Y.Tiny s t u) {A : Pack Y} (hr : A.r ∈ s)
    {i : ℝ} (hi : i ∈ s) : |A.x u i - A.x t i| ≤ 16 / Y.R := by
  rw [Pack.x_eq,Pack.x_eq,add_sub_add_right_eq_sub]
  exact h _ hi _ hr

theorem tiny_of_fine {T : Shape}
    (fine : ∀ i ∈ T.leaves, Y.Doll 0 (T.w i))
    (p : T.Foot t) (q : T.Foot u) :
    Y.Tiny T.face t u := by
  have h (i) (hi : i ∈ T.face) : |(u i - u T.root) - (t i - t T.root)| ≤ 8 / Y.R := by
    by_cases e : i = T.root
    · rw [e,sub_self,sub_self,sub_self,abs_zero]
      exact div_nonneg (by norm_num) Y.R_pos.le
    · have l := mem_erase.mpr ⟨e,hi⟩
      exact ((fine i l).diam (q i l) (p i l)).trans
        (div_le_div_of_nonneg_right (by norm_num) Y.R_pos.le)
  intro i hi j hj
  rw [abs_le,show 16 / Y.R = 8 / Y.R + 8 / Y.R by ring]
  constructor <;> linarith only [abs_le.mp (h i hi),abs_le.mp (h j hj)]

end Yard

namespace Tile

variable {Y : Yard} {A B C : Pack Y} {s s' : Finset ℝ} {t t' : ℝ → ℝ}
  {k k' : Dial Y} {u v : Knob} {f : ℝ}
  {w z : Tile Y} {i : ℝ}

theorem foot_slot : z.Foot A s t ↔ (z.slot A s).Foot t := by
  unfold Foot
  simp only [Pack.x_eq,Stamp.hit_iff]
  rfl

theorem Play.lag_le (p : z.Play A (k A)) (g : k.Good f) (tight : (k A).Tight Y)
    (sub : s ⊆ Y.V) (ht : z.Foot A s t) (hi : i ∈ s) : A.x t i ≤ Y.T + 2 := by
  linarith only [(p.admissible g sub ht).2 i hi,tight.2 i (sub hi)]

end Tile

namespace Way

variable {Y : Yard} {k : Dial Y} {f : ℝ} {s s' : Finset ℝ} {C A : Pack Y}
  {z : Tile Y} {t t' : ℝ → ℝ}
  {Z : Pack Y → ℝ} {u : ℝ → ℝ}
variable (r : Way k f s C s' A z t)

theorem priced (m : k.Measured f Z) (tiny : Y.Tiny s' t u) (foot : z.Foot A s' u) :
    r.Priced u := by
  have close {i j : ℝ} (hi : i ∈ s') (hj : j ∈ s') {w : Window} (ink : w ∈ Y.ink) :
      |thick A u j i w - thick A t j i w| ≤ Y.σ :=
    Y.close_ink ink
      (r.play.lag_le r.good (m.tight A) r.stop foot hi)
      (r.play.lag_le r.good (m.tight A) r.stop r.foot hi)
      (tiny.x r.root hi) (tiny i hi j hj)
  constructor
  · intro i hi n le
    have mem := mem_of_mem_erase hi
    have ink : r.send i n ∈ Y.ink := r.clear.in_ink (m.tight C) (r.cost le) mem
    rw [r.quote]
    linarith only [abs_le.mp (close (r.sub mem) (r.sub r.startRoot) ink)]
  · intro i hi
    rw [prime,_root_.ite_eq_right (mem_erase.mp hi).1]
    have ink := r.play.ink r.good (m.tight A) (erase_subset_erase _ r.stop hi)
    linarith only [abs_le.mp (close (mem_of_mem_erase hi) r.root ink)]

theorem transfer (m : k.Measured f Z)
    (safe : ∀ u, Near s' t Y.box u → z.Foot A s' u → Y.δ / 2 < C.p u - A.p u)
    (v : ℝ → Window) (sub : (z.slot A s').Over v)
    (fine : ∀ i ∈ s'.erase A.r, Y.Doll 0 (v i))
    (hit : (Shape.mk s' A.r v).Foot t)
    (rd : (Y.fielding f).Ready ⟨s',A.r,v⟩ (↑(Knob.base A (Z A) + Y.chip f))) :
    r.Transfer v r.send (↑(Knob.base C (Z C) - Y.pad f))
      (↑(Knob.base A (Z A) + Y.chip f)) := by
  have points : ∀ u, (Shape.mk s' A.r v).Pos u → Y.Tiny s' t u ∧ z.Foot A s' u :=
    fun u p => ⟨Yard.tiny_of_fine (T := ⟨s',A.r,v⟩) fine hit p.foot,
      Tile.foot_slot.mpr (sub.foot p.foot)⟩
  refine ⟨rd,sub,(fun u p => r.priced m (points u p).1 (points u p).2),?_,
    ?_,fun _ _ _ => le_rfl, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · exact WithTop.coe_le_coe.mpr (Knob.base_pad r.good.fee C (m.large C))
  · exact fun _ _ _ _ le => Y.chain_mono _ _ le
  · exact fun _ _ hi _ le => Y.ink_pool
      (r.clear.in_ink (m.tight C) (r.cost le) (mem_of_mem_erase hi))
  · refine .finite ⟨?_, ?_⟩
    · intro eq
      change C.r = A.r at eq
      have l := Knob.guard_depth r.good.fee (m.close A C) (m.large C) r.drop
      rw [eq, sub_self, Real.exp_zero, one_mul] at l
      linarith only [l,r.good.fee]
    · exact fun _ u p =>
        Knob.guard_depth r.good.fee (m.close A C) (m.large C)
          (safe u (points u p).1.near (points u p).2)

end Way

namespace Arena

variable {N : Type u} [Category.{v} N] [Abelian N] [SharedCat.PartialLength N]
variable {Y : Yard} {k : Dial Y} {f : ℝ} {s s' : Finset ℝ} {C A : Pack Y}
  {z : Tile Y} {t t' : ℝ → ℝ}

/-- A single donor for a measured detection box at t.
Only sender overlap measurements are required if backed there. -/
structure Box (a : Arena N (Y.fielding f)) (k : Dial Y) (sub : s ⊆ s')
    (A : Pack Y) (z : Tile Y) (x : a.E s') (t : ℝ → ℝ)
    (C : Pack Y) (y : a.E s) : Prop where
  start : C.U ⊆ s
  score : -(k C).l + Y.η < C.score s t
  locally : ∀ u, Near s' t Y.box u → z.Foot A s' u →
    Y.δ / 2 < C.p u - A.p u ∧ a.Mute (z.slot A s') u x (a.via sub y)
  zero : ∀ z' : Tile Y, z'.On s → z'.Play C (k C) →
    (k.Backed s C t → z'.Overlap C (k C)) →
    a.read (z'.slot C s) (z'.depth C (k C) f) y = 0

/-- To prove vanishing on the measured tile of A, it suffices to have
a donor on each box. Includes the full-depth case (without tight
horizon, budget or measured-resolution requirements). -/
theorem measure
    (a : Arena N (Y.fielding f))
    (g : k.Good f) (face : k.Show s) (sub : s ⊆ s') (stop : s' ⊆ Y.V)
    (root : A.r ∈ s') (play : z.Play A (k A)) (x : a.E s')
    (cover : ∀ t, z.Foot A s' t → ∃ C y, a.Box k sub A z x t C y) :
    a.read (z.slot A s') (z.depth A (k A) f) x = 0 := by
  have plan : ∀ t, z.Foot A s' t →
      ∃ C y, a.Box k sub A z x t C y ∧ Way k f s C s' A z t := by
    intro t ht
    obtain ⟨C,y,b⟩ := cover t ht
    exact ⟨C,y,b,g,face,b.start,sub,stop,root,play,ht,b.score,
      (b.locally t (.refl Y.box_pos) ht).1⟩
  have rd := play.ready g stop root
  rcases g.mode with full|⟨Z,m⟩
  · rw [Tile.depth_top (full A)]
    suffices eq : _ = a.read (z.slot A s') ⊤ 0 by exact eq.trans (map_zero _)
    refine Mute.detect rd.ok.toLive ?_
    intro t ft
    obtain ⟨C,y,b,r⟩ := plan t (Tile.foot_slot.mpr ft)
    apply Mute.trans (b.locally t (.refl Y.box_pos) r.foot).2
    suffices agree : a.Mute (z.slot A s') t (a.via sub y) (a.via sub 0) by
      rwa [map_zero] at agree
    refine r.strict a y 0 ?_
    intro z' o p ov
    apply Mute.of_read (p.ready g face.sub r.startRoot).ok.toLive
    have eq := b.zero z' o p ov
    rw [Tile.depth_top (full C)] at eq
    rw [eq,map_zero]
  rw [z.depth_price A m] at rd ⊢
  have hp : 0 ≤ f := by linarith only [g.fee]
  refine a.detect_fine rd hp
    (fun _ hi => play.ink g (m.tight A) (erase_subset_erase _ stop hi))
    _ (add_le_add (play.price_bounds g m).2 le_rfl) ?_
  intro v le fine rv
  let T : Shape := ⟨s',A.r,v⟩
  by_cases ne : ∃ t, T.Pos t
  swap
  · exact a.dead rv.ok (fun _ p => ne ⟨_,p⟩) x
  obtain ⟨t,pt⟩ := ne
  obtain ⟨C,y,b,r⟩ := plan t (Tile.foot_slot.mpr (le.foot pt.foot))
  have fund := r.transfer m (fun u near foot => (b.locally u near foot).1)
    v le fine pt.foot rv
  let push := a.via sub y
  have same : a.read T ⊤ x = a.read T ⊤ push := by
    refine Mute.detect rv.ok.toLive ?_
    intro u foot
    have near := (Yard.tiny_of_fine (Y := Y) (T := T) fine pt.foot foot).near
    exact Mute.over le (b.locally u near (Tile.foot_slot.mpr (le.foot foot))).2
  rw [← sub_eq_zero,← map_sub] at same
  have here := a.read_shrink (rv.rise le_top).ok rv.ok le_top (fun _ _ => le_rfl) same
  rw [map_sub,sub_eq_zero] at here
  rw [here]
  refine fund.kernel a y ?_
  intro z' o p ov n below shrink
  refine a.read_shrink (p.ready g face.sub r.startRoot).ok (fund.fine.ready below).ok ?_ shrink
    (b.zero z' o p ov)
  rw [z'.depth_price C m]
  exact WithTop.coe_le_coe.mpr (p.price_bounds g m).1

end Arena

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket
