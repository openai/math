module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Hall

/-!
# Second transfer: from a tiny test to full faces

Rather than compare successive finite approximations (Synthetic II),
build a single bridge using countably many pieces for each row. Increase
shift at constant pace, and advance target mask levels much more slowly.
The schedules depend on target-face cardinality: slow down enough to
route into each earlier row, even after changing the root.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

open Filter

structure Schedule (r : ℝ) where
  d : ℕ → ℝ
  step (n : ℕ) : d (n+1) = d n + r
  tends : Tendsto d atTop atTop
  level : ℕ → ℕ
  mono : Monotone level
  cofinal : Tendsto level atTop atTop

namespace Schedule

variable {r : ℝ}

theorem slow (rp : 0 < r) (P : ℕ → ℝ → Prop) (ev : ∀ k, ∀ᶠ d in atTop, P k d) :
    ∃ s : Schedule r, ∀ n, P (s.level n) (s.d n) := by
  choose f hf using fun k ↦ eventually_atTop.mp (ev k)
  let d (n : ℕ) := f 0 + n*r
  have t : Tendsto d atTop atTop := tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const rp)
  have step (n) : d (n+1) = d n + r := by unfold d; push_cast; ring
  have m : Monotone d := monotone_nat_of_le_succ fun n ↦ by rw [step]; linarith
  let g n := Nat.findGreatest (fun k ↦ f k ≤ d n) n
  refine ⟨⟨d,step,t,g,?_,?_⟩,?_⟩
  · intro a b h
    exact Nat.findGreatest_mono (fun _ hl ↦ le_trans hl (m h)) h
  · rw [tendsto_atTop]
    intro k
    filter_upwards [eventually_ge_atTop k,tendsto_atTop.mp t (f k)] with n h h'
    exact Nat.le_findGreatest h h'
  · intro n
    have z : f 0 ≤ d n := le_add_of_nonneg_right (by positivity)
    exact hf (g n) (d n) (Nat.findGreatest_spec (P := fun k ↦ f k ≤ d n) (Nat.zero_le n) z)

def Covers (s : Schedule r) (M : ℝ) (k : ℕ) (d : ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ M → ∃ n, |d+v-s.d n| ≤ r ∧ k ≤ s.level n

theorem covers (s : Schedule r) (M) (k) :
    ∀ᶠ d in atTop, s.Covers M k d := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_atTop.mp s.cofinal k)
  filter_upwards [eventually_ge_atTop (s.d n + M)] with d h v hv
  have g : s.d n ≤ d+v := by linarith [(abs_le.mp hv).1]
  have ex : ∃ i, d+v < s.d (n+i) := by
    obtain ⟨i,p⟩ := eventually_atTop.mp (s.tends.eventually (eventually_gt_atTop (d+v)))
    exact ⟨i,p _ (by omega)⟩
  obtain ⟨i,lo,hi⟩ : ∃ i, s.d (n+i) ≤ d+v ∧ d+v < s.d (n+i+1) := by
    have high := Nat.find_spec ex
    cases e : Nat.find ex with
    | zero => rw [e, Nat.add_zero] at high; linarith
    | succ i =>
      rw [e] at high
      exact ⟨i,le_of_not_gt (Nat.find_min ex (by omega)),high⟩
  rw [s.step] at hi
  exact ⟨n+i, abs_le.mpr (by constructor <;> linarith), hn _ (by omega)⟩

theorem stack (rp : 0 < r) (P : ℕ → ℝ → Prop) (ev : ∀ k, ∀ᶠ d in atTop, P k d)
    (M : ℕ → ℝ) (response : ℕ → ℕ) :
    ∃ s : ℕ → Schedule r, ∀ i n, P ((s i).level n) ((s i).d n) ∧
      ∀ j < i, (s j).Covers (M ((s i).level n)) (response ((s i).level n)) ((s i).d n) := by
  let step (i) (f : ∀ j : ℕ, j < i → Schedule r) (k d) :=
    P k d ∧ ∀ j : Fin i, (f j j.isLt).Covers (M k) (response k) d
  choose g hg using fun i f ↦ slow rp (step i f) (fun k ↦
    (ev k).and (eventually_all.mpr (fun _ ↦ covers _ _ _)))
  let s := Nat.lt_wfRel.wf.fix g
  refine ⟨s, fun i n ↦ ?_⟩
  have e : s i = g i (fun j _ ↦ s j) := WellFounded.fix_eq ..
  rw [e]
  obtain ⟨a,b⟩ := hg i (fun j _ ↦ s j) n
  exact ⟨a,fun j h ↦ b ⟨j,h⟩⟩

theorem shift (s : Schedule r) (rp : 0 < r) : Monotone s.d :=
  monotone_nat_of_le_succ fun n ↦ by rw [s.step]; linarith

end Schedule

def span (k : ℕ) : ℝ := 2 * (k+1 : ℝ)

def reach (k : ℕ) : ℝ := Real.exp (k+1 : ℝ) * k

variable {K : Finset ℕ} {b : ℕ → ℝ} {h : ℝ}

structure Trail (L : Finset ℕ) (C : Camp b h K L.card) where
  disj : Disjoint K L
  s (i : ℕ) : Schedule C.mesh
  fee (i n : ℕ) :
    Fee (2 * C.rad L.card) C.r (span ((s i).level n)) (reach ((s i).level n)) ((s i).d n)
  route {i j : ℕ} (lt : i < j) (n : ℕ) (v : ℝ) (hv : |v| ≤ span ((s j).level n)) :
    let k := (s j).level n
    ∃ m, |(s j).d n + v - (s i).d m| ≤ C.mesh ∧
      span k ≤ (s i).level m ∧ reach k + Real.exp (span k) * reach k < (s i).level m

theorem Camp.trail {L : Finset ℕ} (C : Camp b h K L.card) (d : Disjoint K L) :
    Nonempty (Trail L C) := by
  choose r hr using fun k ↦
    exists_nat_gt (max (span k) (reach k + Real.exp (span k) * reach k))
  obtain ⟨s,g⟩ := Schedule.stack C.mesh_pos _
    (fun k ↦ fee (2*C.rad L.card) C.pos (span k) (reach k)) span r
  refine ⟨d,s,fun i n ↦ (g i n).1,?_⟩
  intro i j lt n v hv k
  obtain ⟨m,a,b⟩ := (g j n).2 i lt v hv
  obtain ⟨x,y⟩ := max_lt_iff.mp ((hr k).trans_le (Nat.cast_le (α := ℝ) |>.mpr b))
  exact ⟨m,a,x.le,y⟩

namespace Trail

variable {L : Finset ℕ} {C : Camp b h K L.card} (T : Trail L C)
  {σ τ t : Finset ℕ} (l : Play L σ)

def bed (n : ℕ) : Bed σ :=
  ⟨Fan.star σ _ (min'_mem _ l.1) (Win.scale ((T.s σ.card).level n)), rfl⟩

theorem grows {i j} (le : i ≤ j) :
    (T.bed l i).base.Shrink (T.bed l j).base :=
  Fan.star_shrink _ (Win.scale_mono ((T.s _).mono le))

def add (w : Win) (n : ℕ) : Rack σ :=
  (T.bed l n).add (fun _ ↦ w) ((T.s σ.card).d n)

def piece := T.add l (C.win (L.card - σ.card))
def link := T.add l (C.link (L.card - σ.card))

def row : Cube Area K where
  area t _ := ⨆ n, ((T.piece l n).fan t).area
  anti _ _ h := iSup_mono (fun n ↦ Fan.area_mono ((T.piece l n).anti h))

include T l in
theorem disjoint : Disjoint σ K := T.disj.symm.mono_left l.sub

private theorem add_shrink {i j} {u v : Win} (le : i ≤ j)
    (sm : ∀ x, u (x - (T.s σ.card).d i) ≤ v (x - (T.s σ.card).d j)) :
    ((T.add l u i).fan t).Shrink ((T.add l v j).fan t) := by
  refine ⟨rfl,rfl,fun k hk ↦ ?_⟩
  change (T.add l u i).win k ≤ (T.add l v j).win k
  unfold add
  by_cases h : k ∈ σ
  · rw [Bed.inside _ _ _ h,Bed.inside _ _ _ h]
    exact (T.grows l le).le_win k (mem_erase.mpr ⟨(mem_erase.mp hk).1,h⟩)
  rw [Bed.outside _ _ _ h,Bed.outside _ _ _ h]
  exact sm

theorem right (n) :
    ((T.link l n).fan t).Shrink ((T.piece l (n+1)).fan t) :=
  T.add_shrink l (Nat.le_succ _) (fun _ ↦
    (C.link_eq _ ((T.s _).step n) _).le.trans (min_le_right ..))

private theorem add_meet {i j k} {u v w : Win} (ht : t ⊆ K) (le : i ≤ k)
    (sm : ∀ x, min (u (x - (T.s σ.card).d i)) (v (x - (T.s σ.card).d j)) ≤
      w (x - (T.s σ.card).d k)) :
    ((T.add l u i).fan t).area ⊓ ((T.add l v j).fan t).area ≤
      ((T.add l w k).fan t).area := by
  have d := (T.disjoint l).mono_right ht
  intro D hd
  have hd := Area.mem_inf.mp hd
  rw [Fan.mem_area,Fan.mem_area] at hd
  apply Fan.mem_area.mpr
  refine ⟨hd.1.1,fun x hx ↦ ?_⟩
  obtain ⟨g,a⟩ := (Bed.mask _ _ _ d x).mp (hd.1.2 hx)
  obtain ⟨_,b⟩ := (Bed.mask _ _ _ d x).mp (hd.2.2 hx)
  exact (Bed.mask _ _ _ d x).mpr ⟨(T.grows l le).le.2 g, fun i hi ↦
    (lt_min (a i hi) (b i hi)).trans_le (sm _)⟩

theorem ribbon (ht : t ⊆ K) :
    Ribbon ((T.row l).area t ht)
      (fun n ↦ ((T.piece l n).fan t).area)
      (fun n ↦ ((T.link l n).fan t).area) where
  part n := le_iSup (fun i ↦ ((T.piece l i).fan t).area) n
  cover := le_rfl
  running p q := T.add_meet l ht p (C.between _
    ((T.s _).shift C.mesh_pos p) ((T.s _).shift C.mesh_pos q))
  left _ := Fan.area_mono (T.add_shrink l le_rfl
    (fun _ ↦ C.link_le _ _)).le
  right n := Fan.area_mono (T.right l n).le
  overlap n := T.add_meet l ht le_rfl
    (fun _ ↦ (C.link_eq _ ((T.s _).step n) _).ge)

variable {X : Sys R Area}

theorem add_sharp (p : X.Palm b h) {w : Win} (m : C.r * C.height ≤ w.mass)
    (short : w.Short h) (n) : X.Sharp ((T.add l w n).cube K) := by
  apply p.rack _ (T.disjoint l)
  intro i hi
  unfold add
  rw [Bed.outside _ _ _ (disjoint_right.mp (T.disjoint l) hi)]
  exact ⟨_,le_rfl,short.slide _,by rw [Win.mass_slide]; exact (C.big i hi).trans_le m⟩

theorem sharp (p : X.Palm b h) : X.Sharp (T.row l) :=
  Sys.Sharp.ribbon p.sheaf (fun n ↦ (T.piece l n).cube K)
    (fun n ↦ (T.link l n).cube K)
    (fun _ ht ↦ T.ribbon l ht)
    (fun _ _ n ↦ p.shrinks (T.right l n))
    (T.add_sharp l p (C.mass _) (C.small (by omega)))
    (T.add_sharp l p (C.link_mass _)
      (Win.Short.of_le (C.link_le _) (C.small (by omega))))

theorem bound (ht : t ⊆ K) : (T.row l).area t ht ≤ Area.full (σ ∪ t) :=
  iSup_le fun _ ↦ Fan.area_le_full.mpr Subset.rfl

theorem base : (T.row l).area ∅ (empty_subset _) = Area.full σ := by
  apply le_antisymm
  · exact (T.bound l _).trans (Area.full_anti subset_union_left)
  · exact (Fan.star_scale_cover (min'_mem _ l.1) (T.s σ.card).cofinal).trans
      (iSup_mono (fun n ↦ (Bed.corner (T.bed l n) _ _).ge))

theorem box (many : 1 < σ.card) (ht : t ⊆ K)
    (n : ℕ) {x} (hx : x ∈ ((T.piece l n).fan t).mask) :
    x.Bounds σ (span ((T.s σ.card).level n)) (reach ((T.s σ.card).level n)) := by
  have h := ((Bed.mask _ _ _ ((T.disjoint l).mono_right ht) x).mp hx).1
  exact (Fan.star_bounds _ (Win.scale_bounds _)).box (by positivity) many h

theorem nest (m : Play L τ) (st : σ ⊂ τ) (ht : t ⊆ K) :
    (T.row m).area t ht ≤ (T.row l).area t ht := by
  apply iSup_le
  intro n
  apply Fan.area_le.mpr
  apply (Area.mem_iSup _).mpr
  refine ⟨C.mesh, C.mesh_pos, fun D sub tiny ↦ ?_⟩
  have face : σ ∪ t ⊆ D.face := (union_subset_union st.1 Subset.rfl).trans sub.1
  by_cases h : D.mask.Nonempty
  swap
  · exact ⟨0,Fan.mem_area.mpr ⟨face,fun x hx ↦ (h ⟨x,hx⟩).elim⟩⟩
  have lt := card_lt_card st
  have many : 1 < τ.card := by have := l.1.card_pos; omega
  obtain ⟨y,hy⟩ := h
  let r := σ.min' l.1
  let r' := τ.min' m.1
  have hr : r ∈ τ := st.1 (min'_mem ..)
  have hr' : r' ∈ τ := min'_mem ..
  obtain ⟨k,g,low,high⟩ := T.route lt n _
    ((T.box m many ht n (sub.2 hy)).span r' hr' r hr)
  refine ⟨k,Fan.mem_area.mpr ⟨face,fun x hx ↦ ?_⟩⟩
  have bx := T.box m many ht n (sub.2 hx)
  have span' := bx.span r' hr' r hr
  unfold piece add
  refine reroot (T.bed l k) (T.bed m n) x ((T.disjoint m).mono_right ht)
    st.1 ?_ ?_ (T.fee _ n) span' (bx.high r hr) ?_ ?_ (sub.2 hx)
  · exact fun _ _ ↦ C.margin (by have := card_le_card m.sub; omega)
  · intro _ _ z hz
    exact (C.bounds L.card).range z
      (hz.trans_le (C.mono (Nat.sub_le ..) z))
  · have v := tiny.lag C.mesh_pos hx hy
      (sub.1 (mem_union_left t hr')) (sub.1 (mem_union_left t hr))
    change |(T.s τ.card).d n + x.lag r' r - (T.s σ.card).d k| ≤ C.r
    rw [Real.dist_eq, abs_lt] at v
    have : 3*C.mesh ≤ C.r := by unfold Hall.mesh; linarith [C.pos]
    rw [abs_le] at g ⊢
    constructor <;> linarith only [g,v,this]
  · exact Fan.star_scale_contains _ low high (bx.mono st.1 le_rfl le_rfl)

def bridge : Bridge C.test.plan (Plan.full L) where
  disj := T.disj
  row _ := T.row
  nest l m st _ := T.nest l m st
  land l _ p := iSup_le fun _ ↦
    Bed.land _ _ _ C.firm (T.disjoint l) (fun _ _ ↦ C.mono (Nat.sub_le ..)) p
  base _ := T.base
  bound _ l _ := T.bound l

theorem active (p : X.Palm b h) : T.bridge.Active X :=
  fun _ l ↦ T.sharp l p

theorem spies (p : X.Palm b h) (ne : L.Nonempty) : T.bridge.Spies X := by
  intro i hi
  obtain ⟨j,hj⟩ := ne
  have m := play_one hj
  let k := L.card - ({j} : Finset ℕ).card
  obtain ⟨n,ec⟩ := ((T.s ({j} : Finset ℕ).card).tends.eventually
    (Win.echo_slide (w := C.win k)
      (C.small (by unfold k; omega)) ((mul_pos C.pos C.high).trans_le (C.mass k)) (b j))).exists
  have e : ((T.piece m n).win i).Echo h (b j) := by
    unfold piece add
    rw [Bed.outside _ _ _ (disjoint_right.mp (T.disjoint m) hi)]
    exact ec
  have neq : i ≠ j := by rintro rfl; exact disjoint_left.mp T.disj hi hj
  exact ⟨j,hj,T.bridge.land m _ (play_one hi),
    injective_echo p _ neq e ((T.ribbon m (Play.sub (play_one hi))).part n)
      (C.firm.one i (play_one hi)) _⟩

end Trail
end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
