module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig.Schedule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Measured
import Mathlib.MeasureTheory.Integral.Bochner.Set


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig

open SharedCat Real Filter

variable {ι G : Type} [Group G]
variable {p : Aster ι G → Prop} {ℓ : ℝ} {bw : ι → ℝ} {A B B' : Sample p}


section

open MeasureTheory

private lemma mass_lower (w : Awning) : w.area ≤ w.window.mass :=
  w.window.area_le_mass w.lt.le fun _ h => (w.core (Set.Ioo_subset_Icc_self h)).ge

private lemma mass_upper (w : Awning) : w.window.mass ≤ w.span * w.height := by
  let s := Set.Ioo (w.lo - w.rim) (w.hi + w.rim)
  have zero : ∀ t, t ∉ s → w.window t = 0 :=
    fun _ h => le_antisymm (le_of_not_gt (mt w.pos_iff.mp h)) (w.window.nonneg _)
  rw [Window.mass, ← setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  have k := setIntegral_mono_on w.window.integrable.integrableOn
    (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
    (fun t (_ : t ∈ s) => w.bound t)
  rw [setIntegral_const, volume_real_Ioo_of_le (by linarith only [w.lt,w.rim_pos]),
    smul_eq_mul] at k
  exact k.trans (le_of_eq (by rw [Awning.span]; ring))

private lemma plate (w : Awning) {c D} (supp : ∀ t, 0 < w.window t → t ∈ Set.Icc (-c) (D+c))
    (h : w.height ≤ c) (rim : exp (-(D+c)) ≤ w.rim) : Window.Plate c D w.window :=
  ⟨supp,_,_,_,_,rim,w.pos.le,h,w.apply⟩

private lemma plate_late (w : Awning) : ∀ᶠ c in atTop, Window.Plate c 0 w.window := by
  filter_upwards [eventually_ge_atTop (-(w.lo-w.rim)), eventually_ge_atTop (w.hi+w.rim),
    eventually_ge_atTop w.height, eventually_ge_atTop (-log w.rim)] with c l u h k
  refine plate w (fun t p => ?_) h ?_
  · obtain ⟨a,b⟩ := w.pos_iff.mp p
    exact ⟨(neg_le.mp l).trans a.le,b.le.trans (by simpa)⟩
  · rw [← exp_log w.rim_pos]
    exact exp_le_exp.mpr (by linarith only [k])

end

def Plated (A : Sample p) (c D : ℝ) : Prop :=
  ∀ a, Aster.Plates c D (A.test.val.star a)

/-- Data held fixed, including Δ (chosen sufficiently short). -/
structure Stock (A B : Sample p) (ℓ : ℝ) (bw : ι → ℝ) where
  T : Template A ℓ bw
  area i : i ∈ A.block → (T.core i).area = bw i
  Δ : ℝ
  pos : 0 < Δ
  width i : i ∈ A.block →
    (T.bar i).hi - (T.bar i).lo + (Δ + 2*B.block.card*Δ) < ℓ
  H : ℝ
  hp : 0 ≤ H
  bound : B.test.val.Bounded Δ H
  plates : ∀ᶠ c in atTop, Plated A c 0 ∧ Plated B c 0

namespace Stock

private lemma tiny (b : Base ι G) {δ} (dp : 0 < δ) (dle : δ ≤ ℓ)
    (bw : ι → ℝ) (J : Finset ι) (hj : (↑J : Set ι) ⊆ b.axes) :
    ∃ (M : Tests (b.Short ℓ) J) (r : Bar) (H : ℝ), 0 ≤ H ∧
      M.val.HasTile ℓ bw (fun _ => r) ∧ r.hi-r.lo < δ ∧
      M.val.Bounded δ H ∧ ∀ᶠ c in atTop, Plated M.sample c 0 := by
  obtain ⟨S,w,k⟩ := Stencil.exists_small_finite J.card dp J bw
  let root (a : FaceIx J) : a.val := ⟨_,a.property.2.choose_spec⟩
  let M : Tests (b.Short ℓ) J :=
    ⟨S.mesh G le_rfl root,S.mesh_short _ _ hj (w.trans_le dle)⟩
  obtain ⟨H,h,bnd⟩ := ((eventually_ge_atTop 0).and (Mesh.eventually_bounded
    (b:=b) (M:=M.val) (fun a => (M.property a).1))).exists
  have small := (S.le_width _).trans_lt w
  refine ⟨M,S.bar,H,h,S.mesh_tile le_rfl root (small.trans_le dle) k,?_,?_,?_⟩
  · simp [Stencil.bar]; exact small
  · intro a x hx
    exact ⟨(S.mesh_tight le_rfl root a x hx).mono w.le,(bnd a x hx).2⟩
  · refine eventually_all.mpr fun a => ?_
    exact (plate_late (S.up (J.card-a.val.card)).canopy).mono
      (fun _ plate _ _ _ => plate)

lemma tiny_stock (b : Base ι G) (pos : 0 < ℓ) (hb : ∀ i ∈ b.axes, 0 < bw i)
    (I J : Finset ι) (hi : (↑I : Set ι) ⊆ b.axes) (hj : (↑J : Set ι) ⊆ b.axes) :
    ∃ (A : Tests (b.Short ℓ) I) (B : Tests (b.Short ℓ) J),
      A.val.Firm ℓ bw ∧ B.val.Firm ℓ bw ∧ Nonempty (Stock A.sample B.sample ℓ bw) := by
  let δ := ℓ / (2+2*(J.card : ℝ))
  have dp : 0 < δ := by unfold δ; positivity
  have d : δ + (δ + 2*J.card*δ) = ℓ := by
    linear_combination (mul_div_cancel₀ ℓ (show (2+2*(J.card : ℝ)) ≠ 0 by positivity))
  have le : δ ≤ ℓ := by linarith only [d,dp,show 0 ≤ 2*J.card*δ by positivity]
  obtain ⟨M,r,_,_,tile,w,_,mp⟩ := tiny b dp le bw I hi
  obtain ⟨N,_,H,h,nt,_,bd,np⟩ := tiny b dp le bw J hj
  obtain ⟨T,e,ar⟩ := Template.of_tile (Stage.short b pos) le_rfl (A:=M.sample) _ tile
  exact ⟨M,N,⟨_,tile⟩,⟨_,nt⟩,⟨{
    T := T
    area := fun i h => ar i h (hb i (hi h))
    Δ := δ
    pos := dp
    width := fun i _ => by rw [e]; exact (add_lt_add_left w _).trans_eq d
    H := H
    hp := h
    bound := bd
    plates := mp.and np
  }⟩⟩

variable (S : Stock A B ℓ bw)

def span := S.Δ + 2*B.block.card*S.Δ

lemma span_pos : 0 < S.span := by unfold span; have := S.pos; positivity

/-- A pattern with range near D and collar O(exp(-D)). -/
structure Near (K D : ℝ) (r : Pattern S.T.sail) : Prop where
  nonneg : 0 ≤ D
  rim : r.grid.rim = exp (-D)
  lo : D ≤ r.grid.lo
  hi : r.grid.hi ≤ D + S.span
  small : r.collar ≤ K * exp (-D)

def cost (i) :=
  (S.T.core i).hi - (S.T.core i).lo + 4*(S.T.bar i).height

lemma cost_pos (i) : 0 < S.cost i :=
  add_pos (sub_pos.mpr (S.T.core i).lt) (mul_pos (by norm_num) (S.T.bar i).pos)

/-- Cost conditions, fixed for arbitrarily many plans. -/
structure Budget (K c : ℝ) : Prop where
  nonneg : 0 ≤ c
  span : S.span + 2 ≤ exp c
  band : S.T.bound + S.span ≤ c
  fees i : i ∈ A.block →
    (S.T.bar i).height ≤ c ∧ exp (-c) ≤ (S.T.core i).height ∧ K * S.cost i ≤ exp c
  src : Plated A c 0
  tgt : Plated B c 0

lemma budget (K) : ∃ c, S.Budget K c := by
  have high (x : ℝ) := tendsto_exp_atTop.eventually (eventually_ge_atTop x)
  have low (x : ℝ) (p : 0 < x) : ∀ᶠ c in atTop, exp (-c) ≤ x :=
    (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually (ge_mem_nhds p)
  have fees := (eventually_all_finite A.block.finite_toSet).mpr
    (fun i _ => (eventually_ge_atTop (S.T.bar i).height).and
      ((low _ (S.T.core i).pos).and (high (K * S.cost i))))
  refine Eventually.exists (f:=atTop) ?_
  filter_upwards [eventually_ge_atTop 0,high (S.span+2),
    eventually_ge_atTop (S.T.bound+S.span),fees,S.plates] with c n x y z w
  exact ⟨n,x,y,z,w.1,w.2⟩

namespace Near

variable {S} {K c D : ℝ} {r : Pattern S.T.sail}
    (m : S.Near K D r) (b : S.Budget K c)

include m

lemma short (l : r.grid.Loc) {i} (h : i ∈ A.block) : ShortWind ℓ (r.wind l i) := by
  refine (r.wing l i).short G
    ((r.span_le l h).trans_lt (lt_of_le_of_lt ?_ (S.width i h)))
  change _ ≤ _ + S.span
  linarith only [l.x_mem.2,l.y_mem.1,m.lo,m.hi]

include b

lemma length : (r.grid.len : ℝ) + 1 ≤ exp (D+c) := by
  refine r.grid.length.trans ?_
  rw [m.rim, exp_neg, div_inv_eq_mul, exp_add]
  have z : r.grid.hi-r.grid.lo+2 ≤ exp c := by linarith only [m.lo,m.hi,b.span]
  linarith only [mul_le_mul_of_nonneg_left z (exp_pos D).le, one_le_exp m.nonneg]

lemma plate (l : r.grid.Loc) {i} (h : i ∈ A.block) :
    Window.Plate c D (r.wing l i).window := by
  refine Rig.plate _ (fun t p => ?_)
    ((r.ht_le _ h).trans (b.fees i h).1) ?_
  · exact Set.Icc_subset_Icc (by linarith only [m.lo,m.nonneg,b.band,S.span_pos])
      (by linarith only [m.hi,b.band]) (r.support l h p)
  · rw [Pattern.rim,m.rim]
    exact exp_le_exp.mpr (by linarith only [b.nonneg])

lemma mass (l : r.grid.Loc) (ord : l.Ordinary) {i} (h : i ∈ A.block) :
    (r.wing l i).window.mass - bw i ∈ Set.Icc (exp (-c-D)) (exp (c-D)) := by
  obtain ⟨_,low,hi⟩ := b.fees i h
  rw [← S.area i h]
  constructor
  · rw [sub_eq_add_neg (-c),exp_add,mul_comm]
    exact (mul_le_mul (m.rim ▸ r.rim_le) low (exp_pos _).le r.pos.le).trans
      (le_sub_iff_add_le'.mpr ((r.lower_area l i).trans (mass_lower _)))
  calc
    _ ≤ r.collar * ((S.T.core i).hi - (S.T.core i).lo + 4*(r.wing l i).height) := by
      have u := (mass_upper _).trans
        (mul_le_mul_of_nonneg_right (r.upper_span l i ord) (r.wing l i).pos.le)
      rw [Bar.area, Pattern.ht]
      rw [Pattern.ht] at u
      linarith only [u]
    _ ≤ r.collar * S.cost i :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (r.ht_le _ h) (by norm_num))) r.pos.le
    _ ≤ K * exp (-D) * S.cost i := mul_le_mul_of_nonneg_right m.small (S.cost_pos i).le
    _ ≤ exp (c-D) := by
      rw [mul_right_comm,sub_eq_add_neg,exp_add]
      exact mul_le_mul_of_nonneg_right hi (exp_pos _).le

lemma measured (a : Seat A) (p₀ : Aster.Plates c D a.star.val) :
    (r.tape a).Measured ℓ bw c D := by
  have p₁ (l) (s : Subsets a.J) : Aster.Plates c D (a.star.val.put (r.wind l) s.val) :=
    Aster.put_leaves (P:=fun _ w => ∀ g, Window.Plate c D (w g)) p₀
      (fun _ hi _ => m.plate b l (a.sub (s.property hi)))
  refine {
    thread := fun s => ?_
    piece := fun k =>
      ⟨(r.large a).piece k,fun _ hi => m.mass b _ (r.grid.ord_pt k) (a.sub hi),
        p₁ (r.grid.pt k)⟩
    overlap := fun k =>
      ⟨(r.large a).overlap k,fun _ hi => m.mass b _ (r.grid.ord_ov k) (a.sub hi),
        p₁ (r.grid.ov k)⟩
  }
  let star l := a.star.val.put (r.wind l) s.val
  have pc : p (star r.grid.cover) :=
    S.T.append a.star (fun i => (r.wing r.grid.cover i).window)
      _ (s.property.trans a.sub) (fun _ hi => m.short _ (a.sub (s.property hi)))
  have tr (l) : Trim (star r.grid.cover) (star l) :=
    Aster.put_trim _ fun i _ => r.le_cover l i
  exact {
    length := m.length b
    piece := fun k => p₁ (r.grid.pt k) s
    overlap := fun k => p₁ (r.grid.ov k) s
    dominant := ⟨⟨_,pc⟩,p₁ r.grid.cover s,fun k => tr (r.grid.pt k),fun k => tr (r.grid.ov k)⟩
  }

end Near

/-- Rate chosen to cover root-depth cost and error margins. -/
def rate := max 3 (exp (S.Δ + S.T.bound) * S.H)

/-- Extra constant in comparison seed; and final collar bound. -/
def boost := 4 + B.block.card * S.rate
def top := S.boost + B.block.card * S.rate

lemma le_boost : 1 ≤ S.boost :=
  (show (1:ℝ) ≤ 4 by norm_num).trans (le_add_of_nonneg_right (mul_nonneg
    (by positivity) ((show (0:ℝ) ≤ 3 by norm_num).trans (le_max_left ..))))

structure Far (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  cap : S.top * exp (-D) ≤ S.T.room

lemma eventually_far : ∀ᶠ D in atTop, S.Far D := by
  have t : Tendsto (fun D => S.top * exp (-D)) atTop (nhds 0) := by
    simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul S.top
  filter_upwards [eventually_ge_atTop 0,t.eventually (ge_mem_nhds S.T.pos)] with D n c
  exact ⟨n,c⟩

def stretch : Bool → ℝ
  | false => 0
  | true => S.Δ

def base : Bool → ℝ
  | false => 1
  | true => S.boost

lemma stretch_range (q : Bool) : 0 ≤ S.stretch q ∧ S.stretch q ≤ S.Δ := by
  cases q
  · exact ⟨le_rfl,S.pos.le⟩
  · exact ⟨S.pos.le,le_rfl⟩

lemma base_range (q : Bool) : 1 ≤ S.base q ∧ S.base q ≤ S.boost := by
  cases q
  · exact ⟨le_rfl,S.le_boost⟩
  · exact ⟨S.le_boost,le_rfl⟩

lemma max_collar (q D) :
    S.base q * exp (-D) + B.block.card * (S.rate * exp (-D)) ≤ S.top * exp (-D) := by
  rw [top,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (S.base_range q).2 (exp_pos _).le) le_rfl

/-- q=false: ordinary. q=true: comparison at D (with arrows to ordinary
at D and D+Δ). -/
def plan (q : Bool) {D} (m : S.Far D) : Plan S.T.sail B where
  R := S.Δ
  H := S.H
  Rp := S.pos.le
  Hp := S.hp
  bound := S.bound
  L := D
  U := D + S.stretch q
  le := le_add_of_nonneg_right (S.stretch_range q).1
  extra := 0
  extra_nonneg := le_rfl
  rim := exp (-D)
  rim_pos := exp_pos _
  gap := S.rate * exp (-D)
  margin := mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le
  pay := by
    rw [Pattern.spill,sub_eq_add_neg,exp_add,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le
  seed := S.base q * exp (-D)
  seed_least := le_mul_of_one_le_left (exp_pos _).le (S.base_range q).1
  cap := (S.max_collar q D).trans m.cap

lemma near (q) {D} (m : S.Far D) (a) : S.Near S.top D ((S.plan q m).row a) where
  nonneg := m.nonneg
  rim := rfl
  lo := (S.plan q m).le_lo a ((S.plan q m).unpad rfl a)
  hi := ((S.plan q m).hi_le a).trans (by
    rw [span,← add_assoc]
    exact add_le_add (add_le_add le_rfl (S.stretch_range q).2) le_rfl)
  small := ((S.plan q m).collar_le a).trans (S.max_collar ..)

variable [LinearOrder ι]

lemma measured (q) {D c} (m : S.Far D) (b : S.Budget S.top c) :
    (S.plan q m).join.Measured ℓ bw c D := by
  have h := add_le_add m.nonneg (le_refl c)
  have tape (a) : ((S.plan q m).join.tape a).Measured ℓ bw c D :=
    (S.near q m a).measured b (.row A B a) ((b.tgt a).mono le_rfl h)
  refine ⟨fun x => ?_, tape, fun _ _ l => (S.plan q m).guides l⟩
  induction x using Join.casesMix with
  | source s =>
    rw [Join.art_source]
    have ps := (b.src s).mono le_rfl h
    refine ⟨?_,fun _ => ps,fun _ => ps,A.stars.obj s,ps,fun _ => .refl _,fun _ => .refl _⟩
    change (↑(0:ℕ) : ℝ) + 1 ≤ _
    simpa only [Nat.cast_zero, zero_add] using one_le_exp (add_nonneg m.nonneg b.nonneg)
  | row a s =>
    rw [Join.art_row]
    exact (tape a).thread s

lemma direct {D E} (m : S.Far D) (n : S.Far E)
    (l : D ≤ E) (u : E ≤ D + S.Δ) :
    (S.plan true m).join.Direct (S.plan false n).join := by
  have end_le : E + S.stretch false ≤ D + S.Δ := by simpa [stretch]
  refine Plan.direct _ _ rfl rfl l end_le ?_
  change 1 * exp (-E) + B.block.card * (S.rate * exp (-E)) + exp (-E) +
    2 * exp (-D) ≤ S.boost * exp (-D)
  have h := exp_le_exp.mpr (neg_le_neg l)

  have k : 0 ≤ S.rate := (show (0:ℝ) ≤ 3 by norm_num).trans (le_max_left ..)
  unfold boost
  linarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h k)
    (show (0:ℝ) ≤ B.block.card by positivity)]

include S in
/-- Reindex the comparison join one step back. -/
lemma run : Nonempty (JoinRun A B ℓ bw) := by
  obtain ⟨c,b⟩ := S.budget S.top
  obtain ⟨z,h⟩ := eventually_atTop.mp S.eventually_far
  let D (j : ℕ) := z + S.Δ * j
  have cmp (j) : S.Far (D j) :=
    h _ (le_add_of_nonneg_right (mul_nonneg S.pos.le (by positivity)))
  let d := z + S.Δ
  have dn : 0 ≤ d := add_nonneg (h z le_rfl).nonneg S.pos.le
  let E (j : ℕ) := d + S.Δ * j
  have sh j : D (j+1) = E j := by unfold D E d; push_cast; ring
  have lo j : D j ≤ E j :=
    add_le_add (le_add_of_nonneg_right S.pos.le) le_rfl
  have hi j : E j ≤ D j + S.Δ := by unfold D E d; exact le_of_eq (by ring)
  have ord j : S.Far (E j) := sh j ▸ cmp (j+1)
  have shift {x y} (l : y ≤ x + S.Δ) : c - x ≤ c + S.Δ - y := by linarith only [l]
  have plus x : x ≤ x + S.Δ := le_add_of_nonneg_right S.pos.le
  have up j : E j ≤ D (j+1) + S.Δ := (sh j).ge.trans (plus _)
  exact ⟨{
    c := c + S.Δ
    d := d
    Δ := S.Δ
    c_nonneg := add_nonneg b.nonneg S.pos.le
    d_nonneg := dn
    Δ_pos := S.pos
    comparison := fun j => (S.plan true (cmp j)).join
    ordinary := fun j => (S.plan false (ord j)).join
    cmp := fun j => (S.measured true (cmp j) b).mono (lo j) (shift (hi j))
    ord := fun j => (S.measured false (ord j) b).mono le_rfl (shift (plus _))
    succ := fun j => (S.measured true (cmp (j+1)) b).mono (sh j).le (shift (up j))
    left := fun j => S.direct (cmp j) (ord j) (lo j) (hi j)
    right := fun j => S.direct (cmp (j+1)) (ord j) (sh j).le (up j)
  }⟩

end Stock

theorem join_run [LinearOrder ι] (b : Base ι G)
    {ℓ : ℝ} (pos : 0 < ℓ) {bw : ι → ℝ} (hb : ∀ i ∈ b.axes, 0 < bw i)
    (I J : Finset ι) (hi : (↑I : Set ι) ⊆ b.axes) (hj : (↑J : Set ι) ⊆ b.axes) :
    ∃ (A : Tests (b.Short ℓ) I) (B : Tests (b.Short ℓ) J),
      A.val.Firm ℓ bw ∧ B.val.Firm ℓ bw ∧ Nonempty (JoinRun A.sample B.sample ℓ bw) := by
  obtain ⟨A,B,a,c,⟨S⟩⟩ := Stock.tiny_stock b pos hb I J hi hj
  exact ⟨A,B,a,c,S.run⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rig
