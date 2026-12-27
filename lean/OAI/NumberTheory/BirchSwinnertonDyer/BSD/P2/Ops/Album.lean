module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Master.Stations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Resolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Cert


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops


open Classical Spectrum AddMonoidAlgebra

section

variable {d : Type} {R : Type*} [CommRing R] [Algebra ℚ R]
variable {f : Filtration d R} {D : Finset d} {N : ℕ}

lemma sparse_neg_idx (hN : 0 < N) {x} (hx : ∀ i ∉ D, x i = 0) {a}
    (h : f.Has a (pointBox (-x))) :
    Sparse f N D (pointBox (-x)) 1 (single (-idx N x) a) := by
  let y := loc N (idx N x)
  have h₀ : pointBox (x-y) ≤ window N 1 := by
    have := add_le_add (le_tile_idx hN x) (le_refl (pointBox (loc N (-idx N x))))
    rw [tile_sub_loc,loc_neg,pointBox_add_pointBox,← sub_eq_add_neg] at this
    exact this.trans tile_zero_le
  have h₁ : pointBox (-(x-y)) ≤ window N 1 := by
    rw [window, Box.point_le_ball (by positivity)] at h₀ ⊢
    simpa only [Pi.neg_apply,abs_neg] using h₀
  refine Sparse.single ⟨fun _ i hi => by simp [idx,hx i hi],fun _ => ?_,h.mono ?_,h⟩
  · rw [loc_neg]
    simpa [sub_eq_add_neg] using add_le_add (le_refl (pointBox (-x))) h₀
  · rw [loc_neg]
    simpa only [pointBox_add_pointBox, show -y + -(x-y) = -x by abel] using
      add_le_add (le_refl (pointBox (-y))) h₁

end

open _root_.CategoryTheory CategoryTheory SharedCat
variable {I K : Type} [Fintype I] [Fintype K] {z : Ribbon}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C]
variable {m : Medium C} (s : Master z I K m)

omit [Fintype I] [Fintype K] in
lemma negate_box_point (x) :
    -Ctx.box (z:=z) (pointBox (d:=Coord I K) x) = Ctx.box (pointBox (-x)) := by
  rw [neg_eq_iff_add_eq_zero,← Ctx.box_add]
  simp

namespace Master

def unit (j p) := (s.tick_unit j p).unit

@[simp] lemma val_unit (j p) : (s.unit j p).val = s.tick j p := rfl

namespace Request.Resolution

variable {s} {N : ℕ} {q : s.Request} (r : q.Resolution N)

/-- Raw clipped pieces, stamped. -/
def raw (k : q.Packet) : Laurent (Coord I K) s.A :=
  ∑ a : q.Cell N k, single a.val (r.x ⟨k,a⟩)

lemma coeff (f : Addr (Coord I K) →+ Addr (Coord I K)) (T : Finset q.Packet) (a) :
    (reAddr f (∑ k ∈ T, r.raw k)).coeff a = ∑ v ∈ q.line N f T a, r.x v := by
  simp only [raw,line,map_sum,reAddr_single,coeff_sum,Finsupp.coe_finsetSum,
    Finset.sum_apply,coeff_single,Finsupp.single_apply,Finset.sum_filter,bunch,Finset.sum_sigma]

lemma eq (f : Addr (Coord I K) →+ Addr (Coord I K)) (T T' : Finset q.Packet)
    (he : ∀ a, q.rules N (q.line N f T a) (q.line N f T' a)) :
    reAddr f (∑ k ∈ T, r.raw k) = reAddr f (∑ k ∈ T', r.raw k) := by
  ext a
  rw [coeff,coeff,r.sat _ _ (he a)]

/-- Raw with inverse tag on leaf inputs. -/
def inputs : q.Packet → Laurent (Coord I K) s.A
  | .inl i => r.raw (.inl i)
  | .inr i => r.raw (.inr i) * single 0 ((s.unit (q.gate i).j (q.gate i).p)⁻¹).val

lemma sparse_inputs (hN : 0 < N) (k) :
    Sparse s.f N q.D (q.box k) 1 (r.inputs k) := by
  rcases k with i|i
  · rw [inputs,raw]
    refine Sparse.sum fun a _ => Sparse.single (Spot.of_cell hN (q.on_box _) (q.range ⟨.inl i,a⟩) ?_)
    exact (r.fits ⟨.inl i,a⟩).bounds le_rfl
  · rw [inputs,raw,Finset.sum_mul]
    refine Sparse.sum fun a _ => ?_
    rw [single_mul_single,add_zero]
    refine Sparse.single (Spot.of_cell hN (q.on_box _) (q.range ⟨.inr i,a⟩) ?_)
    let j := (q.gate i).j
    let p := (q.gate i).p
    let c := Ctx.only j p.center
    have hu : s.Fits (s.unit j p) c := s.tick_fits j p
    refine ((r.fits ⟨.inr i,a⟩).mul
      (hu.inv (Ctx.flat_only (Extent.width_center _)))).bounds ?_
    exact (add_neg_cancel_right (Ctx.box (q.piece ⟨.inr i,a⟩)) c).le

def divisor : Laurent (Coord I K) s.A :=
  single (-idx N q.x) (r.anchor.unit⁻¹).val

/-- Stamp at cell minus corner; coefficient divided by the head value. -/
def play (k) := r.inputs k * r.divisor

lemma sparse (hN : 0 < N) (k) :
    Sparse s.f N q.D (q.shift k) 2 (r.play k) := by
  have hu : s.Fits r.anchor.unit (Ctx.box (pointBox q.x)) := by
    rw [← q.tag_start hN]
    exact r.fits _
  refine (r.sparse_inputs hN k).mul (sparse_neg_idx hN q.here.off ?_)
  exact (hu.inv (Ctx.flat_pointBox _)).bounds (negate_box_point _).le

lemma play_links : q.t.c.Linked (fun i => r.play (.inl i)) := by
  intro i S hi
  have h := r.eq (AddMonoidHom.id _) _ _ (rules.link i S hi)
  rw [reAddr_id,reAddr_id,pins,Finset.sum_map,Finset.sum_singleton] at h
  simp only [play,inputs,h,← Finset.sum_mul]
  rfl

lemma play_head : r.play (.inl .head) = 1 := by
  have h : r.raw (.inl .head) = single (idx N q.x) (r.anchor.unit.val) :=
    q.head_sum _
  rw [play,inputs,divisor,h,single_mul_single,Units.mul_inv,add_neg_cancel]
  rfl

lemma play_leaf (i : q.Leaf) :
    let u := row (q.gate i).j
    reAddr u (r.play (.inl (q.leafPin i))) =
      single 0 (s.tick (q.gate i).j (q.gate i).p) * reAddr u (r.play (.inr i)) := by
  intro u
  have h := r.eq u _ _ (rules.leaf i)
  rw [Finset.sum_singleton,Finset.sum_singleton] at h
  rw [play,play,inputs,inputs,map_mul,map_mul,map_mul,reAddr_single,map_zero,h,← mul_assoc]
  refine congrArg (· * reAddr u r.divisor) ?_
  rw [mul_left_comm,single_mul_single,← s.val_unit,Units.mul_inv,add_zero]
  exact (mul_one _).symm

end Request.Resolution

/-- The unit in the arithmetic product equation, or its inverse. -/
def factor (j p q) (back : Bool) :=
  let u := (s.unit j p * s.unit j q) * (s.unit j (p+q))⁻¹
  if back then u⁻¹ else u

lemma unit_fits (j p) : s.Fits (s.unit j p) (.only j p.center) :=
  s.tick_fits j p

lemma factor_fits (j p q back) : s.Fits (s.factor j p q back) 0 := by
  have eq : Ctx.only j p.center + Ctx.only j q.center = Ctx.only j (p+q).center := by
    funext i
    rcases eq_or_ne i j with rfl|ne
    · simp [Extent.center_add]
    · simp [ne]
  have h := ((s.unit_fits j p).mul (s.unit_fits j q)).mul
    ((s.unit_fits j (p+q)).inv (Ctx.flat_only (Extent.width_center _)))
  rw [eq,add_neg_cancel] at h
  have h' : s.Fits (s.factor j p q false) 0 := h
  cases back
  · exact h'
  have hi := h'.inv (by intro; simp)
  rw [neg_zero] at hi
  exact hi

lemma unit_center (j p) : s.unit j p.center = s.unit j p :=
  Units.ext (s.tick_center j p)

lemma factor_center (j p q back) : s.factor j p.center q.center back = s.factor j p q back := by
  simp [factor,← Extent.center_add,s.unit_center]

lemma factor_inv (j p q) :
    (s.factor j p q false).val * (s.factor j p q true).val = 1 :=
  Units.mul_inv (s.factor j p q false)

lemma factor_mul (j p q) :
    s.tick j p * s.tick j q = s.tick j (p+q) * (s.factor j p q false).val := by
  change _ = _ * (s.tick j p * s.tick j q * ((s.unit j (p+q))⁻¹).val)
  rw [mul_left_comm (s.tick j (p+q)),← s.val_unit j (p+q),Units.mul_inv,mul_one]

omit [Fintype I] [Fintype K] in
lemma single_axis (j : Coord I K) (x : ℝ) :
    pointBox (Pi.single j x) = Box.only j (NonemptyInterval.pure x) := by
  funext i; rcases eq_or_ne i j with rfl|ne <;> simp [*]

lemma bar_back (j t) :
    s.f.Has ((s.unit j (.bar t t))⁻¹).val (pointBox (Pi.single j (-t))) := by
  apply ((s.unit_fits j (.bar t t)).inv (Ctx.flat_only (Extent.width_center _))).bounds
  rw [Pi.single_neg,← negate_box_point,single_axis,Ctx.box_only,Extent.center_bar]
  exact le_rfl

variable {N : ℕ}

/-- The two choices on mesh N: arithmetic subdivisions, request resolutions. -/
structure Album (N : ℕ) where
  pos : 0 < N
  y : (j : Coord I K) → (p : Extent z (slotKind j)) → ↥(rangeCuts N p.price) → s.A
  bounds (j p i) : s.board.Bounds (y j p i) (Box.only j (clipInto p.price (cell N i)))
  eq (j p) : s.tick j p = ∑ i, y j p i
  take (q : s.Request) : q.Resolution N

lemma album (hN : 0 < N) : Nonempty (s.Album N) := by
  choose y h e using fun j p => s.tick_split j p N hN
  exact ⟨hN,y,h,e,fun q => Classical.choice (q.resolve hN)⟩

namespace Album

variable {s} (a : s.Album N)

def split (j : Coord I K) (p : Extent z (slotKind j)) : Laurent (Coord I K) s.A :=
  ∑ i, single (Pi.single j i.val) (a.y j p i)

lemma aug_split (j p) : aug (a.split j p) = s.tick j p := by simp [split,a.eq]

lemma sparse_split (j p) : Sparse s.f N {j} (Box.only j p.price) 1 (a.split j p) := by
  refine Sparse.sum fun i _ => Sparse.single (Spot.of_cell a.pos
    (Box.on_only (Finset.mem_singleton_self _)) ?_ ?_)
  · refine mem_rangeTiles.mpr fun k => ?_
    rcases eq_or_ne k j with rfl|ne
    · simpa using (Finset.mem_filter.mp i.property).1
    · simp [ne,rangeCells]
  · apply (a.bounds j p i).mono
    intro k
    rcases eq_or_ne k j with rfl|ne
    · simp [Box.clip]
    · simpa [Box.clip,ne] using
        (clipInto_self (show (0 : NonemptyInterval ℝ) ≤ seg 0 (1/(N:ℝ)) from
          ⟨le_rfl,le_max_right ..⟩)).ge

def lift : s.Letter → Laurent (Coord I K) s.A
  | .tag j p _ => a.split j p
  | .reverse i k t =>
      atPoint N (Pi.single (i,some k) (-t)) ((s.unit (i,some k) (.bar t t))⁻¹).val
  | .law i p q _ _ back => atPoint N 0 (s.factor (i,none) p q back).val
  | .cell q k => (a.take q).play k

lemma sparse_lift (v) : Sparse s.f N v.slots v.shift 2 (a.lift v) := by
  cases v with
  | tag j p _ => exact (a.sparse_split j p).mono subset_rfl le_rfl (by decide)
  | reverse =>
    rw [Letter.shift,← single_axis,lift]
    refine (sparse_atPoint a.pos ?_ (s.bar_back _ _)).mono subset_rfl le_rfl (by decide)
    rw [single_axis]
    exact Box.on_only (Finset.mem_singleton_self _)
  | law i p q _ _ back =>
    rw [lift,Letter.shift,← pointBox_zero]
    refine (sparse_atPoint a.pos Box.on_zero ?_).mono subset_rfl le_rfl (by decide)
    exact (s.factor_fits _ _ _ _).bounds Ctx.box_zero.ge
  | cell q k => exact (a.take q).sparse a.pos k

lemma bead (j p) : aug (a.lift (s.bead j p)) = s.tick j p :=
  (a.aug_split j p.center).trans (s.tick_center j p)

lemma row_letter {v j b} (e : v.slots = {j}) (h : aug (a.lift v) = b) :
    reAddr (row j) (a.lift v) = singleZeroRingHom b := by
  have := a.sparse_lift v
  rw [e] at this
  rw [this.row_singleton,h]

lemma row_bead (j p) :
    reAddr (row j) (a.lift (s.bead j p)) = singleZeroRingHom (s.tick j p) :=
  a.row_letter rfl (a.bead j p)

lemma row_ratio (i p q back) :
    reAddr (row (i,none)) (a.lift (s.ratio i p q back)) =
      singleZeroRingHom (s.factor (i,none) p q back).val :=
  a.row_letter rfl (by rw [ratio,lift,aug_atPoint,s.factor_center])

lemma row_reverse (i k t) :
    reAddr (row (i,some k)) (a.lift (.reverse i k t)) =
      singleZeroRingHom ((s.unit (i,some k) (.bar t t))⁻¹).val :=
  a.row_letter rfl aug_atPoint

open MvPolynomial

lemma var (q : s.Request) (v) : aeval a.lift (q.var v) = (a.take q).play v :=
  aeval_X ..

lemma clean {D p} (e : s.Equation D p) : Clean (aeval a.lift p) := by
  cases e with
  | silence j h =>
    refine .inr ⟨j,?_⟩
    rw [map_sub,map_sub,aeval_X,row_bead,h,map_one,map_one,map_one,sub_self]
  | reverse i k t =>
    refine .inr ⟨(i,some k),?_⟩
    rw [map_sub,map_sub,map_mul,map_mul,aeval_X,aeval_X,row_bead,row_reverse,
      ← map_mul,← s.val_unit,Units.mul_inv,map_one,map_one,map_one,sub_self]
  | unit i p q =>
    refine .inr ⟨(i,none),?_⟩
    rw [map_sub,map_sub,map_mul,map_mul,aeval_X,aeval_X,row_ratio,row_ratio,← map_mul,
      s.factor_inv,map_one,map_one,map_one,sub_self]
  | law i p q =>
    refine .inr ⟨(i,none),?_⟩
    simp only [map_sub,map_mul,aeval_X,row_bead,row_ratio]
    rw [← map_mul,← map_mul,s.factor_mul _ p q,sub_self]
  | link q i S h =>
    left
    simp only [map_sub,map_sum,var]
    exact sub_eq_zero.mpr ((a.take q).play_links i S h)
  | head q =>
    left
    rw [map_sub,var,(a.take q).play_head,map_one,sub_self]
  | leaf q i =>
    refine .inr ⟨(q.gate i).j,?_⟩
    simp only [map_sub,map_mul,aeval_X,row_bead]
    exact sub_eq_zero.mpr ((a.take q).play_leaf i)

lemma track : s.riff.Track s.f N a.lift := ⟨a.sparse_lift,a.clean⟩

end Album

def stream (N : ℕ) : s.Letter → Laurent (Coord I K) s.A :=
  if h : 0 < N then (s.album h).some.lift else 0

theorem song : s.riff.Song s.f s.stream := by
  intro N hN
  rw [stream,_root_.dite_eq_left hN]
  exact Album.track _

def value (N) (v : s.script.Letter) := aug (s.stream N v)

lemma value_signal (hN : 0 < N) (j p) : s.value N (s.signal.signal j p) = s.tick j p := by
  rw [value,stream,_root_.dite_eq_left hN]
  exact Album.bead _ _ _

lemma value_bounds (hN : 0 < N) (v) :
    s.board.Bounds (s.value N v) (s.script.shift v) :=
  ((s.song _ hN).sparse v).has

lemma value_rel (hN : 0 < N) (e) :
    MvPolynomial.aeval (s.value N) (s.script.rel e) = 0 :=
  (s.song _ hN).rel e

theorem value_batch : Letterbox s.script s.signal.soft s.step s.value :=
  s.song.batch s.step

end Master

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
