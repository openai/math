module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Floor

/-! # Routing on a shelf

One shelf slot per logical cell. Read/write rectangular books, and
transfer operands to and from dedicated scratch lanes where arithmetic
can be performed.
Finally, fit the whole system into a bay as per `Space`, with an
additional, embedded bay for product instructions. These are
the pieces that go into the compiler (`Issue`), on the combinatorial
and spatial side.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity.Book

open Floor Function Set

open Probe

variable {p : Floor} {I A B C J : Type}

namespace Floor

section
variable [Addr A]

/-- Unlabeled layout: shifted shape in the cube. -/
structure Form (p : Floor) (s : A → Site) : Prop where
  shape : ∃ (u : Shape A p.w) (b : Site), ∀ a, s a = b + u.write a
  cube a : Cube p.w (s a)

/-- A window exposes a book in a row of sockets: one core lane,
translated shape with at least one spare bit position. -/
structure Window (x : A → p.Socket) : Prop where
  form : Form p (Prod.snd ∘ x)
  lane : ∃ l, ∀ a, (x a).1 = l
  slim : width A < 3 * p.w

namespace Form

theorem of_shape (u : Shape A p.w) : Form p u.write :=
  ⟨⟨u, 0, fun _ => (zero_add _).symm⟩, u.cube⟩

variable {s : A → Site}

theorem ok (h : Form p s) : ArrayOK p s :=
  let ⟨u, _, e⟩ := h.shape
  ⟨fun i j g => u.write_inj (add_left_cancel (((e i).symm.trans g).trans (e j))), h.cube⟩

theorem mask (h : Form p s) : Mask p.toParam (range s) := by
  obtain ⟨u, b, e⟩ := h.shape
  rw [funext e]
  exact Mask.shape u (by simpa [e] using h.cube (first A))

theorem add (h : Form p s) (k : Site) (hk : ∀ a, Cube p.w (s a + k)) :
    Form p (fun a => s a + k) :=
  let ⟨u, b, e⟩ := h.shape
  ⟨⟨u, b + k, fun a => by rw [e, add_right_comm]⟩, hk⟩

variable [Fintype C] [Fintype A]

theorem center (h : Form p s) (P : Panel p C) :
    ∃ u : Shape A p.w, Glide 1 (P.one u.write) (P.one s) :=
  let ⟨u, b, e⟩ := h.shape
  ⟨u, P.shift (P.ready_one (array_shape u)) (P.ready_one h.ok)
    (fun _ => b) (fun a => (e a).trans (add_comm ..))⟩

theorem glide (P : Panel p C) (hs : Form p s) {t : A → Site} (ht : Form p t)
    (hw : width A < 3 * p.w) :
    Glide (1 + p.changeCost + 1) (P.one s) (P.one t) :=
  let ⟨_, h⟩ := hs.center P
  let ⟨_, g⟩ := ht.center P
  (h.rev.seq (P.change _ _ hw)).seq g

end Form
end

/-! ## Panel access -/

/-- Cost of one side of `touchBook`: relabel, swap into a tray lane. -/
def layer (p : Floor) := 1 + p.testCost
def touch (p : Floor) := (p.layer + 1) + p.layer
def accessCost (p : Floor) := p.touch + (1 + p.changeCost + 1)

def splitPairs : Pair A ≃ A ⊕ A where
  toFun := pair .inl .inr
  invFun := Sum.elim rx tx
  left_inv := by rintro ⟨a, i⟩; fin_cases i <;> rfl
  right_inv := by rintro (_|_) <;> rfl

def peel : Pair A ⊕ C ≃ A ⊕ A ⊕ C :=
  (splitPairs.sumCongr (.refl _)).trans (Equiv.sumAssoc ..)

theorem Glide.relabel [Fintype A] [Fintype C]
    {s : C → p.Socket} {t : A → p.Socket} {n} (e : A ≃ C)
    (g : Glide n (s ∘ e) t) (r : C → Row I) (v : A → Row I)
    (he : ∀ a, r (e a) = v a) :
    Play (1 + n) s t r v ∧ Play (1 + n) t s v r := by
  refine ⟨(Play.relabel _ e.bijective (fun a => ⟨rfl, he a⟩)).seq (g.go v), ?_⟩
  rw [add_comm]
  refine (g.back v).seq (Play.relabel _ e.symm.bijective (fun c => ?_))
  rw [← he, comp_apply, e.apply_symm_apply]
  exact ⟨rfl, rfl⟩

namespace Panel
variable [Fintype C] (P : Panel p C)
variable [Addr A] [Fintype A] (x : A → C) {s : A → Site}

/--
Touch a book exposed by a window in P.rest. Our two states:
* A blank pair of lanes. Access the book by swapping into lane 0.
* A row vector array in lane 0. Access the book by swapping into lane 1.
After the swap we can transition from first to second by copying
(read), or from second to first by erasing the book in lane 1
(write).
-/
private theorem touchBook (hs : Form p s) (l : p.Core)
    (h : ∀ a, P.rest (x a) = (l, s a))
    (r : C → Row I) :
    Play p.touch P.rest (P.one s) r (Sum.elim (r ∘ x) r) ∧
      ∀ v, Play p.touch (P.one s) P.rest (Sum.elim v r) (extend x v r) := by
  classical
  have hx : Injective x := fun a b he =>
    hs.ok.1 (Prod.mk.inj (by rw [← h a, ← h b, he])).2
  have spare i : l ≠ P.lane i := by simpa [h] using P.spare (x (first A)) i

  let Z := {c // c ∉ range x}
  let e : A ⊕ Z ≃ C :=
    ((Equiv.ofInjective x hx).sumCongr (.refl _)).trans (Equiv.sumCompl _)
  let Q : Panel p Z := {
    lane := P.lane
    rest := P.rest ∘ Subtype.val
    ready := ⟨P.ready.1.comp Subtype.val_injective, fun _ => P.ready.2 _⟩
    spare := fun _ => P.spare _ }

  have stays (c : Z) i (hc : (P.rest c).2 ∈ range s) :
      Equiv.swap l (P.lane i) (P.rest c).1 = (P.rest c).1 := by
    obtain ⟨a, ha⟩ := hc
    refine Equiv.swap_apply_of_ne_of_ne (fun g => ?_) (P.spare _ _)
    exact c.prop ⟨a, P.ready.1 ((h a).trans (Prod.ext g.symm ha))⟩

  let pass i (a b : p.Socket) :=
    (a.2 ∈ range s → b = (Equiv.swap l (P.lane i) a.1, a.2)) ∧
    (a.2 ∉ range s → b = a)
  have park i (c : Z) : pass i (P.rest c) (P.rest c) :=
    ⟨fun hc => Prod.ext (stays c i hc).symm rfl, fun _ => rfl⟩
  have move i a : pass i (P.rest (x a)) (P.lane i, s a) := by
    rw [h a]
    exact ⟨fun _ => Prod.ext (Equiv.swap_apply_left ..).symm rfl,
      fun g => (g ⟨a, rfl⟩).elim⟩

  let d := peel.trans ((Equiv.refl A).sumCongr e)
  have little : Glide p.testCost (P.rest ∘ e) (Q.one s) := by
    refine Glide.swap hs.mask l (P.lane 0) ?_
    rintro (a|c)
    · exact move 0 a
    · exact park 0 c
  have big : Glide p.testCost (P.one s ∘ d) (Q.two s) := by
    refine Glide.swap hs.mask l (P.lane 1) ?_
    rintro (⟨a, i⟩|c)
    · fin_cases i
      · have he := Equiv.swap_apply_of_ne_of_ne (spare 0).symm
          (P.lane.injective.ne (by decide : (0 : Fin 2) ≠ 1))
        exact ⟨fun _ => Prod.ext he.symm rfl, fun _ => rfl⟩
      · exact move 1 a
    · exact park 1 c

  let data := r ∘ x
  let rz : Z → Row I := r ∘ Subtype.val
  constructor
  · exact
      ((little.relabel e r (Sum.elim data rz) (by rintro (_|_) <;> rfl)).1.seq
        (Q.copy hs.ok data rz)).seq
        (big.relabel d _ _ (by
          rintro (⟨_, i⟩|_)
          · fin_cases i <;> rfl
          · rfl)).2
  · intro v
    have g := little.relabel e (extend x v r) (Sum.elim v rz) (by
      rintro (a|c)
      · exact hx.extend_apply ..
      · exact extend_apply' _ _ _ c.prop)
    have u := big.relabel d (Sum.elim v r) (Sum.elim (pair v data) rz) (by
      rintro (⟨_, i⟩|_)
      · fin_cases i <;> rfl
      · rfl)

    have erase : Play 1 (Q.two s) (Q.one s) (Sum.elim (pair v data) rz) (Sum.elim v rz) := by
      refine Play.erase Device.fetch ?_ (· ≠ Q.lane 1) ?_ ?_
      · exact (show LeftInverse Device.bus Device.fetch from by rintro (_|_) <;> rfl).injective
      · rintro (⟨a, i⟩|c)
        · simp [mem_range, Device.fetch, rx, two, set]
          fin_cases i <;> simp
        · exact iff_of_true ⟨.inr c, rfl⟩ (Q.spare c 1)
      · rintro (_|_) <;> exact ⟨rfl, rfl⟩
    exact (u.1.seq erase).seq g.2

/-- Read/write through a book window; tray layout is arbitrary. -/
theorem access (hx : Window (P.rest ∘ x)) (hs : Form p s) (r : C → Row I) :
    Play p.accessCost P.rest (P.one s) r (Sum.elim (r ∘ x) r) ∧
      ∀ v, Play p.accessCost (P.one s) P.rest (Sum.elim v r) (extend x v r) := by
  obtain ⟨l, hl⟩ := hx.lane
  obtain ⟨read, write⟩ := P.touchBook x hx.form l (fun a => Prod.ext (hl a) rfl) r
  have g := hx.form.glide P hs hx.slim
  refine ⟨read.seq (g.go _), fun v => ?_⟩
  rw [accessCost, add_comm]
  exact (g.back _).seq (write v)

end Panel

def countCost (p : Floor) := p.testCost * p.n

def shareCost (p : Floor) := p.accessCost + p.shrink (3 * p.w) + p.accessCost

def keepCost (p : Floor) := p.countCost + 1 + p.countCost

/-- Uniform route cost (we can always pad). -/
def planCost (p : Floor) := p.shareCost + p.keepCost

end Floor

/-! ## Shelf-wide operations -/

structure Shelf (p : Floor) (C : Type) where
  slot : C → Place
  inj : Injective slot
  narrow : ℕ
  spare : narrow < p.w
  fits c : (slot c).Fits narrow p.n

namespace Shelf

variable (S : Shelf p C)

/-- A book pointer is u : A → C. OK when its compound layout is
rectangular. -/
abbrev OK [Addr A] (u : A → C) := Rect (S.slot ∘ u)

theorem wide (c) : (S.slot c).Fits p.w p.n :=
  ⟨(S.fits c).1, Cube.mono S.spare.le (S.fits c).2⟩

def lane (c : C) : Fin p.n := ⟨(S.slot c).lane, (S.fits c).1⟩

def loc (u : A → C) (a : A) : Site := (S.slot (u a)).site

/-- Deflection for a book sent to the multiplication chamber.
Added in site coordinates. -/
def here (u : A → C) (k : Site) (a : A) : Site := S.loc u a + k

def rack (c : C) : p.Socket := (.inl (S.lane c), (S.slot c).site)

def panelAt (k : Fin 2 ↪ Fin 3) : Panel p C where
  rest := S.rack
  ready := ⟨fun _ _ h => S.inj (by
    simp [rack, lane] at h
    exact congrArg₂ Place.mk h.1 h.2), fun c => (S.wide c).2⟩
  lane := k.trans Embedding.inr
  spare _ _ := by simp [rack]

def panel := S.panelAt Fin.castSuccEmb

theorem ready : Ready S.rack := S.panel.ready

section
variable {S} [Addr A] {x : A → C}

theorem ok_inj (h : S.OK x) : Injective x :=
  h.injective.of_comp

theorem window (h : S.OK x) : Window (S.rack ∘ x) := by
  obtain ⟨_, _, s, _⟩ := h.fits (fun a => S.fits (x a))
  obtain ⟨l, b, t, hl, _, e⟩ := h.fits (fun a => S.wide (x a))
  exact ⟨⟨⟨t, b, fun a => congrArg Place.site (e a)⟩, fun _ => (S.wide _).2⟩,
    ⟨.inl ⟨l, hl⟩, fun a => congrArg Sum.inl (Fin.ext (congrArg Place.lane (e a)))⟩,
    s.width_le.trans_lt (Nat.mul_lt_mul_of_pos_left S.spare (by decide))⟩

variable [Fintype C] [Fintype A]

/-- Mean (fine to coarse) and broadcast (coarse to fine). -/
theorem share [Addr B] [Fintype B] {f : A → B} (hf : Proj f)
    (hx : S.OK x) {y} (hy : S.OK y) (r : C → Row I) :
    Play p.shareCost S.rack S.rack r (extend y (avg f (r ∘ x)) r) ∧
    Play p.shareCost S.rack S.rack r (extend x ((r ∘ y) ∘ f) r) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hf.width_le
  obtain ⟨s, _⟩ := (window hx).form.shape
  obtain ⟨t, _, _, b, a⟩ := S.panel.matching r s hf m hm
  have h : m ≤ 3 * p.w := by have := s.width_le; omega
  have hl : p.shrink m ≤ p.shrink (3 * p.w) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have cost : p.accessCost + p.shrink m + p.accessCost ≤ p.shareCost := by unfold shareCost; omega
  obtain ⟨rx, wx⟩ := S.panel.access x (window hx) (Form.of_shape s) r
  obtain ⟨ry, wy⟩ := S.panel.access y (window hy) (Form.of_shape t) r
  exact ⟨((rx.seq (a _)).seq (wy _)).le cost,
    ((ry.seq (b _)).seq (wx _)).le cost⟩

theorem finish (hx : S.OK x) {s} (hs : Form p s) (r : C → Row I) (v : A → Row I) :
    Play p.planCost (S.panel.one s) S.rack (Sum.elim v r) (extend x v r) :=
  ((S.panel.access x (window hx) hs r).2 v).le (by unfold planCost shareCost; omega)

/-- Copy operands to paired tray lanes. -/
theorem prep (hx : S.OK x) {y} (hy : S.OK y) {s} (hs : Form p (s : A → Site))
    (r : C → Row I) :
    Play p.planCost S.rack (S.panel.two s) r (Sum.elim (r ∘ pair x y) r) := by
  let P := S.panelAt (Fin.succEmb _)
  have hy := (P.access y (window hy) hs r).1
  let Q : Panel p (A ⊕ C) := {
    rest := P.one s
    ready := P.ready_one hs.ok
    lane := (Fin.succAboveEmb (1 : Fin 3)).trans Embedding.inr
    spare := by
      rintro (a|c) i
      · fin_cases i <;> exact Sum.inr_injective.ne (by dsimp; decide)
      · exact Sum.inl_ne_inr }
  have hx := (Q.access (Sum.inr ∘ x) (window hx) hs (Sum.elim (r ∘ y) r)).1
  refine ((hy.seq hx).seq (Play.relabel _ peel.bijective ?_)).le
    (by unfold planCost shareCost keepCost; omega)
  rintro (⟨_, i⟩|_)
  · fin_cases i <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

end

theorem repeatBook [Fintype C] {t : C → C} (h : Repeat S.slot t) (r : C → Row I) :
    Play p.shareCost S.rack S.rack r (r ∘ t) := by
  cases h with
  | refl => exact Move.refl.le (Nat.zero_le _)
  | @fan A B _ _ f x d h =>
    obtain ⟨hg, hx, hd⟩ := h
    let := Fintype.ofInjective x (ok_inj hx)
    let := Fintype.ofInjective d (ok_inj hd)
    have eq : r ∘ extend d (x ∘ f) id = extend d ((r ∘ x) ∘ f) r := by
      funext i
      dsimp only [Function.comp_apply, extend]
      split <;> rfl
    rw [eq]
    exact (share hg hd hx r).2

/-! ## Clear the shelf except for selected cells

For each lane's packets, reversibly count (in the lane register)
how many rectangles contain this place. Keep exactly the lanes
showing nonzero count; uncompute.
-/

private theorem regionWord {U : Set Place} (h : Regions p.n U)
    (hu : ∀ z ∈ U, z.Fits p.w p.n) (lane : p.Core → ℕ) :
    ∃ g : Site → Equiv.Perm p.Lane, Word p.toParam p.countCost g ∧
      ∀ z, Cube p.w z → ∀ i, (g z (key i)).2.2 ≠ 0 ↔ (⟨lane i, z⟩ : Place) ∈ U := by
  obtain ⟨k, hk, r, rfl, hr⟩ := h
  let a i y : p.Lane := (0, i, y)
  let b j z i : p.Count := miss ((⟨lane i, z⟩ : Place) ∉ r j)
  obtain ⟨g, w, e⟩ := Word.sums (p := p.toParam) (n := p.testCost) a b (by
    intro j
    obtain ⟨A, _, m, hm, he⟩ := hr j
    obtain ⟨l, d, s, _, hd, hs⟩ := hm.fits (fun a => hu _ (mem_iUnion.mpr ⟨j, he ▸ mem_range_self _⟩))
    let M := range (fun i => d + s.write i)
    let c (flag : Prop) i : p.Count := miss (¬ (l = lane i ∧ flag))
    let add flag : Equiv.Perm (p.Core × p.Count) :=
      { toFun := fun (i, y) => (i, y + c flag i)
        invFun := fun (i, y) => (i, y - c flag i)
        left_inv := by rintro ⟨i, y⟩; simp
        right_inv := by rintro ⟨i, y⟩; simp }
    obtain ⟨g, w, e⟩ := (Mask.shape (p := p.toParam) s hd).reads.control add
    refine ⟨g, w, fun z hz i y => ?_⟩
    have h : c (z ∈ M) i = b j z i := by simp [c, b, he, mem_range, hs, M]
    rw [← h]; exact e z hz (i, y))
  refine ⟨g, w.le (by rw [Fintype.card_fin]; exact Nat.mul_le_mul_left _ hk), fun z hz i => ?_⟩
  rw [show key i = a i 0 from rfl, e z hz]
  change (∑ j, b j z i) ≠ 0 ↔ _
  have hk' : Fintype.card (Fin k) < p.n + 1 := by simpa using Nat.lt_succ_of_le hk
  simp [b, counted hk']

theorem keep [Fintype C] [Fintype J] (u : J → C) (hi : Injective u)
    (h : Regions p.n (range (S.slot ∘ u))) (r : C → Row I) :
    Play p.keepCost S.rack (S.rack ∘ u) r (r ∘ u) := by
  obtain ⟨g, w, e⟩ := regionWord h (by rintro _ ⟨_, rfl⟩; exact S.wide _)
    (Sum.elim Fin.val (fun _ => 0))
  let t := pad ∘ S.rack
  let z c := (g (t c).2 (t c).1, (t c).2)
  have count : Move p.countCost t z r r := Move.permutes w
  have live c : c ∈ range u ↔ (z c).1.2.2 ≠ 0 :=
    have h : (z c).1.2.2 ≠ 0 ↔ S.slot c ∈ range (S.slot ∘ u) :=
      e _ (S.ready.2 c) (S.rack c).1
    by rw [h]; simp [mem_range, S.inj.eq_iff]
  have step : Move 1 z (z ∘ u) r (r ∘ u) := .one
    (Move.erase u hi (·.2.2 ≠ 0) live (fun _ => ⟨rfl, rfl⟩))
  refine (count.seq step).seq (Move.perm w.inv ?_)
  intro i _
  exact Prod.ext ((g _).symm_apply_apply _) rfl

end Shelf
end VorticityPreparation.LocalizedVorticity.Book

/-! ## Fitting two book chambers

One large bay is used for dark wiring and general programming. A
smaller one, set up around a displaced copy of the business cube,
is used only for the emitting product instruction; thus the storage
in the original cube is well outside that seat. The displacement
is in whole sites, so processing slots share the coordinate system
during every phase.

`Space.venue` makes the choice. No added constraint on site bit width
beyond `Space`, even if the number of sites dwarfs `M`: `log₂ V`
still bounds the bit width, so routing time is affordable.
-/

open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book
open Metric Set Floor

/-- Geometry of dark and lit bays, for storage bit-width `w`. -/
structure Joined (c : Caps) (l : Reel) (E : ℝ) (D P : Bay) (w : ℕ) : Prop where
  dark : D.valid c l E
  lit : P.valid c l E
  area : P.Area l ⊆ D.Area l
  clear {s} : Cube w s → ∀ i : ℕ, (i : ℝ) ≤ c.N → ∀ x ∈ P.Area l,
    4 ≤ dist (D.z + point (c.cell E) ⟨i, s⟩) x

/-- A choice of bays, routing configuration, lane enumeration and lit displacement. -/
structure Venue (c : Caps) (l : Reel) (E : ℝ) (D P : Bay)
    (w : ℕ) (f : Floor) (nums : f.Lane → ℕ) (k : Site) : Prop
    extends Joined c l E D P w where
  offset : P.z = D.z + base (c.cell E) k
  room : Garage (D.base c l E) f nums
  booth : Hall (c.cell E) P.R w f.m nums
  spare : w < f.w
  shift {s} : Cube w s → Cube f.w (s + k)
  lane (i : Fin f.n) : nums (key (.inl i)) = i.val
  short : ((f.planCost + 1 : ℕ) : ℝ) ≤ steps c

open scoped Finance
variable {c : Caps} [c.Funds]

/-! ## Resource bounds -/

namespace Fit
open Probe

abbrev tiny (c : Caps) := c.M ^ (1e-12 : ℝ)

structure Cheap (c : Caps) (f : Floor) : Prop where
  lanes : (f.n : ℝ) ≤ tiny c
  bits : (f.w : ℝ) ≤ tiny c
  pitch : (f.m : ℝ) ≤ tiny c

variable {f : Floor}

theorem Cheap.limit (h : Cheap c f) : (f.limit : ℝ) ≤ c.M ^ (1e-10 : ℝ) := by
  unfold Param.limit Param.k
  push_cast
  pay [h.bits, h.pitch]

theorem Cheap.count (h : Cheap c f) :
    (Fintype.card f.Lane : ℝ) ≤ steps c := by
  rw [card_lane]
  unfold Param.area Param.bins Param.tests
  push_cast
  pay [h.lanes, h.bits, h.limit]

theorem Cheap.test (h : Cheap c f) :
    (f.testCost : ℝ) ≤ c.M ^ (1e-8 : ℝ) := by
  unfold testCost Param.time Param.bitTime chainTime gateTime Param.tests
  push_cast
  pay [h.lanes, h.bits, h.limit]

theorem Cheap.short (h : Cheap c f) : ((f.planCost + 1 : ℕ) : ℝ) ≤ steps c := by
  dsimp only [planCost, shareCost, keepCost, accessCost, countCost, touch, layer, shrink,
    changeCost, bitCost]
  push_cast
  pay [h.lanes, h.bits, h.test]

/-- Number lanes injectively, preserving storage lane numbers. -/
theorem Cheap.nums (h : Cheap c f) :
    ∃ nums : f.Lane → ℕ, Function.Injective nums ∧
      (∀ a, (nums a : ℝ) ≤ c.N) ∧
      (∀ i : Fin f.n, nums (key (.inl i)) = i.val) := by
  let slot (i : Fin f.n) : f.Lane := (key (.inl i))
  have inj : Function.Injective slot :=
    fun _ _ e => Sum.inl.inj (key_inj e)
  let t := Fintype.equivFin f.Lane
  have le : f.n ≤ Fintype.card f.Lane := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  obtain ⟨σ, eq⟩ := Equiv.Perm.exists_extending_pair (t ∘ slot) _
    (t.injective.comp inj) (Fin.castLE_injective le)
  refine ⟨Fin.val ∘ σ ∘ t, Fin.val_injective.comp (σ.injective.comp t.injective),
    fun a => ?_, fun i => (congrArg Fin.val (eq i)).trans (Fin.val_castLE le _)⟩
  exact (Nat.cast_le.mpr (σ (t a)).isLt.le).trans (by pay [h.count])

attribute [local trop_rule] Gate.Pay.P Gate.Pay.site_pitch

variable {l : Reel} {E : ℝ}

theorem cheap (he : c.Allows E)
    (hm : (c.cell E).Refinement f.m)
    (hw : (c.cell E).pitch * 2 ^ f.w ≤ c.L)
    (hn : (f.n : ℝ) ≤ tiny c) :
    Cheap c f :=
  ⟨hn, bit_bound (by pay [he, hw]), bit_bound (by pay [he, hm.eqn])⟩

/-! ## Enlarging the routing cube

Choose a site offset on the order of the lit seat diameter in space.
Use a dyadic cube covering storage sites and their translates. -/

abbrev jump (p : Cell) (w : ℕ) := p.pitch * 2 ^ w

def offset (d : ℕ) : Site := fun _ => 2 ^ d

structure Double (l : Reel) (w d : ℕ) : Prop where
  lo : 256 * (2 ^ w * l.m ^ 10) ≤ 2 ^ d
  hi : 2 ^ d ≤ 512 * (2 ^ w * l.m ^ 10)
  le : w ≤ d

theorem choose (hl : 1 ≤ l.m) (w : ℕ) : ∃ d, Double l w d := by
  have hw : (1 : ℝ) ≤ 2 ^ w := one_le_pow₀ (by norm_num)
  obtain ⟨i, ha, hb⟩ := exists_nat_pow_near
    (by pay [hl, hw] : 1 ≤ 256 * (2 ^ w * l.m ^ 10)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨i + 1, hb.le, ?_, ?_⟩
  · rw [pow_succ]; pay [ha, hl, hw]
  · exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      ((le_trans (by pay [hw, hl])) hb.le)

theorem Double.shift {w d : ℕ} (h : Double l w d) {s}
    (hs : Cube w s) : Cube (d + 1) (s + offset d) := by
  intro i
  have := (Cube.mono h.le hs) i
  change 0 ≤ s i + 2 ^ d ∧ s i + 2 ^ d < _
  rw [pow_succ]
  omega

abbrev remote (c : Caps) (E : ℝ) (D : Bay) (w d : ℕ) : Bay where
  z := D.z + base (c.cell E) (offset d)
  R := 8 * jump (c.cell E) w

theorem disp (he : c.Allows E) (d : ℕ) :
    ‖base (c.cell E) (offset d)‖ ∈ Icc (jump (c.cell E) d) (3 * jump (c.cell E) d) := by
  have eq i : |base (c.cell E) (offset d) i| = jump (c.cell E) d := by
    rw [base_apply, offset]
    push_cast
    exact abs_of_pos (mul_pos (by pay [he]) (by positivity))

  exact ⟨(eq 0).symm.trans_le (PiLp.norm_apply_le (base (c.cell E) (offset d)) 0),
    norm_le_three_mul _ (fun i => (eq i).le)⟩

variable {D : Bay} {w n d : ℕ}

theorem joined (hl : 1 ≤ l.m) (h : Space c l E D.z D.R w n)
    (hd : Double l w d) :
    Joined c l E D (remote c E D w d) w ∧ 8 * jump (c.cell E) (d + 1) ≤ D.R := by
  set P := remote c E D w d
  have dis : dist P.z D.z ∈ Icc (jump (c.cell E) d) (3 * jump (c.cell E) d) := by
    rw [show P.z = D.z + base (c.cell E) (offset d) from rfl, dist_self_add_left]
    exact disp h.allows d
  have close : l.seat P.R + dist P.z D.z ≤ l.seat D.R :=
    (add_le_add le_rfl dis.2).trans (by pay [hl, h.allows, h.large, h.room, hd.lo, hd.hi])

  refine ⟨⟨h.fits.clears h.allows, ?_, closedBall_subset_closedBall' close, ?_⟩, ?_⟩
  · refine Reel.Fits.clears ⟨by pay [h.large], lt_of_le_of_lt ?_ h.fits.2⟩ h.allows
    have ht := dist_triangle P.z D.z 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith only [ht, close]
  · intro s hs i hi x hx
    let y := D.z + point (c.cell E) ⟨i, s⟩
    have high : dist D.z y ≤ 4 * jump (c.cell E) w := by
      have := cash (B := ∅) h.allows
      simpa [y] using Sheet.point_norm (p := c.cell E) (s := ⟨i, s⟩) hs hi
    have gap : 4 + 4 * jump (c.cell E) w + l.seat P.R ≤ dist D.z P.z := by
      rw [dist_comm]
      exact le_trans (by pay [hl, h.allows, h.large, hd.lo]) dis.1
    change 4 ≤ dist y x
    change dist x P.z ≤ _ at hx
    linarith only [dist_triangle4 D.z y x P.z, high, gap, hx]
  · rw [jump, pow_succ]
    pay [hl, h.allows, h.large, h.room, hd.lo, hd.hi]

end Fit

variable {D : Bay} {l : Reel} {E : ℝ}

theorem Bay.valid.range (hd : D.valid c l E) (hl : 1 ≤ l.m) : D.R ∈ Icc 1 c.L := by
  have hs : D.R ≤ l.seat D.R := by pay [hd.fits.1, hl]
  have hw := hd.fits.2.le
  have ho : c.outer ≤ c.L := by pay
  exact ⟨hd.fits.1, by linarith only [hs, hw, ho, norm_nonneg D.z]⟩

open Fit

theorem Space.venue (H : Cranes c l) {w n}
    (h : Space c l E D.z D.R w n) :
    ∃ P f nums k, f.n = n ∧ Venue c l E D P w f nums k := by
  have hl := H.good.margin.1
  obtain ⟨d, hd⟩ := Fit.choose hl w
  obtain ⟨m, hm⟩ := h.refinement
  let f : Floor := ⟨⟨d + 1, m⟩, n⟩
  obtain ⟨J, span⟩ := joined hl h hd

  have rd := J.dark.range hl
  have rp := J.lit.range hl
  have hc : Cheap c f :=
    cheap h.allows hm
      (show jump (c.cell E) (d + 1) ≤ c.L from by linarith only [span, rd.1, rd.2]) h.lanes
  obtain ⟨nums, hinj, hb, he⟩ := hc.nums
  have hcard : (Fintype.card f.Lane : ℝ) ≤ c.N ^ (0.001 : ℝ) := by pay [hc.count]
  have hm' : (f.limit : ℝ) ≤ c.N ^ (0.001 : ℝ) := by pay [hc.limit]
  exact ⟨remote c E D w d, f, nums, Fit.offset d, rfl, {
    toJoined := J
    offset := rfl
    room := {
      parts := H.parts J.dark
      large := H.large J.dark
      hall := ⟨hm, rd, span, hcard, hinj, hb⟩
      limit := hm' }
    booth := ⟨hm, rp, le_rfl, hcard, hinj, hb⟩
    spare := Nat.lt_succ_of_le hd.le
    shift := hd.shift
    lane := he
    short := hc.short }⟩

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
