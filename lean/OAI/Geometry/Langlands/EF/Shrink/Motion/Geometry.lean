module

public import OAI.Geometry.Langlands.EF.Shrink.Motion.Deck
public import OAI.Geometry.Langlands.EF.Shrink.Motion.Render
public import OAI.Geometry.Langlands.EF.Shrink.Views

/-!
# EF Shrink: shapes on scenes

Identify the active rack with the old sites of a Base, and expose its
views from patches. Then draw the new sites and pin ownership, via a stroke
function on patches. All radii here are constants depending only on the Shape.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Motion

open Page

variable {s : Scale} {u k p d r : ℕ} {P : Type} {f : Fibration s (u+k)}
variable {M M' : Scene f p d P}

namespace Scene

variable (M)

/-- Quotient by copies. -/
abbrev base : Base d k where
  V := M.V
  rot := {
    toFun := M.advance true
    invFun := M.advance false
    left_inv x := (M.advance_inv true x).1
    right_inv x := (M.advance_inv false x).1 }
  mask := M.delta true
  mark v := M.mark v.1.1

theorem across (b x) : M.base.across b x = M.advance (!b) x := by
  cases b <;> rfl

/-- Identify the rack links on active cells with the lifted rotation. -/
theorem placed : Placed M.rack M.loc M.base.oldRot.symm where
  inj := M.loc_inj
  live_iff v := ⟨M.exists_loc v, by rintro ⟨x, rfl⟩; exact M.live_loc x⟩
  src := by
    have h (x : M.base.OldArc) : M.rack.links.flip.src (M.loc x.1, x.2) =
        (M.loc (M.base.oldRot x).1, (M.base.oldRot x).2) := M.way_loc true x.1.1 x.1.2 x.2

    intro v i
    specialize h (M.base.oldRot.symm (v, i))
    rw [Equiv.apply_symm_apply] at h
    rw [← h, Links.src_flip_src]

end Scene

/-- Path word obtained from trail letters. -/
def pathOf : (r : ℕ) → Base.Walk d → Links.Paths (Dir d) r
  | 0, _ => .nil
  | _+1, [] => .nil
  | r+1, (b,i,_) :: w => .cons (dir (!b) i) (pathOf r w)

theorem Scene.land_pathOf (M : Scene f p d P) {v v' : M.V} (a : Face k)
    {w} (hle : w.length ≤ r)
    (hw : M.base.follow w v = some v') :
    ∃ c, M.land (M.loc (v, a)) (pathOf r w) = M.loc (v', c) := by
  induction w generalizing v a r with
  | nil =>
    cases Option.some.inj hw
    exact ⟨a, by cases r <;> rw [pathOf, M.land_nil]⟩
  | cons l w ih =>
    cases r with
    | zero => simp at hle
    | succ r =>
      rcases l with ⟨b, i, j⟩
      rw [pathOf, M.land_cons, M.way_loc]
      rw [Base.follow_cons, Option.bind_eq_some_iff] at hw
      obtain ⟨z, hz, e⟩ := hw
      rw [Base.step_eq_some, M.across] at hz
      change M.advance (!b) (v, i) = (z, j) at hz
      rw [hz]
      exact ih _ (Nat.le_of_succ_le_succ hle) e

/-- Pointer to the given copy at the end of the given walk (if valid). -/
def pointer (p : Patch d k r) (w : Base.Walk d) (c : Face k) : Probe d k r :=
  aim p (pathOf r w) c

theorem Scene.pointer (M : Scene f p d P) {x : M.base.Old}
    {w} (le : w.length ≤ r) {v} (hw : M.base.follow w x.1 = some v) (c) :
    ((M.gather r).src (M.loc x, pointer (M.patch r (M.loc x).1) w c)).1 = M.loc (v, c) := by
  obtain ⟨a, ea⟩ := M.land_pathOf x.2 le hw
  exact M.gather_aim ea c

namespace Match

variable {x : M.base.Old} {x' : M'.base.Old}

/-- Patches expose base views. -/
theorem view (h : Match r M M' x x') :
    M.base.view r x.1 = M'.base.view r x'.1 := by
  funext ⟨w, le⟩
  change (M.base.follow w x.1).map M.base.label = (M'.base.follow w x'.1).map M'.base.label
  induction w generalizing r x x' with
  | nil =>
    have e : M.base.label x.1 = M'.base.label x'.1 :=
      Prod.ext h.mark (funext (h.delta true))
    rw [Base.follow_nil, Base.follow_nil, Option.map_some, Option.map_some, e]
  | cons l w ih =>
    cases r with
    | zero => simp at le
    | succ r =>
      rcases l with ⟨b, i, j⟩
      rw [Base.follow_cons, Base.follow_cons]
      simp only [Base.step, Scene.across, h.slot (!b) i]
      split
      · exact ih (h.step (!b) i) (Nat.le_of_succ_le_succ le)
      · rfl

/-- Agreement across all gather slots transfers to the base vertices and all copies. -/
theorem near (h : Match r M M' x x') (R : Cell s → Cell s → Prop)
    (agree : ∀ i, R ((M.gather r).src (M.loc x, i)).1
                    ((M'.gather r).src (M'.loc x', i)).1) :
    @Base.Near d k M.base M'.base r
      (fun v v' => ∀ a, R (M.loc (v, a)) (M'.loc (v', a))) x.1 x'.1 := by
  refine ⟨h.view, ?_⟩
  intro w v v' hw hw' a
  rw [← M.pointer (x := x) w.bound hw, ← M'.pointer (x := x') w.bound hw', h]
  exact agree _

end Match

/-! ## Rooted occurrences -/

/-- Radius witnessing presence by key. -/
def presence (A : Basket d k) : ℕ := A.copies.choose

/-- Address of an object using copy `c` based on its key. Pairing the
address with the key always identifies the object. -/
def spot (A : Basket d k) (c : A.Key → Face k) (M : Scene f p d P)
    (o : A.Obj M.base) : Cell s :=
  M.loc (A.root o, c (A.key o))

section Spot

variable (A : Basket d k) (c : A.Key → Face k)

theorem spot_ext {o o' : A.Obj M.base} (e : spot A c M o = spot A c M o')
    (hk : A.key o = A.key o') : o = o' :=
  A.ext (Prod.mk.inj (M.loc_inj e)).1 hk

theorem spot_inj (hc : Function.Injective c) :
    Function.Injective (spot A c M) := by
  intro o o' e
  obtain ⟨hr, hc'⟩ := Prod.mk.inj (M.loc_inj e)
  exact A.ext hr (hc hc')

theorem spot_match (hc : Function.Injective c) {o : A.Obj M.base} {o' : A.Obj M'.base}
    (h : M.patch r (spot A c M o).1 = M'.patch r (spot A c M' o').1) :
    A.Match r o o' := by
  change Match r M M' _ _ at h
  exact ⟨hc h.copy, h.view⟩

theorem spot_transfer (le : presence A ≤ r) (o : A.Obj M.base) (v' : Cell s)
    (h : M.patch r (spot A c M o).1 = M'.patch r v'.1) :
    ∃ o', v' = spot A c M' o' ∧ A.Match r o o' := by
  obtain ⟨⟨v', a'⟩, rfl⟩ := M'.exists_loc v' ((patch_live h).symm.trans (M.live_loc _))
  change Match r M M' _ _ at h
  obtain ⟨o', hr, hk⟩ :=
    A.copies.choose_spec M.base M'.base o v' (Base.view_mono le h.view)
  subst v'
  cases h.copy
  refine ⟨o', ?_, hk.symm, h.view⟩
  rw [spot, hk]

theorem spot_range_iff (le : presence A ≤ r) {v v' : Cell s}
    (h : M.patch r v.1 = M'.patch r v'.1) :
    v ∈ Set.range (spot A c M) ↔ v' ∈ Set.range (spot A c M') := by
  constructor
  · rintro ⟨o, rfl⟩
    obtain ⟨o', e, _⟩ := spot_transfer A c le o v' h
    exact ⟨o', e.symm⟩
  · rintro ⟨o', rfl⟩
    obtain ⟨o, e, _⟩ := spot_transfer A c le o' v h.symm
    exact ⟨o, e.symm⟩

end Spot

/-! ## Drawing a shape -/

variable {d' z : ℕ}

namespace Drawing

variable (S : Shape d k d' z)

/-- Address copies for the output basket. -/
def code : S.out.Key ↪ Face k :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    change _ ≤ Fintype.card (Copies k)
    rw [card_copies]
    exact S.key_bound

def site (M : Scene f p d P) : S.New M.base → Cell s :=
  spot S.out (code S) M

theorem site_inj : Function.Injective (site S M) :=
  spot_inj _ _ (code S).injective

/-- Either direction of output rotation: false for pull, true for push. -/
def turn (b dir : Bool) (G : Base d k) : S.NewArc G → S.NewArc G :=
  if dir then S.rot b G else (S.rot b G).symm

theorem reach (b dir) :
    (S.out.prod (Fin d')).Reach (S.out.prod (Fin d')) (turn S b dir) := by
  cases dir
  · exact Basket.Reach.symm (A := S.out.prod (Fin d')) (B := S.out.prod (Fin d'))
      (S.rot b) (S.reach_rot b)
  · exact S.reach_rot b

structure Guide (S : Shape d k d' z) (b dir : Bool) where
  rad : ℕ
  word (G) : S.NewArc G → Base.Walk d
  length (G x) : (word G x).length ≤ rad
  follows (G x) :
    G.follow (word G x) (S.out.root x.1) = some (S.out.root (turn S b dir G x).1)
  congruent {G H} {o : S.New G} {o' : S.New H} (i) :
    S.out.Match rad o o' →
    word G (o, i) = word H (o', i) ∧
      S.out.key (turn S b dir G (o, i)).1 = S.out.key (turn S b dir H (o', i)).1 ∧
      (turn S b dir G (o, i)).2 = (turn S b dir H (o', i)).2

def guide (b dir) : Guide S b dir :=
  Classical.choice (by
    obtain ⟨⟨m, hk⟩, n, path, ⟨l, hp⟩, hf⟩ := reach S b dir
    refine ⟨⟨m+n+l, fun G x => (path G x).word,
      fun G x => (path G x).bound.trans (by omega), hf, ?_⟩⟩
    intro G H o o' i h
    have h₁ : (S.out.prod (Fin d')).Match _ (o, i) (o', i) :=
      ⟨Prod.ext h.key rfl, h.view⟩
    exact ⟨congrArg Base.Trail.word (hp (h₁.mono (by omega))), Prod.mk.inj (hk (h₁.mono (by omega)))⟩)

def radius : ℕ :=
  Finset.univ.sup (fun p : Bool × Bool =>
    max (max (presence S.out) S.pinRadius)
      (max (S.used_here p.1).choose (guide S p.1 p.2).rad))

structure Ready (S : Shape d k d' z) (r : ℕ) : Prop where
  presence : presence S.out ≤ r
  pins : S.pinRadius ≤ r
  used (b) : (S.used_here b).choose ≤ r
  route (b dir) : (guide S b dir).rad ≤ r

theorem ready (le : radius S ≤ r) : Ready S r := by
  have h (b dir) :
      (presence S.out ≤ r ∧ S.pinRadius ≤ r) ∧
      ((S.used_here b).choose ≤ r ∧ (guide S b dir).rad ≤ r) := by
    rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
    exact le_trans (Finset.le_sup_of_le (Finset.mem_univ (b, dir)) (by exact le_rfl)) le
  exact ⟨(h false false).1.1, (h false false).1.2, fun b => (h b false).2.1,
    fun b dir => (h b dir).2.2⟩

abbrev Ink (r) := Stroke (Probe d k r) d' S.PinSlot

def idle (r) : Ink S r :=
  ⟨false, fun _ i => (.self, i), fun _ => none⟩

open scoped Classical

def active (b : Bool) (q : Patch d k r) {G} (o : S.New G) : Ink S r where
  live := true
  travel dir i :=
    let y := turn S b dir G (o, i)
    (pointer q ((guide S b dir).word G (o, i)) (code S (S.out.key y.1)), y.2)
  inheritSlot a := if a ∈ S.used b G o then some (pointer q a.1.word a.2) else none

theorem active_eq (hr : Ready S r) (b) (q : Patch d k r)
    {G H} {o : S.New G} {o' : S.New H}
    (h : S.out.Match r o o') :
    active S b q o = active S b q o' := by
  unfold active
  congr 1
  · funext dir i
    obtain ⟨hw, hk, hi⟩ := (guide S b dir).congruent i (h.mono (hr.route ..))
    simp only [hw, hk, hi]
  · simp only [(S.used_here b).choose_spec (h.mono (hr.used b))]

/-- Universal strokes by patch, uniform across scenes of the given type. -/
def paint (f : Fibration s (u+k)) (p : ℕ) (P : Type)
    (b : Bool) (q : Patch d k r) : Ink S r :=
  if h : ∃ t : (Σ M : Scene f p d P, S.New M.base),
      q = t.1.patch r (site S t.1 t.2).1 then
    active S b q h.choose.2
  else idle S r

theorem paint_site (hr : Ready S r) (b) (M : Scene f p d P) (o : S.New M.base) :
    paint S f p P b (M.patch r (site S M o).1) =
      active S b (M.patch r (site S M o).1) o := by
  unfold paint
  split
  · rename_i h
    exact active_eq S hr b _ (spot_match _ _ (code S).injective h.choose_spec.symm)
  · rename_i h
    exact False.elim (h ⟨⟨M, o⟩, rfl⟩)

theorem paint_idle (hr : Ready S r) (b) {v : Cell s}
    (hv : v ∉ Set.range (site S M)) :
    paint S f p P b (M.patch r v.1) = idle S r := by
  unfold paint
  rw [dite_eq_right]
  rintro ⟨⟨M', o⟩, h⟩
  have hh : M.patch r v.1 = M'.patch r (site S M' o).1 := h
  exact hv ((spot_range_iff S.out (code S) hr.presence hh).mpr ⟨o, rfl⟩)

def canvas (r : ℕ) (b : Bool) (M : Scene f p d P) :
    Canvas s (Probe d k r) d' S.PinSlot :=
  ⟨M.gather r, fun n => paint S f p P b (M.patch r n)⟩

private theorem hop (hr : Ready S r) (b) (o : S.New M.base) (dir i) :
    (canvas S r b M).hop dir (site S M o) i =
      (site S M (turn S b dir M.base (o, i)).1, (turn S b dir M.base (o, i)).2) := by
  simp only [Canvas.hop, canvas, paint_site S hr, active]
  exact Prod.ext
    (M.pointer (x := (S.out.root o, code S (S.out.key o)))
      (((guide S b dir).length _ _).trans (hr.route ..))
      ((guide S b dir).follows M.base (o, i)) _) rfl

private theorem from_assigned (hr : Ready S r) (b) (x : M.base.Old) :
    (canvas S r b M).fromPin
        (site S M (S.send b M.base x)) (S.pinSlot b M.base x) = some (M.loc x) := by
  simp only [Canvas.fromPin, canvas, paint_site S hr, active]
  rw [ite_eq_left ⟨x, rfl, rfl⟩, Option.map_some]
  let o := S.send b M.base x
  exact congrArg some (M.pointer (x := (S.out.root o, code S (S.out.key o)))
    ((S.pinSlot b M.base x).1.bound.trans hr.pins)
    (S.pinSlot_follows b x) x.2)

private theorem assigned_of_from (hr : Ready S r) (b v a w)
    (e : (canvas S r b M).fromPin v a = some w) :
    ∃ x, v = site S M (S.send b M.base x) ∧ a = S.pinSlot b M.base x ∧ w = M.loc x := by
  by_cases hv : v ∈ Set.range (site S M)
  · obtain ⟨o, rfl⟩ := hv
    by_cases ha : a ∈ S.used b M.base o
    · obtain ⟨x, rfl, rfl⟩ := ha
      rw [from_assigned S hr] at e
      exact ⟨x, rfl, rfl, (Option.some.inj e).symm⟩
    · simp [Canvas.fromPin, canvas, paint_site S hr, active, ha] at e
  · simp [Canvas.fromPin, canvas, paint_idle S hr b hv, idle] at e

theorem draws (hr : Ready S r) (b) (M : Scene f p d P) :
    (canvas S r b M).Draws M.loc (site S M) (S.rot b M.base)
      (S.send b M.base) (S.pinSlot b M.base) where
  inj := site_inj S
  live_iff v := by
    by_cases hv : v ∈ Set.range (site S M)
    · refine iff_of_true ?_ hv
      obtain ⟨o, rfl⟩ := hv
      simp only [Canvas.live, canvas, paint_site S hr, active]
    · refine iff_of_false ?_ hv
      simp [Canvas.live, canvas, paint_idle S hr b hv, idle]
  old_inj := M.loc_inj
  pull o i := hop S hr b o false i
  push o i := hop S hr b o true i
  idle v hv dir i := by
    simp only [Canvas.hop, canvas, paint_idle S hr b hv, idle, M.gather_self]
  pin v a w := by
    refine ⟨assigned_of_from S hr b v a w, ?_⟩
    rintro ⟨x, rfl, rfl, rfl⟩
    exact from_assigned S hr b x

theorem valid (hr : Ready S r) (b) (M : Scene f p d P) :
    (canvas S r b M).Valid (cut f) :=
  (draws S hr b M).valid (cut f)
    (fun h v => congrArg (paint S f p P b) (M.patch_twist r h v))
    (M.symmetric_gather r)

end Drawing

end Motion

end OAI.Geometry.Langlands.EF.Shrink
