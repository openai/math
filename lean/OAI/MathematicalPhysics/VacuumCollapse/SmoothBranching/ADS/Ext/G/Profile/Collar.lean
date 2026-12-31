module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Exterior.Ready

/-!
# Coupled angular solver at the wall; resolver provider

We split a collar problem into signal problems. Mixed signals can
be solved independently, and then their contribution upon collapsing
to the wall is moved to the data. This leaves pure signals, coupled
in pairs via the wall equation, and the soft sector with its wall
equation.

First we obtain these keys, using the mode solver and mask
restoration as in the bulk. Then we carry out the splitting and
assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped FastAdd

section
variable [Zoom]

namespace Wall
open scoped RealArith
open AxK Mono
open scoped Matrix

abbrev Space := KV 4

/-- Mixed signals. -/
abbrev Fog := {s : Signal // s.both}

/-- High layer for pure signals. -/
abbrev Ray := {j : Layer // j ≠ .low}

def plus (j : Ray) : Signal := .solo true j

/-- prism for a leg in common angle variables -/
def view {I : Type} (a : I → Prism Space) (b : Bool) (i : I) :=
  if b then a i else (a i).swap

/-- assigning a leg to the data rows -/
def leg : Seats → Bool
  | .inl b => b
  | .inr _ => true

/-- Mono desk without support restriction -/
def desk {I : Type} (P : Pad I) (M : Mesh Space) : Desk I Space :=
  { P := P, M := M, W := Set.univ }

-- Internal results stated in uniform context throughout.

set_option linter.unusedSectionVars false
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] [Theory] [ElemTheory]
variable {I I₀ : Type} [Reps I I₀]
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]
  [Module KC Y] [IsScalarTower K KC Y] [Bins Y] [Binned Y] [Racked Y]
  [PriceSMul KC Y]
  {P : Pad I} {M : Mesh Space} {a : I → Prism Space}
  {i : I} {p q : ℝ} {l : Coeff Y}

structure Program (P : Pad I) (M : Mesh Space) (a : I → Prism Space) (l : Coeff Y) : Prop where
  sound : Sound P M a
  mirror : Mirror P M a atWall
  dr : Fringe M.pad 0 AxK.dr
  wall (x) : x ∈ M.s → z (atWall x) = 0
  turns : Turns M (-debitG) l.yy
  soft : Key (desk P M) (fun _ => SoftWall M.s l)
  fog (m : Fog) : BulkKeyAt debitG P M a m ∅ l.yy
  ray (j : Ray) :
    ScoreKey P M (plus j) ∅ (fun k => view a (leg k)) (view a) (Duet M l.yy)

/-! ## Shared canvas -/

theorem view_sound (h : Sound P M a) (b : Bool) : Sound P M (view a b) := by
  cases b; exact h.swap; exact h

theorem view_mask (h : Mirror P M a atWall) (hi : i ∈ P.s) (b : Bool) :
    (view a b i).mask = (a i).mask := by
  cases b
  · funext ⟨t,c⟩; exact (h.prism i hi).mask _ _ _
  · rfl

section
variable {s : Signal} (h : Mirror P M a atWall)

private theorem hello_convey {a c : Prism Space} {x y : Space}
    (v : a.mask = c.mask) (w : a.locks = c.locks)
    (u : ∀ t, x ∈ a.lit t → y ∈ c.lit t)
    (z : ∀ t, x ∈ a.hosting t → y ∈ c.hosting t)
    {k} (j : Hello s a k x) : Hello s c k y :=
  { j with
    knows := fun t ht =>
      { j.knows t ht with
        mask := v ▸ (j.knows t ht).mask
        ortho := w ▸ (j.knows t ht).ortho }
    lit := fun t ht => u t (j.lit t ht)
    hosting := fun t ht => z t (j.hosting t ht) }

include h

theorem view_hello (hi : i ∈ P.s) {x} (hx : x ∈ M.s) (b : Bool) (k) :
    Hello s (view a b i) k x ↔ Hello s (a i) k (atWall x) := by
  have r := h.prism i hi
  have v := view_mask h hi b
  have w : (view a b i).locks = (a i).locks := by
    cases b
    · funext ⟨t,c⟩; exact r.locks _ _ _
    · rfl
  have u (t : Plane) : x ∈ (view a b i).lit t ↔ atWall x ∈ (a i).lit t := by
    cases b <;> exact r.lit x hx _ _ _
  have d (t) : x ∈ (view a b i).hosting t ↔ atWall x ∈ (a i).hosting t := by
    cases b <;> exact r.hosting x hx _ _
  exact ⟨hello_convey v w (fun t => (u t).mp) (fun t => (d t).mp),
    hello_convey v.symm w.symm (fun t => (u t).mpr) (fun t => (d t).mpr)⟩

theorem view_window (hi : i ∈ P.s) {x} (hx : x ∈ M.s) (b : Bool) (u : Token) :
    ((i,u),x) ∈ (score P M (view a b) s ∅).W ↔ ((i,u),x) ∈ (canvas P M a s).W := by
  rw [score_empty]
  exact (view_hello h hi hx b _).trans (view_hello h hi hx true _).symm

omit h in
private theorem hem_iff {T U : Set I} {f : I → Y}
    (e : ∀ i ∈ P.s, i ∈ T ↔ i ∈ U) :
    Hem P T p f ↔ Hem P U p f :=
  ⟨fun j => ⟨j.toFringe,fun hi hn => j.vanish hi (mt (e _ hi).mp hn)⟩,
   fun j => ⟨j.toFringe,fun hi hn => j.vanish hi (mt (e _ hi).mpr hn)⟩⟩

theorem view_notes {b : Bool} {f : I × Token → Space → Y} :
    Notes P M (view a b) s ∅ p f ↔ (canvas P M a s).Runs p f :=
  hem_iff (fun _ ht => view_window h ht.1.1 ht.2 b _)

theorem view_note (hi : i ∈ P.s) {b : Bool} {u} {f : Space → Y} :
    Note M (view a b i) s ∅ u p f ↔ (canvas P M a s).Run (i,u) p f :=
  hem_iff (fun _ hx => view_window h hi hx b _)

theorem view_blend (g : Sound P M a) (b : Bool) {φ}
    (j : Shift (canvas P M a s) (view a b) φ) :
    Blend P M (view a b) s ∅ φ (fun t => chime (view a b t.1) t.2) where
  lined := (view_sound g b).lined_score (fun _ _ _ _ => Iff.rfl)
  has := j.comp (.cut (.mono_left .id Pad.cut_le)
    (fun _ ht => (view_window h ht.1.1.1 ht.1.2 b _).mp ht.2))

/-- Pass from a two-leg amplitude key to an angular key. -/

theorem duet_key (g : Sound P M a) {φ : Bool → I × Token → Space → K}
    (sh : ∀ b, Shift (canvas P M a s) (view a b) (φ b))
    (t : Key (canvas P M a s) (fun i => PureWall M.s l (fun b => φ b i))) :
    NoteKey P M s ∅ (fun k => view a (leg k)) (view a) (Duet M l.yy) := by
  have c b := view_blend h g b (sh b)
  refine ModeKey.rephase (φ := fun i k => φ (leg k) i) (ψ := fun i b => φ b i)
    ?_ (fun k => c (leg k)) c
  constructor
  · intro p A f
    have d k := (view_notes h).mp (f k)
    obtain ⟨H,w,e⟩ := t.solve
      (f := fun i x => (fun b => A (.inl b) i x, A (.inr true) i x, A (.inr false) i x))
      (.pair (.pi (fun b => d _)) (.pair (d _) (d _)))
    exact ⟨fun b i x => H i x b, fun b => (view_notes h).mpr (w.apply b),
      fun i hi => e i ⟨hi,trivial⟩⟩
  · intro i hi u hu p A q H f w e b x hx
    have d k := (view_note h hi).mp (f k)
    exact (t.bound (i := (i,u)) ⟨⟨hi,hu⟩,trivial⟩
      (f := fun x => (fun b => A (.inl b) x, A (.inr true) x, A (.inr false) x))
      (h := fun x b => H b x)
      (.pair (.pi (fun b => d _)) (.pair (d _) (d _)))
      (.pi (fun b => (view_note h hi).mp (w b))) e x hx).apply b

end

/-! ## Blank case (empty canvas at high signals) -/

theorem blank_no {s : Signal} (hs : s ≠ .low) (k : Ang) (x : Space) :
    ¬ Hello s .blank k x := by
  intro h
  apply hs
  rw [← h.grade_eq]
  exact funext fun b => grade_low.mpr
    ⟨not_not.mp (h.hosting b), fun c => h.lit (b,c)⟩

theorem blank_view (b) : view (fun _ : I => .blank) b = fun _ => .blank := by
  cases b <;> rfl

theorem empty_key {β γ : Type} {s : Signal} (hs : s ≠ .low)
    {E : Law β γ Space Y}
    (z : ∀ f, (∀ j, ∀ x ∈ M.s, f j x = 0) → E f (fun _ _ => 0)) :
    NoteKey P M s ∅ (fun _ _ => .blank) (fun _ _ => .blank) E where
  solve {p A} h := by
    refine ⟨fun _ _ _ => 0, fun _ => .zero,fun t ht => ?_⟩
    unfold voice notesAt
    simp only [smul_zero]
    refine z _ (fun j x hx => ?_)
    have e : A j t x = 0 :=
      (h j).vanish (x := (t,x)) ⟨ht,hx⟩ (fun r => blank_no hs _ _ r.1)
    rw [e, smul_zero]
  bound := by
    intro i _ u _ p A q H _ w _ j x hx
    rw [(w j).vanish hx (fun r => blank_no hs _ _ r.1)]
    exact .zero

/-! ## Obtaining the program -/

section

theorem coeffs {b} {D : Desk I Space} (w : WallBounds D.M b l) :
    CollarBound D b (fun _ => l) where
  symm _ _ x hx _ := w.symm x hx
  g := w.g.right.restrict Pad.cut_le
  j _ _ _ := (w.j ..).right.restrict Pad.cut_le
  k _ _ := (w.k ..).right.restrict Pad.cut_le

theorem normal {b} {D : Desk I Space} (w : WallBounds D.M b l) (d : Fringe D.M.pad 0 dr) :
    Normal D (fun _ => l.g) where
  nonzero _ _ x hx _ := (w.normal x hx).ne_zero
  has := by
    have j := d.dot (w.g.mulVec d)
    simp only [zero_add] at j
    exact ((j.inv w.normal).mono (neg_zero (G := ℝ)).ge).right.restrict Pad.cut_le

variable [SpoolTheory] [Mono.Theory]

theorem wick {r c} (e : M = Mesh.cord r c (YardAt c)) (hc : r ∈ Set.Ioo 0 c)
    (v : Mirror P M a atWall) (s : Signal) :
    Wick (canvas P M a s) c := by
  subst M
  intro t x y ht hx hy
  have j := belt_yard (hc.1.trans hc.2) (Set.Ioo_subset_Icc_self hc)
  have i := Set.mem_image_of_mem z hy
  exact (view_hello (s := s) v ht.1 (j.setZ_mem hx i) true t.2.1).trans
    ((by rw [atWall, j.setZ_set hx i 0] : _ ↔ Hello s (a t.1) t.2.1 (atWall x)).trans
      (view_hello v ht.1 hx true _).symm)

theorem obtain_program {r c b} (e : M = Mesh.cord r c (YardAt c))
    (hr : r ∈ Set.Ioo 0 c) (hc : c ≤ wallFee)
    (u : Sound P M a) (v : Mirror P M a atWall)
    (hb : b ∈ Set.Ioo 0 c) (w : WallBounds M b l)
    (cert : a = (fun _ => .blank) ∨ (c = wallFee ∧ b = 3*σG ∧ Canon P r a l.g)) :
    Program P M a l := by
  subst M
  have pos := hr.1.trans hr.2
  have yard := belt_yard pos (Set.Ioo_subset_Icc_self hr)
  have d := yard.fringe_dr
  have turns := w.turns (hb.2.le.trans (hc.trans (by unfold wallFee; rarith)))
  have coll (s : Signal) : Collar (canvas P (Mesh.cord r c (YardAt c)) a s) r c :=
    ⟨rfl, u.lined_canvas, hr, hc⟩
  refine ⟨u,v,d,fun _ hx => yard.z_set hx (anchor_zero pos),turns,?_,?_,?_⟩
  · exact (Mono.Theory.collar _ _).soft ⟨rfl,Mesh.Lined.univ,hr,hc⟩
      (fun _ _ _ _ _ _ => Iff.rfl) hb (coeffs w) (normal w d)
  · intro m
    rcases cert with rfl | ⟨rfl,rfl,g⟩
    · refine bulk_of_noteKey u (fun _ _ _ _ => Iff.rfl) turns (empty_key ?_ ?_)
      · intro h; exact m.2 true (congrFun h true)
      · exact fun _ n x hx => (turns.map_zero () x).trans (n () x hx).symm

    · obtain ⟨φ, μ, θ, ρ, Δ, sh, mix⟩ := g.mixed m m.2
      exact bulk_empty u turns sh
        ((Mono.Theory.collar _ _).mixed (coll m) (coeffs w) mix)
  · intro j
    refine NoteKey.scoreKey ?_ (stable_duet u.cozy u.cost turns d)
      (fun _ => view_sound u _) (view_sound u)
      (fun _ hi _ _ => by rw [view_mask v hi, view_mask v hi])
    rcases cert with rfl | ⟨rfl,rfl,g⟩
    · rw [funext blank_view]
      refine empty_key ?_ (fun f n => ⟨fun _ x hx =>
        (turns.map_zero () x).trans (n _ x hx).symm, fun x hx _ => ?_⟩)
      · intro h; exact j.2 (congrFun h true)
      · rw [n _ x hx, n _ x hx]
        simp only [Cache.traceZ, difZ_const, Prod.mk_add_mk, add_zero]
    · obtain ⟨φ, μ, θ, Δ, sh, sh', bounce⟩ := g.pure j j.2
      exact duet_key v u (φ := φ) (by rintro (_|_); exact sh'; exact sh)
        ((Mono.Theory.collar _ _).pure (coll _) (wick rfl hr v _) (coeffs w) bounce)

end

/-! ## Angular decomposition at the wall -/

open scoped Classical

abbrev Frame := Fog ⊕ Unit ⊕ Ray × Bool

def signal : Frame → Signal
  | .inl m => m
  | .inr (.inl _) => .low
  | .inr (.inr (j,b)) => .solo b j

theorem frame_inj : Function.Injective signal := by
  rintro (m|(_|⟨j,b⟩)) (n|(_|⟨i,c⟩)) e <;> simp only [signal] at e
  · rw [Subtype.ext e]
  · exact (m.2 true (congrFun e true)).elim
  · exact (m.2 (!c) (by rw [e, Signal.solo_not])).elim
  · exact (n.2 true (congrFun e.symm true)).elim
  · rfl
  · exact (i.2 (by rw [← Signal.solo_self c i, ← e])).elim
  · exact (n.2 (!b) (by rw [← e, Signal.solo_not])).elim
  · exact (j.2 (by rw [← Signal.solo_self b j, e])).elim
  · have h := congrFun e b
    simp only [Signal.solo] at h
    by_cases k : b = c
    · have g : j = i := Subtype.ext (by simpa [k] using h)
      rw [g,k]
    · exact (j.2 (by simpa [k] using h)).elim

theorem frame_surj : Function.Surjective signal := by
  intro s
  rcases s.cases with rfl | ⟨b,j,h,rfl⟩ | h
  · exact ⟨.inr (.inl ()),rfl⟩
  · exact ⟨.inr (.inr (⟨j,h⟩,b)),rfl⟩
  · exact ⟨.inl ⟨_,h⟩,rfl⟩

theorem frame_sum {B : Type} [AddCommMonoid B] (f : Signal → B) :
    ∑ s, f s = (∑ m : Fog, f m) +
      (f .low + ∑ j : Ray, (f (plus j) + f (.solo false j))) := by
  rw [← (Equiv.ofBijective _ ⟨frame_inj,frame_surj⟩).sum_comp f,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_unique]
  rfl

section
variable {f g : Ang → Y}

/-- Doubled data minus the mixed contribution. -/
def residual (f : Ang → Y) (θ) :=
  f (double θ) - ∑ m : Fog, slice m f (double θ)

def duo (f : Ang → Y) (j : Ray) :=
  slice (plus j) f + fun θ => slice (.solo false j) f (swap θ)

theorem residual_eq (h : Torus f) :
    residual f = slice .low f + ∑ j, duo f j := by
  funext θ
  rw [residual, ← sum_slice_apply f, frame_sum (fun s => slice s f (double θ)),
    add_sub_cancel_left, h.slice_low, Pi.add_apply, Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl (fun j _ => congrArg₂ (· + ·)
    ((h.ignores_side rfl).double_eq _)
    ((h.ignores_side rfl).double_swap _)))

theorem plus_inj : Function.Injective plus :=
  fun _ _ e => Subtype.ext (congrFun e true)

theorem plus_ne (j : Ray) : plus j ≠ .low :=
  fun e => j.2 (congrFun e true)

theorem slice_duo (h : Torus f) (s : Signal) (j : Ray) :
    slice s (duo f j) = if s = plus j then duo f j else 0 := by
  have e : s.swap = .solo false j ↔ s = plus j := by
    constructor <;> intro e
    · rw [← Signal.swap_swap s, e, Signal.swap_solo]; rfl
    · rw [e,plus,Signal.swap_solo]; rfl
  funext θ
  rw [duo,map_add,Pi.add_apply,slice_swap (h.sliced _).lift,
    h.slice_slice,h.slice_slice]
  simp only [e]
  split
  · rfl
  · rw [Pi.zero_apply, Pi.zero_apply, add_zero]

/-- Formula for the wall equation in signals. -/
theorem residual_iff (h : Torus f) (k : Torus g) (n : Ignores (side false) g) :
    residual f = g ↔
      avg f = avg g ∧ ∀ j, duo f j = slice (plus j) g := by
  rw [residual_eq h]
  constructor
  · intro e
    have d s := congrArg (slice s) e
    simp only [map_add, map_sum, slice_duo h, h.slice_slice] at d
    constructor
    · simpa [fun j => (plus_ne j).symm, h.slice_low,k.slice_low] using congrFun (d .low) 0
    · intro j; simpa [plus_ne, plus_inj.eq_iff] using d (plus j)
  · rintro ⟨a,b⟩
    have z := (k.ignores_side_iff false).mp n
    have e (m : Fog) : slice m g = 0 := z _ (m.2 false)
    have v (j : Ray) : slice (.solo false j) g = 0 := z _ j.2
    have d := sum_slice g
    rw [frame_sum (fun s => slice s g)] at d
    simpa only [e,v,k.slice_low,Finset.sum_const_zero,add_zero,zero_add,
      b,h.slice_low,a] using d

end

/-! ## Pages in the signal split -/

abbrev Sheet (B : Type) := Ang → Space → B

/-- Separate the fog, soft, and ray contributions. For negative legs
we record the contribution *in swapped variables*, so that both legs
can be viewed in positive-leg variables. -/
structure Pages (B : Type) where
  fog (m : Fog) : Sheet B
  soft : Space → B
  ray (j : Ray) (b : Bool) : Sheet B

def orient (b : Bool) (θ : Ang) := if b then θ else swap θ

theorem orient_twice (b : Bool) (θ : Ang) : orient b (orient b θ) = θ := by
  cases b; exact swap_swap _; rfl

/-- One signal contribution, in original variables. -/
def Pages.part (d : Pages Y) : Frame → Sheet Y
  | .inl m => d.fog m
  | .inr (.inl _) => fun _ => d.soft
  | .inr (.inr (j,b)) => fun θ => d.ray j b (orient b θ)

/-- Signal split, determined on the mesh. -/
def Shows (M : Mesh Space) (f : Sheet Y) (d : Pages Y) : Prop :=
  ∀ n θ, ∀ x ∈ M.s, sectionOf (signal n) f θ x = d.part n θ x

def pages (f : Sheet Y) : Pages Y where
  fog m := sectionOf m f
  soft := average f
  ray j b θ := sectionOf (.solo b j) f (orient b θ)

section

variable {f : Sheet Y}

theorem shows_pages (k : ∀ x ∈ M.s, Torus (fun θ => f θ x)) :
    Shows M f (pages f) := by
  rintro (m|(_|⟨j,b⟩)) θ x hx
  · rfl
  · exact sectionOf_low (k x hx) θ
  · simp only [signal, Pages.part, pages, orient_twice]

theorem Shows.eq_iff {d : Pages Y} (u : Shows M f d)
    {g : Sheet Y} {e : Pages Y} (v : Shows M g e) {x} (hx : x ∈ M.s) :
    (∀ θ, f θ x = g θ x) ↔
      (∀ m θ, d.fog m θ x = e.fog m θ x) ∧ d.soft x = e.soft x ∧
        ∀ j b θ, d.ray j b θ x = e.ray j b θ x := by
  constructor
  · intro h
    have k n θ : d.part n θ x = e.part n θ x := by
      rw [← u n θ x hx, ← v n θ x hx, sectionOf_congr _ h]
    refine ⟨fun m => k (.inl m),k (.inr (.inl ())) 0,fun j b θ => ?_⟩
    simpa only [Pages.part,orient_twice] using k (.inr (.inr (j,b))) (orient b θ)
  · rintro ⟨hf,hs,hr⟩ θ
    rw [← sum_sectionOf_apply f, ← sum_sectionOf_apply g]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    obtain ⟨n,rfl⟩ := frame_surj s
    rw [u n θ x hx,v n θ x hx]
    rcases n with (m|(_|⟨j,b⟩))
    · exact hf ..
    · exact hs
    · exact hr ..

end

/-! ### Well-formed pages -/

def ClearFog (P : Pad I) (M : Mesh Space) (a : I → Prism Space)
    (p : ℝ) (g : I → Fog → Sheet Y) :=
  ∀ m : Fog, Row P M a m ∅ p (fun i => g i m)

structure Clear (P : Pad I) (M : Mesh Space) (a : I → Prism Space)
    (p : ℝ) (d : I → Pages Y) : Prop where
  fog : ClearFog P M a p (fun i => (d i).fog)
  soft : Fringe (P.prod M.pad) p (fun t => (d t.1).soft t.2)
  ray (j b) : Row P M (view a b) (plus j) ∅ p (fun i => (d i).ray j b)

theorem row {f : I → Sheet Y} (h : Stitch P M a p f) {s}
    (e : ∀ i ∈ P.s, PureOn s (f i) M.s) :
    Row P M a s ∅ p f :=
  ⟨h, fun i hi => ⟨e i hi,fun _ _ _ g => g.elim⟩⟩

theorem swap_row (u : Sound P M a) {s} {f : I → Sheet Y}
    (h : Row P M a s ∅ p f) :
    Row P M (fun i => (a i).swap) s.swap ∅ p (fun i θ => f i (swap θ)) :=
  row h.stitch.swap (fun i hi => (h.along i hi).pure.swapped
    (fun _ hx => (h.stitch.torus u hi hx).lift))

theorem sec (u : Sound P M a) {f : I → Sheet Y}
    (h : Stitch P M a p f) (s) :
    Row P M a s ∅ p (fun i => sectionOf s (f i)) :=
  row (h.sectionOf u s) (fun _ hi => h.pure_sectionOf u hi s)

theorem clear_pages (u : Sound P M a) {f : I → Sheet Y}
    (h : Stitch P M a p f) :
    Clear P M a p (fun i => pages (f i)) where
  fog m := sec u h m
  soft := h.average u
  ray j b := by
    cases b
    · have k := swap_row u (sec u h (.solo false j))
      rw [Signal.swap_solo] at k
      exact k
    · exact sec u h (plus j)

theorem view_swap_twice : (fun i => (view a false i).swap) = a := by
  funext i
  change (a i).swap.swap = a i
  simp [Prism.swap]

variable {d : I → Pages Y}

theorem Clear.part (h : Clear P M a p d) (u : Sound P M a) (n : Frame) :
    Row P M a (signal n) ∅ p (fun i => (d i).part n) := by
  rcases n with (m|(_|⟨j,b⟩))
  · exact h.fog m
  · exact row (.soft (f := fun i => (d i).soft) h.soft) (fun _ _ => .const _)
  cases b
  · have k := swap_row (view_sound u _) (h.ray j false)
    rw [view_swap_twice,plus,Signal.swap_solo] at k
    exact k
  · exact h.ray j true

theorem Clear.assemble (h : Clear P M a p d) (u : Sound P M a) :
    ∃ f, Stitch P M a p f ∧ ∀ i ∈ P.s, Shows M (f i) (d i) := by
  refine ⟨fun i => ∑ n, (d i).part n, ?_,?_⟩

  · refine Stitch.congr (f := fun i θ x => ∑ n, (d i).part n θ x)
      (.sum (fun n _ => (h.part u n).stitch)) ?_
    intros; simp only [Finset.sum_apply]
  · intro i hi n θ x hx
    rw [map_sum,Finset.sum_apply,Finset.sum_apply]
    have g m := (h.part u m).stitch.torus u hi hx
    have e m := ((h.part u m).along i hi).pure.section hx (g m) (signal n) θ
    simp [e,frame_inj.eq_iff]

/-! ## Equations on pages -/

def Full (M : Mesh Space) (l : Coeff Y) (f : Sheet Y) (t : Sheet (Y × Y)) (h : Sheet Y) :=
  (∀ θ, ∀ x ∈ M.s, l.yy (h θ) x = f θ x) ∧
  ∀ θ, ∀ x ∈ M.s, z x = 0 → Cache.traceZ (h (double θ)) x = t θ x

/-- Trace data after moving the mixed contributions to the right.
Extended into the bulk. -/
structure After (M : Mesh Space) (t : Sheet (Y × Y))
    (g : Fog → Sheet Y) (w : Sheet (Y × Y)) : Prop where
  wall (x) : x ∈ M.s → z x = 0 →
    ∀ θ, w θ x = t θ x - ∑ m, Cache.traceZ (g m (double θ)) x
  ignores (x) : x ∈ M.s → z x = 0 → Ignores (side false) (fun θ => w θ x)

def softData (f : Sheet Y) (w : Sheet (Y × Y)) (x) :=
  (average f x, average w x)

def rayData (f : Sheet Y) (w : Sheet (Y × Y)) (j : Ray) : Seats → Sheet Y
  | .inl b => (pages f).ray j b
  | .inr true => fun θ x => (sectionOf (plus j) w θ x).1
  | .inr false => fun θ x => (sectionOf (plus j) w θ x).2

structure Laws (M : Mesh Space) (l : Coeff Y)
    (f : Sheet Y) (w : Sheet (Y × Y)) (d : Pages Y) : Prop where
  fog (m : Fog) (θ) : ∀ x ∈ M.s, l.yy (d.fog m θ) x = sectionOf m f θ x
  soft : SoftWall M.s l (softData f w) d.soft
  ray (j : Ray) (θ) : Duet M l.yy (fun k => rayData f w j k θ) (fun b => d.ray j b θ)

def Pages.map {Z : Type} (L : (Space → Y) → Space → Z) (d : Pages Y) : Pages Z where
  fog m θ := L (d.fog m θ)
  soft := L d.soft
  ray j b θ := L (d.ray j b θ)

theorem Pages.part_map {Z : Type} (L : (Space → Y) → Space → Z)
    (e : Pages Y) (n : Frame) (θ) :
    (e.map L).part n θ = L (e.part n θ) := by
  rcases n with (m|(_|⟨j,b⟩)) <;> rfl

section

variable {c : Prism Space} {h : Sheet Y} {b : Pages Y}

theorem Shows.yy (s : Shows M h b)
    (u : c.Good M) (k : Pat M c p h) (tr : Turns M (-debitG) l.yy) :
    Shows M (fun θ => l.yy (h θ)) (b.map l.yy) := by
  intro n θ x hx
  rw [← tr.comm u k _ θ hx,Pages.part_map]
  exact tr.congr () (Filter.eventually_of_mem (domain_nhds u.cozy hx)
    (fun _ hy => s n θ _ hy))

theorem Shows.trace (s : Shows M h b)
    (u : c.Good M) (k : Pat M c p h) :
    Shows M (fun θ => Cache.traceZ (h θ)) (b.map Cache.traceZ) := by
  intro n θ x hx
  rw [Pages.part_map]
  apply Prod.ext
  · exact (map_sectionOf (LinearMap.fst K Y Y) ..).trans (s n θ x hx)
  · exact (map_sectionOf (LinearMap.snd K Y Y) ..).trans
      ((k.difZ_sectionOf u (i := 0) trivial hx (signal n) θ (-dr x)).symm.trans
       (difZ_congr (Filter.eventually_of_mem (domain_nhds u.cozy hx)
         (fun _ hy => s n θ _ hy)) _))

theorem Shows.doubled_iff (s : Shows M h b)
    {x} (hx : x ∈ M.s) (k : Torus (fun θ => h θ x))
    {t : Ang → Y} {w : Sheet Y}
    (e : ∀ θ, w θ x = t θ - ∑ m, b.fog m (double θ) x)
    (kw : Torus (fun θ => w θ x))
    (n : Ignores (side false) (fun θ => w θ x)) :
    (∀ θ, h (double θ) x = t θ) ↔
      b.soft x = average w x ∧
      ∀ j θ, b.ray j true θ x + b.ray j false θ x = sectionOf (plus j) w θ x := by
  have mf (m : Fog) (θ) : slice m (fun ρ => h ρ x) θ = b.fog m θ x :=
    s (.inl m) θ x hx
  have ms : avg (fun θ => h θ x) = b.soft x :=
    (sectionOf_low k 0).symm.trans (s (.inr (.inl ())) 0 x hx)

  have mr (j : Ray) (θ) :
      duo (fun ρ => h ρ x) j θ = b.ray j true θ x + b.ray j false θ x := by
    refine congrArg₂ (· + ·) (s (.inr (.inr (j,true))) θ x hx) ?_
    have d := s (.inr (.inr (j,false))) (orient false θ) x hx
    simp only [Pages.part,orient_twice] at d
    exact d
  have v : (∀ θ, h (double θ) x = t θ) ↔
      residual (fun θ => h θ x) = (fun θ => w θ x) := by
    simp only [funext_iff,residual,e,mf,sub_left_inj]
  rw [v,residual_iff k kw n, ms]
  simp only [funext_iff,mr]
  rfl

theorem Program.full_iff (r : Program P M a l) (hi : i ∈ P.s)
    (s : Shows M h b) (k : Pat M (a i) p h)
    {f t w} (af : Pat M (a i) q f)
    {v} (aw : Pat M (a i) v w) (j : After M t b.fog w) :
    Full M l f t h ↔ Laws M l f w b := by
  have u := r.sound.at_param hi
  have sf := shows_pages (fun _ => af.torus u (i := 0) trivial)
  have vol x (hx : x ∈ M.s) := (s.yy u k r.turns).eq_iff sf hx
  have wall x (hx : x ∈ M.s) (z0 : z x = 0) :=
    (s.trace u k).doubled_iff (t := fun θ => t θ x) (w := w) hx
      ((k.traceZ u r.dr).torus u (i := 0) trivial hx) (j.wall x hx z0)
      (aw.torus u (i := 0) trivial hx) (j.ignores x hx z0)
  constructor
  · intro law
    have d x hx := (vol x hx).mp (fun θ => law.1 θ x hx)
    have e x hx z0 := (wall x hx z0).mp (fun θ => law.2 θ x hx z0)
    exact
      { fog := fun m θ x hx => (d x hx).1 m θ
        soft := ⟨fun x hx => (d x hx).2.1,fun x hx z0 => (e x hx z0).1⟩
        ray := fun n θ =>
          ⟨fun g x hx => (d x hx).2.2 n g θ,
           fun x hx z0 => (e x hx z0).2 n θ⟩ }

  · intro law
    exact ⟨fun θ x hx => (vol x hx).mpr
        ⟨fun m φ => law.fog m φ x hx,
         law.soft.1 x hx,
         fun n g φ => (law.ray n φ).1 g x hx⟩ θ,
      fun θ x hx z0 => (wall x hx z0).mpr
        ⟨law.soft.2 x hx z0,fun n φ => (law.ray n φ).2 x hx z0⟩ θ⟩

end

/-! ## Constructing adjusted data -/

section
variable {f : I → Sheet Y} {t w : I → Sheet (Y × Y)}

theorem fixed_wall {x} (e : z x = 0) : atWall x = x := by
  unfold atWall
  rw [← e,setZ_self]

theorem obtain_after
    (u : Sound P M a) (v : Mirror P M a atWall) (d0 : Fringe M.pad 0 dr)
    (ht : Stitch P M (fun i => (a i).wall atWall) p t)
    {g : I → Fog → Sheet Y} (hg : ClearFog P M a (p-debitG) g) :
    ∃ w, Stitch P M a (p-2*debitG) w ∧ ∀ i ∈ P.s, After M (t i) (g i) (w i) := by
  let w0 := fun i θ x =>
    t i θ x - ∑ m, Cache.traceZ (g i m (double θ)) (atWall x)
  have k : Stitch P M (fun i => (a i).wall atWall) (p-2*debitG) w0 :=
    (ht.mono (by rarith)).sub (.sum (fun m _ =>
      (((hg m).stitch.traceZ u d0).collapse v.map v.prism).mono (by rarith)))
  refine ⟨_,k.emit u v,fun i hi => ⟨?_,?_⟩⟩
  · intro x _ e θ
    rw [Prism.emit_eq _ _ _ _ (fixed_wall e)]
    simp only [w0,fixed_wall e]
  · intro x hx e
    simp only [Prism.emit_eq _ _ _ _ (fixed_wall e)]
    exact k.ignores_wall hi hx

variable (u : Sound P M a)
  (hf : Stitch P M a p f) (hw : Stitch P M a p w)
include u hf hw

theorem soft_runs :
    (desk P M).Runs p (fun i => softData (f i) (w i)) :=
  ⟨(hf.average u).pair (hw.average u), fun _ e => (e trivial).elim⟩

theorem ray_row (j : Ray) (k) :
    Row P M (view a (leg k)) (plus j) ∅ p (fun i => rayData (f i) (w i) j k) := by
  rcases k with b|b
  · exact (clear_pages u hf).ray j b
  · have r := sec u hw (plus j)
    cases b
    · exact row r.stitch.snd
        (fun i hi => (r.along i hi).pure.map (fun _ => LinearMap.snd K Y Y))
    · exact row r.stitch.fst
        (fun i hi => (r.along i hi).pure.map (fun _ => LinearMap.fst K Y Y))

end

/-! ## Solving and estimating, in triangular order -/

namespace Program

variable (r : Program P M a l)
include r

theorem solve {f t}
    (hf : Stitch P M a p f)
    (ht : Stitch P M (fun i => (a i).wall atWall) p t) :
    ∃ h, Stitch P M a (p-lossG) h ∧ ∀ i ∈ P.s, Full M l (f i) (t i) (h i) := by
  have cf := clear_pages r.sound hf
  choose g gh ga ge using fun m => (r.fog m).solve (cf.fog m).stitch (cf.fog m).along
  have cg : ClearFog P M a (p-debitG) (fun i m => g m i) :=
    fun m => ⟨gh m,ga m⟩
  obtain ⟨w,hw,after⟩ := obtain_after r.sound r.mirror r.dr ht cg
  have hf' := hf.mono (show p-2*debitG ≤ p by rarith)
  obtain ⟨s,sh,se⟩ := r.soft.solve (soft_runs r.sound hf' hw)
  choose v vh ve using fun j => (r.ray j).solve (ray_row r.sound hf' hw j)
  let b (i) : Pages Y :=
    ⟨fun m => g m i,s i,fun j l => v j l i⟩
  have cb : Clear P M a (p-lossG) b :=
    { fog := fun m => (cg m).mono (by rarith)
      soft := sh.toFringe.mono (by rarith)
      ray := fun j l => (vh j l).mono (by rarith) }
  obtain ⟨h,hh,k⟩ := cb.assemble r.sound
  refine ⟨h,hh,fun i hi => (r.full_iff hi (k i hi) (hh.at_param hi)
    (hf.at_param hi) (hw.at_param hi) (after i hi)).mpr ?_⟩

  exact
    { fog := fun m => ge m i hi
      soft := se i ⟨hi,trivial⟩
      ray := fun j => ve j i hi }

section

variable (hi : i ∈ P.s) {h : Sheet Y} (hh : Pat M (a i) q h)
    (hp : ∀ θ, ∀ x ∈ M.s, Price p (l.yy (h θ) x))

include hi hh hp

theorem pat_yy : Pat M (a i) p (fun θ => l.yy (h θ)) :=
  (r.turns.stitch (r.sound.at_param hi) hh).reprice (fun _ _ => hp)

/-- Mixed estimate needs no wall data. -/
theorem mixed (m : Fog) :
    ∀ θ, ∀ x ∈ M.s, Price (p-debitG) (sectionOf m h θ x) := by
  have u := r.sound.at_param hi
  have w := sec u hh m
  have hw := sec u (r.pat_yy hi hh hp) m
  refine (r.fog m).bound hi w.stitch (w.along 0 trivial) (fun θ x hx => ?_)
  rw [r.turns.comm u hh _ θ hx]
  exact hw.stitch.price 0 trivial θ x hx

omit r hi hh hp in
private theorem piece {s} {f : I → Sheet Y} (w : Row P M a s ∅ q f) (e : i ∈ P.s) :
    Piece M (a i) s ∅ q (f i) :=
  ⟨w.stitch.at_param e,w.along i e⟩

theorem bound
    (ht : ∀ θ, ∀ x ∈ M.s, z x = 0 → Price p (Cache.traceZ (h (double θ)) x)) :
    ∀ θ, ∀ x ∈ M.s, Price (p-lossG) (h θ x) := by
  have u := r.sound.at_param hi
  have v := r.mirror.reindex (Q := soloPad) (.const hi)
  have hf := r.pat_yy hi hh hp
  let t := collapse atWall (fun θ => Cache.traceZ (h θ))
  have k : Pat M ((a i).wall atWall) p t :=
    ((hh.traceZ u r.dr).collapse v.map v.prism).reprice
      (fun _ _ θ x hx => ht θ _ (v.map.maps hx) (r.wall x hx))
  have eqn : Full M l (fun θ => l.yy (h θ)) t h :=
    ⟨fun _ _ _ => rfl,fun _ _ _ e => by simp only [t,collapse,fixed_wall e]⟩

  have c := clear_pages u hh
  have s := shows_pages (fun _ => hh.torus u (i := 0) trivial)
  have g : ClearFog soloPad M (fun _ => a i) (p-debitG) (fun _ => (pages h).fog) :=
    fun m => ⟨(c.fog m).stitch.reprice (fun _ _ => r.mixed hi hh hp m),(c.fog m).along⟩
  obtain ⟨w,hw,after⟩ := obtain_after u v r.dr k g
  have e : (0 : K) ∈ soloPad.s := trivial
  have j := (r.full_iff hi s hh hf (hw.at_param e) (after 0 e)).mp eqn

  have hf' := hf.mono (show p-2*debitG ≤ p by rarith)
  intro θ x hx
  rw [← sum_sectionOf_apply h]
  refine .sum fun n _ => ?_
  obtain ⟨d,rfl⟩ := frame_surj n
  rw [s d θ x hx]
  rcases d with (m|(_|⟨n,b⟩))
  · exact ((g m).stitch.price 0 e θ x hx).mono (by rarith)
  · exact (r.soft.bound (i := i) ⟨hi,trivial⟩
      ⟨(soft_runs u hf' hw).toFringe.fixLeft e,fun _ a => (a trivial).elim⟩
      ⟨c.soft.fixLeft e,fun _ a => (a trivial).elim⟩
      j.soft x hx).mono (by rarith)
  · exact ((r.ray n).bound hi
      (f := rayData (fun θ => l.yy (h θ)) (w 0) n) (h := (pages h).ray n)
      (fun d => piece (ray_row u hf' hw n d) e)
      (fun g => piece (c.ray n g) e) (j.ray n) b (orient b θ) x hx).mono (by rarith)

end

theorem key : WallKey P M a l.yy where
  solve h _ k := by
    obtain ⟨g,t,e⟩ := r.solve h k
    exact ⟨g,t,fun i hi => (e i hi).1,fun i hi => (e i hi).2⟩
  bound hi _ _ hh _ hp ht := r.bound hi hh hp ht
  mixed_section hi _ _ hh _ hp s hs θ x hx :=
    (r.mixed hi hh hp ⟨s,hs⟩ θ x hx).mono (by rarith)

end Program
end Wall
end

/-! ## Resolver provider (all linear problems) -/

private theorem binPriceSMul [Zoom] (Y : Type) [AddCommGroup Y] [SMul KC Y]
    [Prices Y] [Arcs Y] [Bins Y] [Binned Y] [Racked Y] :
    PriceSMul KC Y where
  smul h k := Racked.price_iff.mpr fun i => by
    rw [bin_smul]
    exact h.mul (Racked.price_iff.mp k i)

attribute [local instance] binPriceSMul in
theorem resolveTheory [Theory] [Mono.Theory] [SpoolTheory] [PorchTheory]
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] :
    ResolveTheory where
  opt := solve_opt
  rack r u t v :=
    solve_rack r u v (turns_exterior r.physical r.physical_inv t).1
  aug r u t v _ h :=
    solve_aug r u v (turns_exterior r.physical r.physical_inv t).2 h
      (sat_foam ((Price.ofNat 2).of_le (le_trans (by norm_num) h.1) h.2))
  collar e hr hc u v hb w cert := (Wall.obtain_program e hr hc u v hb w cert).key

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Profile.resolveTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Profile
