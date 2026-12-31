module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Stencil

/-!
# Cell formulas in sideband analysis

ADS hmem, hstable. Slot data of pure angular frequencies. Use the
same patch expansions as in `Cut`.

* `heavy` cell (large mixer): `pressing` using straight spots on
  a single patch, analytically continuing at slot expense
  (`tax` plus `r`).
* `light` cell (small mixer): `singing` using two patch centers.
  When phases balance in total, the first patch sweeps a mode
  for each fixed second center.
* Helicity charge; smallness or exclusions in mismatches.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Sideband Hunt Edge

/-! ## Charge -/

namespace Charge

variable {i j : Fin 2}

private theorem mixed (v : HH) (h : v i j = 0) (h' : v j i = 0) (θ φ : K) :
    mixHel θ φ v i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp at h h' <;> simp [mixHel,h,h']

variable {x y z w : Leaf}

private theorem hole (ℓ : K) (h : x.hel ≠ i ∨ y.hel ≠ j) (q : Duo) :
    pair (x.packet ℓ) (y.packet ℓ) q i j = 0 := by
  rw [pair,x.packet_eq_single,y.packet_eq_single]
  rcases h with h|h
  · rw [Pi.single_eq_of_ne h.symm,zero_mul]
  · rw [Pi.single_eq_of_ne h.symm,mul_zero]

private theorem op (v : Twin) (h : ∀ q, v q i j = 0) (h' : ∀ q, v q j i = 0)
    (L : K) (q : Duo) : afOrderOp L v q i j = 0 := by
  have f θ φ : mix v θ φ q i j = 0 := mixed _ (h _) (h' _) ..
  simp only [afOrderOp,mixFM,mixAvg,Pi.add_apply,Pi.smul_apply,h,integralZ_apply,
    Pi.sub_apply,f,integralZ_zero,smul_zero,sub_zero,add_zero]

private theorem orth (z : Leaf) (ℓ : K) (v : Rad) (h : ∀ p, v p z.hel = 0) :
    kip2 (z.packet ℓ) v = 0 := by
  have f p : kip (z.packet ℓ p) (v p) = 0 := by
    rw [kip_pi,z.packet_eq_single]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    obtain rfl|e := eq_or_ne i z.hel
    · rw [h,kip_zero_right]
    · rw [Pi.single_eq_of_ne e,kip_zero_left]
  simp only [kip2,f,integralZ_zero]

theorem entry (ℓ : K) (h : x.hel ≠ z.hel ∨ y.hel ≠ w.hel)
    (h' : x.hel ≠ w.hel ∨ y.hel ≠ z.hel) :
    Fabric.flat.entry ℓ x y z w = 0 :=
  orth z ℓ _ fun _ => orth w ℓ _ fun _ =>
    op _ (hole ℓ h) (hole ℓ h') _ _

end Charge

/-! ## Both cells -/

structure Four (α : Type) where
  x : α
  y : α
  z : α
  w : α

structure All {α : Type} (P : α → Prop) (a : Four α) : Prop where
  x : P a.x
  y : P a.y
  z : P a.z
  w : P a.w

def Four.rev {α : Type} (a : Four α) : Four α := ⟨a.y,a.x,a.z,a.w⟩

omit [Zoom] in
theorem All.rev {α : Type} {P : α → Prop} {a : Four α}
    (h : All P a) : All P a.rev :=
  ⟨h.y,h.x,h.z,h.w⟩

abbrev Song := Four Note
abbrev SetUp := Four Spot

def notes (b : SetUp) : Song := ⟨b.x.n,b.y.n,b.z.n,b.w.n⟩

def play (ℓ : K) (a : Song) : KC :=
  Fabric.flat.entry ℓ a.x.leaf a.y.leaf a.z.leaf a.w.leaf

def light (r m : ℝ) (ℓ : K) (a : Song) : KC :=
  cell (fine .flat r m) ℓ a.x.leaf a.y.leaf a.z.leaf a.w.leaf

def heavy (r m : ℝ) (ℓ : K) (a : Song) : KC :=
  cell (coarse r m) ℓ a.x.leaf a.y.leaf a.z.leaf a.w.leaf

theorem play_eq (r m : ℝ) (ℓ : K) (a : Song) :
    play ℓ a = light r m ℓ a + heavy r m ℓ a :=
  entry_split ..

structure Couple (a : Song) : Prop where
  left : a.x.a.L = a.z.a.L
  right : a.y.a.L = a.w.a.L

structure Tied (a : Song) : Prop extends Couple a where
  same : a.x.a.L = a.y.a.L
  balance : a.x.x + a.y.x = a.z.x + a.w.x

abbrev Sounds := All Note.ClearTone
abbrev Natural (ℓ : K) := All (Note.Actual ℓ)
abbrev Proper (m : ℝ) := All (fun s : Spot => s.Ok m)
abbrev Realizes (m : ℝ) (ℓ : K) := All (fun s : Spot => s.Realized m ℓ)

variable {a : Song} {b : SetUp}

theorem Tied.rev (h : Tied a) : Tied a.rev :=
  ⟨⟨h.same.symm.trans h.left,h.same.trans h.right⟩,h.same.symm,(add_comm ..).trans h.balance⟩

theorem Tied.tie (h : Tied a) : Tie a.x.leaf a.y.leaf a.z.leaf a.w.leaf :=
  ⟨h.same,h.left,h.same.trans h.right,funext fun _ => h.balance⟩

theorem Realizes.proper (h : Realizes m ℓ b) : Proper m b :=
  ⟨h.x.toOk,h.y.toOk,h.z.toOk,h.w.toOk⟩

theorem Realizes.song (h : Realizes m ℓ b) : Natural ℓ (notes b) :=
  ⟨h.x.wind,h.y.wind,h.z.wind,h.w.wind⟩

/-! ## Large mixer -/

def printed (r m : ℝ) (ℓ : K) (a : Song) (α : K) : KC :=
  rope r m ℓ (a.x.straight.arrow thread α) (a.y.straight.arrow (wide m) α)
    (a.z.straight.arrow (wide m) α) (a.w.straight.arrow (wide m) α)

def pressing (r m : ℝ) (ℓ : K) (a : Song) : KC :=
  integralZ circleZ (printed r m ℓ a)

structure Walks (c : ℝ) (v : K → Song) : Prop where
  x : Chroma c (fun t => (v t).x.straight)
  y : Chroma c (fun t => (v t).y.straight)
  z : Chroma c (fun t => (v t).z.straight)
  w : Chroma c (fun t => (v t).w.straight)

theorem Walks.rev {c : ℝ} {v : K → Song} (h : Walks c v) :
    Walks c (fun t => (v t).rev) :=
  ⟨h.y,h.x,h.z,h.w⟩

theorem dart_straight [Rack] [RibbonTheory] (he : ℓ ≠ 0) (n : Note) (k : Taper) (α : K) :
    dart ℓ n.leaf k α = n.straight.arrow k α := by
  have e : n.leaf.tile ℓ α k = n.straight.tile k := by
    funext z
    simp only [Leaf.tile,Note.leaf,chirp_const he,mul_one,Note.straight,Spot.tile,
      dye,mode,mul_zero,KC.phase_zero,one_mul]
  rw [dart,e]; rfl

namespace Spool

variable [Rack] [QuadTheory] (l : Spool r m ℓ)
include l

theorem heavy_void (h : Natural ℓ a) (e : Couple a) (g : a.x.a.L.With a.y.a.L)
    (hn : a.x.a.L ≠ a.y.a.L) :
    heavy r m ℓ a = 0 := by
  by_contra ne
  have p := l.coarse_same (h.x.mild l) (h.y.mild l) (h.z.mild l) (h.w.mild l)
    (twin_of_pair g h.x.clear.valid) (.inl rfl) (.inr rfl)
    (.inl e.left.symm) (.inr e.right.symm) ne
  exact hn p.1.symm

theorem heavy_eq [RibbonTheory] (h : Natural ℓ a) (g : Tied a) :
    heavy r m ℓ a = pressing r m ℓ a := by
  have e := l.integrate_coarse (h.x.mild l) (h.y.mild l) (h.z.mild l) (h.w.mild l) g.tie
  unfold coarsePoint at e
  simp only [dartN,dartB,dart_straight l.pos.ne'] at e
  exact e

theorem printed_lifts (h : Sounds a) : Lifts (printed r m ℓ a) :=
  (LiftsOn.const _).smul (lifts_form (boxCore_coarse ..)
    (h.x.straight.gang l l.thin .id)
    (h.y.straight.gang l l.broad .id)
    (h.z.straight.gang l l.broad .id)
    (h.w.straight.gang l l.broad .id))

theorem pressing_price (h : Sounds a) (g : Tied a) :
    Price (3*r-tax m) (pressing r m ℓ a) := by
  have p (α : K) : Price (3*r-tax m) (printed r m ℓ a α) := by
    have p := (l.rope_paid
      (by exact ⟨⟨g.same,rfl⟩,⟨g.left,rfl⟩,⟨g.tie.same_w,rfl⟩⟩)
      (h.x.straight.paid l l.thin α) (h.y.straight.paid l l.broad α)
      (h.z.straight.paid l l.broad α) (h.w.straight.paid l l.broad α)).1
    rw [one_mul,one_mul,one_smul] at p
    exact p.mono (by price [l.active])
  exact price_circleZ ((l.printed_lifts h).restrict _) (fun α _ => p α)

private theorem pull {n : K → Note} (g : ∀ t ∈ delta, (n t).ClearTone)
    (d : Chroma (r+tax m) (fun t => (n t).straight))
    {k : Taper} (hk : Shade m k) (α : K) :
    Pull (bigW m) (fun t => (n t).straight.arrow k α) :=
  ⟨fun _ ht => (g _ ht).straight.mild l hk α,
    move_mono (d.post α) (by price [l.active,l.room]), d.tile k,d.hel⟩

theorem pressing_arc {v : K → Song} (h : ∀ t ∈ delta, Sounds (v t))
    (g : ∀ t ∈ delta, Tied (v t)) (d : Walks (r+tax m) v) :
    Arc (fun t => pressing r m ℓ (v t)) := by
  refine arc_integralZ_finite (fun α _ => ?_) (fun _ ht => (l.printed_lifts (h _ ht)).restrict _)
  refine l.arc_rope (l.pull (fun _ ht => (h _ ht).x) d.x l.thin α)
    (l.pull (fun _ ht => (h _ ht).y) d.y l.broad α)
    (l.pull (fun _ ht => (h _ ht).z) d.z l.broad α)
    (l.pull (fun _ ht => (h _ ht).w) d.w l.broad α)
    (fun t ht =>
      have e := g t ht
      ⟨⟨⟨e.same,rfl⟩,⟨e.left,rfl⟩,⟨e.tie.same_w,rfl⟩⟩, e.tie.tune α⟩) (.inr ?_)
  intro t ht
  rw [sub_sub_sub_comm]
  exact (((d.x.post α).freq t ht).sub ((d.z.post α).freq t ht)).mono (by price [l.active])

end Spool

/-! ## Small mixer -/

def rawPrint (r m : ℝ) (ℓ : K) (a : Song) (z : Spin) : KC :=
  (fan ℓ)^2 • fine .flat r m (stripN ℓ a.x.leaf z.1) (stripN ℓ a.y.leaf z.2)
    (stripB m ℓ a.z.leaf z.1) (stripB m ℓ a.w.leaf z.2)

namespace Spool

variable [Rack] [QuadTheory] (l : Spool r m ℓ) (h : Natural ℓ a)
include l h

theorem light_print : light r m ℓ a = avg (rawPrint r m ℓ a) := by
  have e := l.fine_cell (h.x.mild l) (h.y.mild l) (h.z.mild l) (h.w.mild l)
    (h.x.ok.frm.trans h.z.ok.frm.symm) (h.y.ok.frm.trans h.w.ok.frm.symm) .flat
  simp only [sweep,integralZ_smul,smul_smul,← sq] at e
  simp only [rawPrint,avg,integralZ_smul]
  exact e

theorem lifts_print : Lifts (rawPrint r m ℓ a) :=
  (LiftsOn.const _).smul (lifts_form (boxCore_fine ..)
    (((l.window (h.x.mild l)).narrow _).comp (.fst .id) (Set.mapsTo_univ ..))
    (((l.window (h.y.mild l)).narrow _).comp (.snd .id) (Set.mapsTo_univ ..))
    (((l.window (h.z.mild l)).broad _).comp (.fst .id) (Set.mapsTo_univ ..))
    (((l.window (h.w.mild l)).broad _).comp (.snd .id) (Set.mapsTo_univ ..)))

theorem turn_print : light r m ℓ a = avg (fun z => rawPrint r m ℓ a (z.2+z.1,z.1)) := by
  rw [l.light_print h,avg_swap (l.lifts_print h)]
  symm
  refine integralZ_congr' (fun β _ => circleZ_translate β ?_
    ((LiftsOn.pair .id (.const β)).post (l.lifts_print h)))
  intro α n hn
  simp only [rawPrint,stripN,stripB]
  rw [strip_periodic (h.x.mild l) l.pos.ne' _ α hn,strip_periodic (h.z.mild l) l.pos.ne' _ α hn]

theorem light_gap (g : Couple a) (ne : light r m ℓ a ≠ 0) :
    Price (closeW r m) (a.x.x - a.z.x) ∧ Price (closeW r m) (a.y.x - a.w.x) := by
  have X := h.x.mild l
  have Y := h.y.mild l
  have Z := h.z.mild l
  have W := h.w.mild l
  obtain ⟨_,_,_,_,ha⟩ := l.any_node X Y Z W (boxCore_fine ..) ne
  have p := l.fine_node X Y Z W (congrArg Line.frm g.left) (congrArg Line.frm g.right) ha
  have aux {n k : Note} (h : n.Actual ℓ) (e : n.a.L = k.a.L)
      (d : Price (closeW r m) (n.a.f n.x - k.a.f k.x)) :
      Price (closeW r m) (n.x-k.x) := by
    rw [Key.f,Key.f,← e,← sub_div] at d
    zprice [h.clear.valid.radius,d]
  exact ⟨aux h.x g.left p.1.2,aux h.y g.right p.2.2⟩

end Spool

def twoSpots (m : ℝ) (s t : Spot) (α : K) : Dyad :=
  ⟨s.post α, s.n.a.hel,t.n.a.hel,s.tile thread,t.tile (wide m)⟩

def joinChord (m : ℝ) (b : SetUp) (α β : K) : Chord :=
  ⟨twoSpots m b.x b.z α,twoSpots m b.y b.w β⟩

def flatSound (r m : ℝ) (ℓ : K) (b : SetUp) (α β : K) : KC :=
  (joinChord m b α β).flat ℓ (knife r m)

/-- Both dyads on common posts. -/
structure Joined (b : SetUp) : Prop where
  left (α : K) : b.x.post α = b.z.post α
  right (β : K) : b.y.post β = b.w.post β

theorem ket_eq (s t : Spot) (α : K) :
    (twoSpots m s t α).ket ℓ = (s.arrow thread α).signal ℓ := rfl

theorem bra_eq {s t : Spot} {α : K} (h : s.post α = t.post α) :
    (twoSpots m s t α).bra ℓ = (t.arrow (wide m) α).signal ℓ := by
  simp only [Dyad.bra,twoSpots,h]; rfl

theorem flat_sound (h : Joined b) (α β : K) :
    flatSound r m ℓ b α β = (fan ℓ)^2 • dotFour (fine .flat r m) ℓ
      (b.x.arrow thread α) (b.y.arrow thread β) (b.z.arrow (wide m) α) (b.w.arrow (wide m) β) := by
  simp only [flatSound,Chord.flat,Chord.box,joinChord,ket_eq,bra_eq (h.left α),bra_eq (h.right β)]
  rfl

def tones (ℓ : K) (b : SetUp) (α β : K) : KC :=
  b.x.phase ℓ α * conj (b.z.phase ℓ α) * (b.y.phase ℓ β * conj (b.w.phase ℓ β))

theorem tones_price (ℓ : K) (b : SetUp) (α β : K) :
    Price 0 (tones ℓ b α β) := by
  unfold tones Spot.phase stamp
  zprice []

namespace Spool

variable [Rack] [QuadTheory] (l : Spool r m ℓ)
include l

theorem pair_fit {s t : Spot} (hs : s.Ok m) (ht : t.Ok m) (α : K) : Fit m (twoSpots m s t α) :=
  ⟨(hs.post α).mono (by price [l.active]),hs.band l l.thin,ht.band l l.broad,
    hs.price l l.thin,ht.price l l.broad⟩

section

variable (h : Proper m b)
include h

theorem joined_good (α β : K) : (joinChord m b α β).Good (smallW m) (bigW m) :=
  ⟨l.pair_fit h.x h.z α,l.pair_fit h.y h.w β,h.x.clear.frm.trans h.y.clear.frm.symm⟩

omit [Rack] in
theorem joined_cross (α β : K) : (joinChord m b α β).Cross (smallW m) :=
  have e : 0 ≤ smallW m := by price [l.active]
  ⟨⟨fun _ => (h.x.row_band ..).mono e e,fun _ => (h.z.row_band ..).mono e e⟩,
   ⟨fun _ => (h.y.row_band ..).mono e e,fun _ => (h.w.row_band ..).mono e e⟩⟩

theorem flatSound_lifts (g : Joined b) : Lifts (Function.uncurry (flatSound r m ℓ b)) := by
  change Lifts (fun z : Spin => flatSound r m ℓ b z.1 z.2)
  simp only [flat_sound g]
  exact (LiftsOn.const _).smul (lifts_form (boxCore_fine ..)
    (h.x.gang l l.thin (.fst .id))
    (h.y.gang l l.thin (.snd .id))
    (h.z.gang l l.broad (.fst .id))
    (h.w.gang l l.broad (.snd .id)))

end

theorem print_eq [RibbonTheory] (h : Realizes m ℓ b) (g : Joined b) (α β : K) :
    rawPrint r m ℓ (notes b) (α,β) = tones ℓ b α β * flatSound r m ℓ b α β := by
  simp only [rawPrint,notes,stripN,stripB]
  rw [h.x.strip_eq l.pos.ne',h.y.strip_eq l.pos.ne',h.z.strip_eq l.pos.ne',h.w.strip_eq l.pos.ne',
    pull_four (boxCore_fine ..)
      (h.proper.x.nice l l.thin _) (h.proper.y.nice l l.thin _)
      (h.proper.z.nice l l.broad _) (h.proper.w.nice l l.broad _),
    flat_sound g, ← mul_smul_comm]
  rfl

end Spool

/-! ## Singing -/

def verse (r m : ℝ) (ℓ k : K) (b : SetUp) (z : Spin) : KC :=
  KC.phase (k*z.2) * flatSound r m ℓ b (z.2+z.1) z.1

def singing (r m : ℝ) (ℓ k : K) (b : SetUp) : KC :=
  avg (verse r m ℓ k b)

def stanza (r m : ℝ) (ℓ k : K) (b : SetUp) (β : K) : KC :=
  ∫ᶻ θ, verse r m ℓ k b (β,θ) ∂circleZ

theorem stanza_mode (k : K) (b : SetUp) (β : K) :
    stanza r m ℓ k b β = flatMode ℓ (knife r m) (joinChord m b 0 β) (-k) := by
  simp only [flatMode,modeZ,neg_mul,neg_neg]; rfl

variable {k : K}

structure Tune (ℓ k : K) (a : Song) : Prop where
  left : a.x.x - a.z.x = bump ℓ k
  right : a.w.x - a.y.x = bump ℓ k

private theorem primitive_pair (x y α : K) :
    primitive (fun _ => x) α - primitive (fun _ => y) α =
      primitive (fun _ => x-y) α :=
  (congrFun (map_sub primitiveLinear (fun _ => x) (fun _ => y)) α).symm

theorem Tune.tones [Rack] [RibbonTheory] (h : Tune ℓ k (notes b)) (he : ℓ ≠ 0)
    (θ β : K) :
    tones ℓ b (θ+β) β = KC.phase (k*θ) := by
  simp only [Stitch.tones,Spot.phase,stamp,KC.conj_phase,← KC.phase_add,← sub_eq_add_neg,← sub_div]
  have hx : b.x.n.x - b.z.n.x = bump ℓ k := h.left
  have hy : b.w.n.x - b.y.n.x = bump ℓ k := h.right
  rw [← add_div, ← neg_sub (primitive (fun _ => b.w.n.x) β), ← sub_eq_add_neg,
    primitive_pair,primitive_pair,hx,hy,
    (Ribbon.const (p := 0) (bump ℓ k)).primitive_sub, integralZ_const,boxZ_mass_k,
    add_sub_cancel_right, smul_eq_mul,mul_comm θ, bump,mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero _ he)]

structure Echoes (m : ℝ) (v : K → SetUp) : Prop where
  x : Chroma (toll m) (fun t => (v t).x)
  y : Chroma (toll m) (fun t => (v t).y)
  z : Chroma (toll m) (fun t => (v t).z)
  w : Chroma (toll m) (fun t => (v t).w)
  sep (α β t : K) : (joinChord m (v t) α β).sep = (joinChord m (v 0) α β).sep

namespace Spool

variable [Rack] [QuadTheory] (l : Spool r m ℓ)
include l

theorem singing_eq [RibbonTheory] (h : Realizes m ℓ b) (g : Joined b)
    (e : Tune ℓ k (notes b)) : light r m ℓ (notes b) = singing r m ℓ k b := by
  rw [l.turn_print h.song]
  simp only [l.print_eq h g, e.tones l.pos.ne']
  rfl

section

variable (h : Proper m b) (g : Joined b)
include h g

theorem verse_lifts : Lifts (verse r m ℓ k b) :=
  (.mul (.phase (.mul (.const _) (.snd .id)))
    ((LiftsOn.id.snd.add LiftsOn.id.fst |>.pair (.fst .id)).post (l.flatSound_lifts h g)))

theorem stanza_lifts : Lifts (stanza r m ℓ k b) :=
  .integralZ_finite ((l.verse_lifts h g).restrict _)

theorem singing_of {p : ℝ} (hp : ∀ β, Price p (stanza r m ℓ k b β)) :
    Price p (singing r m ℓ k b) :=
  price_circleZ ((l.stanza_lifts h g).restrict _) (fun β _ => hp β)

theorem singing_sub {p : ℝ} {z : KC} (hp : ∀ β, Price p (stanza r m ℓ k b β - z)) :
    Price p (singing r m ℓ k b - z) := by
  have e := price_circleZ (((l.stanza_lifts h g).sub (.const z)).restrict _)
    (fun β _ => hp β)
  rw [integralZ_sub,circleZ_const] at e; exact e

end

variable [EdgeTheory]

theorem singing_arc (k : K) {v : K → SetUp} (h : ∀ t ∈ delta, Proper m (v t))
    (g : ∀ t ∈ delta, Joined (v t)) (d : Echoes m v) :
    Arc (fun t => singing r m ℓ k (v t)) := by
  refine avg_arc (fun _ ht => l.verse_lifts (h _ ht) (g _ ht)) ?_
  rintro ⟨β,θ⟩
  let q t := joinChord m (v t) (θ+β) β
  have good t ht := l.joined_good (h t ht) (θ+β) β
  have mv : Chord.Motion q (toll m) :=
    ⟨⟨d.x.post _,d.x.hel,d.z.hel,d.x.tile _,d.z.tile _⟩,
     ⟨d.y.post _,d.y.hel,d.w.hel,d.y.tile _,d.w.tile _⟩⟩
  have a := l.law.mixPart_arc mv good (fun t _ => by
    simp only [q,d.sep (θ+β) β t]; zprice [])
  have f := a.add (l.law.diag_arc mv good (fun _ _ => rfl))
  simp only [Chord.mixPart, sub_add_cancel] at f
  exact (Arc.const _).mul f

end Spool

theorem price_avg [Rack] {p : ℝ} {f : Spin → KC} (hf : Lifts f) (h : Price p f) :
    Price p (avg f) :=
  price_circleZ (.integralZ_finite (hf.restrict _)) (fun _ _ =>
    price_circleZ ((LiftsOn.pair (.const _) .id).post hf) (fun _ _ => h _))

theorem Spool.singing_price [Rack] [QuadTheory] [EdgeTheory] (l : Spool r m ℓ)
    (h : Proper m b) (g : Joined b) (k : K) :
    Price (-(toll m)) (singing r m ℓ k b) := by
  refine price_avg (l.verse_lifts h g) ?_
  rintro ⟨β,θ⟩
  have p : Price (-(toll m)) (flatSound r m ℓ b (θ+β) β) :=
    l.law.flat_price (l.joined_good h _ _)
  simp only [verse]
  zprice [p]

/-! ## Mismatch -/

def Unpaired (a : Song) : Prop :=
  a.x.a.hel ≠ a.z.a.hel ∨ a.y.a.hel ≠ a.w.a.hel

namespace Spool

variable (l : Spool r m ℓ)
include l

private def inSpot (ℓ : K) (n : Note) (t : K) : Spot := ⟨n,t,(n.x-t)/ℓ⟩

private theorem in_spot {n : Note} {t : K} (h : n.Actual ℓ) (p : Price (closeW r m) (t-n.x)) :
    (inSpot ℓ n t).Realized m ℓ := by
  have e : Clear n.a t := by
    simpa only [add_sub_cancel] using h.clear.add (p.high (by price [l.active,l.room]))
  refine ⟨⟨e,h.tone,?_⟩,h,?_⟩
  · show Price _ ((n.x-t)/ℓ)
    rw [← neg_sub t]
    zprice [p,l.active,l.price]
  · show t + ℓ*((n.x-t)/ℓ) = n.x
    rw [mul_div_cancel₀ _ l.pos.ne',add_sub_cancel]

variable [Rack] [QuadTheory] [EdgeTheory] [RibbonTheory]

private theorem mismatch_spots (h : Realizes m ℓ b) (g : Joined b)
    (u : Unpaired (notes b)) :
    Price (7*r) (light r m ℓ (notes b)) := by
  rw [l.light_print h.song]
  refine price_avg (l.lifts_print h.song) ?_
  rintro ⟨α,β⟩
  rw [l.print_eq h g]
  have p : Price (8*r-toll m) (flatSound r m ℓ b α β) :=
    l.law.flat_mismatch (l.joined_good h.proper _ _)
      (fun e => u.elim (· e.1) (· e.2))
  zprice [p,tones_price ℓ b α β,l.room,l.active]

theorem light_unpaired (h : Natural ℓ a) (e : Couple a) (u : Unpaired a) :
    Price (7*r) (light r m ℓ a) := by
  by_cases hz : light r m ℓ a = 0
  · rw [hz]; zprice []
  let b : SetUp := ⟨a.x.straight,a.y.straight,inSpot ℓ a.z a.x.x,inSpot ℓ a.w a.y.x⟩
  have p := l.light_gap h e hz
  have H : Realizes m ℓ b :=
    ⟨h.x.straight,h.y.straight,l.in_spot h.z p.1,l.in_spot h.w p.2⟩
  have aux (n n' : Note) (e : n.a.L = n'.a.L) (α : K) :
      n.straight.post α = (inSpot ℓ n' n.x).post α := by
    simp only [Spot.post,Note.straight,inSpot,Key.f,e]
  have he : a = notes b := rfl
  rw [he] at u ⊢
  exact l.mismatch_spots H ⟨aux a.x a.z e.left,aux a.y a.w e.right⟩ u

omit l [Rack] [QuadTheory] [EdgeTheory] [RibbonTheory] in
private theorem unpaired {p q r s : Key}
    (e : p.L = r.L) (f : q.L = s.L) (h : p ≠ r ∨ q ≠ s) :
    p.hel ≠ r.hel ∨ q.hel ≠ s.hel :=
  h.imp (fun n hp => n (Key.ext e hp)) (fun n hq => n (Key.ext f hq))

theorem mismatch (h : Natural ℓ a) (g : Spaced a.x.a a.y.a)
    (u : Mismatch a.x.a a.y.a a.z.a a.w.a) :
    Price (6*r) (play ℓ a) := by
  obtain ⟨left,right,f,t⟩ := u
  have e : Couple a := ⟨left,right⟩
  have v : Unpaired a := unpaired left right f
  by_cases d : a.x.a.L = a.y.a.L
  · have z : play ℓ a = 0 :=
      Charge.entry ℓ v (unpaired (d.trans right) (d.symm.trans left) t)
    rw [z]; zprice []
  rw [play_eq r m,l.heavy_void h e (h.x.clear.pair h.y.clear g) d,add_zero]
  exact (l.light_unpaired h e v).mono (by price [l.room,l.active])

end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
