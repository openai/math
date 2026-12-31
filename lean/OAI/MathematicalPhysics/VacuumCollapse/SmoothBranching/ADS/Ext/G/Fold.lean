module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Periods, true and artificial

Slides, tile conditions, and maps for making a function periodic
in some dummy directions by folding space into intervals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra

variable {α : Type}

@[expose] def TilesOn {A B : Type} [Deck A] [Add A] (p : A) (s : Set A) (f : A → B) : Prop :=
  ∀ ⦃t⦄, Slides p t → ∀ ⦃x⦄, x ∈ s → f (x+t) = f x

@[expose] def Ticks.trueSpace [Zero α] (b : Ticks α) : Col 4 α :=
  vec4 b.period 0 0 0

@[expose] def Ticks.trueFreq [Field α] (b : Ticks α) : α × α :=
  (b.period / b.m, 0)

@[expose] def Ticks.trueOpt [Zoom] (b : Ticks K) : TS K :=
  (b.period / b.m, vec3 (2*K.pi) 0 0, 0)

/-! ## Slide calculus -/

class DeckLaw (A : Type) [AddCommGroup A] [Deck A] : Prop where
  slides_self (p : A) : Slides p p
  eq_zero {t : A} : Slides 0 t → t = 0
  trans {p q t : A} : Slides p q → Slides q t → Slides p t
  sub {p x y : A} : Slides p x → Slides p y → Slides p (x-y)

namespace Deck.Slides

variable {A : Type} [AddCommGroup A] [Deck A] [DeckLaw A]
variable {p x y : A}

alias self := DeckLaw.slides_self
alias trans := DeckLaw.trans
alias sub := DeckLaw.sub
alias eq_zero := DeckLaw.eq_zero

theorem zero : Slides p 0 := (sub_self p) ▸ (self p).sub (self p)

theorem neg (h : Slides p x) : Slides p (-x) :=
  (zero_sub x) ▸ zero.sub h

theorem add (h : Slides p x) (g : Slides p y) : Slides p (x+y) :=
  (sub_neg_eq_add x y) ▸ h.sub g.neg

end Deck.Slides

instance : DeckLaw ℝ where
  slides_self _ := ⟨1, by rw [Int.cast_one, one_mul]⟩
  eq_zero := by rintro _ ⟨_,rfl⟩; exact mul_zero _
  trans := by
    rintro _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨j*i, by rw [Int.cast_mul, mul_assoc]⟩
  sub := by
    rintro _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact ⟨i-j, by rw [Int.cast_sub, sub_mul]⟩

instance [Zoom] : DeckLaw K where
  slides_self p := ⟨1, .one, (one_mul p).symm⟩
  eq_zero := by rintro _ ⟨_,_,rfl⟩; exact mul_zero _
  trans := by
    rintro _ _ _ ⟨_,hi,rfl⟩ ⟨_,hj,rfl⟩
    exact ⟨_, hj.mul hi, (mul_assoc ..).symm⟩
  sub := by
    rintro _ _ _ ⟨_,hi,rfl⟩ ⟨_,hj,rfl⟩
    exact ⟨_, hi.sub hj, (sub_mul ..).symm⟩

instance {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Deck (A i)] [∀ i, DeckLaw (A i)] : DeckLaw (∀ i, A i) where
  slides_self _ _ := .self _
  eq_zero h := funext fun i => (h i).eq_zero
  trans h g i := (h i).trans (g i)
  sub h g i := (h i).sub (g i)

instance {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Deck A] [Deck B] [DeckLaw A] [DeckLaw B] : DeckLaw (A × B) where
  slides_self _ := ⟨.self _, .self _⟩
  eq_zero h := Prod.ext h.1.eq_zero h.2.eq_zero
  trans h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  sub h g := ⟨h.1.sub g.1, h.2.sub g.2⟩

section
variable {A B : Type} [Deck A] [AddCommGroup A]
variable {p q : A} {U V : Set A} {f : A → B}

theorem Tiles.on (h : Tiles p f) : TilesOn p U f :=
  fun _ hg _ _ => h hg _

theorem TilesOn.mono (h : TilesOn p U f) (g : V ⊆ U) : TilesOn p V f :=
  fun _ ha _ hx => h ha (g hx)

theorem tilesOn_univ : TilesOn p Set.univ f ↔ Tiles p f :=
  ⟨fun h _ hg _ => h hg (Set.mem_univ _), fun h => h.on⟩

variable [DeckLaw A]

theorem TilesOn.weaken (h : TilesOn p U f) (g : Slides p q) : TilesOn q U f :=
  fun _ ha => h (g.trans ha)

theorem Tiles.weaken (h : Tiles p f) (g : Slides p q) : Tiles q f :=
  fun _ ha => h (g.trans ha)

end

theorem Deck.Slides.vec3 [Deck α] {a b c x y z : α}
    (ha : Slides a x) (hb : Slides b y) (hc : Slides c z) :
    Slides (vec3 a b c) (vec3 x y z) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc

theorem Deck.Slides.vec4 [Deck α] {a b c d x y z w : α}
    (ha : Slides a x) (hb : Slides b y) (hc : Slides c z) (hd : Slides d w) :
    Slides (vec4 a b c d) (vec4 x y z w) := by
  intro i
  fin_cases i
  exact ha
  exact hb
  exact hc
  exact hd

namespace Ticks

section
variable [Field α] [Deck α] [DeckLaw α] (b : Ticks α)

theorem space_true : Slides b.spacePer b.trueSpace :=
  .vec4 (.self _) .zero .zero .zero

theorem freq_true : Slides b.freqPer b.trueFreq :=
  ⟨.self _, .zero⟩

end

variable [Zoom] (b : Ticks K)

theorem opt_true : Slides b.optPer b.trueOpt :=
  ⟨.self _, .vec3 (.self _) .zero .zero, .zero⟩

theorem slides_trueSpace {v : KV 4} :
    Slides b.trueSpace v ↔ ∃ i, IntK i ∧ v = vec4 (i*b.period) 0 0 0 := by
  constructor
  · intro h
    obtain ⟨i,hi,g⟩ := h 0
    refine ⟨i,hi,funext fun j => ?_⟩
    fin_cases j
    exact g
    exact (h 1).eq_zero
    exact (h 2).eq_zero
    exact (h 3).eq_zero
  · rintro ⟨_,hi,rfl⟩
    exact .vec4 ⟨_,hi,rfl⟩ .zero .zero .zero

theorem slides_trueFreq {v : K × K} :
    Slides b.trueFreq v ↔ ∃ i, IntK i ∧ v = (i*(b.period/b.m), 0) := by
  constructor
  · intro h
    obtain ⟨i,hi,g⟩ := h.1
    exact ⟨i,hi,Prod.ext g h.2.eq_zero⟩
  · rintro ⟨_,hi,rfl⟩
    exact ⟨⟨_,hi,rfl⟩,.zero⟩

theorem slides_trueOpt {v : TS K} :
    Slides b.trueOpt v ↔
      ∃ i j, IntK i ∧ IntK j ∧ v = (i*(b.period/b.m), vec3 (j*(2*K.pi)) 0 0, 0) := by
  constructor
  · intro h
    obtain ⟨i,hi,g⟩ := h.1
    obtain ⟨j,hj,f⟩ := h.2.1 0
    refine ⟨i,j,hi,hj,Prod.ext g (Prod.ext (funext fun k => ?_) h.2.2.eq_zero)⟩
    fin_cases k
    exact f
    exact (h.2.1 1).eq_zero
    exact (h.2.1 2).eq_zero
  · rintro ⟨_,_,hi,hj,rfl⟩
    exact ⟨⟨_,hi,rfl⟩, .vec3 ⟨_,hj,rfl⟩ .zero .zero, .zero⟩

end Ticks

/-! ## Scalar fold -/

variable [Zoom]

namespace Fold

private def center (y : K) : K :=
  y * K.smoothTransition (y + 100000) * K.smoothTransition (100000 - y)

/-- Two relevant representatives, in decreasing order. -/
private theorem center_sep {x y : K} (hx : x ≤ 500001) (hy : -500001 ≤ y)
    (h : dummy ≤ x - y) : center x = center y := by
  unfold dummy at h
  have a : 100000 - x ≤ 0 := by linarith only [hy,h]
  have b : y + 100000 ≤ 0 := by linarith only [hx,h]
  rw [center, K.smoothTransition.zero_of_nonpos a, mul_zero,
    center, K.smoothTransition.zero_of_nonpos b, mul_zero, zero_mul]

private theorem center_eq {x y : K} (hx : |x| ≤ 500001) (hy : |y| ≤ 500001)
    (h : Slides dummy (x-y)) : center x = center y := by
  obtain ⟨i,hi,e⟩ := h
  have hp : 0 ≤ (dummy : K) := by unfold dummy; norm_num
  rcases lt_trichotomy i 0 with hi' | rfl | hi'
  · refine (center_sep (abs_le.mp hy).2 (abs_le.mp hx).1 ?_).symm
    rw [← neg_sub, e, ← neg_mul]
    exact le_mul_of_one_le_left hp (by linarith only [hi.add_one_le .zero hi'])
  · rw [sub_eq_zero.mp (e.trans (zero_mul _))]
  · refine center_sep (abs_le.mp hx).2 (abs_le.mp hy).1 ?_
    rw [e]
    exact le_mul_of_one_le_left hp (by simpa using IntK.zero.add_one_le hi hi')

private def residue (x : ℝ) : ℝ :=
  x - (round (x/dummy) : ℝ) * dummy

omit [Zoom] in
private theorem residue_bound (x : ℝ) : |residue x| ≤ 500000 := by
  have hp : 0 < (dummy : ℝ) := by unfold dummy; norm_num
  have h := mul_le_mul_of_nonneg_right (abs_sub_round (x / dummy)) (abs_nonneg dummy)
  rw [show (1/2 : ℝ)*|dummy| = 500000 by unfold dummy; norm_num,
    ← abs_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at h
  exact h

private theorem choose_read {a : K} {x : Hy ℝ} (hx : Reads a x) :
    ∃ b, |b| ≤ 500000 ∧ Slides dummy (a-b) ∧ Reads b (residue x) := by
  have hm : Moderate (residue x) :=
    (Moderate.const 500000).of_bound (.of_abs_le
      (.of_forall ((residue_bound _).trans (le_abs_self _))))
  obtain ⟨b,hb⟩ := hm.exists_value
  have hp : (dummy : K) ≠ 0 := by unfold dummy; norm_num
  refine ⟨b, hb.abs.le (.ofNat _) (.of_forall (residue_bound _)),
    ⟨_, ?_, (div_mul_cancel₀ _ hp).symm⟩, hb⟩
  refine ⟨round (x / dummy),
    ((hx.sub hb).div (.ofNat _) hp).congr (.of_forall ?_)⟩
  intro
  rw [residue, sub_sub_cancel]
  exact mul_div_cancel_right₀ _ (by unfold dummy; norm_num)

private theorem loosen : (500000:K) ≤ 500001 := by norm_num

end Fold

open Fold

/-- Scalar folding function. -/
def fold (x : K) : K := center (choose_read (.rep x)).choose

private theorem fold_eq {x y : K} (h : Slides dummy (x-y)) (hy : |y| ≤ 500001) :
    fold x = center y := by
  obtain ⟨hz,hz',_⟩ := (choose_read (.rep x)).choose_spec
  refine center_eq (hz.trans loosen) hy ?_
  simpa only [sub_sub_sub_cancel_left] using h.sub hz'

theorem tiles_fold : Tiles dummy fold := by
  intro t ht x
  obtain ⟨y,hy,g,_⟩ := choose_read (.rep x)
  rw [fold_eq g (hy.trans loosen)]
  exact fold_eq (by rw [add_sub_right_comm]; exact g.add ht) (hy.trans loosen)

theorem lifts_fold : LiftsOn fold Set.univ := by
  refine ⟨fun x => residue x * Real.smoothTransition (residue x + 100000) *
    Real.smoothTransition (100000 - residue x), ?_⟩
  intro a _ x hx
  obtain ⟨b,hb,g,hr⟩ := choose_read hx
  rw [fold_eq g (hb.trans loosen)]
  exact (hr.mul (hr.add (.ofNat _)).smoothTransition).mul
    ((Reads.ofNat _).sub hr).smoothTransition

theorem fold_small {x : K} (h : |x| ≤ 10000) : fold x = x := by
  have a : 1 ≤ x + 100000 := by linarith only [(abs_le.mp h).1]
  have b : 1 ≤ 100000 - x := by linarith only [(abs_le.mp h).2]
  rw [fold_eq (by rw [sub_self]; exact .zero) (h.trans (by norm_num)), center,
    K.smoothTransition.one_of_one_le a, K.smoothTransition.one_of_one_le b, mul_one, mul_one]

theorem abs_fold_le (x : K) : |fold x| ≤ 500000 := by
  have step (a b : K) : |a * K.smoothTransition b| ≤ |a| := by
    rw [abs_mul, abs_of_nonneg (K.smoothTransition.nonneg b)]
    exact mul_le_of_le_one_right (abs_nonneg _) (K.smoothTransition.le_one b)
  obtain ⟨y,hy,g,_⟩ := choose_read (.rep x)
  rw [fold_eq g (hy.trans loosen), center]
  exact (step ..).trans ((step ..).trans hy)

theorem price_fold (x : K) : Price 0 (fold x) :=
  (Price.ofNat _).of_abs_le ((abs_fold_le x).trans (le_abs_self _))

section
variable [ElemTheory]

private theorem hol_center (x : K) : Hol center (disc 0 x) := by
  refine (Hol.id.mul ((hol_smoothTransition (x + 100000)).comp
      (Hol.id.add (.const _)) ?_)).mul
    ((hol_smoothTransition (100000 - x)).comp ((Hol.const _).sub .id) ?_)
  · intro y h
    change High 0 (y + _ - _)
    rwa [add_sub_add_right_eq_sub]
  · intro y h
    change High 0 (_ - y - _)
    rw [sub_sub_sub_cancel_left]
    exact High.sub_symm h

theorem hol_fold (x : K) : Hol fold (disc 0 x) := by
  obtain ⟨y,hy,g,_⟩ := choose_read (.rep x)
  let u (z : K) := z - x + y
  have hu : Hol u (disc 0 x) := (Hol.id.sub (.const _)).add (.const _)
  have hm : Set.MapsTo u (disc 0 x) (disc 0 y) := by
    intro z hz
    change High 0 (z-x+y-y)
    rwa [add_sub_cancel_right]
  refine ((hol_center y).comp hu hm).congr ?_
  intro z hz
  change center (z-x+y) = _
  symm
  apply fold_eq
  · rwa [← sub_sub, sub_sub_cancel]
  · have b : |z-x| ≤ 1 := by simpa using (High.abs_lt_mon hz).le
    exact (abs_add_le ..).trans ((add_le_add b hy).trans (by norm_num))

theorem stored_fold : Stored 0 0 dummy fold :=
  ⟨price_fold, hol_fold, tiles_fold, lifts_fold⟩

theorem high_fold [ArcTheory] {x y : K} {r : ℝ} (hr : 0 ≤ r) (h : High r (y-x)) :
    High r (fold y - fold x) := by
  simpa only [zero_add, sub_zero] using (hol_fold x).high_sub_disc (fun z _ => price_fold z)
    (h.mono hr) mem_disc_self h

end

/-! ## Coordinatewise folding -/

variable {A B R S : Type}

/-- An operation u for changing periods. -/
structure Wrap [Deck A] [Add A] [Sub A] [Prices A] [Arcs A] [Reps A R]
    (p q : A) (u : A → A) : Prop where
  hol (x : A) : Hol u (disc 0 x)
  mapsTo ⦃r : ℝ⦄ (hr : 0 ≤ r) (x : A) : Set.MapsTo u (disc r x) (disc r (u x))
  lift : LiftsOn u Set.univ
  slide ⦃t⦄ (h : Slides q t) (x : A) : Slides p (u (x+t) - u x)

section
variable [Deck A] [AddCommGroup A] [Prices A] [Arcs A] [Reps A R] {p q : A} {u : A → A}

theorem Wrap.hol' (h : Wrap p q u) {r : ℝ} (hr : 0 ≤ r) (x : A) : Hol u (disc r x) :=
  (h.hol x).mono fun _ g => High.mono g hr

theorem Tiles.wrap {f : A → B} (h : Tiles p f) (hu : Wrap p q u) :
    Tiles q (fun x => f (u x)) := by
  intro _ ht x
  simpa only [add_sub_cancel] using h (hu.slide ht x) (u x)

theorem Stored.wrap [Prices B] [Arcs B] [Reps B S] {c r : ℝ} {f : A → B}
    (h : Stored c r p f) (hu : Wrap p q u) (hr : 0 ≤ r) :
    Stored c r q (fun x => f (u x)) where
  price _ := h.price _
  hol x := (h.hol _).comp (hu.hol' hr x) (hu.mapsTo hr x)
  tile := h.tile.wrap hu
  lift := h.lift.comp hu.lift (Set.mapsTo_univ ..)

namespace Wrap

theorem id (p : A) : Wrap p p id where
  hol _ := .id
  mapsTo _ _ _ := fun _ h => h
  lift := .id
  slide _ ht x := by rwa [id_eq,id_eq, add_sub_cancel_left]

variable [Deck B] [AddCommGroup B] [Prices B] [Arcs B] [Reps B S]

theorem pair {p' q' : B} {v : B → B} (h : Wrap p q u) (g : Wrap p' q' v) :
    Wrap (p,p') (q,q') (fun x => (u x.1, v x.2)) where
  hol x :=
    ((h.hol x.1).comp (Hol.id (U:=disc 0 x)).fst (fun _ a => (mem_disc.mp a).fst)).pair
      ((g.hol x.2).comp Hol.id.snd (fun _ a => (mem_disc.mp a).snd))
  mapsTo _ hr x := fun _ a =>
    High.pair (h.mapsTo hr x.1 ((mem_disc.mp a).fst)) (g.mapsTo hr x.2 ((mem_disc.mp a).snd))
  lift := (h.lift.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).pair
    (g.lift.comp LiftsOn.id.snd (Set.mapsTo_univ ..))
  slide _ ht x := ⟨h.slide ht.1 x.1, g.slide ht.2 x.2⟩

theorem pi {ι : Type} [Finite ι] {a b : ι → A} {f : ι → A → A}
    (h : ∀ i, Wrap (a i) (b i) (f i)) : Wrap a b (fun x i => f i (x i)) where
  hol x := hol_pi_iff.mpr fun i =>
    ((h i).hol (x i)).comp (Hol.id.apply i) (fun _ a => High.apply a i)
  mapsTo _ hr x := fun _ a =>
    high_pi_iff.mpr fun i => (h i).mapsTo hr (x i) (High.apply a i)
  lift := .pi fun i => (h i).lift.comp (LiftsOn.id.apply i) (Set.mapsTo_univ ..)
  slide _ ht x i := (h i).slide (ht i) (x i)

end Wrap
end

@[expose] def foldSpace (x : KV 4) : KV 4 :=
  fun i => vec4 id fold fold fold i (x i)

@[expose] def foldFreq (x : K × K) : K × K :=
  (x.1, fold x.2)

@[expose] def foldOpt (x : TS K) : TS K :=
  (x.1,
   fun i => vec3 id fold fold i (x.2.1 i),
   fun i => fold (x.2.2 i))

section
variable [ElemTheory] [ArcTheory]

theorem wrap_fold : Wrap 0 dummy fold where
  hol := hol_fold
  mapsTo _ hr _ := fun _ a => high_fold hr a
  lift := lifts_fold
  slide _ ht x := by rw [tiles_fold ht x, sub_self]; exact .zero

namespace Ticks
variable (b : Ticks K)

theorem wrap_space : Wrap b.trueSpace b.spacePer foldSpace := by
  refine .pi (f := vec4 id fold fold fold) fun i => ?_
  fin_cases i
  exact .id b.period
  all_goals exact wrap_fold

theorem wrap_freq : Wrap b.trueFreq b.freqPer foldFreq :=
  (Wrap.id (b.period/b.m)).pair wrap_fold

theorem wrap_opt : Wrap b.trueOpt b.optPer foldOpt := by
  refine .pair (.id _) (.pair (.pi (f := vec3 id fold fold) (fun i => ?_))
    (.pi (f := fun _ => fold) (fun _ => wrap_fold)))
  fin_cases i
  exact .id (2*K.pi)
  all_goals exact wrap_fold

end Ticks
end

theorem foldSpace_small {x : KV 4} (h : ∀ i, i ≠ 0 → |x i| ≤ 10000) :
    foldSpace x = x := by
  funext i
  fin_cases i
  rfl
  exact fold_small (h 1 (by decide))
  exact fold_small (h 2 (by decide))
  exact fold_small (h 3 (by decide))

theorem foldFreq_small {x : K × K} (h : |x.2| ≤ 10000) : foldFreq x = x :=
  Prod.ext rfl (fold_small h)

theorem foldOpt_small {x : TS K} (h : ∀ i, i ≠ 0 → |x.2.1 i| ≤ 10000)
    (h' : ∀ i, |x.2.2 i| ≤ 10000) : foldOpt x = x := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => fold_small (h' i)))
  fin_cases i
  rfl
  exact fold_small (h 1 (by decide))
  exact fold_small (h 2 (by decide))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
