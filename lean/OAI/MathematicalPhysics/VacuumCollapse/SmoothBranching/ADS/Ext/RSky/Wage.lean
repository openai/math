module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Wages

Closure rules. See `Core` for the definitions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set Filter

variable [Zoom] {A B C D R S T U : Type} {w q : ℝ}

/-! ## Schedules -/

namespace ScheduleZ

variable {P : ScheduleZ A}

theorem Trial.free [Arcs A] {x} (h : P.Trial x) : P.free.Trial x :=
  ⟨h.arc, h.maps, h.probe⟩

section
variable [AddCommGroup A] [Prices A] {s : Set A}

omit [Zoom] in
theorem Buffered.weaken (h : Buffered w s) (hle : w ≤ q) : Buffered q s :=
  fun _ ha => (disc_anti hle).trans (h ha)

variable [Arcs A]

theorem Open.weaken (h : P.Open w) (hle : w ≤ q) : P.Open q where
  buffered := h.buffered.weaken hle
  tiny ha hx hm := h.tiny ha hx (fun _ ht => disc_anti hle (hm ht))
  around hx hy hd := h.around hx hy fun _ ht => disc_anti hle (hd _ ht)
  along hab hd := h.along hab (hd.mono hle)

theorem Open.free (h : P.Open w) : P.free.Open w where
  buffered := h.buffered
  tiny ha hx hm := (h.tiny ha hx hm).free
  around hx hy hd := (h.around ⟨hx.arc,hx.maps,hx.probe⟩ hy hd).free
  along hab _ := hab.rel.elim

theorem Buffered.iso [PriceGroup A] (h : Buffered w s) : (iso w s).Open w := by
  have tiny {a x} (ha : a ∈ s) (hx : Arc x) (hd : MapsTo x delta (disc w a)) :
      (ScheduleZ.iso w s).Trial x :=
    ⟨hx, fun _ ht => h ha (hd ht), show MapsTo x delta (disc w (x 0)) from
      (disc_eq (hd zero_mem_delta)).symm ▸ hd⟩
  refine ⟨h, tiny, fun hx hy hd => tiny (hx.maps zero_mem_delta) hy ?_, fun hab _ => hab.rel.elim⟩
  exact fun t ht => disc_eq (hx.probe ht) ▸ hd t ht

end
end ScheduleZ

/-! ## Wages -/

namespace Wage

variable [Arcs A] [Reps A R] {P : ScheduleZ A}

section
variable [Arcs B] [Reps B S] [Arcs C] [Reps C T]
variable {f g : A → B}

theorem const (b : B) : Wage P (fun _ => b) :=
  ⟨.const _, fun _ => .const _, fun _ => rfl⟩

theorem id : Wage P.free (fun x => x) :=
  ⟨.id, fun hx => hx.arc, fun hab => hab.rel.elim⟩

theorem free (hf : Wage P f) : Wage P.free f :=
  ⟨hf.lifts, fun hx => hf.arc ⟨hx.arc,hx.maps,hx.probe⟩, fun hab => hab.rel.elim⟩

theorem congr (hf : Wage P f) (e : EqOn f g P.dom) : Wage P g where
  lifts := hf.lifts.congr e
  arc hx := (hf.arc hx).congr fun _ ht => e (hx.maps ht)
  eq hab := by rw [← e hab.left, ← e hab.right, hf.eq hab]

theorem pull {Q : ScheduleZ B} {g : B → C}
    (hg : Wage Q g) (hf : P.Map Q f) : Wage P (fun x => g (f x)) where
  lifts := hg.lifts.comp hf.lifts hf.maps
  arc hx := hg.arc (hf.trial hx)
  eq hab := hg.eq (hf.pair hab)

theorem post {g : B → C} (hf : Wage P f) (hl : Lifts g) (ha : Hol g univ) :
    Wage P (fun x => g (f x)) where
  lifts := hf.lifts.post hl
  arc hx := ha (hf.arc hx) (fun _ _ => trivial)
  eq hab := congrArg g (hf.eq hab)

theorem pair {g : A → C} (hf : Wage P f) (hg : Wage P g) :
    Wage P (fun x => (f x,g x)) where
  lifts := hf.lifts.pair hg.lifts
  arc hx := (hf.arc hx).pair (hg.arc hx)
  eq hab := Prod.ext (hf.eq hab) (hg.eq hab)

theorem fst {f : A → B × C} (h : Wage P f) : Wage P (fun x => (f x).1) where
  lifts := h.lifts.fst
  arc hx := (h.arc hx).fst
  eq hab := congrArg Prod.fst (h.eq hab)

theorem snd {f : A → B × C} (h : Wage P f) : Wage P (fun x => (f x).2) where
  lifts := h.lifts.snd
  arc hx := (h.arc hx).snd
  eq hab := congrArg Prod.snd (h.eq hab)

/-- Coarse isotropic width test. -/
theorem paid [AddCommGroup A] [Prices A] (hf : Wage P f) (hp : P.Open w) :
    Paid w P.dom f where
  lifts := hf.lifts
  arc hx := hf.arc (hp.tiny (hx.maps zero_mem_delta) hx.arc hx.probe)
  eq hab := hab.rel.elim

theorem hol [AddCommGroup A] [Prices A] (hf : Wage P f) (hp : P.Open w)
    {a : A} (ha : a ∈ P.dom) : Hol f (disc w a) :=
  fun _ hx hd => hf.arc (hp.tiny ha hx hd)

theorem holAt [AddCommGroup A] [Prices A] (hf : Wage P f) (hp : P.Open w)
    {a : A} (ha : a ∈ P.dom) : HolAt f a := ⟨w,hf.hol hp ha⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]

theorem smul [SMul ℝ S] [RepsSMul K ℝ B S]
    {f : A → K} (hf : Wage P f) (hg : Wage P g) : Wage P (fun x => f x • g x) where
  lifts := hf.lifts.smul hg.lifts
  arc hx := (hf.arc hx).smul (hg.arc hx)
  eq hab := by rw [hf.eq hab,hg.eq hab]

variable [AddCommGroup S] [RepsGroup B S]

theorem add (hf : Wage P f) (hg : Wage P g) : Wage P (fun x => f x + g x) where
  lifts := hf.lifts.add hg.lifts
  arc hx := (hf.arc hx).add (hg.arc hx)
  eq hab := by rw [hf.eq hab,hg.eq hab]

theorem sub (hf : Wage P f) (hg : Wage P g) : Wage P (fun x => f x - g x) where
  lifts := hf.lifts.sub hg.lifts
  arc hx := (hf.arc hx).sub (hg.arc hx)
  eq hab := by rw [hf.eq hab,hg.eq hab]

theorem neg (hf : Wage P f) : Wage P (fun x => -f x) where
  lifts := hf.lifts.neg
  arc hx := (hf.arc hx).neg
  eq hab := by rw [hf.eq hab]

end

section

variable {f g : A → K}

theorem mul (hf : Wage P f) (hg : Wage P g) : Wage P (fun x => f x * g x) :=
  hf.smul hg

theorem div [ArcTheory] (hf : Wage P f) (hg : Wage P g)
    (hp : ∀ x ∈ P.dom, ExactPrice q (g x)) : Wage P (fun x => f x / g x) where
  lifts := hf.lifts.div hg.lifts (fun x hx => (hp x hx).ne_zero)
  arc hx := (hf.arc hx).div (hg.arc hx) (fun _ ht => (hp _ (hx.maps ht)).price)
    (hp _ (hx.maps zero_mem_delta)).low
  eq hab := by rw [hf.eq hab,hg.eq hab]

end

/-! ### Limits and derivatives -/

variable [ArcTheory] [Arcs B] [Reps B S] [AddCommGroup B] [Module K B] [Prices B] [Cart B]
variable {f : A → B}

theorem of_limZ {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {g : ι → A → B}
    (hf : LiftsOn f P.dom)
    (hg : ∀ᶠ i in l, Wage P (g i))
    (h : ∀ x ∈ P.dom, LimZ l (fun i => g i x) (f x)) : Wage P f where
  lifts := hf
  arc hx := arc_of_limZ (hg.mono fun _ h => h.arc hx) fun _ ht => h _ (hx.maps ht)
  eq hab := (h _ hab.left).uniq fun p =>
    ((h _ hab.right p).and hg).mono fun _ ⟨hp,hg⟩ => by dsimp; rw [hg.eq hab]; exact hp

variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]

/-- Closure under uniform limits. -/
theorem limit (h : ∀ p, ∃ g, Wage P g ∧ ∀ x ∈ P.dom, Price p (g x - f x)) :
    Wage P f := by
  choose g hg hp using h
  exact of_limZ (l:=atTop) (.limit fun p => ⟨_,(hg p).lifts,hp p⟩)
    (.of_forall hg) fun _ hx p => (eventually_ge_atTop p).mono fun _ h => (hp _ _ hx).mono h

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [TransferTheory] [FilterTheory]

omit [ArcTheory] [TransferTheory] [FilterTheory] [Cart B] [RepsCart B S] [AddCommGroup B]
  [Module K B] [Prices B] [Module ℝ S] [AddCommGroup S] in
theorem shifted (hf : Wage P f) (hp : P.Open w) {v : A} (hv : High w v) :
    Wage P (fun x => f (x+v)) := by
  have e (x : A) : x + v ∈ disc w x := mem_disc.mpr (by simpa)
  exact hf.pull {
    lifts := .add .id (.const _)
    maps := fun x hx => hp.buffered hx (e x)
    trial := fun hx => hp.around hx (hx.arc.add (.const _)) fun _ _ => e _
    pair := fun hab => hp.along hab hv
  }

/-- Differentiate in any direction. -/
theorem dif (hf : Wage P f) (hp : P.Open w) (v : A) :
    Wage P (fun x => difZ f x v) := by
  have hl := hf.lifts.difZ_local fun _ hx => ⟨hp.buffered hx,hf.hol hp hx⟩
  refine of_limZ (l:=atTop) (g:=fun r x => (mon r)⁻¹ • (f (x + mon r • v)-f x))
    (hl.comp (.pair .id (.const v)) fun _ hx => ⟨hx,trivial⟩) ?_ ?_
  · obtain ⟨p,h⟩ := exists_price v
    filter_upwards [eventually_gt_atTop (w-p)] with r hr
    exact .smul (.const _) ((hf.shifted hp (((ExactPrice.mon r).price.smul h).high (by linarith))).sub hf)
  · intro x hx p
    obtain ⟨r,h⟩ := (hf.holAt hp hx).hasDifZ v p
    exact (eventually_ge_atTop r).mono fun t ht =>
      h _ ((ExactPrice.mon t).price.mono ht) (ExactPrice.mon t).ne_zero

end Wage

/-! ### Purely isotropic wages -/

namespace Paid

variable [Arcs A] [Reps A R] [AddCommGroup A] [Prices A] {s t : Set A}
variable [Arcs B] [Reps B S] {f : A → B}

theorem mono (hf : Paid w s f) (h : t ⊆ s) : Paid w t f where
  lifts := hf.lifts.mono h
  arc hx := hf.arc ⟨hx.arc,fun _ ht => h (hx.maps ht),hx.probe⟩
  eq hab := hab.rel.elim

theorem weaken (hf : Paid w s f) (h : w ≤ q) : Paid q s f where
  lifts := hf.lifts
  arc hx := hf.arc ⟨hx.arc,hx.maps,fun _ ht => disc_anti h (hx.probe ht)⟩
  eq hab := hab.rel.elim

theorem mk (hl : LiftsOn f s) (hh : ∀ x ∈ s, Hol f (disc w x)) : Paid w s f where
  lifts := hl
  arc hx := hh _ (hx.maps zero_mem_delta) hx.arc hx.probe
  eq hab := hab.rel.elim

theorem id : Paid w s (fun x => x) where
  lifts := .id
  arc hx := hx.arc
  eq hab := hab.rel.elim

variable [PriceGroup A]

theorem hol (hf : Paid w s f) (hs : Buffered w s)
    {a : A} (ha : a ∈ s) : Hol f (disc w a) := Wage.hol hf hs.iso ha

theorem holAt (hf : Paid w s f) (hs : Buffered w s)
    {a : A} (ha : a ∈ s) : HolAt f a := ⟨w,hf.hol hs ha⟩

end Paid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
