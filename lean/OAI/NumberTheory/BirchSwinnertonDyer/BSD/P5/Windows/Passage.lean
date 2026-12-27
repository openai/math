module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Remit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.WSys.Preserves.Reflect

/-!
# Transfer of Window estimates to another cost category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CostCat C] [CostCat D]

section
variable {P : C ⥤ D} [P.Additive] (hp : (weightSys.{0} C).Preserves (weightSys D) P _root_.id)
variable {X Y : EntCat C} {f : X ⟶ Y} {a K : ℝ}

theorem Pinned.map (h : Pinned f) :
    Pinned (hp.pentire.lift.map f) where
  delayed := h.delayed.map hp.pentire
  back := (hp.pentire_static_map _).symm.trans (congrArg _ h.back)

theorem Punctual.map (h : Punctual a K f) :
    Punctual a K (hp.pentire.lift.map f) :=
  let ⟨_,ha,hK,w⟩ := h
  ⟨_,ha,hK,w.map hp.pentire⟩

theorem PinnedPlus.map (h : PinnedPlus f) :
    PinnedPlus (hp.pentire.lift.map f) where
  toPinned := h.toPinned.map hp
  timely K hK := (h.timely K hK).map hp

abbrev Grow.map (g : Grow X) : Grow (hp.pentire.lift.obj X) where
  Y := hp.pentire.lift.obj g.Y
  s := hp.pentire.lift.map g.s
  r := hp.pentire.lift.map g.r
  inv := by rw [← Functor.map_comp, g.inv, hp.pentire.lift.map_id]
  s_pinned := g.s_pinned.map hp
  r_pinned := g.r_pinned.map hp

theorem Grow.map_enlarge (g : Grow X) (W : X ⟶ X) :
    hp.pentire.lift.map (g.enlarge W) = (g.map hp).enlarge (hp.pentire.lift.map W) := by
  rw [Grow.enlarge,Functor.map_comp,Functor.map_comp]; rfl

theorem Mask.map {b W : X ⟶ X} (h : Mask b W) :
    Mask (hp.pentire.lift.map b) (hp.pentire.lift.map W) where
  pinned := h.pinned.map hp
  idem := by rw [← Functor.map_comp,h.idem]
  comm := by rw [← Functor.map_comp, h.comm, Functor.map_comp]

theorem Widen.map {g : Grow X} {b b'} (h : Widen g b b') :
    Widen (g.map hp) (hp.pentire.lift.map b) (hp.pentire.lift.map b') where
  pinned := h.pinned.map hp
  idem := by rw [← Functor.map_comp,h.idem]
  inc := by rw [← hp.pentire.lift.map_comp g.s b',h.inc,hp.pentire.lift.map_comp]
  ret := by rw [← hp.pentire.lift.map_comp g.r b,h.ret,hp.pentire.lift.map_comp]

variable (hr : hp.pentire.Reflects)
include hr

theorem Pinned.of_map [P.Faithful] (h : Pinned (hp.pentire.lift.map f)) :
    Pinned f where
  delayed := hr.delayed h.delayed
  back := hp.pentire.lift.map_injective ((hp.pentire_static_map _).trans h.back)

theorem Punctual.of_map (h : Punctual a K (hp.pentire.lift.map f)) :
    Punctual a K f :=
  let ⟨_,ha,hK,w⟩ := h
  ⟨_,ha,hK,hr.dBound w⟩

theorem PinnedPlus.of_map [P.Faithful] (h : PinnedPlus (hp.pentire.lift.map f)) :
    PinnedPlus f where
  toPinned := .of_map hp hr h.toPinned
  timely K hK := .of_map hp hr (h.timely K hK)

end

variable [Linear ℂ C] [CostLinear ℂ C] [Linear ℂ D] [CostLinear ℂ D]

variable {I : Type*} {T S K N : I → ℝ} {X : I → EntCat C} {W b : ∀ i, X i ⟶ X i}
variable {r : C → ℝ≥0∞} {s : D → ℝ≥0∞} {j : I → ℤ}

section
variable {P : I → C ⥤ D} [∀ i, (P i).Additive] [∀ i, (P i).Linear ℂ]
variable (hp : ∀ i, (weightSys.{0} C).Preserves (weightSys D) (P i) _root_.id)

private theorem remit (W : ∀ i, X i ⟶ X i) (s : Sample X X) :
    fee T (tare T) (fun i => (hp i).pentire.lift.map (W i)) s =
    (P s.i.i).map (fee T (tare T) W s) := by
  rw [fee,voucher_map (hp _)]; rfl

variable (cost : ∀ i {X Y} (f : X ⟶ Y) (t), ocost ((P i).map f) t ≤ ocost f (t - 1))
variable (size : ∀ i X, s ((P i).obj X) ≤ r X)
include cost size

theorem Fares.map (h : Fares r T S K W) :
    Fares s T S K (fun i => (hp i).pentire.lift.map (W i)) where
  large := h.large
  one_le := h.one_le
  nonneg := h.nonneg
  caliber := h.caliber.map (fun i => (P i).obj) size
  prices := by
    obtain ⟨G,g⟩ := weight_iff.mp h.prices
    refine weight_iff.mpr ⟨G+1,fun e t ht => ?_⟩
    rw [remit hp]
    refine (cost _ _ _).trans ?_
    rw [Growth.add_apply,Growth.one_apply,← add_assoc,add_sub_cancel_right]
    exact g e t ht

def Coach.map (h : Coach r T N W) :
    Coach s T N (fun i => (hp i).pentire.lift.map (W i)) where
  K := h.K
  fares := h.fares.map hp cost size
  degree := h.degree
  budget := h.budget

theorem Sale.map (h : Sale r T S K j W) :
    Sale s T S K j (fun i => (hp i).pentire.lift.map (W i)) where
  toFares := h.toFares.map hp cost size
  gap := h.gap
  discount c := by
    refine affordable_iff_ocost.mpr fun M => ?_
    obtain ⟨_,k,b⟩ := affordable_iff_ocost.mp (h.discount c) M
    refine ⟨_,k.add (.const _ _ 1),fun i => ?_⟩
    rw [remit hp]
    refine (cost _ _ _).trans ?_
    rw [add_sub_cancel_right]
    exact b i

theorem Upgrade.map (h : Upgrade r T S W b) :
    Upgrade s T S (fun i => (hp i).pentire.lift.map (W i))
      (fun i => (hp i).pentire.lift.map (b i)) := by
  obtain ⟨a,g,b',p,w⟩ := h
  refine ⟨a,fun q => (g q).map (hp q.i), fun q => (hp q.i).pentire.lift.map (b' q),
    ?_, fun q => (w q).map (hp q.i)⟩
  unfold Offer
  rewrite [← funext (fun q => Grow.map_enlarge (hp q.i) (g q) (W q.i))]
  exact p.map (P := fun q => P q.i) (fun q => hp q.i)
    (fun q => cost q.i) (fun q => size q.i)

theorem Itinerary.map (h : Itinerary r T N W b) :
    Itinerary s T N (fun i => (hp i).pentire.lift.map (W i))
      (fun i => (hp i).pentire.lift.map (b i)) where
  coach := ⟨h.coach.some.map hp cost size⟩
  mask i := (h.mask i).map (hp i)
  widen :=
    let ⟨t,h⟩ := h.widen
    ⟨t,h.map (P := fun i => P i.1) (fun i => hp i.1)
      (fun i => cost i.1) (fun i => size i.1)⟩

end

def Coach.reflect {P : C ⥤ D} [P.Additive] [P.Linear ℂ]
    (hp : (weightSys.{0} C).Preserves (weightSys D) P _root_.id)
    (cost : ∀ {X Y} (f : X ⟶ Y), ocost (P.map f) = ocost f)
    (h : Coach s T N (fun i => hp.pentire.lift.map (W i))) :
    Coach (fun X => s (P.obj X)) T N W where
  K := h.K
  degree := h.degree
  budget := h.budget
  fares := {
    large := h.fares.large
    one_le := h.fares.one_le
    nonneg := h.fares.nonneg
    caliber := h.fares.caliber
    prices := by
      obtain ⟨G,g⟩ := weight_iff.mp h.fares.prices
      refine weight_iff.mpr ⟨G,fun e t ht => ?_⟩
      rw [← cost,← remit (P := fun _ => P) (fun _ => hp)]
      exact g e t ht
  }

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
