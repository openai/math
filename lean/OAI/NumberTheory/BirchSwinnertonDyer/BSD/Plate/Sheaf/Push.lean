module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CMap.Up
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Lift

/-!
# Direct image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology

namespace Sheaf

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : CMap Y X} {B : Sheaf Y} {x : X} {y : Y}
  {i j k : ℤ} {s t : ∀ y, B.stalk y}
  {R S : Type} [CommRing R] [CommRing S]

/-- A section near the preimage of a point (i.e., over a neighborhood). -/
structure Hovers (B : Sheaf Y) (f : CMap Y X) (x : X) (s : ∀ y, B.stalk y) : Prop where
  good : ∀ᶠ y in f.up x, B.Good y s
  joint : ∃ t, DG.Joint B.stalk t ∧ ∀ᶠ y in f.up x, t y = s y

theorem hovers_zero : B.Hovers f x 0 :=
  ⟨.of_forall B.good_zero, 0, DG.joint_zero _, .of_forall fun _ => rfl⟩

theorem hovers_joint (g : ∀ᶠ y in f.up x, B.Good y s) (j : DG.Joint B.stalk s) :
    B.Hovers f x s :=
  ⟨g, s, j, .of_forall fun _ => rfl⟩

namespace Hovers

theorem here (h : B.Hovers f (f y) s) : B.Good y s := without_expected_type CMap.here h.good

variable (h : B.Hovers f x s)
include h

theorem persist : ∀ᶠ z in 𝓝 x, B.Hovers f z s := by
  obtain ⟨t,j,e⟩ := h.joint
  filter_upwards [CMap.persist h.good,CMap.persist e] with _ g e using ⟨g,t,j,e⟩

theorem congr (e : ∀ᶠ y in f.up x, s y = t y) : B.Hovers f x t where
  good := by filter_upwards [h.good,CMap.near e] with _ g e using g.congr e
  joint := by
    obtain ⟨a,j,e₁⟩ := h.joint
    exact ⟨a,j,(e₁.and e).mono fun _ p => p.1.trans p.2⟩

theorem add (h' : B.Hovers f x t) : B.Hovers f x (s+t) where
  good := by filter_upwards [h.good,h'.good] with _ g g' using g.add g'
  joint := by
    obtain ⟨a,j,e⟩ := h.joint
    obtain ⟨b,k,d⟩ := h'.joint
    exact ⟨_,j.add k,(e.and d).mono fun _ p => congrArg₂ _ p.1 p.2⟩

theorem neg : B.Hovers f x (-s) where
  good := h.good.mono fun _ => Good.neg
  joint := by obtain ⟨a,j,e⟩ := h.joint; exact ⟨_,j.neg,e.mono fun _ => congrArg _⟩

theorem part (i) : B.Hovers f x (fun y => (B.stalk y).part i (s y)) :=
  hovers_joint (h.good.mono fun _ g => g.part i) (DG.joint_part ..)

theorem d : B.Hovers f x (fun y => (B.stalk y).d (s y)) where
  good := h.good.mono fun _ => Good.d
  joint := by obtain ⟨a,j,e⟩ := h.joint; exact ⟨_,j.diff,e.mono fun _ => congrArg _⟩

theorem smul [∀ y, Module R (B.stalk y)] [B.Linear R] (r : R) : B.Hovers f x (r • s) where
  good := h.good.mono fun _ g => g.smul r
  joint := by obtain ⟨a,j,e⟩ := h.joint; exact ⟨_,j.smul r,e.mono fun _ => congrArg _⟩

end Hovers

@[instance_reducible]
def pushPre (B : Sheaf Y) (f : CMap Y X) : Pre X (∀ y, B.stalk y) where
  Good s x := B.Hovers f x s
  Null s x := ∀ᶠ y in f.up x, s y = 0
  part := (DG.weakPi B.stalk).part
  d := (DG.weakPi B.stalk).d
  good_eventually := Hovers.persist
  good_add := Hovers.add
  good_neg := Hovers.neg
  good_part := Hovers.part
  good_d := Hovers.d
  null_zero _ := .of_forall fun _ => rfl
  null_eventually := CMap.persist
  null_add h k := by filter_upwards [h,k] with _ h k; simp [h,k]
  null_neg h := h.mono fun _ => neg_eq_zero.mpr
  null_part h i := h.mono fun y e => (congrArg ((B.stalk y).part i) e).trans (map_zero _)
  null_d h := h.mono fun y e => (congrArg (B.stalk y).d e).trans (map_zero _)
  good_of_null h := hovers_zero.congr (h.mono fun _ => Eq.symm)
  part_part := (DG.weakPi B.stalk).part_part
  d_part _ _ := funext fun _ => DG.d_part ..
  d_d _ := .of_forall fun _ => DG.d_d ..
  sum_part {s x} h := by
    obtain ⟨t,j,e⟩ := h.joint
    obtain ⟨m,g⟩ := (DG.weakPi _).small_iff.mp j
    refine ⟨m,e.mono fun y hy => ?_⟩
    have eq := congrFun g y
    rw [Pi.sub_apply, sub_eq_zero]
    rw [Finset.sum_apply] at eq ⊢
    change ∑ i ∈ m, (B.stalk y).part i (s y) = _
    rw [← hy]; exact eq
  bdd := by
    obtain ⟨i,h⟩ := B.exists_ge
    exact ⟨i,fun j l _ _ _ => .of_forall fun y => (h y l).part _⟩

/-- Direct image. -/
abbrev push (B : Sheaf Y) (f : CMap Y X) := (B.pushPre f).sheaf

/-- Germ over x of a section (use where it hovers). -/
abbrev swab (B : Sheaf Y) (f : CMap Y X) (x) (s : ∀ y, B.stalk y) : (B.push f).stalk x :=
  (B.pushPre f).germ x s

instance [∀ y, Module R (B.stalk y)] [B.Linear R] : (B.pushPre f).Linear R where
  good_smul h r := Hovers.smul h r
  null_smul h r := by
    filter_upwards [h] with y e
    rw [Pi.smul_apply,e,smul_zero]
  part_smul _ _ _ := funext fun _ => DG.part_smul ..
  d_smul _ r := by
    apply (Eventually.of_forall _ : ∀ᶠ y in _, _)
    intro y
    exact sub_eq_zero.mpr (DG.d_smul ..)

theorem pushPre_rel :
    (B.pushPre f).Rel x s t ↔ ∀ᶠ y in f.up x, s y = t y :=
  eventually_congr (.of_forall fun _ => sub_eq_zero)

theorem exists_swab (b : (B.push f).stalk x) :
    ∃ s, B.Hovers f x s ∧ B.swab f x s = b :=
  (B.pushPre f).exists_germ _

theorem swab_zero : B.swab f x 0 = 0 := (B.pushPre f).germ_zero _

theorem swab_congr (e : ∀ᶠ y in f.up x, s y = t y) : B.swab f x s = B.swab f x t :=
  (pushPre_rel.mpr e).germ

theorem deg_swab (d : ∀ y, (B.stalk y).Deg i (s y)) (x) :
    ((B.push f).stalk x).Deg i (B.swab f x s) :=
  (B.pushPre f).deg_germ (funext d) x

theorem swab_tw (i x s) :
    B.swab f x (fun y => tw i (s y)) = tw i (B.swab f x s) := by
  have : (fun y => tw i (s y)) = tw i s := funext fun y => (tw_pi ..).symm
  rw [this]
  exact (B.pushPre f).germ_tw ..

namespace Hovers
variable (h : B.Hovers f x s)
include h

theorem swab : (B.push f).Good x (fun z => B.swab f z s) :=
  (B.pushPre f).good_germ h

theorem swab_eq (k : B.Hovers f x t) :
    B.swab f x s = B.swab f x t ↔ ∀ᶠ y in f.up x, s y = t y :=
  ((B.pushPre f).germ_eq h k).trans pushPre_rel

theorem swab_eq_zero :
    B.swab f x s = 0 ↔ ∀ᶠ y in f.up x, s y = 0 :=
  (B.pushPre f).germ_eq_zero h

theorem swab_add (k : B.Hovers f x t) :
    B.swab f x (s+t) = B.swab f x s + B.swab f x t :=
  (B.pushPre f).germ_add h k

theorem d_swab :
    ((B.push f).stalk x).d (B.swab f x s) = B.swab f x (fun y => (B.stalk y).d (s y)) :=
  (B.pushPre f).d_germ h

theorem part_swab (i) :
    ((B.push f).stalk x).part i (B.swab f x s) =
      B.swab f x (fun y => (B.stalk y).part i (s y)) :=
  (B.pushPre f).part_germ h i

theorem swab_smul [∀ y, Module R (B.stalk y)] [B.Linear R] (r : R) :
    B.swab f x (r • s) = r • B.swab f x s :=
  (B.pushPre f).germ_smul h r

end Hovers

/-- For an embedding, hovering at an image point is just ordinary local goodness. -/
theorem hovers_embedding (e : IsEmbedding f) :
    B.Hovers f (f y) s ↔ B.Good y s := by
  refine ⟨Hovers.here, fun h => ⟨?_,?_⟩⟩
  · rw [CMap.up_eq e]
    exact h.eventually
  · rw [CMap.up_eq e]
    obtain ⟨t,j,_,e⟩ := h.joint
    exact ⟨t,j,e⟩

variable (B f)

theorem liftSwab : (B.pushPre f).IsLift f B 0 (fun y s => s y) where
  good _ _ := Hovers.here
  add _ _ _ _ _ := rfl
  nul y _ h := CMap.here (y := y) h
  deg y _ _ _ d := by rw [add_zero]; exact congrFun d.eq y
  d _ _ _ := rfl

/-- Counit for direct image. -/
def fromPush : (B.push f).Map f B := (B.liftSwab f).lift

theorem fromPush_swab (h : B.Hovers f (f y) s) :
    B.fromPush f y (B.swab f (f y) s) = s y :=
  (B.liftSwab f).lift_germ y h

theorem fromPush_linear (R : Type) [CommRing R] [∀ y, Module R (B.stalk y)] [B.Linear R] :
    (B.fromPush f).Linear R :=
  (B.liftSwab f).lift_linear (fun _ _ _ _ => rfl)

variable {B f}

theorem swab_reconstruct {u} (g : (B.push f).Good x u) :
    B.Hovers f x (fun y => B.fromPush f y (u (f y))) ∧
    B.swab f x (fun y => B.fromPush f y (u (f y))) = u x := by
  obtain ⟨s,h,e⟩ := (B.pushPre f).sheaf_good.mp g
  have d : ∀ᶠ y in f.up x, s y = B.fromPush f y (u (f y)) := by
    filter_upwards [(f.tendsto_up x).eventually (Hovers.persist h),
      (f.tendsto_up x).eventually e] with y h e
    rw [← e]; exact (B.fromPush_swab f h).symm
  exact ⟨Hovers.congr h d,(swab_congr d).symm.trans e.self_of_nhds⟩

theorem Good.fromPush_eq {u v} (g : (B.push f).Good x u) (g' : (B.push f).Good x v) :
    u x = v x ↔ ∀ᶠ y in f.up x, B.fromPush f y (u (f y)) = B.fromPush f y (v (f y)) := by
  rw [← (swab_reconstruct g).2,← (swab_reconstruct g').2]
  exact (swab_reconstruct g).1.swab_eq (swab_reconstruct g').1

theorem Good.fromPush_zero {u} (g : (B.push f).Good x u) :
    u x = 0 ↔ ∀ᶠ y in f.up x, B.fromPush f y (u (f y)) = 0 := by
  rw [← (swab_reconstruct g).2]
  exact (swab_reconstruct g).1.swab_eq_zero

variable (B)

theorem fromPush_bijective (e : IsEmbedding f) : (B.fromPush f).Bijective := by
  intro y
  constructor
  · rw [injective_iff_map_eq_zero]
    intro b
    obtain ⟨s,h,rfl⟩ := exists_swab b
    rw [B.fromPush_swab f h,h.swab_eq_zero,CMap.up_eq e]
    exact h.here.eq_zero
  · intro b
    obtain ⟨s,g,rfl⟩ := B.realize b
    exact ⟨_, B.fromPush_swab f ((hovers_embedding e).mpr g)⟩

theorem push_stalk_subsingleton (h : x ∉ closure (Set.range f)) :
    Subsingleton ((B.push f).stalk x) := by
  constructor
  intro b b'
  obtain ⟨s,_,rfl⟩ := exists_swab b
  obtain ⟨t,_,rfl⟩ := exists_swab b'
  exact swab_congr (by rw [CMap.up_eq_bot.mpr h]; simp)

theorem push_stalk_off (e : IsClosedEmbedding f) (h : x ∉ Set.range f) :
    Subsingleton ((B.push f).stalk x) :=
  B.push_stalk_subsingleton (by rwa [e.isClosed_range.closure_eq])

variable {B}

theorem push_stalk_vanishes (h : ∀ᶠ y in f.up x, (B.stalk y).Vanishes i) :
    ((B.push f).stalk x).Vanishes i :=
  ((B.pushPre f).vanishes_stalk).mpr fun _ _ => h.mono fun _ g => g.part _

theorem GE.push (h : B.GE i) : (B.push f).GE i :=
  fun _ _ e => push_stalk_vanishes (.of_forall fun y => h y e)

theorem LE.push (h : B.LE i) : (B.push f).LE i :=
  fun _ _ e => push_stalk_vanishes (.of_forall fun y => h y e)

end Sheaf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
