module
public import OAI.NumberTheory.BirchSwinnertonDyer.Restrict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Specialize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Decompose
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RoofEquiv
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P2.SensorAtlas
open SharedCat Probe Stone Privacy

local notation "k₂" => ZMod 2

@[expose] public section

variable (A : SensorAtlas)

/-- Unit-width positive pole along which to tighten. Includes
mass-normalized cells, as well as base places directly. -/
structure Test where
  pole : Pole
  pos : 0 < pole
  width : pole.width = 1

namespace Test

def Apart (u v : Test) : Prop := ∀ x, u.pole x = 0 ∨ v.pole x = 0

def cell (c : Cell) : Test where
  pole := c.mass⁻¹ • c.pole
  pos := by
    have h := inv_pos.mpr c.mass_pos
    exact lt_of_le_of_ne (smul_nonneg h.le c.pole_pos.le)
      (smul_ne_zero h.ne' c.pole_pos.ne').symm
  width := by rw [Pole.width_smul,Cell.width_pole,inv_mul_cancel₀ c.mass_pos.ne']

theorem apart_cell {c d : Cell} (h : Disjoint c.set d.set) : (cell c).Apart (cell d) := by
  intro x
  by_cases hx : x ∈ c.set
  · have h' : x ∉ d.set := Set.disjoint_left.mp h hx
    right; simp [cell,h']
  · left; simp [cell,hx]

def place (v : Place ℚ) : Test := ⟨_,Pole.atBase_pos v,Pole.width_atBase v⟩

theorem apart_place {u v : Place ℚ} (h : u ≠ v) : (place u).Apart (place v) := by
  rintro (x|x)
  · by_cases hu : x.base = u
    · right; simp [place,Pole.atBase_inl,hu,h]
    · left; simp [place,Pole.atBase_inl,hu]
  · simp [place]

end Test

abbrev onePole : Unit → Pole := fun _ => A.ref

/-- Depth along a test pole. -/
def depth (v : Test) : Score (A.L A.onePole) :=
  (A.J.W.depth A.ref (v.pole)).cylinder (fun _ => A.J.W.obj A.ref) ()

def step (v) (t) := (A.depth v).level t

variable {A} {N : A.Model}

/-- Mask stability. -/
def Masked (D : N.Seed k₂ A.all.region) (i : A.Plan Unit) (v : Test) : Prop :=
  let X := i.frame A.onePole
  ∀ {t s}, 0 < t → t < s → s < A.b →
    Products (X.row N k₂ (A.step v s)) (X.band D ⊤)
      (D.hull ⊔ X.row N k₂ (A.step v t))

end

variable (A : SensorAtlas) {u v : Test} {s t : ℝ}

theorem depth_read (v) : Readable (A.readings _) (A.depth v) :=
  Readable.cylinder _ _ _ ((A.J.standard.below A.ref).readable_depth _ _)

theorem step_sensor (v t) : A.Sensor _ (A.step v t) :=
  ((A.depth_read v).level t).isSensor

theorem step_zero (v) : A.step v 0 = ⊤ := by
  rw [step,depth,Score.level_cylinder,
    (Score.const_le_iff _).mp (Wire.depth_nonneg (A.J.standard.below A.ref) _),
    Subobject.cylinder_top]

theorem size_step (v) (ht : 0 ≤ t) (ht' : t ≤ A.b) :
    size (A.step v t) = A.b - t := by
  have : IsEmpty {j : Unit // j ≠ ()} := ⟨fun x => x.property rfl⟩
  rw [step,depth,Score.level_cylinder,size_cylinder,len_tensorPi,
    (A.J.standard.below A.ref).size_depth_level v.pos,Test.width,
    width_ref,posPart_eq_self.mpr ht,mul_one,posPart_eq_self.mpr (sub_nonneg.mpr ht')]
  simp

structure Complementary (u v : Test) (s t : ℝ) : Prop where
  ne : u.Apart v
  left : 0 ≤ s
  right : 0 ≤ t
  add : s+t = A.b

variable {A}

namespace Complementary

variable (c : A.Complementary u v s t)
include c

theorem size_add : size (A.step u s) + size (A.step v t) = A.b := by
  rw [A.size_step _ c.left (c.add ▸ le_add_of_nonneg_right c.right),
    A.size_step _ c.right (c.add ▸ le_add_of_nonneg_left c.left), ← c.add]
  ring

theorem pole_inf :
    (A.ref - s • u.pole) ⊓ (A.ref - t • v.pole) =
      A.ref - s • u.pole - t • v.pole := by
  apply Pole.ext
  intro x
  rw [Pole.inf_apply,Pole.sub_apply,Pole.sub_apply,Pole.sub_apply,Pole.sub_apply,
    Pole.smul_apply,Pole.smul_apply,Pole.smul_apply]
  rcases c.ne x with hu|hv
  · rw [hu,mul_zero,sub_zero]
    exact inf_eq_right.mpr (sub_le_self _ (mul_nonneg c.right (v.pos.le x)))
  · rw [hv,mul_zero,sub_zero,sub_zero]
    exact inf_eq_left.mpr (sub_le_self _ (mul_nonneg c.left (u.pos.le x)))

theorem disjoint : A.step u s ⊓ A.step v t = ⊥ := by
  have h := A.J.standard.below A.ref
  rw [← size_eq_zero, step,step, depth,depth, Score.level_cylinder,Score.level_cylinder,
    h.depth_level u.pos, h.depth_level v.pos,
    ← Subobject.cylinder_inf, Sheet.meet,size_cylinder,Sheet.size_cut,A.J.standard,
    posPart_eq_self.mpr c.left,posPart_eq_self.mpr c.right,c.pole_inf,
    Pole.width_sub,Pole.width_sub,width_ref,Pole.width_smul,Pole.width_smul,
    Test.width,Test.width,mul_one,mul_one,← sub_add_eq_sub_sub,
    c.add,sub_self,posPart_zero,zero_mul]

end Complementary

/-! Some row operations on a single frame. -/

namespace Frame
variable (F : A.Frame) {N : A.Model} (D : N.Seed k₂ A.all.region)

abbrev r (F : A.Frame) (N : A.Model) := F.row N k₂

def modRow (x) := D.hull ⊔ F.r N x

theorem mod_inf {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    F.modRow D x ⊓ F.modRow D y = F.modRow D (x ⊓ y) := by
  unfold modRow r
  rw [F.row_inf N k₂ hx hy]
  exact projects D (free_all _) (free_all _)

theorem mod_bot : F.modRow D ⊥ = D.hull := by rw [modRow,r,row_bot,sup_bot_eq]

theorem band_eq (x) : F.band D x = D.hull ⊓ F.r N x :=
  (tight D (free_all _)).symm

theorem le_mod (x) : F.r N x ≤ F.modRow D x := le_sup_right

theorem row_prod (x) : Products (F.r N x) (F.r N x) (F.r N x) :=
  Products.group ((F.calibrated N).le x)

theorem row_sup {x y z} (hx : F.Sensor x) (hy : F.Sensor y)
    (hz : F.Sensor z) (e : z = x ⊔ y) :
    F.r N z = F.r N x ⊔ F.r N y :=
  (F.calibrated N).group_of_sup _ hx hy hz e

theorem split_band_aux {L : Type*} [Lattice L] [IsModularLattice L]
    {h x y : L} (d : (h ⊔ x) ⊓ (h ⊔ y) = h) :
    h ⊓ (x ⊔ y) ≤ (h ⊓ x) ⊔ (h ⊓ y) := by
  have l : y ⊓ (h ⊔ x) ≤ h :=
    (le_inf inf_le_right (inf_le_left.trans le_sup_right)).trans d.le
  have k : (x ⊔ y) ⊓ (h ⊔ x) ≤ x ⊔ (h ⊓ y) := by
    rw [sup_inf_assoc_of_le _ le_sup_right]
    exact sup_le_sup le_rfl (le_inf l inf_le_left)
  rw [inf_sup_assoc_of_le x inf_le_left]
  exact le_inf inf_le_left
    ((le_inf inf_le_right (inf_le_left.trans le_sup_left)).trans k)

theorem split_band {x y} (hx : F.Sensor x) (hy : F.Sensor y)
    (e : ⊤ = x ⊔ y) (d : x ⊓ y = ⊥) :
    F.band D ⊤ ≤ F.band D x ⊔ F.band D y := by
  rw [band_eq, band_eq, band_eq, F.row_sup hx hy (IsSensor.top _) e]
  apply split_band_aux
  exact (F.mod_inf D hx hy).trans (by rw [d,mod_bot])

theorem elim_aux {L : Type*} [Lattice L] [IsModularLattice L]
    {h i j z x y : L} (d : (h ⊔ i) ⊓ (h ⊔ j) = h)
    (e : z = x ⊔ y) (hx : x ≤ i) (hy : y ≤ j) :
    (h ⊔ i) ⊓ (z ⊔ j) ≤ h ⊔ z := by
  subst z
  rw [sup_assoc, sup_eq_right.mpr hy, inf_comm,
    sup_inf_assoc_of_le _ (hx.trans le_sup_right), inf_comm]
  exact sup_le (le_sup_left.trans le_sup_right)
    (((inf_le_inf le_rfl le_sup_right).trans d.le).trans le_sup_left)

theorem elim {i j z} (hi : F.Sensor i) (hj : F.Sensor j) (hz : F.Sensor z)
    (d : i ⊓ j = ⊥) (e : z = z ⊓ i ⊔ z ⊓ j) :
    F.modRow D i ⊓ (F.r N z ⊔ F.r N j) ≤ F.modRow D z :=
  elim_aux ((F.mod_inf D hi hj).trans (by rw [d,mod_bot]))
    (F.row_sup (hz.inf hi) (hz.inf hj) hz e)
    (F.row_mono N _ inf_le_right) (F.row_mono N _ inf_le_right)

/-! Limiting mixed products. -/

open Topology Filter

variable {ι : Type*} {l : Filter ι}

theorem defect {x y} (hx : F.Sensor x) (hy : F.Sensor y) :
    edefect (F.r N x) (F.r N y) =
      ENNReal.ofReal (Real.log (Nat.card k₂) * (A.mass F.X)⁻¹ * dirDist x y) := by
  rw [← ((F.calibrated N).specialize_scale k₂).dirDist_eq hx hy,
    UnderRoof.ofReal_dirDist]
  rfl

variable (N) in
theorem defect_lim {x y : ι → F.L} {z}
    (hx : ∀ i, F.Sensor (x i)) (hy : ∀ i, F.Sensor (y i))
    (tx : Tendsto x l (𝓝 z)) (ty : Tendsto y l (𝓝 z)) :
    Tendsto (fun i => edefect (F.r N (x i)) (F.r N (y i))) l (𝓝 0) := by
  simp_rw [F.defect (hx _) (hy _)]
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
    (((continuous_dirDist.tendsto (z,z)).comp (tx.prodMk_nhds ty)).const_mul
    (Real.log (Nat.card k₂) * (A.mass F.X)⁻¹))

theorem mixed_lim [l.NeBot] {x y : ι → F.L} {z}
    (hx : ∀ i, F.Sensor (x i)) (hy : ∀ i, F.Sensor (y i)) (hz : F.Sensor z)
    (tx : Tendsto x l (𝓝 z)) (ty : Tendsto y l (𝓝 z))
    (h : ∀ᶠ i in l, Products (F.r N (x i)) (F.band D ⊤) (F.modRow D (y i))) :
    Products (F.r N z) (F.band D ⊤) (F.modRow D z) := by
  apply Products.lim_left _ _ h
  · simp_rw [← erk_proj_eq, ← edefect_eq_erk]
    exact F.defect_lim N (fun _ => hz) hx tendsto_const_nhds tx
  · simp_rw [← erk_proj_eq, ← edefect_eq_erk]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (F.defect_lim N hy (fun _ => hz) ty tendsto_const_nhds) (fun _ => zero_le) ?_
    intro i
    exact (edefect_sup_le ..).trans (by rw [edefect_self, zero_add])

/-! An auxiliary one-axis block. -/

structure Aux where
  m : A.Plan Unit
  disj : Disjoint F.X m.X

namespace Aux

variable {F} (a : F.Aux)

abbrev E := a.m.frame A.onePole

abbrev K := F.pair a.E a.disj

def cyl (x : F.L) : a.K.L := A.left _ _ x

def spot (v : Test) (t : ℝ) : a.K.L := A.right _ _ (A.step v t)

theorem cyl_top : a.cyl ⊤ = ⊤ := A.left_top ..

theorem cyl_sensor {x} (hx : F.Sensor x) : a.K.Sensor (a.cyl x) :=
  A.left_sensor _ _ hx

theorem sensor (v t) : a.K.Sensor (a.spot v t) :=
  A.right_sensor _ _ (A.step_sensor v t)

section Split
variable (c : A.Complementary u v s t)
include c

theorem bot : a.spot u s ⊓ a.spot v t = ⊥ := by
  rw [spot,spot, ← A.right_inf, c.disjoint, ← size_eq_zero, A.size_right,
    size_bot, mul_zero]

theorem split (x) :
    a.cyl x = a.cyl x ⊓ a.spot u s ⊔ a.cyl x ⊓ a.spot v t := by
  refine (eq_of_le_of_size_eq (sup_le inf_le_left inf_le_left) ?_).symm
  have h := size_inf_add_size_sup (a.cyl x ⊓ a.spot u s) (a.cyl x ⊓ a.spot v t)
  rw [inf_inf_inf_comm, a.bot c, inf_bot_eq, size_bot, zero_add] at h
  rw [h]
  unfold spot cyl
  rw [A.size_pair, A.size_pair, ← mul_add, c.size_add, A.size_left, A.size_ref (ι := Unit)]

theorem band_split :
    a.K.band D ⊤ ≤ a.K.band D (a.spot u s) ⊔ a.K.band D (a.spot v t) :=
  split_band _ D (a.sensor _ _) (a.sensor _ _)
    (by simpa [cyl_top] using a.split c ⊤) (a.bot c)

end Split

theorem transport (i : A.Plan Unit) (h : F.Rich ∅) :
    ∃ g, ∀ x, A.Sensor A.onePole x →
      act g ((i.frame A.onePole).put x) =
        a.K.put (A.right F.pole A.onePole x) := by
  obtain ⟨m,hm,r⟩ := fresh_plan h.nonempty F.pole (IsSensor.top _) h.pos
    (Colors.room_countable i.X.countable_toSet)
  have d : Disjoint (F.atPlan m).X (i.frame A.onePole).X :=
    Finset.disjoint_left.mpr (fun _ hx hy => hm hx hy)
  let G := (F.atPlan m).pair (i.frame A.onePole) d
  obtain ⟨g,-,p⟩ := G.plan.can_send a.K.plan Colors.room_empty
    (fun _ _ => id) (fun _ _ => id)
  refine ⟨g, fun x hx => ?_⟩
  rw [← put_right d r hx]
  exact G.act_put p (A.right_sensor _ _ hx)

/-- Mask testing on the auxiliary frame. -/
theorem mask {i} (h : F.Rich ∅) (m : Masked D i v)
    (ht : 0 < t) (hl : t < s) (hs : s < A.b) :
    Products (a.K.r N (a.spot v s)) (a.K.band D ⊤)
      (a.K.modRow D (a.spot v t)) := by
  obtain ⟨g,hg⟩ := a.transport i h
  let G := i.frame A.onePole
  have row r : N.sub k₂ g (G.row N k₂ (A.step v r)) = a.K.r N (a.spot v r) :=
    (N.sub_W ..).trans (congrArg (N.W k₂) (hg _ (A.step_sensor v r)))
  have top : act g (G.put ⊤) = a.K.put ⊤ := by
    simpa only [A.right_top] using hg ⊤ (IsSensor.top _)
  have band : N.sub k₂ g (G.band D ⊤) = a.K.band D ⊤ :=
    (D.sub_fiber (allowed_all g) (free_all _)).trans (congrArg D.fiber top)
  rw [modRow, ← row, ← row, ← band, ← D.sub_hull (allowed_all g), ← map_sup (N.sub k₂ g)]
  exact (m ht hl hs).act (N.maps_q g)

/-! Incorporating the old frame. -/

variable {D a}

def Anchored (a : F.Aux) (u : Test) (s : ℝ) : Prop :=
  a.E.Rooted (A.step u s)

theorem anchored (F : A.Frame) (u) (hs : 0 ≤ s) (hs' : s < A.b) :
    ∃ a : F.Aux, a.Anchored u s := by
  obtain ⟨m,hm,r⟩ := fresh_plan (ι := Unit) ⟨()⟩ A.onePole (A.step_sensor u s)
    (by rw [A.size_step u hs hs'.le]; exact sub_pos.mpr hs') (Colors.room_countable F.X.countable_toSet)
  exact ⟨⟨m, Finset.disjoint_left.mpr (fun _ hx hy => hm hy hx)⟩, r⟩

namespace Anchored

variable (hr : a.Anchored u s)
include hr

theorem eq {x} (hx : F.Sensor x) :
    F.put x = a.K.put (a.cyl x ⊓ a.spot u s) :=
  (put_pair_left a.disj hx hr).symm

theorem top : F.put ⊤ = a.K.put (a.spot u s) := by
  rw [hr.eq (IsSensor.top _), cyl_top, top_inf_eq]

theorem row_top : F.r N ⊤ = a.K.r N (a.spot u s) :=
  congrArg (N.W k₂) hr.top

theorem band_le : F.band D ⊤ ≤ a.K.band D ⊤ := by
  rw [band,hr.top]
  exact a.K.band_mono D le_top

theorem le_cyl {x} (hx : F.Sensor x) :
    F.r N x ≤ a.K.r N (a.cyl x) := by
  rw [r,row,hr.eq hx]
  exact a.K.row_mono N _ inf_le_left

theorem meet {x} (hx : F.Sensor x) :
    a.K.modRow D (a.cyl x) ⊓ F.modRow D ⊤ = F.modRow D x := by
  have eq₁ : F.modRow D ⊤ = a.K.modRow D (a.spot u s) :=
    congrArg (D.hull ⊔ ·) hr.row_top
  rw [eq₁,a.K.mod_inf D (a.cyl_sensor hx) (a.sensor _ _)]
  exact congrArg (fun z => D.hull ⊔ N.W k₂ z) (hr.eq hx).symm

end Anchored

variable (a)

/-- Interpolation on the auxiliary frame: cylinder at threshold zero on
the left, depth at half mass on the right. -/
theorem interpolate {f : Score F.L} (hf : Readable F.readings f)
    {z : ℝ} (hz : z < 0) (hzf : f.level z = ⊤) (v) (δ : ℝ) :
    Products (a.K.r N (a.cyl (f.level 0))) (a.K.r N (a.spot v (A.b/2)))
      (a.K.r N (a.cyl (f.level (δ*z))) ⊔ a.K.r N (a.spot v (δ*(A.b/2)))) := by
  obtain ⟨l, hl, hl'⟩ :
      ∃ l, Readable a.K.readings l ∧ ∀ t, l.level t = a.cyl (f.level t) := by
    obtain ⟨e,rfl⟩ := hf
    exact ⟨_, .eval _ _, fun t => (A.left_level ..).symm⟩
  obtain ⟨g, hg, hg'⟩ :
      ∃ g, Readable a.K.readings g ∧ ∀ t, g.level t = a.spot v t := by
    obtain ⟨e,he⟩ := A.depth_read v
    unfold spot step
    rw [← he]
    exact ⟨_, .eval _ _, fun t => (A.right_level ..).symm⟩
  have gl : l.level z = ⊤ := by rw [hl',hzf,cyl_top]
  have gr : g.level 0 = ⊤ := by rw [hg',spot,A.step_zero,A.right_top]
  rw [← hl', ← hl', ← hg', ← hg']
  have c := (a.K.calibrated N)
  intro U x y hx hy
  have rx := (Passes.group_iff (c.le (l.level 0))).mp hx
  have ry := (Passes.group_iff (c.le (g.level (A.b/2)))).mp hy
  have p := c.interpolate_mul a.K.bounded hl hg hz (half_pos A.pos) δ
    rx (rx.mono (c.mono (gr ▸ le_top))) (ry.mono (c.mono (gl ▸ le_top))) ry
  simp only [sub_zero, zero_add] at p
  exact p

end Aux

/-- Main calculation after taking just one of the half-mass components
of the second factor. -/
theorem half_mask {i} {δ c} (a : F.Aux)
    (hr : a.Anchored u c) (q : A.Complementary u v s (δ*(A.b/2)))
    (hs : 0 < s) (hc : s < c) (hb : c < A.b)
    (ht : 0 < δ*(A.b/2)) (ht' : δ*(A.b/2) < A.b/2)
    (h : F.Rich ∅) (mu : Masked D i u) (mv : Masked D i v)
    {f : Score F.L} (hf : Readable F.readings f)
    {z} (hz : z < 0) (hzf : f.level z = ⊤) :
    let Y := a.K.band D (a.spot v (A.b/2))
    Products (F.band D ⊤) Y D.hull ∧
      Products (F.r N (f.level 0)) Y (a.K.modRow D (a.cyl (f.level (δ*z)))) := by
  intro Y
  have p : Products (F.r N ⊤) Y (a.K.modRow D (a.spot u s)) := by
    rw [hr.row_top]
    exact (a.mask D h mu hs hc hb).mono le_rfl (a.K.band_mono D le_top) le_rfl
  constructor
  · have p₁ := p.mono (F.band_le D _) le_rfl le_rfl
    have p₂ := (a.mask D h mv ht ht' (half_lt_self A.pos)).symm.mono
      hr.band_le (a.K.band_le D _) le_rfl
    have pm := p₁.inf p₂
    rwa [a.K.mod_inf D (a.sensor _ _) (a.sensor _ _), a.bot q, mod_bot] at pm
  · have p₂ := (a.interpolate hf hz hzf v δ).mono
      (hr.le_cyl (hf.level _).isSensor) (a.K.band_le D _) le_rfl
    exact ((p.mono (F.row_mono N _ le_top) le_rfl le_rfl).inf p₂).mono le_rfl le_rfl
      (a.K.elim D (a.sensor _ _) (a.sensor _ _)
        (a.cyl_sensor (hf.level _).isSensor) (a.bot q) (a.split q _))

end Frame

structure Triple {N : A.Model} (D : N.Seed k₂ A.all.region) where
  i : A.Plan Unit
  u : Test
  v : Test
  w : Test
  uv : u.Apart v
  uw : u.Apart w
  vw : v.Apart w
  mu : Masked D i u
  mv : Masked D i v
  mw : Masked D i w

namespace Triple

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Frame Filter Topology

variable {N : A.Model} {D : N.Seed k₂ A.all.region}
  (m : Triple D) {F : A.Frame} (h : F.Rich ∅)
include m h

theorem slack {f : Score F.L} (hf : Readable F.readings f)
    {z} (hz : z < 0) (hzf : f.level z = ⊤) {δ : ℝ} (hd : δ ∈ Set.Ioo (0:ℝ) 1) :
    Products (F.band D ⊤) (F.band D ⊤) D.hull ∧
      Products (F.r N (f.level 0)) (F.band D ⊤) (F.modRow D (f.level (δ*z))) := by
  let t := δ*(A.b/2)
  let s := A.b - t
  have ht : 0 < t := mul_pos hd.1 (half_pos A.pos)
  have ht' : t < A.b/2 := mul_lt_of_lt_one_left (half_pos A.pos) hd.2
  have hs : 0 < s := sub_pos.mpr (ht'.trans (half_lt_self A.pos))
  obtain ⟨c,hc,hb⟩ := exists_between (show s < A.b from sub_lt_self _ ht)
  obtain ⟨a,hr⟩ := Aux.anchored F m.u (hs.trans hc).le hb
  have q {v} (hne : m.u.Apart v) : A.Complementary m.u v s t :=
    ⟨hne,hs.le,ht.le,sub_add_cancel ..⟩
  obtain ⟨p₁,p₂⟩ := F.half_mask D a hr (q m.uv) hs hc hb ht ht' h m.mu m.mv hf hz hzf
  obtain ⟨q₁,q₂⟩ := F.half_mask D a hr (q m.uw) hs hc hb ht ht' h m.mu m.mw hf hz hzf
  have ch := half_pos A.pos
  have qh : A.Complementary m.v m.w (A.b/2) (A.b/2) := ⟨m.vw,ch.le,ch.le,add_halves _⟩
  have split := hr.band_le.trans (a.band_split D qh)
  refine ⟨(p₁.sup_right q₁).mono le_rfl split le_rfl, ?_⟩
  rw [← hr.meet (hf.level _).isSensor]
  refine ((p₂.sup_right q₂).mono le_rfl split le_rfl).inf ?_
  exact (F.row_prod _).mono (F.row_mono N _ le_top) (F.band_le D _) (F.le_mod D _)

theorem closed_band : Products (F.band D ⊤) (F.band D ⊤) D.hull :=
  (m.slack h (.zero _) (by norm_num : (-1:ℝ) < 0) (by simp)
    (δ := 1/2) (by constructor <;> norm_num)).1

theorem gate {x} (hx : IsGate F.readings x) :
    Products (F.r N x) (F.band D ⊤) (F.modRow D x) := by
  obtain ⟨e,rfl⟩ := hx
  let f := e.eval F.readings
  have hf : Readable F.readings f := .eval _ _
  obtain ⟨b,_,hb,_⟩ := hf.bounded F.bounded
  obtain ⟨z,hz⟩ := exists_lt (min b 0)
  obtain ⟨hz',hz⟩ := lt_min_iff.mp hz
  have hzf : f.level z = ⊤ :=
    top_unique (((Score.const_le_iff _).mp hb).ge.trans (f.antitone hz'.le))
  have t : Tendsto (fun δ => δ*z) (𝓝[>] (0:ℝ)) (𝓝[<] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have t' : Tendsto (fun δ => δ) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
      simpa using t'.mul_const z
    · filter_upwards [self_mem_nhdsWithin] with δ hd using mul_neg_of_pos_of_neg hd hz
  have hs u := (hf.level u).isSensor
  refine F.mixed_lim D (fun _ => hs _) (fun δ => hs (δ*z)) (hs _) tendsto_const_nhds
    ((f.tendsto_level_left _).comp t) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with δ hd
  exact (m.slack h hf hz hzf hd).2

theorem sensor {x} (hx : F.Sensor x) :
    Products (F.r N x) (F.band D ⊤) (F.modRow D x) := by
  obtain ⟨_,hs,t⟩ := hx.seq_gate
  exact F.mixed_lim D (fun n => (hs n).isSensor) (fun n => (hs n).isSensor) hx t t
    (.of_forall fun n => m.gate h (hs n))

omit h

theorem pair (p q : A.S) :
    Products (D.fiber p) (D.fiber q) D.hull ∧
    Products (N.W k₂ p) (D.fiber q) (D.hull ⊔ N.W k₂ p) := by
  obtain ⟨F,h,⟨x,hx,rfl⟩,y,-,rfl⟩ := rich_common A.all.room (free_all p) (free_all q)
  exact ⟨(m.closed_band h).mono (F.band_mono D le_top) (F.band_mono D le_top) le_rfl,
    (m.sensor h hx).mono le_rfl (F.band_mono D le_top) le_rfl⟩

theorem closure :
    Products D.hull D.hull D.hull ∧
    ∀ p, Products (N.W k₂ p) D.hull (D.hull ⊔ N.W k₂ p) := by
  have : Nonempty ↥A.all.region.free := ⟨⟨⊥,free_all _⟩⟩
  exact ⟨Products.iSup_left D.directed (fun p =>
      (Products.iSup_left D.directed (fun q => (m.pair q p).1)).symm),
    fun p => (Products.iSup_left D.directed (fun q => (m.pair p q).2.symm)).symm⟩

end Triple

public theorem mask_closure {N : A.Model} (D : N.Seed k₂ A.all.region)
    {i : A.Plan Unit} {w} (huv : u.Apart v) (huw : u.Apart w) (hvw : v.Apart w)
    (mu : Masked D i u) (mv : Masked D i v) (mw : Masked D i w) :
    Products D.hull D.hull D.hull ∧
    ∀ p, Products (N.W k₂ p) D.hull (D.hull ⊔ N.W k₂ p) :=
  Triple.closure ⟨i,u,v,w,huv,huw,hvw,mu,mv,mw⟩

end BSD.P2.SensorAtlas

end OAI.NumberTheory.BirchSwinnertonDyer
