module
public import OAI.NumberTheory.RankCircuits.Lens.LocalNat
public import OAI.NumberTheory.EllipticRank.Dense.Paddle
public import OAI.NumberTheory.EllipticRank.HX.SpellMatrix
public import OAI.NumberTheory.EllipticRank.HX.Lucid
public import OAI.NumberTheory.EllipticRank.Rebase.Sync
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

/-- Grid-and-digits extension of the raw station data. -/
structure Marquee (z : Plates true) where
  roomy : z.roomy = true
  grid : GridAction z.toSheets
  W : ℕˢ
  canopy : Canopy grid W
  hall : z.C.Zone z.w
  top (U) : U ≤ hall
  table (A) : grid.strut (z.table A) = z.track A

namespace Marquee
variable {z : Plates true} (m : Marquee z) {s : Obs z.G} {x y : ℝˢ}

/-- The entire tape. -/
@[implicit_reducible] def hub := m.hall.obj

instance : Whole m.hub where
  den := rfl
  le := m.top

instance : (no_index z.G).Small (HFin m.W) := Scale.small_hFin m.canopy.mod

/-- Sheet lucidity. -/
scoped instance sheetLucid (z : Sheets true) (x) : Lucid (z.V x) := ⟨rfl⟩

def paddle : Paddle z.toParams m.hub where
  act M := m.hub.byMap _ (m.grid.strut M)
  legal := by legal
  one := by rw [GridMotor.strut_one]; rfl
  add _ _ := by rw [GridMotor.strut_add,byMap_add]
  mul _ _ := by rw [GridMotor.strut_mul,m.hub.byMap_comp m.hub]

@[simp] lemma raw_act (M) (a : m.hub.El s) :
    (m.paddle.act M a).raw = z.C.act (m.grid.strut M) a.raw := by
  exact raw_byMap ..

/-- Physical action of a natural. -/
def wheel (a : ℕˢ) := m.paddle.act (a • 1)
@[legal] lemma legal_wheel : Legal m.wheel := by unfold wheel; legal

lemma wheel_nat (a : ℕˢ) : m.paddle.wheel.act a = m.wheel a := Paddle.wheel_nat ..

lemma wheel_mul (a b) : m.wheel (a*b) = (m.wheel a).comp (m.wheel b) := by
  simp [← wheel_nat,hnatCast_mul,Turnstile.mul]

@[simp] lemma wheel_one : m.wheel 1 = Hom.id _ := by simp [← wheel_nat,Turnstile.one]

lemma wheel_comm (a M) : (m.wheel a).comp (m.paddle.act M) = (m.paddle.act M).comp (m.wheel a) := by
  unfold wheel; rw [← Paddle.mul,← Paddle.mul]; congr 1
  have f := z.finite
  standardize with f
  let := @Fintype.ofFinite _ f
  classical
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

lemma killed : m.wheel (base z.n ^ m.W) = 0 := by
  change m.hub.byMap m.hub (m.grid.slide _) = _
  rw [m.canopy.zero,byMap_zero]

/-- Digit shift by `i` places. -/
def move (i : ℕˢ) := m.wheel (base z.n ^ i)
@[legal] lemma legal_move : Legal m.move := by unfold move; legal

lemma move_zero : m.move 0 = Hom.id _ := by
  rw [move,show base z.n ^ (0 : ℕˢ) = 1 by standardize; simp,wheel_one]

lemma move_add (i j) : m.move (i+j) = (m.move i).comp (m.move j) := by
  unfold move; rw [← wheel_mul]; congr 1
  standardize; rw [pow_add]

lemma move_tail {i} (h : m.W ≤ i) : m.move i = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = m.W + j := by standardize with h; exact Nat.exists_eq_add_of_le h
  rw [move_add, show m.move _ = 0 from m.killed]; ext; simp

lemma desc (x) : Descends (z.V x) m.hub (Knobs.id _) :=
  ⟨m.top _, by rw [Lucid.den,Zone.image_bot]; exact bot_le⟩

/-- Inclusion of the section of width `x`. -/
def enter (x) := (m.desc x).hom
@[legal] lemma legal_enter : Legal m.enter := by unfold enter; legal
@[simp] lemma raw_enter (a : (z.V x).El s) : (m.enter x a).raw = a.raw := by
  simp [enter]

lemma enter_inj (x) : (m.enter x).Injective := fun _ _ _ h =>
  El.raw_inj.mp (by simpa only [raw_enter] using congrArg El.raw h)

/-- Insertion of the `i`-th digit (a width-one section). -/
def bar (i : ℕˢ) := (m.move i).comp (m.enter 1)
@[legal] lemma legal_bar : Legal m.bar := by unfold bar; legal
@[simp] lemma bar_zero : m.bar 0 = m.enter 1 := by ext; simp [bar,move_zero]

lemma bar_last_inj : (m.bar (m.W-1)).Injective := by
  rw [Hom.injective_iff]
  intro x hx
  have : x.raw ∈ₕ (z.v 1).ker (m.grid.slide (base z.n ^ (m.W-1))) := by
    rw [Zone.mem_ker]
    refine ⟨x.raw_num,?_⟩
    simpa [bar,move,wheel] using! congrArg El.raw hx
  rw [m.canopy.last,Zone.mem_bot] at this
  exact El.raw_inj.mp (by simpa)

lemma pos : 0 < m.W := by
  have : (0:ℝˢ) < m.W := by trop [m.canopy.large]
  exact_mod_cast this

lemma bar_add (i j) : m.bar (i+j) = (m.move i).comp (m.bar j) := by
  rw [bar,move_add]; ext; simp [bar]

lemma bar_tail {i} (h : m.W ≤ i) : m.bar i = 0 := by ext; simp [bar,m.move_tail h]

lemma bar_killed : (m.bar (m.W-1)).range ≤ (m.move 1).ker := by
  intro s a ha
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp ha
  have p := m.pos
  rw [Hom.mem_ker,← Hom.comp_apply,← bar_add,m.bar_tail (by standardize with p; omega)]
  simp

/-- Lower bound by packing successive shift losses. -/
lemma lower {U : m.hub.Sub} (contains : ∀ i, i < m.W → (m.bar i).range ≤ U) :
    z.G.res m.W * (z.V 1).dim ≤ U.dim := by
  obtain ⟨i,hi,low⟩ := Legal.nat_step
    (F := fun i => - ((m.move i).image U).dim) (by legal) m.pos m.canopy.mod
  have sub : (m.bar (m.W-1)).range ≤ (m.move i).image U ⊓ (m.move 1).ker := by
    refine le_inf ?_ m.bar_killed
    obtain ⟨j,hj,e⟩ : ∃ j, j < m.W ∧ m.W-1 = i+j := by
      refine ⟨m.W-1-i,?_⟩
      standardize with hi; omega
    rw [e,bar_add,Hom.range,Hom.image_comp]
    exact Hom.image_mono _ (contains j hj)
  have dim : (z.V 1).dim ≤ - ((m.move (i+1)).image U).dim - -((m.move i).image U).dim := by
    rw [← m.bar_last_inj.rank]
    refine (Sub.dim_mono sub).trans ?_
    rw [add_comm i,move_add,Hom.image_comp]
    linarith only [(m.move 1).dim_inf_ker_add_image ((m.move i).image U)]
  refine (mul_le_mul_of_nonneg_left dim (by rtrop [m.canopy.mod])).trans (low.trans ?_)
  rw [move_zero,show (Hom.id _).image U = U by ext; simp [Hom.mem_image]]
  linarith only [((m.move m.W).image U).dim_nonneg]

/-- Digit assembly map. -/
def digits : (z.V 1).pow (HFin m.W) ⟶ₕ m.hub :=
  Hom.copi fun i => m.bar (hval i)

def digitSpell : Spell m.digits := by
  have d (i : ℕˢ) := m.hub.descends m.hub (m.grid.slide (base z.n ^ i))
  exact Spell.copi (fun i => (Spell.ofDesc (d (hval i))).comp (Spell.ofDesc (m.desc 1)))

lemma digits_inj : m.digits.Injective := by
  rw [Hom.injective_iff_dim_le_rank,Obj.dim_pi (fun _ : HFin m.W => z.V 1),
    Scale.sum_const (I := HFin m.W) (z.V 1).dim,hcard_hFin]
  apply m.lower
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : HFin m.W, hval j = i := by
    standardize with hi; exact ⟨⟨i,hi⟩,rfl⟩
  rw [digits,Hom.range_copi]
  exact Sub.le_join (fun j => (m.bar (hval j)).range) j

/-- Identification of hub with digits. -/
lemma digits_fill [SectionPage z] : m.digits.Bijective := by
  apply m.digits_inj.bijective
  rw [Lucid.dim m.hub,Obj.dim_pi (fun _ : HFin m.W => z.V 1),
    Scale.sum_const (I := HFin m.W) (z.V 1).dim,hcard_hFin,z.dim_V_mass (by trop),
    Scale.res_one,mul_one]
  exact m.canopy.cap _

/-- Repeat a unit cut on every digit. -/
def spread (U : (z.V 1).Sub) : m.hub.Sub :=
  m.digits.image (U.pow (HFin m.W))

@[legal] lemma legal_spread : Legal m.spread := by unfold spread; legal

lemma spread_mono : Monotone m.spread := fun _ _ h =>
  m.digits.image_mono (by rw [Sub.le_iff]; intro x; rw [Sub.mem_pi,Sub.mem_pi]; exact fun a i => h (a i))

lemma dim_spread (U) : (m.spread U).dim = z.G.res m.W * U.dim := by
  rw [spread,m.digits_inj.dim_image,Sub.dim_pi (fun _ : HFin m.W => U),
    Scale.sum_const,hcard_hFin]

lemma height_spread (U : (z.V 1).Sub) (h : z.height U.zone = 0) :
    z.height (m.spread U).zone = 0 := by
  apply le_antisymm _ (z.Q.ht_isWeight.nonneg _)
  rw [spread,← m.digitSpell.hom,Descends.zone_image,Lucid.den]
  simp only [sup_bot_eq]
  refine (z.Q.ht_isWeight.image_le ..).trans ?_
  change z.Q.ht U.zone = 0 at h
  rw [Sub.zone_pi (U := fun _ : HFin m.W => U),
    z.Q.ht_isWeight.pi (fun _ : HFin m.W => U.zone),Scale.sum_const,h,mul_zero]

lemma mem_spread (U) (a : ((z.V 1).pow (HFin m.W)).El ⊤) :
    m.digits a ∈ₕ m.spread U ↔ ∀ i, a.eval i ∈ₕ U := by
  simp (disch := licit) [spread,Hom.mem_image,m.digits_inj.eq_iff,Sub.pow]

lemma spread_join (U) :
    m.spread U = ⋁ₕ i : HFin m.W, (m.bar (hval i)).image U :=
  Hom.image_copi_pi ..

lemma bar_into (U) (i : ℕˢ) : (m.bar i).image U ≤ m.spread U := by
  rcases lt_or_ge i m.W with lt | ge
  · obtain ⟨j,rfl⟩ : ∃ j : HFin m.W, hval j = i := by
      standardize with lt; exact ⟨⟨i,lt⟩,rfl⟩
    rw [spread_join]
    exact Sub.le_join (fun j => (m.bar (hval j)).image U) j
  · rw [m.bar_tail ge,Hom.image_le_iff]; simp

lemma act_stable (U) (f : m.hub ⟶ₕ m.hub)
    (h : ∀ i, i < m.W → (f.comp (m.bar i)).image U ≤ m.spread U) :
    f.image (m.spread U) ≤ m.spread U := by
  rw [Hom.image_le]
  conv_lhs => rw [spread_join]
  refine Sub.join_le ?_
  intro i
  rw [← Hom.image_le,← Hom.image_comp]
  exact h _ (Runner.val_lt i)

lemma move_stable (U) (i) : (m.move i).image (m.spread U) ≤ m.spread U :=
  m.act_stable U _ fun _ _ => by rw [← bar_add]; exact m.bar_into ..

end Marquee
end OAI.NumberTheory.RankCircuits.Square
