module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.SpecBuild
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Config


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Stars P4 CategoryTheory

structure Frame where
  axes : Set ℝ
  ordinary : ℕ ↪ ℝ
  probe : ℝ
  aux : ℕ ↪ ℝ
  live (i) : ordinary i ∈ axes
  live_probe : probe ∈ axes
  live_aux (j) : aux j ∈ axes
  ordinary_probe (i) : ordinary i ≠ probe
  aux_probe (j) : aux j ≠ probe
  aux_ordinary (j i) : aux j ≠ ordinary i

def threshold : ℝ := curve.threshold

structure Horizon where
  T : ℝ
  ge : threshold ≤ T

structure Setting extends Frame, Horizon

namespace Horizon

variable (h : Horizon)

lemma large : 1000000 ≤ h.T := curve.large.trans h.ge
lemma one_le : 1 ≤ h.T := by linarith [h.large]
lemma pos : 0 < h.T := zero_lt_one.trans_le h.one_le

def shape : Profile h.T := curve.profile _ h.ge
def W : Job → Window := h.shape.W

def P : Rope.Config where
  T := h.T
  large := by linarith [h.large]
  scale := unitHeight h.T
  scale_pos := div_pos (by have := b₀_pos; positivity) (by have := h.pos; positivity)
  F := h.shape.F
  lo := 0.08*h.T
  min_le := by linarith [h.large]
  le_max := by linarith [h.large]
  F_spec _ := h.shape.F_spec

@[simp] lemma P_T : h.P.T = h.T := rfl

lemma scale_mul : h.P.scale * h.T = 4 * b₀ / 3 := by
  have := h.pos.ne'
  change 4 * b₀ / (3 * h.T) * h.T = _
  field_simp

lemma scale_le : h.P.scale ≤ b₀ / 100 := by
  have := mul_le_mul_of_nonneg_left h.large h.P.scale_pos.le
  linarith [h.scale_mul, b₀_pos]

lemma inv_T_pos : 0 < h.T⁻¹ := inv_pos.mpr h.pos
lemma inv_T_le : h.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.one_le

lemma W_mass (j) : (h.W j).mass = b₀ * (1 + excess h.T j) := h.shape.W_mass _

lemma excess_bound (j) : excess h.T j ∈ Set.Icc ((h.T ^ 2)⁻¹) 1 := by
  have le := pow_le_one₀ h.inv_T_pos.le h.inv_T_le (n := 2)
  rw [← inv_pow, excess]
  split
  · exact ⟨le,le_rfl⟩
  · exact ⟨le_rfl,le⟩

lemma W_cap (j) : (h.W j).mass ≤ cap := by
  rw [cap,h.W_mass,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [(h.excess_bound j).2]) b₀_pos.le

lemma core_gap (j) : (h.T ^ 2)⁻¹ ≤ (h.W j).mass - b₀ := by
  rw [h.W_mass,mul_add,mul_one,add_sub_cancel_left]
  have le := (h.excess_bound j).1
  exact le.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ (h.T ^ 2)⁻¹).trans le)
    (by linarith [b₀_large]))

lemma W_gap (j) : b₀ < (h.W j).mass :=
  sub_pos.mp ((inv_pos.mpr (pow_pos h.pos _)).trans_le (h.core_gap _))

lemma W_gap_inv (j) : ((h.W j).mass - b₀)⁻¹ ≤ h.T ^ 2 := by
  simpa using inv_anti₀ (inv_pos.mpr (pow_pos h.pos _)) (h.core_gap j)

lemma endpoint_mass_le : (h.P.window 0).mass ≤ b₀ * 1.5 := by
  apply h.P.window_zero_mass_le.trans
  rw [P_T, mul_add, scale_mul]
  linarith [h.scale_le,b₀_pos]

lemma endpoint_cap : (h.P.window 0).mass ≤ cap :=
  h.endpoint_mass_le.trans (by unfold cap; linarith [b₀_pos])

lemma endpoint_mass_ge : 4 * b₀ / 3 ≤ (h.P.window 0).mass := by
  rw [← h.scale_mul]
  exact h.P.window_mass_ge _

lemma endpoint_gap : b₀ < (h.P.window 0).mass := by
  linarith [h.endpoint_mass_ge, b₀_pos]

lemma endpoint_ratio : (h.P.window 0).mass / b₀ - 1 ∈ Set.Icc (1/3 : ℝ) 0.5 := by
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ b₀_pos]
    linarith [h.endpoint_mass_ge]
  · rw [sub_le_iff_le_add, div_le_iff₀ b₀_pos]
    linarith [h.endpoint_mass_le]

/-- Controlled uniformly over removal labels. -/
lemma W_control (j : Job) : Window.Control Horizon.T (fun h => h.W j) := by
  let f (h : Horizon) : Set.Ici curve.threshold := ⟨h.T,h.ge⟩
  cases j
  · exact curve.ctl_head.comp f
  · exact curve.ctl_tail.comp f
  · exact curve.ctl_exit.comp f

lemma W_controls {I : Type*} (H : I → Horizon) (j : I → Job) :
    Window.Control (fun i => (H i).T) (fun i => (H i).W (j i)) :=
  (((W_control .head).comp H).ite
    (((W_control .tail).comp H).ite ((W_control .exit).comp H) (fun i => j i = .tail))
    (fun i => j i = .head)).congr fun i => by cases j i <;> simp

lemma endpoint_control : Window.Control Horizon.T (fun h => h.P.window 0) := by
  have k : ExpLin Horizon.T (fun h => h.P.scale) :=
    (ExpLin.const T (b₀/100)).of_le' (fun h => by rw [abs_of_pos h.P.scale_pos]; exact h.scale_le)
  refine (Window.Control.plateau (Lin.const T (-0.05))
    ((Lin.refl T).add (Lin.const T 0.05)) (Lin.const T 0.05)
    (by intro; norm_num) (ExpLin.const ..)).times
    ((Window.LocalSmooth.const k).mul
      ((Window.LocalSmooth.const (ExpLin.const T 1)).add
        ((Window.LocalSmooth.const (ExpLin.const T (Rope.width 0))).mul (.exp (-1))))) ?_
  intro h t
  rw [neg_one_mul, mul_comm]
  rfl

end Horizon

namespace Frame
variable (f : Frame)

def base : Base ℝ Unit := ⟨f.axes, .mono _⟩

lemma pull : f.base.pull f.ordinary = Rope.base :=
  congrArg (fun axes => (⟨axes,.mono _⟩ : Base ℕ Unit))
    (Set.ext fun i => ⟨fun _ => Set.mem_univ i, fun _ => f.live i⟩ :
      f.ordinary ⁻¹' f.axes = Set.univ)

end Frame

namespace Setting
variable (g : Setting)

def domain : Aster ℝ Unit → Prop := g.base.Short (5*g.T)
abbrev Test := Slice.Test g.domain

lemma via (a : Aster ℕ Unit) :
    g.domain (a.rename g.ordinary) ↔ Rope.short g.P a := by
  rw [domain, Base.short_rename, Frame.pull]
  rfl

@[instance_reducible]
def route : Renaming (Rope.short g.P) g.domain :=
  ⟨g.ordinary, fun a => (g.via a).mpr⟩

abbrev Brine (C : Type*) [Category* C] := Pond g.domain g.W C
abbrev Step := Pond.Step g.domain g.W

abbrev cell (n : ℤ) (i : Rope.Center n) : g.Test :=
  (g.P.cell 0 n i).rename g.route

lemma cell_center (n : ℤ) (i : Rope.Center n) :
    (g.cell n i).center = g.ordinary i := rfl

def rack (c : ℝ) : Rack := ⟨g.axes,5*g.T,c⟩

lemma on_le (c : ℝ) : (g.rack c).domain ≤ g.domain :=
  fun _ h => h.1

/-- Forget center. -/
abbrev global {c : ℝ} (a : (g.rack c).Test) : g.Test :=
  a.incl (g.on_le c)

/-- Regard test as fixed-center. -/
def pin (c : ℝ) (a : g.Test) (h : a.center = c) : (g.rack c).Test :=
  ⟨a.val,a.property,h⟩

abbrev pinned (n : ℤ) (i : Rope.Center n) : (g.rack (g.ordinary i)).Test :=
  g.pin _ (g.cell n i) rfl

abbrev fixed (c : ℝ) (C : Type*) [Category* C] :=
  Pond (g.rack c).domain g.W C

abbrev StepAt (c : ℝ) := Pond.Step (g.rack c).domain g.W

abbrev localize (c : ℝ) {C : Type*} [Category* C] (X : g.Brine C) : g.fixed c C :=
  X.restrict (g.on_le c)

end Setting

/-! ### Uniform palette -/

namespace Horizon
variable (h : Horizon)

/-- Windows used by tagged expressions. -/
inductive Admit (h : Horizon) : Window → Prop
  | cell : Admit h (h.P.window 0)
  | probe : Admit h h.shape.V
  | aux : Admit h h.shape.Y
  | job (j) : Admit h (h.W j)
  | clip (a b) : (∃ x, 2*h.T ≤ x ∧ x ≤ 5*h.T ∧ a ≤ x ∧ x + 0.001 ≤ b) →
      Admit h (h.shape.V * Window.plateau a b 0.003)

lemma Admit.mass {w} (p : h.Admit w) : w.mass ≤ cap := by
  cases p
  · exact h.endpoint_cap
  · exact h.shape.V_cap
  · exact h.shape.Y_cap
  · exact h.W_cap _
  · refine le_trans (Window.mass_mono ?_) h.shape.V_cap
    exact fun t => mul_le_of_le_one_right (Window.nonneg ..) (Window.plateau_le_one ..)

lemma v_mass : 4*b₀ ≤ h.shape.V.mass := by
  calc
    4*b₀ = (5*h.T - 2*h.T) * unitHeight h.T := by
      unfold unitHeight
      field_simp [h.pos.ne']
      ring
    _ ≤ _ := Window.area_le_mass _ (by linarith [h.large])
      fun _ hz => h.shape.V_plateau ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Also after entrance clipping: reciprocal masses bounded at linear cost. -/
lemma Admit.lower {w} (p : h.Admit w) : unitHeight h.T * 0.001 ≤ w.mass := by
  have b : unitHeight h.T * 0.001 ≤ b₀ := by
    change h.P.scale * _ ≤ _
    linarith [h.scale_le, b₀_pos]
  cases p with
  | cell => exact b.trans h.endpoint_gap.le
  | probe => linarith [h.v_mass,b₀_pos]
  | aux => exact b.trans h.shape.Y_mass
  | job j => exact b.trans (h.W_gap j).le
  | clip a c e =>
    obtain ⟨x,x₁,x₂,ax,xc⟩ := e
    rw [mul_comm, show (0.001:ℝ) = (x + 0.001) - x by ring]
    refine Window.area_le_mass _ (by linarith) fun z hz => ?_
    rw [Window.mul_apply, Window.plateau_one (by norm_num)
      ⟨ax.trans hz.1.le,hz.2.le.trans xc⟩,mul_one]
    exact h.shape.V_plateau ⟨by linarith [hz.1], by linarith [hz.2]⟩

lemma Admit.range {w} (p : h.Admit w) {x} (hx : 0 < w x) :
    x ∈ Set.Icc (-10*h.T) (10*h.T) := by
  cases p with
  | cell =>
    obtain ⟨l,u⟩ := (h.P.window_pos ..).mp hx
    rw [P_T] at u
    constructor <;> linarith [h.large]
  | probe =>
    obtain ⟨l,u⟩ := h.shape.V_spec hx
    constructor <;> linarith [h.large]
  | aux =>
    obtain ⟨l,u⟩ := h.shape.Y_spec hx
    constructor <;> linarith [h.large]
  | clip =>
    obtain ⟨l,u⟩ := h.shape.V_spec (pos_of_mul_pos_left hx (Window.nonneg ..))
    constructor <;> linarith [h.large]
  | job j =>
    cases j
    · obtain ⟨l,u⟩ := h.shape.head_spec hx; constructor <;> linarith [h.large]
    · obtain ⟨l,u⟩ := h.shape.tail_spec hx; constructor <;> linarith [h.large]
    · obtain ⟨l,u⟩ := h.shape.exit_spec hx; constructor <;> linarith [h.large]

lemma V_control : Window.Control T (fun h => h.shape.V) :=
  curve.ctl_V.comp (fun h : Horizon => ⟨h.T,h.ge⟩)

lemma Y_control : Window.Control T (fun h => h.shape.Y) :=
  curve.ctl_Y.comp (fun h : Horizon => ⟨h.T,h.ge⟩)

lemma admit_control {I : Type*} (H : I → Horizon) {w : I → Window}
    (p : ∀ i, (H i).Admit (w i)) : Window.Control (fun i => (H i).T) w := by
  classical
  have repr (h : Horizon) (w : Window) (q : h.Admit w) :
      ∃ a b j, (if h.P.window 0 = w then h.P.window 0
        else if h.shape.V = w then h.shape.V
        else if h.shape.Y = w then h.shape.Y
        else if h.W j = w then h.W j
        else h.shape.V * Window.plateau a b 0.003) = w := by
    cases q
    case clip a b _ =>
      exact ⟨a,b,.head, by split_ifs <;> first | assumption | contradiction | rfl⟩
    case job j =>
      exact ⟨0,0,j, by split_ifs <;> first | assumption | contradiction⟩
    all_goals exact ⟨0,0,.head, by split_ifs <;> first | assumption | contradiction⟩
  choose a b j eq using fun i => repr _ _ (p i)
  exact Window.Control.congr
    ((endpoint_control.comp H).ite
      ((V_control.comp H).ite
        ((Y_control.comp H).ite
          ((W_controls H j).ite
            ((V_control.comp H).mul_plateau a b
              (d := fun _ => 0.003) (by intro; norm_num) (ExpLin.const ..))
            (fun i => (H i).W (j i) = w i))
          (fun i => (H i).shape.Y = w i))
        (fun i => (H i).shape.V = w i))
      (fun i => (H i).P.window 0 = w i))
    eq

end Horizon

namespace Setting
open Horizon Relay

/-- Common set of axes for all expressions in one degree. -/
def roster (g : Setting) (n : ℤ) : Finset ℝ :=
  insert g.probe ((initial (n+1)).map g.ordinary ∪ (initial (n+1)).map g.aux)

lemma roster_card (g : Setting) (n) : (g.roster n).card ≤ n.toNat + n.toNat + 3 := by
  refine (Finset.card_insert_le ..).trans <|
    (Nat.succ_le_succ (Finset.card_union_le ..)).trans ?_
  rw [Finset.card_map, Finset.card_map, initial_card]
  omega

lemma roster_probe (g : Setting) (n) : g.probe ∈ g.roster n :=
  Finset.mem_insert_self ..

lemma roster_ord (g : Setting) {n} {j} (hj : j ∈ initial (n+1)) :
    g.ordinary j ∈ g.roster n :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hj))

lemma roster_aux (g : Setting) {n} {j} (hj : j ∈ initial (n+1)) :
    g.aux j ∈ g.roster n :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_map_of_mem _ hj))

lemma in_next (n : ℤ) : initial n ⊆ initial (n+1) := by
  intro j hj; rw [mem_initial] at *; omega

/-- In pointwise vocabulary, so consumers can reindex freely. -/
structure Stock (h : Setting) (n : ℤ) {p : Aster ℝ Unit → Prop} (a : Slice.Test p) : Prop where
  axes : a.face ⊆ h.roster n
  admit (j : ℝ) : a.Leaf j → h.Admit (a.wind j)

variable {I : Type} (H : I → Setting) {n : I → ℤ}
  {p : I → Aster ℝ Unit → Prop} {a : ∀ i, Slice.Test (p i)}

lemma Stock.card {h : Setting} {m} {q : Aster ℝ Unit → Prop} {a : Slice.Test q}
    (s : h.Stock m a) : a.face.card ≤ m.toNat + m.toNat + 3 :=
  (Finset.card_le_card s.axes).trans (h.roster_card m)

lemma stock_control {u v : I → ℝ} (hn : Poly u (fun i => (n i : ℝ)))
    (hT : Lin v (fun i => (H i).T))
    (h : ∀ i, (H i).Stock (n i) (a i)) :
    Slice.Test.Control u v a := by
  refine .of_leaf (((hn.abs.add hn.abs).add (Poly.const u 3)).of_le' ?_) ?_
  · intro i
    simp only [Nat.abs_cast]
    have := (h i).card
    norm_cast
    simp only [abs_eq_max_neg]
    omega
  · exact (admit_control (fun x : Σ i, {j // (a i).Leaf j} => (H x.1).toHorizon)
      (fun x => (h x.1).admit x.2.1 x.2.2)).mono (hT.comp Sigma.fst)

lemma stock_lin {u : I → ℝ} (hn : Lin u (fun i => (n i : ℝ)))
    (h : ∀ i, (H i).Stock (n i) (a i)) :
    Lin u (fun i => ((a i).face.card : ℝ)) := by
  apply ((hn.abs.add hn.abs).add (Lin.const _ 3)).of_le'
  intro i
  simp only [Nat.abs_cast]

  have := (h i).card
  norm_cast
  simp only [abs_eq_max_neg]
  omega

lemma Stock.mass {h : Setting} {m} {q : Aster ℝ Unit → Prop} {a : Slice.Test q}
    (s : h.Stock m a) {j} (l : a.Leaf j) : (a.wind j).mass ≤ cap :=
  Admit.mass _ (s.admit j l)

end Setting

namespace Setting
variable (g : Setting)

lemma cell_stock (n : ℤ) (i : Rope.Center n) :
    g.Stock n (g.cell n i) := by
  constructor
  · change (Relay.initial n).map g.ordinary ⊆ _
    intro j hj; obtain ⟨_,hk,rfl⟩ := Finset.mem_map.mp hj
    exact g.roster_ord (in_next n hk)
  · intro j l
    obtain ⟨k,_,rfl⟩ := (g.P.cell 0 n i).val.exists_of_rename_leaf _ l
    simp only [cell,Slice.Test.wind_rename]
    exact .cell

lemma pinned_stock (n : ℤ) (i : Rope.Center n) :
    g.Stock n (g.pinned n i) :=
  ⟨(g.cell_stock n i).axes, (g.cell_stock n i).admit⟩

end Setting
/-- Time gate with fixed extra plateau at both ends. -/
def padGate (a b : ℝ) : Rack.Gate :=
  { Rack.Gate.intervalCut (a-0.002) (b+0.002) 0.003 (by norm_num) with
    interval := Set.Icc a b
    basic := .inr ⟨a,b,rfl⟩
    one := fun _ h => Window.plateau_one (by norm_num)
      ⟨by linarith [h.1],by linarith [h.2]⟩ }

lemma padGate_bound {a b x : ℝ} {w : Window}
    (hx : 0 < (padGate a b).wind w x) :
    x ∈ Set.Icc (a-0.005) (b+0.005) := by
  have hp : 0 < Window.plateau (a-0.002) (b+0.002) 0.003 x :=
    pos_of_mul_pos_right hx (w.nonneg _)
  obtain ⟨l,u⟩ := (Window.plateau_pos (by norm_num)).mp hp
  constructor <;> linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
