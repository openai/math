module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

/-! ### Base chart for the arithmetic poles

Extend a chart to unrestricted arguments by clamping the *non-H*
coordinates to be nonpositive. -/
section
open Pole

def Low (p : Pole) := ∀ x, H x = 0 → p x ≤ 0

def clamp (p : Pole) : Pole := H * p⁺ - p⁻

variable {p q : Pole}

namespace Low

lemma mono (h : Low q) (e : p ≤ q) : Low p :=
  fun x hx ↦ (e x).trans (h x hx)

lemma arch (w : ℝ) : Low (w • H) := fun _ h ↦ by simp [h]

lemma add (hp : Low p) (hq : Low q) : Low (p+q) :=
  fun x hx ↦ add_nonpos (hp x hx) (hq x hx)

end Low

lemma H_cases (x) : H x = 0 ∨ H x = 1 := by rw [H,atBase_apply]; split <;> simp

lemma clamp_off (p) {x} (hx : H x = 0) : (clamp p) x = min (p x) 0 := by
  simp [clamp,hx,negPart_def]
  grind

lemma clamp_on (p) {x} (hx : H x = 1) : (clamp p) x = p x := by simp [clamp,hx]

lemma clamp_le (p) : clamp p ≤ p := by
  intro x
  rcases H_cases x with h|h <;> simp [clamp_off,clamp_on,h]

lemma low_clamp (p) : Low (clamp p) := by
  intro x hx
  rw [clamp_off _ hx]; exact min_le_right ..

lemma Low.le_clamp (hp : Low p) (h : p ≤ q) : p ≤ clamp q := by
  intro x
  rcases H_cases x with e|e
  · rw [clamp_off _ e]; exact le_min (h x) (hp _ e)
  · rw [clamp_on _ e]; exact h x

lemma Low.clamped (hp : Low p) : clamp p = p :=
  le_antisymm (clamp_le p) (hp.le_clamp le_rfl)

lemma clamp_mono : Monotone clamp :=
  fun p _ h ↦ (low_clamp p).le_clamp ((clamp_le _).trans h)

lemma clamp_inf (p q) : clamp (p ⊓ q) = clamp p ⊓ clamp q :=
  le_antisymm (le_inf (clamp_mono inf_le_left) (clamp_mono inf_le_right))
    (((low_clamp _).mono inf_le_left).le_clamp (inf_le_inf (clamp_le p) (clamp_le q)))

lemma clamp_add_le (hq : Low q) (p) : clamp p + q ≤ clamp (p+q) :=
  ((low_clamp _).add hq).le_clamp (by gcongr; exact clamp_le _)

/-- Non-expansion in increments. -/
lemma clamp_add {d : Pole} (h : 0 ≤ d) (p) : clamp (p+d) ≤ clamp p + d := by
  have h' : Low (-d) := fun x _ ↦ neg_nonpos.mpr (h x)
  simpa using sub_le_iff_le_add.mp (by simpa using clamp_add_le h' (p+d) :
    clamp (p+d) - d ≤ clamp p)

lemma low_growth {x : Qbar} (hx : IsIntegral ℤ x) {r : ℝ} (hr : 0 ≤ r) :
    Low (r • growth x) := by
  rintro (v|v) h
  · rw [H_inl] at h
    split at h
    · norm_num at h
    · rename_i e
      rw [smul_apply,growth_inl]
      exact mul_nonpos_of_nonneg_of_nonpos hr (Real.log_nonpos
        (v.abs.nonneg x) (AbsPlace.abs_le_one e hx))
  · simp

end

/-! ### Ambient system and costs -/

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}

/-- Wires and commuting operators.
Only the meet rule at *same marker widths* is asked for. -/
structure Chassis (K : Type) [Fintype K] (X : C) where
  W : Pole → (K → ℚ) → Subobject X
  density : ℝ
  density_nonneg : 0 ≤ density
  W_fin (p a) : esize (W p a) ≠ ⊤
  W_size (p a) : rsize (W p a) = density * area a * (clamp p).width⁺
  W_mono {p p' a a'} : p ≤ p' → a ≤ a' → W p a ≤ W p' a'
  W_inf (p q a) : W p a ⊓ W q a = W (p ⊓ q) a
  ops : Subring (End X)
  comm (f g : ops) : f*g = g*f

namespace Chassis

variable (G : Chassis K X)

def Op : Type v := G.ops

instance : CommRing G.Op where
  toRing := (inferInstance : Ring G.ops)
  mul_comm := G.comm

def realize : G.Op →+* End X := G.ops.subtype

namespace Op

variable {G}

def arr (f : G.Op) : End X := G.realize f

@[ext] lemma ext {f g : G.Op} (h : f.arr = g.arr) : f = g := Subtype.ext h

@[simp] lemma arr_mul (f g : G.Op) : (f*g).arr = g.arr ≫ f.arr := rfl
@[simp] lemma arr_one : (1 : G.Op).arr = 𝟙 X := rfl
@[simp] lemma arr_zero : (0 : G.Op).arr = 0 := rfl
@[simp] lemma arr_sum {ι : Type*} (u : Finset ι) (f : ι → G.Op) :
    (∑ i ∈ u, f i).arr = ∑ i ∈ u, (f i).arr := map_sum G.realize _ _

def act (f : G.Op) := push f.arr

lemma mono (f : G.Op) : Monotone f.act := fun _ _ ↦ push_mono _

@[simp] lemma act_bot (f : G.Op) : f.act ⊥ = ⊥ := push_bot _

lemma act_sup (f : G.Op) (R S) : f.act (R ⊔ S) = f.act R ⊔ f.act S :=
  push_sup ..

lemma act_iSup [SubobjectComplete C] {ι : Sort*} (f : G.Op) (S : ι → Subobject X) :
    f.act (⨆ i, S i) = ⨆ i, f.act (S i) := push_iSup ..

@[simp] lemma zero_act (S) : (0 : G.Op).act S = ⊥ := push_zero _

@[simp] lemma one_act (S) : (1 : G.Op).act S = S := push_id _

lemma mul_act (f g : G.Op) (S) : (f*g).act S = f.act (g.act S) :=
  push_comp g.arr f.arr S

lemma comm (f g : G.Op) (S) : f.act (g.act S) = g.act (f.act S) := by
  rw [← mul_act,mul_comm,mul_act]

lemma add_act_le {f g : G.Op} {R S} (hf : f.act R ≤ S) (hg : g.act R ≤ S) :
    (f+g).act R ≤ S :=
  (push_add_le f.arr g.arr R).trans (sup_le hf hg)

lemma sum_act_le {ι : Type*} {u : Finset ι} {f : ι → G.Op} {R S}
    (h : ∀ i ∈ u, (f i).act R ≤ S) :
    (∑ i ∈ u, f i).act R ≤ S :=
  Finset.sum_induction f (fun g ↦ g.act R ≤ S) (fun _ _ ↦ add_act_le) (by simp) h

end Op

def Cost (f : G.Op) (a : K → ℚ) (q : Pole) : Prop :=
  ∀ p b, f.act (G.W p b) ≤ G.W (p+q) (b+a)

/-- Associated up to cheap operators, both ways. -/
structure Near (f g : G.Op) : Prop where
  fwd : ∃ u, G.Cost u 0 0 ∧ f = g * u
  bwd : ∃ u, G.Cost u 0 0 ∧ g = f * u

end Chassis

/-! ### Engine -/

structure Engine (pens : K → Pencil) (X : C) extends Chassis K X where
  T : Sec pens → ℚ → toChassis.Op
  T_zero (s) : T s 0 = 1
  T_zero_left {r} : 0 < r → T 0 r = 0
  T_one {r} : 0 ≤ r → toChassis.Near (T 1 r) 1
  T_add {s r r'} : 0 ≤ r → 0 ≤ r' → toChassis.Near (T s (r+r')) (T s r * T s r')
  T_mul {a b s t r} : Valid a s → Valid b t → 0 ≤ r → toChassis.Near (T (s*t) r) (T s r * T t r)
  cost_uniform {a s} : Valid a s → ∃ c : ℝ, ∀ r, 0 ≤ r →
    toChassis.Cost (T s r) (r • a) (((r:ℝ)*c) • Pole.H)
  scalar {c : Qbar} {r} : IsIntegral ℤ c → c ≠ 0 → 0 ≤ r → ∀ {p}, Low p → ∀ a,
    (T (algebraMap Qbar _ c) r).act (W p a) = W (p + (r:ℝ) • Pole.growth c) a
  cost_X [DecidableEq K] (k) {r} : 0 ≤ r →
    toChassis.Cost (T (Sec.X pens k) r) (r • mark k (pens k).deg) 0
  cost_Y [DecidableEq K] (k) {r} : 0 ≤ r →
    toChassis.Cost (T (Sec.Y pens k) r) (r • mark k (pens k).deg) 0
  double [DecidableEq K] {k r} {a : K → ℚ} : 0 ≤ r → r * (pens k).deg = a k → ∀ p,
    W p (a + mark k (a k)) ≤
      (T (Sec.X pens k) r).act (W p a) ⊔ (T (Sec.Y pens k) r).act (W p a)
  toll : ℝ
  toll_nonneg : 0 ≤ toll
  split {a s t r} : Valid a s → Valid a t → 0 < r → ∀ {ε : ℚ}, 0 < ε →
    ∀ P : toChassis.Op → Prop, P 0 → (∀ f g, P f → P g → P (f+g)) →
      (∀ {x y d : ℚ} {f}, 0 ≤ x → 0 ≤ y → 0 ≤ d → d ≤ ε → x+y+d = r →
        toChassis.Cost f (d • a) (((r:ℝ)*toll) • Pole.H) → P (T s x * T t y * f)) →
      P (T (s+t) r)

attribute [simp] Engine.T_zero

variable {p q : Pole} {a b : K → ℚ} {s t : Sec pens} {r : ℚ}

/-! ### Calculus -/
namespace Chassis

variable {G : Chassis K X} {f g : G.Op}

namespace Cost

lemma zero : G.Cost 0 a q := fun _ _ ↦ by simp

lemma one : G.Cost 1 0 0 := fun _ _ ↦ by simp

lemma mono (hf : G.Cost f a p) (ha : a ≤ b) (hp : p ≤ q) : G.Cost f b q :=
  fun _ _ ↦ (hf _ _).trans (G.W_mono (by gcongr) (by gcongr))

lemma raise {x y : ℝ} (hf : G.Cost f a (x • Pole.H)) (h : x ≤ y) :
    G.Cost f a (y • Pole.H) :=
  hf.mono le_rfl (smul_le_smul_of_nonneg_right h Pole.H_nonneg)

lemma add (hf : G.Cost f a p) (hg : G.Cost g a p) : G.Cost (f+g) a p :=
  fun _ _ ↦ Op.add_act_le (hf _ _) (hg _ _)

lemma mul (hf : G.Cost f a p) (hg : G.Cost g b q) : G.Cost (f*g) (a+b) (p+q) := by
  intro u c
  rw [mul_comm,Op.mul_act,← add_assoc,← add_assoc]
  exact (g.mono (hf u c)).trans (hg _ _)

lemma prod {ι : Type*} {S : Finset ι} {f : ι → G.Op} {a : ι → K → ℚ} {p : ι → Pole}
    (h : ∀ i ∈ S, G.Cost (f i) (a i) (p i)) :
    G.Cost (∏ i ∈ S, f i) (∑ i ∈ S, a i) (∑ i ∈ S, p i) := by
  classical induction S using Finset.induction_on with
  | empty => simpa using one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj ↦ h j (by simp [hj])))

lemma cheap (hf : G.Cost f 0 0) (p a) : f.act (G.W p a) ≤ G.W p a := by
  simpa using hf p a

end Cost

namespace Near

lemma refl (f : G.Op) : G.Near f f :=
  ⟨⟨1,.one,by simp⟩, ⟨1,.one,by simp⟩⟩

lemma symm (h : G.Near f g) : G.Near g f := ⟨h.bwd,h.fwd⟩

lemma trans {k} (h : G.Near f g) (h' : G.Near g k) : G.Near f k := by
  constructor
  · obtain ⟨u,hu,rfl⟩ := h.fwd
    obtain ⟨v,hv,rfl⟩ := h'.fwd
    exact ⟨_, by simpa using hv.mul hu, mul_assoc ..⟩
  · obtain ⟨u,hu,rfl⟩ := h.bwd
    obtain ⟨v,hv,rfl⟩ := h'.bwd
    exact ⟨_, by simpa using hu.mul hv, mul_assoc ..⟩

lemma mul {f' g'} (h : G.Near f g) (h' : G.Near f' g') :
    G.Near (f*f') (g*g') := by
  constructor
  · obtain ⟨u,hu,rfl⟩ := h.fwd
    obtain ⟨v,hv,rfl⟩ := h'.fwd
    exact ⟨_, by simpa using hu.mul hv, mul_mul_mul_comm ..⟩
  · obtain ⟨u,hu,rfl⟩ := h.bwd
    obtain ⟨v,hv,rfl⟩ := h'.bwd
    exact ⟨_, by simpa using hu.mul hv, mul_mul_mul_comm ..⟩

lemma prod {ι : Type*} {S : Finset ι} {f g : ι → G.Op}
    (h : ∀ i ∈ S, G.Near (f i) (g i)) : G.Near (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical induction S using Finset.induction_on with
  | empty => simpa using refl _
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj ↦ h j (by simp [hj])))

lemma cost (h : G.Near f g) (hg : G.Cost g a p) : G.Cost f a p := by
  obtain ⟨_,hu,rfl⟩ := h.fwd
  simpa using hg.mul hu

lemma act {R : Subobject X} (h : G.Near f g)
    (hR : ∀ u, G.Cost u 0 0 → u.act R ≤ R) : f.act R = g.act R := by
  apply le_antisymm
  · obtain ⟨_,hu,rfl⟩ := h.fwd
    rw [Op.mul_act]
    exact g.mono (hR _ hu)
  · obtain ⟨_,hu,rfl⟩ := h.bwd
    rw [Op.mul_act]
    exact f.mono (hR _ hu)

lemma le {R S : Subobject X} (h : G.Near f g)
    (hS : ∀ u, G.Cost u 0 0 → u.act S ≤ S)
    (hg : g.act R ≤ S) : f.act R ≤ S := by
  obtain ⟨u,hu,rfl⟩ := h.fwd
  rw [mul_comm,Op.mul_act]
  exact (u.mono hg).trans (hS _ hu)

end Near

variable (G)

def roof (p : Pole) (a : K → ℚ) : Roof X := ⟨G.W p a,G.W_fin p a⟩

@[simp] lemma roof_cut : (G.roof p a).cut = G.W p a := rfl

lemma W_rsize (hp : Low p) (a) :
    rsize (G.W p a) = G.density * area a * p.width⁺ := by rw [G.W_size,hp.clamped]

def well (hp : Low p) (a) : Well (G.roof p a) p where
  W q := G.W q a
  rate := G.density * area a
  mono _ _ h := G.W_mono h le_rfl
  top := rfl
  law h := G.W_rsize (hp.mono h) _

@[simp] lemma W_clamp (p a) : G.W (clamp p) a = G.W p a := by
  refine eq_of_rsize (G.W_mono (clamp_le _) le_rfl) (G.W_fin _ _) ?_
  rw [G.W_rsize (low_clamp p),G.W_size]

lemma W_bot (h : p.width ≤ 0) : G.W p a = ⊥ := by
  symm
  refine eq_of_rsize bot_le (G.W_fin _ _) ?_
  rw [rsize_bot, G.W_size,
    posPart_eq_zero.mpr ((Pole.width_le_width (clamp_le p)).trans h), mul_zero]

lemma W_empty (h : ¬Wide a) (p) : G.W p a = ⊥ := by
  have e : area a = 0 :=
    ((area_nonneg a).eq_or_lt.resolve_right (mt wide_of_pos h)).symm
  exact (eq_of_rsize bot_le (G.W_fin _ _) (by simp [G.W_size,e])).symm

open Filter Topology

lemma le_closed {R : Subobject X} {d : Pole} (hd : 0 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → R ≤ G.W (p + ε • d) a) :
    R ≤ G.W p a := by
  have le (ε : ℝ) (he : 0 < ε) : R ⊔ G.W p a ≤ G.W (p + ε • d) a :=
    sup_le (h ε he) (G.W_mono (le_add_of_nonneg_right (smul_nonneg he.le hd)) le_rfl)
  rw [← sup_eq_right]
  symm
  refine eq_of_rsize le_sup_right (roof_down (le _ zero_lt_one) (G.W_fin _ _)) ?_
  let v (ε : ℝ) := G.density * area a * ((clamp p).width + ε*d.width)⁺
  have c : Continuous v := by unfold v posPart; fun_prop
  rw [G.W_size,show ((clamp p).width) = (clamp p).width + 0 * d.width by ring]
  refine ge_of_tendsto (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  refine (rsize_mono (le ε he) (G.W_fin _ _)).trans ?_
  rw [G.W_size]
  unfold v
  rw [← Pole.width_smul, ← Pole.width_add]
  exact mul_le_mul_of_nonneg_left
    (posPart_mono (Pole.width_le_width (clamp_add (smul_nonneg he.le hd) p)))
    (mul_nonneg G.density_nonneg (area_nonneg _))

end Chassis

namespace Engine
open Chassis

variable (G : Engine pens X)

lemma T_pow (hs : Valid a s) (n : ℕ) (hr : 0 ≤ r) :
    G.Near (G.T (s^n) r) (G.T s (n*r)) := by
  induction n with
  | zero => simpa using G.T_one hr
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (G.T_mul (hs.pow n) hs hr).trans
      ((ih.mul (.refl _)).trans (G.T_add (by positivity) hr).symm)

lemma T_prod {ι : Type*} {S : Finset ι} {s : ι → Sec pens} {a : ι → K → ℚ}
    (h : ∀ i ∈ S, Valid (a i) (s i)) (hr : 0 ≤ r) :
    G.Near (G.T (∏ i ∈ S, s i) r) (∏ i ∈ S, G.T (s i) r) := by
  classical induction S using Finset.induction_on with
  | empty => simpa using G.T_one hr
  | @insert i S hi ih =>
    have ht := fun j (hj : j ∈ S) ↦ h j (by simp [hj])
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (G.T_mul (h i (by simp)) (.prod ht) hr).trans
      ((Near.refl _).mul (ih ht))

def cash (x : Qbar) := G.T (algebraMap Qbar _ x)

lemma cash_move {x : Qbar} (hx : IsIntegral ℤ x) (ne : x ≠ 0) (hr : 0 ≤ r) (p a) :
    (G.cash x r).act (G.W p a) = G.W (clamp p + (r:ℝ) • Pole.growth x) a := by
  rw [← G.W_clamp p]; exact G.scalar hx ne hr (low_clamp p) a

lemma cost_cash {x : Qbar} (hx : IsIntegral ℤ x) (ne : x ≠ 0) (hr : 0 ≤ r) :
    G.Cost (G.cash x r) 0 ((r:ℝ) • Pole.growth x) := by
  intro p a
  rw [G.cash_move hx ne hr,add_zero]
  exact G.W_mono (add_le_add_left (clamp_le p) _) le_rfl

lemma T_scale {x : Qbar} (hx : IsIntegral ℤ x) (hs : Valid a s) (hr : 0 ≤ r) :
    G.Near (G.T (x • s) r) (G.cash x r * G.T s r) := by
  rw [Algebra.smul_def]; exact G.T_mul (.scalar pens hx) hs hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
