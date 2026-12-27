module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Balance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Archimedean detection: numerical parameters

We choose integer centers.  One offset 1/D
works for all the collisions, tuned using Dirichlet balance and with
its negative log-growth over the prime 2.  The choices of parameters:
* first mesh h=1/J small depending only on target depth s and slack δ;
* for any given leakage tolerance, choose b large and take the
  sample count N = (b+1)²; then u small (narrow width), then
  m large (axis width 1/m).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset Filter Real Topology
open BSD.H.Mat
open scoped Classical

namespace BSD.P2.Detection
open Collision Pole

section Focus

/-- Parameters of an archimedean test, in units E = δ/16. -/
structure Aim where
  r : Probe
  v : IPlace r.F
  s : ℝ
  E : ℝ
  hs : 0 < s
  he : 0 < E

def two : Place ℚ := .finite (ratPlace ⟨2,Nat.prime_two⟩)
lemma not_arch {z : AbsPlace} (h : z.base = two) : ¬ z.IsArch := by
  rw [AbsPlace.IsArch,h]; exact nofun

namespace Aim

variable (a : Aim)

def q := a.s • (Cell.place a.r.F (.infinite a.v)).pole

lemma valid : a.q.Valid a.r.F := (Pole.Valid.place ..).smul _

lemma nn : 0 ≤ a.q := smul_nonneg a.hs.le (Cell.pole_nonneg _)

lemma small (z : AbsPlace) : a.q (.inl z) ≤ a.s := by
  rw [q, Pole.smul_apply,Cell.place_pole_inl]; split <;> simp [a.hs.le]

lemma vanish {z : AbsPlace} (h : ¬ z.IsArch) : a.q (.inl z) = 0 := by
  simp [q,show z.res a.r.F ≠ .infinite a.v from
    fun e => h (AbsPlace.isArch_of_res e)]

def cap := a.s + 16*a.E
lemma cap_pos : 0 < a.cap := add_pos a.hs (mul_pos (by norm_num) a.he)

def limit := (a.r.drop (.infinite a.v) a.s (16*a.E)).width

lemma limit_eq : a.limit = a.q.width + 16*a.E := by simp [limit,q,Probe.drop]

lemma limit_pos : 0 < a.limit := by
  rw [a.limit_eq]
  exact add_pos_of_nonneg_of_pos (width_nonneg a.nn) (mul_pos (by norm_num) a.he)

lemma grows (c : ℝ) : ∀ᶠ m : ℕ in atTop, c ≤ m*a.E :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const a.he).eventually (eventually_ge_atTop _)

/-- Required log growth for D. -/
structure Offset (m : ℕ) where
  D : a.r.F
  ne : (D:Qbar) ≠ 0
  arch (z : AbsPlace) (hz : z.IsArch) :
    growth D (.inl z) ∈
      Set.Icc (m * (a.q (.inl z) + 7*a.E)) (m * (a.q (.inl z) + 9*a.E))
  integral (z : AbsPlace) (hz : ¬ z.IsArch) : z.abs D ≤ 1
  low (z : AbsPlace) (hz : z.base = two) : z.abs D ≤ exp (-(m*a.E))

lemma balanced : ∀ᶠ m in atTop, Nonempty (a.Offset m) := by
  let p := a.q + (8*a.E) • Pole.H
  have hp : p.Valid a.r.F := a.valid.add (Pole.Valid.H.smul _)
  have wide : 2*a.E ≤ p.width := by
    simp [p]; linarith only [a.he,width_nonneg a.nn]
  let u := p - p.width • atBase two
  have hu : u.Valid a.r.F := hp.sub (Pole.Valid.smul ⟨isPin_atBase _,atLevel_atBase _ _⟩ _)
  have uf (z : AbsPlace) (hz : ¬ z.IsArch) :
      u (.inl z) = -(p.width * atBase two (.inl z)) := by
    simp [u,p,a.vanish hz,H_inl,hz]
  have h := Count.balance_spec hu (by simp [u])
  obtain ⟨b,_,_,hb⟩ := h.error
  obtain ⟨c,hc⟩ := b.finite_range.bddAbove
  filter_upwards [a.grows c] with m hm
  have err (x) := abs_le.mp ((hb m x).trans ((hc ⟨x,rfl⟩).trans hm))
  refine ⟨⟨⟨_,h.mem m⟩,h.nonzero m,?_,?_,?_⟩⟩
  · intro z hz
    specialize err (.inl z)
    have e : u (.inl z) = a.q (.inl z)+8*a.E := by
      simp [u,p,H_inl,hz,atBase_inl,show z.base ≠ two from fun h => not_arch h hz]
    rw [Pole.sub_apply,Pole.smul_apply,e] at err
    constructor <;> dsimp <;> linarith only [err]
  · intro z hz
    exact (h.finite m z hz).1 (by
      rw [uf z hz]; exact neg_nonpos.mpr (mul_nonneg ((mul_nonneg (by norm_num) a.he.le).trans wide) (atBase_nonneg _ _)))
  · intro z hz
    specialize err (.inl z)
    rw [Pole.sub_apply,Pole.smul_apply,uf z (not_arch hz),atBase_inl,_root_.ite_eq_left hz] at err
    apply ((Fits.self _ z).trans (exp_le_exp.mpr _))
    dsimp
    linarith only [err,mul_le_mul_of_nonneg_left wide (Nat.cast_nonneg (α := ℝ) m)]

end Aim
end Focus

structure Trial (a : Aim) (g : Groups) (b m : ℕ) extends a.Offset m where
  b_pos : 0 < b
  h_small : 4*g.h*a.cap ≤ a.E
  j_ok : 8 ≤ g.J
  pos : 0 < m
  big : 1 ≤ m * a.E
  size (i) : pad (g.center i) ≤ m*a.E

namespace Trial

variable {a : Aim} {g : Groups} {b m : ℕ} (t : Trial a g b m) {z : AbsPlace}
include t

lemma mp : (0:ℝ) < m := by exact_mod_cast t.pos

lemma grow_up :
    (growth t.D)⁺ ≤ (m:ℝ) • (a.q + (9*a.E) • Pole.H) := by
  have nn := smul_nonneg t.mp.le (add_nonneg a.nn
    (smul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) a.he.le) H_nonneg))
  refine sup_le ?_ nn
  rintro (z|x)
  · by_cases h : z.IsArch
    · simpa [H_inl,h,mul_add] using (t.arch z h).2
    · exact le_trans (by rw [growth_inl]; exact log_nonpos (z.abs.nonneg _) (t.integral z h)) (nn _)
  · rw [growth_inr]; exact nn _

def x (i : g.Seat) : a.r.F := t.D * g.center i

def y (i j) := 1 + (t.x i + -t.x j)

lemma diff (i j) : (↑(t.x i + -t.x j):Qbar) =
    (t.D:Qbar) * ((g.center i - (g.center j:ℤ) : ℤ) : Qbar) := by
  simp [x]; ring

lemma x_grows (i) : ((m:ℝ) • (a.q + (10*a.E) • Pole.H)).Fits (t.x i) := by
  have hc : log (g.center i) ≤ m*a.E := by
    apply (log_le_self (Nat.cast_nonneg _)).trans
    have h := t.size i
    unfold pad at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) (g.center i)]
  have h := ((fits_posPart_growth _).mono t.grow_up).mul (fits_natCast (g.center i))
  unfold x; push_cast
  refine h.mono ?_
  rw [smul_add,smul_add (m:ℝ) a.q,add_assoc,smul_smul,smul_smul,← add_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_right (by linarith only [hc]) H_nonneg)

lemma y_coe (i j) : (↑(t.y i j) : Qbar) = 1 + ↑(t.x i + -t.x j) := rfl

lemma envelope (n : ℝ) (hn : 0 ≤ n) :
    0 ≤ (m:ℝ) • (a.q + (n*a.E) • Pole.H) :=
  smul_nonneg t.mp.le (add_nonneg a.nn (smul_nonneg (mul_nonneg hn a.he.le) H_nonneg))

lemma y_fit (i j) : ((m:ℝ) • (a.q + (14*a.E) • Pole.H)).Fits (t.y i j) := by
  have hx := (t.x_grows i).add (t.x_grows j).neg
  rw [t.y_coe]
  refine ((Fits.one.mono (add_nonneg (t.envelope _ (by norm_num : (0:ℝ) ≤ 10))
    (smul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) H_nonneg))).add hx).mono ?_
  rw [smul_add,smul_add (m:ℝ) a.q,add_assoc,add_assoc,smul_smul,smul_smul,
    ← add_smul, ← add_smul]
  refine add_le_add le_rfl (smul_le_smul_of_nonneg_right ?_ H_nonneg)
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 2),t.big]

lemma far (hz : z.IsArch) {d : ℤ} (hd : d ≠ 0) :
    exp (m * (a.q (.inl z) + 6*a.E)) ≤ z.abs (1 + (t.D:Qbar) * d) := by
  let w := m * (a.q (.inl z) + 6*a.E)
  have w0 : 0 ≤ w := mul_nonneg t.mp.le (add_nonneg (a.nn _)
    (mul_nonneg (by norm_num) a.he.le))
  have hd0 : exp (w+1) ≤ z.abs t.D := by
    rw [← le_log_iff_exp_le (z.abs.pos_iff.mpr t.ne), ← growth_inl]
    exact le_trans (by unfold w; linarith only [t.big]) (t.arch z hz).1
  change exp w ≤ _
  rw [← add_le_add_iff_right (1:ℝ)]
  calc
    exp w + 1 ≤ exp (w+1) := by
      rw [exp_add]
      linarith only [one_le_exp_iff.mpr w0, mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos w).le]
    _ ≤ z.abs t.D := hd0
    _ ≤ z.abs (1 + (t.D:Qbar) * d + -1) := by
      rw [add_right_comm,add_neg_cancel,zero_add,map_mul,hz.abs_intCast]
      exact le_mul_of_one_le_right (z.abs.nonneg _) (by exact_mod_cast Int.one_le_abs hd)
    _ ≤ _ := by simpa using z.abs.add_le (1 + (t.D:Qbar) * d) (-1)

lemma far_two (z : AbsPlace) : 2 ≤ exp (m * (a.q (.inl z) + 6*a.E)) := by
  apply (add_one_le_exp _).trans'
  have h : 0 ≤ m * a.q (.inl z) := mul_nonneg t.mp.le (a.nn _)
  linarith only [h,t.big]

lemma y_far {i j} (ij : i ≠ j) (hz : z.IsArch) :
    exp (m * (a.q (.inl z) + 6*a.E)) ≤ z.abs (t.y i j) := by
  rw [t.y_coe,t.diff]
  exact t.far hz (sub_ne_zero.mpr (by exact_mod_cast g.distinct.ne ij))

lemma y_pos (i j) (z : AbsPlace) : 0 < z.abs (t.y i j) := by
  rcases eq_or_ne i j with rfl|ij
  · simp [y]
  obtain ⟨z',h⟩ := AbsPlace.surjective_res a.r.F (.infinite a.v)
  have hz' := AbsPlace.isArch_of_res h
  exact z.abs.pos_iff.mpr (z'.abs.pos_iff.mp ((exp_pos _).trans_le (t.y_far ij hz')))

lemma y_diff (hz : ¬ z.IsArch) (i j) :
    z.abs ↑(t.x i + -t.x j) ≤ z.abs t.D := by
  rw [t.diff,map_mul]
  exact mul_le_of_le_one_right (z.abs.nonneg _) (AbsPlace.abs_intCast_le_one hz _)

lemma y_one (hz : ¬ z.IsArch) (hz' : z.abs t.D < 1) (i j) :
    z.abs (t.y i j) = 1 := by
  rw [t.y_coe,(AbsPlace.nonarch hz).add_eq_left_of_lt z.abs.map_neg,map_one]
  rw [map_one]
  exact (t.y_diff hz i j).trans_lt hz'

lemma y_two (hz : z.base = two) (i j) :
    z.abs (t.y i j) = 1 :=
  t.y_one (not_arch hz) ((t.low z hz).trans_lt
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos t.mp a.he)))) i j

lemma node_collision (hz : ¬ z.IsArch) {i j} (hy : z.abs (t.y i j) < 1) :
    z.abs (node (g.center i) t.D - g.center j) = z.abs (t.y i j) := by
  have hd : z.abs t.D = 1 :=
    (t.integral z hz).eq_or_lt.resolve_right (fun h => hy.ne (t.y_one hz h i j))
  rw [← mul_one (z.abs _), ← hd, ← map_mul,t.y_coe,t.diff]
  congr 1
  unfold node
  rw [sub_mul, add_mul,inv_mul_cancel₀ t.ne]
  push_cast
  ring

def tick (i j) := growth (t.y i j)

lemma tick_floor {i j} (ij : i ≠ j) (hz : z.IsArch) :
    m * (a.q (.inl z) + 6*a.E) ≤ t.tick i j (.inl z) := by
  rw [tick,growth_inl]
  exact (le_log_iff_exp_le (t.y_pos i j z)).mpr (t.y_far ij hz)

lemma tick_arch (hz : z.IsArch) (i j) : 0 ≤ t.tick i j (.inl z) := by
  rcases eq_or_ne i j with rfl|ij
  · simp [tick,y]
  exact le_trans (mul_nonneg t.mp.le (add_nonneg (a.nn _)
    (mul_nonneg (by norm_num) a.he.le))) (t.tick_floor ij hz)

lemma tick_finite (hz : ¬ z.IsArch) (i j) : t.tick i j (.inl z) ≤ 0 := by
  have h := (t.y_fit i j).growth_le (t.envelope _ (by norm_num))
  simpa [tick,H_inl,hz,a.vanish hz] using h (.inl z)

lemma tick_two (hz : z.base = two) (i j) : t.tick i j (.inl z) = 0 := by
  rw [tick,growth_inl,t.y_two hz,log_one]

omit t in
lemma endpoint {p : Pole} {F : Level} (hp : p.AtLevel F) (hn : 0 ≤ p) (v : Place F) :
    p.down F v * (Cell.place F v).pole.width ≤ p.width := by
    rw [← width_smul]
    apply width_le_width
    rintro (z|x)
    · rw [Pole.smul_apply,Cell.place_pole_inl]
      split
      · rw [mul_one,← ‹_ = v›, hp.down_res]
      · rw [mul_zero]; exact hn _
    · rw [Pole.smul_apply,Cell.isPin_place _ _ x,mul_zero]; exact hn _

omit t in
lemma valid_loss {F : Level} (x : F) : (growth x)⁻.Valid F :=
  (Pole.Valid.neg ⟨isPin_growth _,growth_atLevel x⟩).sup .zero

lemma depth_limit (i j) (v : Place a.r.F) :
    (t.tick i j)⁻.down a.r.F v / m * (Cell.place a.r.F v).pole.width ≤
      a.q.width + 14*a.E := by
  rw [div_mul_eq_mul_div, div_le_iff₀' t.mp]
  apply (endpoint (valid_loss (t.y i j)).2 (negPart_nonneg _) v).trans
  rw [width_negPart_growth]
  simpa [mul_add] using (t.y_fit i j).hgt_le (t.envelope _ (by norm_num))

lemma h_upper : g.h ≤ (8:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast t.j_ok)
lemma h_slack : 0 < 1 - 3*g.h := by linarith only [t.h_upper]

lemma arch_num {x r : ℝ} (hx : x ≤ a.s)
    (hr : m*(x+6*a.E) ≤ r) :
    -(1-5*g.h)*r+(2-7*g.h) ≤ -(m*x) := by
  have h : 5*g.h*(x+6*a.E) ≤ 2*a.E := by
    have h1 : x+6*a.E ≤ a.cap := add_le_add hx
      (mul_le_mul_of_nonneg_right (by norm_num) a.he.le)
    linarith only [mul_le_mul_of_nonneg_left h1 g.h_bounds.1.le,t.h_small,a.he]
  linarith only [g.h_bounds.1, mul_le_mul_of_nonneg_left h t.mp.le,t.big,
    mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-5*g.h by linarith only [t.h_upper])]

def l (_ : Trial a g b m) := g.J - 4

lemma l_mul : g.h*t.l = (1:ℝ) - 4*g.h := by
  rw [l,Nat.cast_sub ((show 4 ≤ 8 from by decide).trans t.j_ok),mul_sub,Groups.h,
    inv_mul_cancel₀ (by have := t.j_ok; positivity)]
  push_cast; ring

lemma expense {i j} (ij : i ≠ j) (z : AbsPlace) :
    let r := t.tick i j (.inl z)
    g.h * (|r| - t.l*r + (1+2*t.l)*Pole.H (.inl z)) ≤
      (1-3*g.h)*r⁻ - m*a.q (.inl z) := by
  intro r
  rw [mul_add,mul_sub,← mul_assoc _ _ r,t.l_mul]
  rw [H_inl]; split
  · rename_i hz
    have hr : 0 ≤ r := t.tick_arch hz i j
    rw [abs_of_nonneg hr,negPart_eq_zero.mpr hr,mul_zero,zero_sub]
    exact (t.arch_num (a.small z) (r := r) (t.tick_floor ij hz)).trans'
      (by linarith only [t.l_mul])
  · rename_i hz
    have hr : r ≤ 0 := t.tick_finite hz i j
    rw [abs_of_nonpos hr,show r⁻ = -r from max_eq_left (neg_nonneg.mpr hr),a.vanish hz]
    exact le_of_eq (by ring)

end Trial

/-- Preimage and image places of the probe; transfer growth from
the preimage at z to the image z'. -/
def Probe.Cross (r : Probe) (z z' : AbsPlace) : Prop :=
  z'.res r.F = r.image (z.res r.F)

namespace Probe.Cross
variable {r : Probe} {z z' : AbsPlace}

lemma av (h : r.Cross z z') (x : r.F) : z'.abs (r.g⁻¹ x) = z.abs x := by
  rw [← AbsPlace.abs_res,h,image,Place.abs_smul,AlgEquiv.symm_apply_apply,AbsPlace.abs_res]

lemma base (h : r.Cross z z') : z'.base = z.base := by
  rw [← z'.below r.F,h,image,Place.below_smul,z.below]

lemma arch (h : r.Cross z z') : z'.IsArch ↔ z.IsArch := by
  rw [AbsPlace.IsArch,h.base]; rfl

lemma hh (h : r.Cross z z') : Pole.H (.inl z') = Pole.H (.inl z) := by
  simp only [H_inl,AbsPlace.IsArch,h.base]

lemma price {a : Aim} (h : a.r.Cross z z') :
    a.r.price (.infinite a.v) a.s (.inl z') = a.r.ρ*a.q (.inl z) := by
  unfold Cross at h
  simp [Probe.price,Aim.q,Cell.place_pole_inl,h,image]

end Probe.Cross

lemma Probe.pre (r : Probe) (z' : AbsPlace) : ∃ z, r.Cross z z' := by
  obtain ⟨z,hz⟩ := AbsPlace.surjective_res r.F (r.g • z'.res r.F)
  dsimp at hz
  exact ⟨z,by rw [Cross,hz,image,inv_smul_smul]⟩

namespace Trial

variable {a : Aim} {g : Groups} {b m : ℕ} (t : Trial a g b m)
variable {z z' : AbsPlace}

def c (_ : Trial a g b m) := a.r.ρ/m

lemma cp : 0 < t.c := div_pos a.r.ρ_pos t.mp
lemma c_mul : t.c*m = a.r.ρ := div_mul_cancel₀ _ t.mp.ne'

def loss (i j) :=
  (t.c * (1-3*g.h)) • (growth (a.r.g⁻¹ (t.y i j)))⁻

lemma effective (i j) : Effective a.r.F (t.loss i j) :=
  Effective.smul ⟨valid_loss _,negPart_nonneg _⟩ (mul_pos t.cp t.h_slack).le

lemma loss_eval (i j) (h : a.r.Cross z z') :
    t.loss i j (.inl z') = (t.c * (1-3*g.h)) * (t.tick i j (.inl z))⁻ := by
  rw [loss,Pole.smul_apply,negPart_apply,growth_inl,h.av,tick,growth_inl]

def auxiliary (_ : Trial a g b m) := a.r.ρ*g.h*a.E*b
lemma aux_pos : 0 < t.auxiliary :=
  mul_pos (mul_pos (mul_pos a.r.ρ_pos g.h_bounds.1) a.he) (by exact_mod_cast t.b_pos)

def plan : BudgetPlan a.r.F g.Seat where
  d := a.r.price (.infinite a.v) a.s
  e := t.auxiliary • atBase two
  w := t.loss
  d_eff := (Effective.place _ _).smul (mul_pos a.r.ρ_pos a.hs).le
  e_eff := Effective.smul ⟨⟨isPin_atBase _,atLevel_atBase _ _⟩,atBase_nonneg _⟩ t.aux_pos.le
  w_eff := t.effective
  w_sep i j := by
    refine le_antisymm ?_ (le_inf (smul_nonneg t.aux_pos.le (atBase_nonneg _)) (t.effective _ _).nonneg)
    rintro (z'|x)
    · obtain ⟨z,h⟩ := a.r.pre z'
      rw [Pole.inf_apply,t.loss_eval _ _ h,Pole.smul_apply,atBase_inl,h.base]
      split
      · simp [t.tick_two ‹_›]
      · simp
    · simp [isPin_atBase _ x]

lemma aux_loc (hz : 0 < t.plan.e (.inl z')) : z'.base = two := by
  by_contra h
  simp [plan,atBase_inl,h] at hz

lemma crossed_y (i j) (h : a.r.Cross z z') :
    z'.abs ↑(1 + (a.r.g⁻¹ (t.x i) + -(a.r.g⁻¹ (t.x j)))) = z.abs (t.y i j) := by
  rw [← h.av, y, map_add,map_one,map_add,map_neg]

def resources : Resources t.plan (b+1) where
  rate := t.c * g.h
  pos := mul_pos t.cp g.h_bounds.1
  l := t.l
  x i := a.r.g⁻¹ (t.x i)
  far i z' hz := by
    obtain ⟨z,h⟩ := a.r.pre z'
    have hd : -(g.center i:ℤ) ≠ 0 := by unfold Groups.center; omega
    have hf := t.far (h.arch.mp hz) hd
    rw [show 1 + -(a.r.g⁻¹ (t.x i)) = a.r.g⁻¹ (1 + -t.x i) by rw [map_add,map_one,map_neg],h.av]
    exact (t.far_two z).trans (by simpa [x] using hf)
  expense {i j} hij z' := by
    obtain ⟨z,h⟩ := a.r.pre z'
    refine ⟨t.tick i j (.inl z), ?_, ?_, ?_⟩
    · rw [t.crossed_y _ _ h, tick,growth_inl,exp_log (t.y_pos ..)]
    · intro hz
      exact (t.far_two z).trans (exp_le_exp.mpr (t.tick_floor hij (h.arch.mp hz)))
    · simp only [Pole.sub_apply,plan]
      rw [t.loss_eval _ _ h,h.price,h.hh,mul_assoc, ← t.c_mul,mul_assoc,mul_assoc,← mul_sub]
      exact mul_le_mul_of_nonneg_left (t.expense hij z) t.cp.le
  close z' hz := by
    obtain ⟨z,h⟩ := a.r.pre z'
    have hh : z.base = two := h.base ▸ t.aux_loc hz
    refine ⟨not_arch (t.aux_loc hz), m*a.E, mul_pos t.mp a.he, ?_, ?_⟩
    · intro i
      rw [h.av,x]; push_cast
      rw [map_mul]
      exact le_trans (mul_le_of_le_one_right (z.abs.nonneg _)
        (AbsPlace.abs_natCast_le_one (not_arch hh) _)) (t.low z hh)
    · simp [plan,auxiliary,atBase_inl,t.aux_loc hz,← t.c_mul]
      exact le_of_eq (by ring)

lemma tick_down (i j) (z : AbsPlace) :
    (t.tick i j)⁻.down a.r.F (z.res _) = (t.tick i j (.inl z))⁻ :=
  (valid_loss (t.y i j)).2.down_res z

lemma loss_down (i j) (v : Place a.r.F) :
    (t.loss i j).down _ (a.r.image v) =
      (t.c * (1-3*g.h)) * (t.tick i j)⁻.down a.r.F v := by
  obtain ⟨z,rfl⟩ := AbsPlace.surjective_res a.r.F v
  obtain ⟨z',hz'⟩ := AbsPlace.surjective_res a.r.F (a.r.image (z.res _))
  dsimp at hz' ⊢
  rw [← hz',(t.effective i j).valid.2.down_res,t.tick_down]
  exact t.loss_eval _ _ hz'

include t in
lemma tip (i) : (m:ℝ)⁻¹ * pad (g.center i) ≤ a.E :=
  (inv_mul_le_iff₀ t.mp).mpr (t.size i)

lemma pay (i) :
    (m:ℝ)⁻¹ • ((growth t.D)⁺ + pad (g.center i) • Pole.H) ≤
      a.r.drop (.infinite a.v) a.s (16*a.E) := by
  apply (smul_le_smul_of_nonneg_left (add_le_add t.grow_up le_rfl)
    (inv_pos.mpr t.mp).le).trans
  rw [smul_add,inv_smul_smul₀ t.mp.ne',add_assoc,smul_smul,← add_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
    (by linarith only [t.tip i,a.he]) H_nonneg)

lemma collision {w} (hw : a.limit ≤ w) (i j) (v : Place a.r.F)
    (hv : 0 < (t.loss i j).down _ (a.r.image v)) :
    (∃ v', v = Place.finite v') ∧
    ∃ u : ℝ, 0 < u ∧ u * (Cell.place a.r.F v).pole.width + (m:ℝ)⁻¹ * pad (g.center j) < w ∧
      (t.loss i j).down _ (a.r.image v) < a.r.ρ*((g.a-g.h)*u) ∧
      ∀ z : AbsPlace, z.res _ = v →
        z.abs (node (g.center i) t.D - g.center j) ≤ exp (-(u/(m:ℝ)⁻¹)) := by
  rw [t.loss_down] at hv ⊢
  have hp := pos_of_mul_pos_right hv (mul_pos t.cp t.h_slack).le
  have hu := div_pos hp t.mp
  have neg (z : AbsPlace) (hz : z.res _ = v) : t.tick i j (.inl z) < 0 :=
    negPart_pos_iff.mp (by rw [← t.tick_down,hz]; exact hp)
  have fin (z : AbsPlace) (hz : z.res _ = v) : ¬ z.IsArch :=
    fun ha => (neg z hz).not_ge (t.tick_arch ha i j)
  refine ⟨?_, _, hu, ?_, ?_, ?_⟩
  · obtain ⟨z,rfl⟩ := AbsPlace.surjective_res a.r.F v
    exact AbsPlace.finite_of_not_isArch (fin z rfl) _
  · rw [a.limit_eq] at hw
    linarith only [t.depth_limit i j v,t.tip j,hw,a.he]
  · rw [c,mul_assoc,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
      (by unfold Groups.a; linarith only [g.h_bounds.1]) hu) a.r.ρ_pos
  · intro z hz
    have hn := neg z hz
    have hy := hn
    rw [tick,growth_inl, log_neg_iff (t.y_pos i j z)] at hy
    rw [t.node_collision (fin z hz) hy, div_inv_eq_mul,div_mul_cancel₀ _ t.mp.ne', ← hz,t.tick_down,
      negPart_eq_neg.mpr hn.le, neg_neg]
    exact Fits.self _ _

end Trial

lemma valid_smul {p} (hp : Collision.Valid p) {r : ℝ} (hr : 0 < r) : Collision.Valid (r • p) :=
  ⟨hp.1.smul _, (smul_nonneg hr.le hp.2.le).lt_of_ne (smul_ne_zero hr.ne' hp.2.ne').symm⟩


def Aim.d (a : Aim) := (a.r.price (.infinite a.v) a.s).width

def Aim.cost (a : Aim) (w : ℝ) (J b N : ℕ) : ℝ :=
  J * (↑(b+1 : ℕ) / N + (a.r.ρ*w) / (a.r.ρ*(J:ℝ)⁻¹*a.E*b)) * a.d

def Aim.supplement (a : Aim) (g : Groups) (u : ℝ) :=
  2*u*a.d + g.J*(a.r.ρ*u)

namespace Trial

variable {a : Aim} {g : Groups} {b m : ℕ} (t : Trial a g b m)
variable {w : ℝ} (hw : a.limit ≤ w) {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) w)
variable (hf : ∀ i, (m:ℝ)⁻¹ * pad (g.center i) ≤ u^2)

def test : Test a.r a.v a.s (16*a.E) w where
  s_pos := a.hs
  target := by
    have h := valid_smul ⟨isPin_H,H_pos⟩ (mul_pos (by norm_num : (0:ℝ) < 16) a.he)
    exact ⟨a.valid.1.add h.1, add_pos_of_nonneg_of_pos a.nn h.2⟩
  η := (m:ℚ)⁻¹
  pos := by have := t.pos; positivity
  g := g
  u := u
  narrow := hu
  small := by simpa
  p := t.plan
  b := b+1
  res := t.resources
  d := rfl
  e_pos := by simpa [plan] using t.aux_pos
  D := t.D
  D_ne := t.ne
  pay := by simpa using t.pay
  collision := by simpa [plan] using t.collision hw

lemma score : (t.test hw hu hf).score = a.cost w g.J b g.N + a.supplement g u := by
  simp [test, Test.score,Aim.cost,Aim.supplement,Aim.d,plan,auxiliary,Groups.h]

end Trial

lemma cost_small (a : Aim) (w : ℝ) (J : ℕ) (pos : 0 < J) :
    Tendsto (fun b => a.cost w J b ((b+1)^2)) atTop (𝓝 0) := by
  have inv : Tendsto (fun b : ℕ => (↑(b+1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
  have pos' : 0 < a.r.ρ*(J:ℝ)⁻¹*a.E := mul_pos (mul_pos a.r.ρ_pos (by positivity)) a.he
  have k := ((inv.add ((tendsto_natCast_atTop_atTop.const_mul_atTop pos').const_div_atTop
    (a.r.ρ*w))).const_mul (J:ℝ)).mul_const a.d
  rw [add_zero,mul_zero,zero_mul] at k
  refine k.congr (fun b => ?_)
  rw [Aim.cost,Nat.cast_pow,sq, div_mul_eq_div_div (↑(b+1 : ℕ) : ℝ),
    div_self (by positivity),one_div]

lemma small_test (a : Aim) {w ε : ℝ} (hw : a.limit ≤ w) (he : 0 < ε) :
    ∃ t : Test a.r a.v a.s (16*a.E) w, t.score < ε := by
  -- large J gives the slack conditions
  have inv := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hj := (inv.const_mul 4).mul_const a.cap; rw [mul_zero,zero_mul] at hj
  obtain ⟨J,hJ,small⟩ := ((eventually_ge_atTop 8).and (hj.eventually (ge_mem_nhds a.he))).exists
  -- large b dilutes both degree cost and Taylor width
  obtain ⟨b,bJ,hb⟩ := ((eventually_ge_atTop J).and
    ((cost_small a w J (by omega)).eventually (gt_mem_nhds he))).exists
  have b0 : 0 < b := by omega
  let g : Groups := ⟨(b+1)^2,J,bJ.trans (by nlinarith), by omega⟩
  change a.cost w g.J b g.N < ε at hb
  -- small u diminishes the spanning error
  have hu := (((inv.const_mul 2).mul_const a.d).add
    ((inv.const_mul a.r.ρ).const_mul (g.J:ℝ))).const_add (a.cost w g.J b g.N)
  simp only [mul_zero,zero_mul,add_zero] at hu
  obtain ⟨u,hu,cost⟩ : ∃ u ∈ Set.Ioc (0:ℝ) w, a.cost w g.J b g.N + a.supplement g u < ε := by
    obtain ⟨n,p,l,c⟩ := ((eventually_gt_atTop 0).and
      ((inv.eventually (ge_mem_nhds (a.limit_pos.trans_le hw))).and
        (hu.eventually (gt_mem_nhds hb)))).exists
    exact ⟨(n:ℝ)⁻¹,⟨by positivity,l⟩,c⟩
  -- large m enables balancing and width slack
  have ht : ∀ᶠ m in atTop, Nonempty (Trial a g b m) := by
    filter_upwards [eventually_gt_atTop 0,a.balanced,a.grows 1,
      eventually_all.mpr fun i => a.grows (pad (g.center i))] with m mp hoff big size
    obtain ⟨off⟩ := hoff
    exact ⟨off,b0,small,hJ,mp,big,size⟩
  have hf : ∀ᶠ m : ℕ in atTop, ∀ i, (m:ℝ)⁻¹ * pad (g.center i) ≤ u^2 := by
    refine eventually_all.mpr fun i => ?_
    have h := inv.mul_const (pad (g.center i))
    rw [zero_mul] at h
    exact h.eventually (ge_mem_nhds (pow_pos hu.1 _))
  obtain ⟨m,⟨t⟩,hf⟩ := (ht.and hf).exists
  exact ⟨t.test hw hu hf, by rw [t.score]; exact cost⟩

public theorem detect {A : H.Arith} [H.Shifts A] [H.Good A] (T : Tape A) [T.Good]
    (L : ∀ η, 0 < η → Lens T η) (M : World A) : T.Detection := by
  apply of_arch
  intro r v s δ hs hd
  let a : Aim := ⟨r,v,s,δ/16,hs,by positivity⟩
  rw [show δ = 16*a.E from (show δ = 16*(δ/16) from by ring)]
  intro w hw
  apply tendsto_order.2
  constructor
  · intro c hc
    exact .of_forall (fun _ => hc.trans_le (r.leak_nonneg ..))
  · intro c hc
    obtain ⟨t,ht⟩ := small_test a hw.le hc
    exact t.bound (L _ t.pos) (M.data _) _ ht

end BSD.P2.Detection

end OAI.NumberTheory.BirchSwinnertonDyer
