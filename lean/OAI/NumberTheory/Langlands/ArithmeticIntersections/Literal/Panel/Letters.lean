module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Panel.Echo

/-!
# Columns for the evaluation matrix, and rows for the pole matrix

Use letters for the fixed outer Laurent disk, the fixed holes, or
the fixed terminal disks. The column functions (row functions for poles)
are evaluated by taking a jet at the moving point.

* Evaluation letter at a disk with coordinate D=(z-a)/d:
  column (i,j) means D^i u^j (outer) or D^(-i) u^j (hole).
* Pole letter at terminal center t:
  row (i,j) means Taylor coefficient i at t (j ignored) of the Cauchy kernel.
  Thus taking jets gives the matrix whose inputs are indexed
  by coefficients in the fixed-coordinate moving jet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Study Polynomial

namespace Panel

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {P : Panel p}

variable {G : Set (Pt P)} {M N : ℝ} {E : Subfield (Cp p)}
  {f g : Pt P → Cp p}

lemma Control.const {c : K} (hc : c ∈ E) (hb : ‖c‖ ≤ M) :
    Control G M E (fun _ => c) :=
  ⟨fun _ _ => hb,fun _ _ _ => hc,fun _ _ _ => Arena.const ..⟩

lemma Control.mul (hf : Control G M E f) (hg : Control G N E g) :
    Control G (M*N) E (fun x => f x * g x) :=
  ⟨fun _ hx => Ultra.mul (hf.bound hx) (hg.bound hx),
    fun _ hx he => E.mul_mem (hf.over hx he) (hg.over hx he),
    fun ha hr hx => Arena.mul _ (hf.reg ha hr hx) (hg.reg ha hr hx)⟩

lemma Control.pow (hf : Control G 1 E f) (i : ℕ) : Control G 1 E (fun x => f x ^ i) :=
  ⟨fun _ hx => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hf.bound hx),
    fun _ hx he => E.pow_mem (hf.over hx he) i,
    fun ha hr hx => Arena.pow _ (hf.reg ha hr hx) i⟩

lemma control_u : Control G 1 E (fun x => x.u) :=
  ⟨fun x _ => x.norm_u,fun _ _ he => he.2,fun _ hr _ => hr.2⟩

structure Gauge (p : ℕ) [Fact p.Prime] where
  a : Cp p
  d : Cp p
  a_alg : a ∈ algField p
  d_alg : d ∈ algField p
  pos : 0 < ‖d‖

inductive Letter (P : Panel p)
  | outer (g : Gauge p)
  | hole (g : Gauge p)
  | pole (t : Pt P) (ht : Good t) (r : ℝ) (hr : 0 < r)

namespace Letter

def radius : Letter P → ℝ
  | outer g | hole g => ‖g.d‖
  | pole _ _ r _ => r

def region : Letter P → Set (Pt P)
  | outer g => {x | dist x.z g.a ≤ ‖g.d‖}
  | hole g => {x | ‖g.d‖ ≤ dist x.z g.a}
  | pole t _ r _ => {x | r ≤ dist x t}

def entry (l : Letter P) (b : Pin p) (i j : ℕ) (x : Pt P) : K :=
  match l with
  | outer g => ((x.z-g.a)/g.d)^i * x.u^j
  | hole g => (g.d/(x.z-g.a))^i * x.u^j
  | pole t _ _ _ => b.coef t (cauchy x) i

variable {b : Pin p}

lemma pos : (l : Letter P) → 0 < l.radius
  | outer g | hole g => g.pos
  | pole _ _ _ hr => hr

lemma guard (l : Letter P) (hb : ‖b.a‖ < l.radius) : Guard b l.region := by
  intro x hx y hy
  cases l with
  | outer g => exact Ultra.trans (((dist_z ..).trans hy).trans hb.le) hx
  | hole g =>
    change ‖g.d‖ ≤ dist x.z g.a at hx
    exact (le_max_iff.mp (hx.trans (dist_triangle_max _ y.z _))).resolve_left
      ((dist_comm ..).trans_lt (((dist_z ..).trans hy).trans_lt hb)).not_ge
  | pole t _ r _ =>
    change r ≤ dist x t at hx
    exact (le_max_iff.mp (hx.trans (dist_triangle_max _ y _))).resolve_left
      ((dist_comm ..).trans_lt (hy.trans_lt hb)).not_ge

lemma control (l : Letter P) (hb : ‖b.a‖ < l.radius) :
    ∀ᶠ E in stages p, ∀ i j,
      Control l.region (2*b.R * b.R^i) E (l.entry b i j) := by
  have easy (i j : ℕ) (E) (G : Set (Pt P)) (f) (hf : Control G 1 E f) :
      Control G (2*b.R * b.R^i) E (fun x => f x^i * x.u^j) :=
    ((hf.pow i).mul (control_u.pow j)).mono (Set.Subset.refl _)
      (mul_le_mul (by linarith [b.R_ge]) (one_le_pow₀ b.R_ge) zero_le_one (by linarith [b.R_ge]))
  cases l with
  | outer g =>
    filter_upwards [stages_mem g.a_alg,stages_mem g.d_alg] with E ha hd i j
    refine easy _ _ E _ (fun x => (x.z-g.a)/g.d) ⟨fun _ hx => ?_,
      fun _ _ he => E.div_mem (E.sub_mem he.1 ha) hd,
      fun _ hr _ => Arena.div _ (Arena.sub _ hr.1 (Arena.const ..)) (Arena.const ..) g.pos (fun _ => le_rfl)⟩
    rw [norm_div,div_le_one g.pos, ← dist_eq_norm]
    exact hx
  | hole g =>
    filter_upwards [stages_mem g.a_alg,stages_mem g.d_alg] with E ha hd i j
    refine easy _ _ E _ (fun x => g.d/(x.z-g.a)) ⟨fun x hx => ?_,
      fun _ _ he => E.div_mem hd (E.sub_mem he.1 ha),
      fun _ hr hx => Arena.div _ (Arena.const ..) (Arena.sub _ hr.1 (Arena.const ..)) g.pos
        (fun s => by rw [← dist_eq_norm]; exact hx s)⟩
    change ‖g.d‖ ≤ dist x.z g.a at hx
    rw [norm_div, ← dist_eq_norm, div_le_one (g.pos.trans_le hx)]
    exact hx
  | pole t ht r hr =>
    filter_upwards [b.fieldOK P,stages_over ht] with E hE he i j
    have h := pair_cauchy hE.toBaseField (show ‖b.a‖ < r from hb)
    refine ⟨fun x hx => ((h.small hx).coef i).trans (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg b.R_pos.le i)),fun x hx hxe => Pin.coef_mem hE he (h.small hx).reg
        (fun y hy => h.over (h.stable x hx hy) hxe) _,?_⟩
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ b.pos hb.le) (by norm_num)
    · intro Ω A x ha hx hd
      exact Pin.reg_coef (fun s => h.small (hd s))
        (fun _ => h.reg ha hx (reg_const ..) (fun s => h.stable _ (hd s) (b.ball_mem ..))) i

/-- Taking the terminal coefficient first or last gives the same answer. -/
lemma pole_jet (t : Pt P) (ht : Good t) (r : ℝ) (hr : 0 < r) (hb : ‖b.a‖ < r)
    (i j : ℕ) (x : Pt P) (hd : r ≤ dist x t) (c : K) (n k : ℕ) :
    b.jet x c n ((pole t ht r hr).entry b i j) k =
      b.coef t (fun w => b.jet x c n (fun y => cauchy y w) k) i := by
  obtain ⟨_,he⟩ := (baseField P).exists
  exact (((pair_cauchy he hb).bi hd).swap.coef_jet c i n k).symm

end Letter

lemma pin_for_letters {ι : Type*} [Finite ι] (l : ι → Letter P) :
    ∃ b : Pin p, ∀ i, ‖b.a‖ < (l i).radius := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r < (l i).radius :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (l i).pos)
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and h).exists
  obtain ⟨b,hb⟩ := pin_small p hr
  exact ⟨b,fun i => hb.trans (h i)⟩

end Panel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
