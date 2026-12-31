module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Nonlinear correction

API for the C iteration (see V.C and Zb; for the independent
residual argument and regularity restoration, see also Ma2).

Here we work with the joint system (`Render.System`); this module
does not do the Bianchi step or return actual solutions to the
unreduced equation.

* `Render.Picard.API.reply` gives a correction function `B` on
  (data `d`, residual `w`). The *same* correction works simultaneously
  at different levels.
* `Ticket`: absolute nonstandard hypotheses. Roughly: `d` near
  compact setup on every window, `w` tiny, both sufficiently regular.
* `Result`: regularity, smallness, symmetry and smooth dependence.
* `Reply` also says the correction solves the nonlinear system.

With identity postprocessing this directly solves `incOp d b + w = 0`
for `b`. We allow more general postprocessing `L` for seeking
symmetry (CSS). In this case the remainder and the parameter of
the modified principal part are evaluated at `L b`, but we still
insert `b` itself into the linear slot of that operator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut

/-- Loss for smoothness of the correction. -/
def cost (D : ℕ) : ℕ := loss D / 100

abbrev deck : ℕ := 20 + baseLevel
abbrev stateH (c : Mode) (k s : ℕ) := ctrlH c (30 + k) s

/-- Gauge on input at solve level `s`. -/
def domG (c : Mode) (s : ℕ) := (dataC c (3000 + s)).prod (forceH c s)

structure Post (c : Mode) (k : ℕ) (L : Ctrl →ₗ[ℝ] Ctrl) : Prop where
  op {s : ℕ} : baseLevel ≤ s → s ≤ k →
    ((stateH c k s).op (stateH c k s)).mem L
  shift (i : ℤ) {x : Ctrl} : (stateH c k baseLevel).mem x →
    L (scroll i x) = scroll i (L x)

/-- `k` is the ceiling in the setup, `D` the smoothness request, `s`
the solve level. In gas mode there is just one solve level. -/
structure Level (c : Mode) (k D s : ℕ) : Prop where
  low : baseLevel + cost D ≤ s
  high : s ≤ k
  gas : c.gas = true → s = k

/-- Hypotheses on data and residual, for solving at level `s`.
The tiny bound on `w` in vacuum is at a fixed low order only. -/
structure Ticket (c : Mode) (p k D : ℕ) (K : Set Data) (s : ℕ)
    (d : Hy Data) (w : Hy Force) : Prop where
  level : Level c k D s
  near : NearData c p k K d
  mem_data : Ev ((dataC c (3000 + s)).mem d)
  mem_force : Ev ((forceH c s).mem w)
  tiny : w ≺₀g[forceH c deck] 1
  tiny_gas : c.gas = true → w ≺₀g[forceH c s] 1

/-- Properties of a good correction (apart from the equation). -/
structure Result (c : Mode) (p k D s : ℕ) (B : Data × Force → Ctrl)
    (d : Hy Data) (w : Hy Force) : Prop where
  mem : Ev ((stateH c k s).mem (B (d, w)))
  tiny : B (d, w) ≺₀g[stateH c k deck] 1
  top : d ≲g[dataC c (3000 + s)] 1 → w ≺₀g[forceH c s] 1 →
    B (d, w) ≺₀g[stateH c k s] 1
  zero : Ev (w = 0 → B (d, w) = 0)
  shift : Ev (∀ i : ℤ, B (scroll (i * p) d, scroll (i * p) w) = scroll (i * p) (B (d, w)))
  smooth : Ev ((domG c s).SmoothNear (stateH c k (s - cost D)) D B (d, w))

/-- Nonlinear correction function, simultaneous at all solve levels. -/
def Reply (c : Mode) (p k D : ℕ) (K : Set Data) (L : Ctrl →ₗ[ℝ] Ctrl)
    (B : Data × Force → Ctrl) : Prop :=
  ∀ ⦃s : ℕ⦄ ⦃d : Hy Data⦄ ⦃w : Hy Force⦄, Ticket c p k D K s d w →
  Result c p k D s B d w ∧
  Ev (modOp d (L (B (d, w))).1.1 (B (d, w)) + remainder d (L (B (d, w))) + w = 0)

class API : Prop where
  reply {c : Mode} {p k D : ℕ} {K : Set Data} {L : Ctrl →ₗ[ℝ] Ctrl}
    (setup : Setup c p k K) (hd : 1 ≤ D) (post : Post c k L) :
    ∃ B, Reply c p k D K L B

/-! ## Arithmetic and wrappers -/

theorem cost_eq (D : ℕ) : cost D = 10000 * (D+1)^2 := by
  rw [cost, loss_eq]
  omega

theorem min_cost (D : ℕ) : 10000 ≤ cost D := by
  rw [cost]
  have := min_loss D
  omega

variable {c : Mode} {p k D s : ℕ} {K : Set Data} {L : Ctrl →ₗ[ℝ] Ctrl}
variable {B : Data × Force → Ctrl} {d : Hy Data} {w : Hy Force}

namespace Level

theorem base_out (h : Level c k D s) : baseLevel ≤ s - cost D := by
  have := h.low
  omega

theorem base (h : Level c k D s) : baseLevel ≤ s :=
  h.base_out.trans (Nat.sub_le ..)

theorem deck_le (h : Level c k D s) : deck ≤ s := by
  have := min_cost D
  have := h.low
  unfold deck
  omega

theorem reg (h : Level c k D s) : baseReg c k ≤ 3000 + s := by
  unfold baseReg
  split
  · rename_i hg; rw [h.gas hg]
  · exact Nat.add_le_add_left h.base _

end Level

theorem base_deck : baseLevel ≤ deck := Nat.le_add_left ..

theorem base_four (hs : baseLevel ≤ s) : (4 : ℝ) ≤ s := by
  rw [baseLevel_eq] at hs
  exact_mod_cast Nat.le_trans (by decide : 4 ≤ 1000000000) hs

theorem base_five (hs : baseLevel ≤ s) : (5 : ℝ) ≤ s := by
  rw [baseLevel_eq] at hs
  exact_mod_cast Nat.le_trans (by decide : 5 ≤ 1000000000) hs

theorem Post.id : Post c k .id where
  op _ _ := ⟨1, zero_le_one, fun _ r h => (one_mul r).symm ▸ h⟩
  shift _ _ _ := rfl

theorem Reply.id_eq (h : Reply c p k D K .id B) (t : Ticket c p k D K s d w) :
    Ev (incOp d (B (d, w)) + w = 0) :=
  (h t).2.mono fun he => by rw [incOp_split]; exact he

theorem Ticket.data_bound_gas (t : Ticket c p k D K s d w) (hg : c.gas = true) :
    d ≲g[dataC c (3000 + s)] 1 := by
  rw [t.level.gas hg, ← show baseReg c k = 3000 + k from ite_eq_left hg]
  exact t.near.bound

theorem Result.top_gas (h : Result c p k D s B d w) (t : Ticket c p k D K s d w)
    (hg : c.gas = true) : B (d, w) ≺₀g[stateH c k s] 1 :=
  h.top (t.data_bound_gas hg) (t.tiny_gas hg)

theorem Result.loops (h : Result c p k D s B d w) :
    Ev (Loops p d → Loops p w → Loops p (B (d, w))) :=
  h.shift.mono fun e hd hw => by simpa only [Loops, one_mul, hd.eq, hw.eq] using (e 1).symm

section
open scoped FilterAll

variable [SpaceHAPI]

theorem domG_valid (hs : baseLevel ≤ s) : (domG c s).Valid :=
  dataC_solid.valid.prod (forceH_solid (base_five hs)).valid

theorem Ticket.mem (t : Ticket c p k D K s d w) : Ev ((domG c s).mem (d, w)) :=
  filter_all _ =>
    (mem_prod dataC_solid.valid (forceH_solid (base_five t.level.base)).valid).mpr
      ⟨¡(t.mem_data), ¡(t.mem_force)⟩

theorem Ticket.perturb (t : Ticket c p k D K s d w) {y : Hy (Data × Force)}
    (hy : y - (d, w) ≺₀g[domG c s] 1) :
    Ticket c p k D K s y.1 y.2 := by
  have hv : (dataC c (3000 + s)).Valid := dataC_solid.valid
  have hw : (forceH c s).Valid := (forceH_solid (base_five t.level.base)).valid
  have hh : y.1 - d ≺₀g[dataC c (3000 + s)] 1 ∧ y.2 - w ≺₀g[forceH c s] 1 :=
    (hv.evValid.prod_iff hw.evValid).mp hy
  obtain ⟨h1, h2⟩ := hh
  refine ⟨t.level, t.near.perturb dataC_solid ((dataC_drop t.level.reg).gbound h1),
    filter_all _ => sub_add_cancel y.1 d ▸ hv.add_mem ¡(h1.mem) ¡(t.mem_data),
    filter_all _ => sub_add_cancel y.2 w ▸ hw.add_mem ¡(h2.mem) ¡(t.mem_force), ?_, fun hg => ?_⟩
  · have gate := forceH_gate (c := c) (base_five base_deck) (Nat.cast_le.mpr t.level.deck_le)
    simpa only [sub_add_cancel] using gate.tgt.evValid.add (gate.drop.gbound h2) t.tiny
  · simpa only [sub_add_cancel] using hw.evValid.add h2 (t.tiny_gas hg)

theorem Post.gbound (h : Post c k L) (hs : baseLevel ≤ s) (hk : s ≤ k)
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R Budget.base]
    {x : Hy Ctrl} {r : Hy ℝ} (hx : GBound R (stateH c k s) x r) :
    GBound R (stateH c k s) (L x) r := by
  have hp : (stateH c k s).Valid := (ctrlH_solid (base_four hs)).valid
  simpa only [one_mul] using ((hp.op hp).bound_const (h.op hs hk)).apply_right hx

theorem Result.post (h : Result c p k D s B d w) (l : Level c k D s) (hp : Post c k L) :
    Result c p k D s (L ∘ B) d w where
  mem := by
    obtain ⟨_, hL⟩ := hp.op l.base l.high
    exact h.mem.mono fun hm => ⟨_, hL.2 hm.choose_spec⟩
  tiny := hp.gbound base_deck (l.deck_le.trans l.high) h.tiny
  top hd hw := hp.gbound l.base l.high (h.top hd hw)
  zero := h.zero.mono fun e hw => by rw [Function.comp_apply, e hw, map_zero]
  shift := by
    filter_upwards [h.shift, h.mem] with j e hm i
    rw [Function.comp_apply, e i]
    exact hp.shift _ ((ctrlH_gate (base_four le_rfl) (Nat.cast_le.mpr l.base)).drop.mem hm)
  smooth := h.smooth.mono fun hs =>
    hs.map hs.tgt L (hp.op l.base_out ((Nat.sub_le ..).trans l.high))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Picard
