module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Restore
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Render


open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.PacketExpression
open LocalizedVorticity LocalizedVorticity.SDK Book Set
open scoped FastVector

/-!
## Scheduling shared expressions on the temporary shelf

The schedule is independent of all run data. `Reach` is a plan of
shelf instructions with inductive assertions for what they should
do to payload data, given gears. In particular this is for shadow
purposes; the interpreter doesn't read the (potentially huge)
payload data when generating actual emissions or computing the
gauge and Vox. Each task is evaluated *once*. The gauge update and
non-interference then yield a single Vox even for re-used
subexpressions. Final copies into the chosen outlet slots don't
change the Vox, just the gauge.

Here we produce a `Reach` from a program and its placement
certificates, at cost within the lane budget.
-/

namespace Render
open Expr

variable {Γ : Ctx} {F : Fam} {C : Type} {loc : C → Place}

/-- Assertion on interpreter state, signal inputs and current payloads. -/
abbrev Mark (Γ : Ctx) (C : Type) := State Γ C → Value Γ.s → (C → ℂ) → Prop

/-- One valid instruction. It can do the job with light read just from
state; it transforms a precondition `P` into a postcondition `Q`. -/
structure Move (loc : C → Place) (P Q : Mark Γ C) (r : Note Γ C) : Prop where
  valid : r.step.Valid loc
  proper : r.Proper
  lit {x s p} : P x s p → EqOn p (r.light x) r.step.lit
  act {x s p} : P x s p → ∀ G, (∀ c, (r.update x G).gauge c ≠ 0) →
    Q (r.update x G) s (r.step.eval G (r.light x) p)

/-- Reach the goal assertion from P in n steps. -/
inductive Reach (loc : C → Place) (goal : Mark Γ C) : Mark Γ C → ℕ → Prop
  | done {P} : P ≤ goal → Reach loc goal P 0
  | cons {P Q n r} : Render.Move loc P Q r → Reach loc goal Q n → Reach loc goal P (n + 1)

theorem Reach.imp {goal P Q : Mark Γ C} {n} (h : P ≤ Q)
    (hr : Render.Reach loc goal Q n) : Render.Reach loc goal P n := by
  cases hr with
  | done hd => exact .done (h.trans hd)
  | cons m hr =>
    exact .cons ⟨m.valid, m.proper,
      fun hp => m.lit (h _ _ _ hp), fun hp => m.act (h _ _ _ hp)⟩ hr

variable {A : Alf}

/-- Location b holds this expression up to the gauge. -/
def Holds (u : Expr Γ A) (b : A → C) : Mark Γ C :=
  fun x s p => ∀ j, p (b j) = x.gauge (b j) * u.eval x.vox s j

section Tasks

/-- Every live expression stored in gauge semantics. -/
def LiveMark (atKey : Directory Γ C) (m : Finset (Key Γ)) : Mark Γ C :=
  fun x s p => ∀ {B} (v : Expr Γ B), Live m v → Holds v (atKey v) x s p

variable {atKey : Directory Γ C} {m all : Finset (Key Γ)}

open Classical in
/-- Evaluate one new node, given the Book op and correctness (the
one-node certificate from Render, assuming live values are still
correct in the patched Vox). -/
theorem add {u : Expr Γ A} (hs : Stored (insert u.key m) atKey loc)
    (closed : ∀ e ∈ m, Ready m e.2)
    (task : u.task) (fresh : u.key ∉ m)
    (t : Step C) (badge : Bulletin Γ)
    (hv : t.Valid loc) (hd : t.dst = range (atKey u))
    (hlit : ∀ c ∈ t.lit, ∃ k, badge = some k ∧ c ∈ range (atKey (bit k)))
    (cert : let r : Note Γ C := ⟨atKey, t, badge, some u.key, fun _ => none⟩
            ∀ x G s p, (∀ c, (r.update x G).gauge c ≠ 0) → r.Hit u →
              (∀ {B} (v : Expr Γ B), Live m v → r.In x G s p v) → r.Out x G s p u) :
    ∃ r, Render.Move loc (LiveMark atKey m) (LiveMark atKey (insert u.key m)) r := by
  let r : Note Γ C := ⟨atKey, t, badge, some u.key, fun _ => none⟩
  have hl := live_of_mem (Finset.mem_insert_self u.key m)
  have prop : r.Proper := fun k => hs.inj (live_bit k)
  refine ⟨r, hv, prop, ?_, ?_⟩
  · intro x s p hx c hc
    obtain ⟨k, hk, j, rfl⟩ := hlit c hc
    have hh : p (r.addr (bit k) j) = _ := hx _ (live_bit k) j
    rw [r.light_on prop hk]
    rwa [eval] at hh
  · intro x s p hx G hne
    -- Previously live expressions immune to this patch.
    have ready {B} (v : Expr Γ B) (hvm : Live m v) : r.In x G s p v := by
      intro j
      rw [r.immune x G s closed _ v hvm]
      · exact hx v hvm j
      · intro k hk he
        have : u.key = k := Option.some.inj he
        exact fresh (this.symm ▸ hk)
    intro B v hvm
    by_cases he : u.key = v.key
    · cases he
      exact cert x G s p hne ⟨rfl, hs.inj hl⟩ ready
    -- Previously live: update by idle gain, still correct.
    have hv : Live m v := fun ht =>
      (Finset.mem_insert.mp (hvm ht)).resolve_left (Ne.symm he)
    intro j
    have idle : atKey v j ∉ r.step.dst := by
      change _ ∉ t.dst
      rw [hd]
      rintro ⟨i, hij⟩
      exact hs.fresh hl (hv.mono (Finset.subset_insert ..)) task he i j hij
    rw [Step.eval_idle idle, r.gauge_idle rfl, mul_assoc]
    exact congrArg (_ * ·) (ready v hv j)

open Classical in
theorem add_move {u : Expr Γ A} (hs : Stored (insert u.key m) atKey loc)
    (closed : ∀ e ∈ m, Ready m e.2)
    (task : u.task) (fresh : u.key ∉ m) (hvu : u.Valid) (hv : Ready m u) :
    ∃ r, Render.Move loc (LiveMark atKey m) (LiveMark atKey (insert u.key m)) r := by
  have rect {B} {v : Expr Γ B} (hv : Live m v) := hs.rect (hv.mono (Finset.subset_insert ..))
  have dest := hs.rect (live_of_mem (Finset.mem_insert_self ..))
  cases u with
  | bit | src => exact task.elim
  | mix a b v w =>
    obtain ⟨hv, hw⟩ := hv
    apply Render.add hs closed task fresh (.mix a b (atKey v) (atKey w) _) none
      ⟨hvu.1, hvu.2, rect hv, rect hw, dest⟩ rfl (fun _ h => h.elim)
    intro r x G s p hne hit ready
    exact r.out_mix hne hit rfl (ready v hv) (ready w hw)
  | broad f v =>
    apply Render.add hs closed task fresh (.broad f (atKey v) _) none
      ⟨hvu, rect hv, dest⟩ rfl (fun _ h => h.elim)
    intro r x G s p hne hit ready
    exact r.out_broad hne hit rfl (ready v hv)
  | mean v =>
    apply Render.add hs closed task fresh (.mean Prod.fst (atKey v) _) none
      ⟨Proj.fst, rect hv, dest⟩ rfl (fun _ h => h.elim)
    intro r x G s p hne hit ready
    exact r.out_mean hne hit rfl (ready v hv)
  | mul k v =>
    apply Render.add hs closed task fresh (.mul (atKey (bit k)) (atKey v) _) (some k)
      ⟨rect (live_bit k), rect hv, dest⟩ rfl (fun _ h => ⟨k, rfl, h⟩)
    intro r x G s p hne hit ready
    exact r.out_mul hne hit rfl rfl (ready v hv)

/-- It suffices to reach the goal from a Ready set of evaluated tasks.
Work backwards, removing a maximal task. -/
theorem run_tasks {goal : Mark Γ C} {k} (hs : Stored all atKey loc)
    (ha : ∀ e ∈ all, Ready all e.2)
    (hvalid : ∀ e ∈ all, e.2.task ∧ e.2.Valid)
    (hfinal : Render.Reach loc goal (LiveMark atKey all) k) :
    Render.Reach loc goal (LiveMark atKey ∅) (k + all.card) := by
  classical
  induction all using Finset.induction_on_max_value (fun e : Key Γ => sizeOf e.2)
      generalizing k with
  | empty => exact hfinal
  | insert i m fresh hmax ih =>
    have ready e (he : e ∈ insert i m) : Ready m e.2 := by
      apply (ha e he).max
      intro v hv hlt
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exfalso
        apply hlt.not_ge
        rcases Finset.mem_insert.mp he with rfl | he
        · exact le_rfl
        · exact hmax _ he
      exact hv
    have sub := Finset.subset_insert i m
    have closed := fun e he => ready e (sub he)
    have hi := Finset.mem_insert_self i m
    obtain ⟨r, hr⟩ := add_move hs closed (hvalid i hi).1 fresh (hvalid i hi).2 (ready i hi)
    rw [Finset.card_insert_of_notMem fresh, add_comm _ 1, ← add_assoc]
    exact ih ⟨fun h => hs.rect (h.mono sub),
      fun hx hy => hs.fresh (hx.mono sub) (hy.mono sub)⟩
      closed (fun e he => hvalid e (sub he)) (.cons hr hfinal)

end Tasks

section Copies

/-- Wrapped outputs at the outlets. -/
def Goal (P : Prog Γ F) (out : F.Slot → C) : Mark Γ C :=
  fun x s p => ∀ i, Holds (P i).wrap (fun j => out ⟨i, j⟩) x s p

/-- All wrapped outputs stored at their task cells;
those not in `m` also at their outlet cells. -/
def Pending (P : Prog Γ F) (atKey : Directory Γ C)
    (out : F.Slot → C) (m : Finset F.I) : Mark Γ C :=
  fun x s p =>
    (∀ i, Holds (P i).wrap (atKey (P i).wrap) x s p) ∧
    (∀ i ∉ m, Holds (P i).wrap (fun j => out ⟨i, j⟩) x s p)

variable {P : Prog Γ F} {atKey : Directory Γ C} {out : F.Slot → C}

/-- After all tasks: copy outputs to their outlet cells. -/
theorem copy_out (hs : Stored (tasks P) atKey loc) (hi : Function.Injective out)
    (hrect : ∀ i, Rect (fun j => loc (out ⟨i, j⟩)))
    (hd : ∀ k j q, out q ≠ atKey (P k).wrap j) :
    Render.Reach loc (Goal P out) (LiveMark atKey (tasks P)) (Fintype.card F.I) := by
  classical
  have hlive i := live_of_mem (wrap_task P i)
  suffices ∀ m, Render.Reach loc (Goal P out) (Pending P atKey out m) m.card from
    (this Finset.univ).imp fun _ _ _ h =>
      ⟨fun i => h _ (hlive i), fun i hi => (hi (Finset.mem_univ _)).elim⟩
  intro m
  induction m using Finset.induction_on with
  | empty => exact .done (fun _ _ _ h i => h.2 i (by simp))
  | @insert i m him ih =>
    rw [Finset.card_insert_of_notMem him]
    let dst := fun j => out ⟨i, j⟩
    let src := atKey (P i).wrap
    have inj : Function.Injective dst := Function.Injective.of_comp (hrect i).injective
    let r : Note Γ C := {
      addr := atKey
      step := .broad id src dst
      badge := none
      target := none
      route := Function.extend dst (fun j => some (src j)) (fun _ => none)
    }
    refine .cons (r := r)
      ⟨⟨Proj.id, hs.rect (hlive i), hrect i⟩, (fun k => hs.inj (live_bit k)),
       fun _ _ h => h.elim, ?_⟩ ih
    intro x s p hp G _
    have immune := r.vox_copy x G rfl
    -- Preserve storage outside this outlet.
    have keep {B} {v : Expr Γ B} {b : B → C}
        (hh : Holds v b x s p) (ho : ∀ j j', dst j' ≠ b j) :
        Holds v b (r.update x G) s (r.step.eval G (r.light x) p) := by
      intro j
      have hs : b j ∉ r.step.dst := fun ⟨_, he⟩ => ho _ _ he
      have hr : r.route (b j) = none :=
        Function.extend_apply' (fun j => some (src j)) (fun _ => none) _ hs
      rw [Step.eval_idle hs, r.gauge_idle hr, immune, hh, mul_assoc]
    refine ⟨fun k => keep (hp.1 k) (fun j _ => hd k j _), ?_⟩
    intro k hk
    rcases eq_or_ne i k with rfl | hne
    · intro j
      have hr : r.route (dst j) = some (src j) :=
        inj.extend_apply (fun j => some (src j)) (fun _ => none) j
      change _ = (r.update x G).gauge (dst j) * _
      rw [immune, r.gauge_routed hr]
      have he : r.step.eval G (r.light x) p (dst j) = G.arm false (dst j) * p (src j) :=
        Gears.write_at inj _ _ _ _
      rw [mul_assoc]
      exact he.trans (congrArg (_ * ·) (hp.1 i j))
    · refine keep (hp.2 k ?_) ?_
      · simpa [Ne.symm hne]
      · exact fun _ _ he => hne (congrArg Sigma.fst (hi he))

end Copies

/-! ### Scheduling -/

variable {X Y : Type}

/-- Initial state with payloads at the inlets. -/
def Entry (tin : Γ.family.Slot ≃ X) (atIn : X → C) : Mark Γ C :=
  fun x s p => ∃ b, x = start C b ∧ Γ.ports tin b s = p ∘ atIn

variable {w n : ℕ} {P : Prog Γ F} {tin : Γ.family.Slot ≃ X} {tout : F.Slot ≃ Y}

theorem fill_leaf {atIn : X → Rack w n}
    {atKey : Directory Γ (Rack w n)}
    (hk : Allocated (tasks P) (Subtype.val ∘ atIn ∘ tin) atKey) :
    Entry tin atIn ≤ LiveMark atKey ∅ := by
  rintro x s p ⟨b, rfl, h⟩
  obtain ⟨hb, hs⟩ := Ctx.ports_eq_iff.mp h
  intro A u hu j
  cases u with
  | bit k =>
    have he : atKey (bit k) j = atIn (Γ.key tin k j) := Subtype.ext (hk.bit k j)
    rw [he, eval]
    exact (hb k j).symm.trans (one_mul _).symm
  | src k =>
    have he : atKey (src k) j = atIn (Γ.wire tin k j) := Subtype.ext (hk.src k j)
    rw [he, eval]
    exact (hs k j).symm.trans (one_mul _).symm
  | _ => simpa using hu trivial

variable {c : LocalizedVorticity.Caps} {E : ℝ}
  {seat : Set R3} {z : R3} {inlet : X → R3} {outlet : Y → R3}

/-- Produce an admitted shelf and a short schedule on it. -/
theorem schedule (hb : Bench c E seat z w n)
    (hi : Placed c E z w n ⟨_, tin⟩ inlet)
    (ho : Placed c E z w n ⟨_, tout⟩ outlet)
    (hp : Priced w n P) :
    ∃ (C : Type) (loc : C → Place) (pos : C → R3), ∃ atIn atOut k,
      Stock c E seat pos n loc ∧
      inlet = pos ∘ atIn ∧ outlet = pos ∘ atOut ∧
      Function.Injective atIn ∧ Function.Injective atOut ∧
      Regions n (range (loc ∘ atOut)) ∧
      k ≤ n ∧
      Render.Reach loc (Goal P (atOut ∘ tout)) (Entry tin atIn) k := by
  have hn : 0 < n := by
    exact_mod_cast (show (0 : ℝ) < n by pay [hb.base])
  have hbudget : 2 * (tasks P).card + Fintype.card F.I ≤ n := by
    have h1 := tasks_card hp.ops
    have h2 := hp.count
    unfold quota at h1 h2
    exact_mod_cast (show (2 : ℝ) * (tasks P).card + (Fintype.card F.I) ≤ n by
      unfold Fam.count at h1 h2
      pay [hb.base, h1, h2])
  have hf : F.count ≤ n := by
    unfold Fam.count
    exact_mod_cast (show Fintype.card F.I ≤ n by omega)
  have valid e (he : e ∈ tasks P) : e.1.size ≤ pages w ∧ e.2.Valid := by
    obtain ⟨i, h⟩ := (mem_tasks.mp he).1
    exact (hp.fees i).wrap _ h
  obtain ⟨li, hi, rfl⟩ := hi
  obtain ⟨lo, ho, rfl⟩ := ho
  let atIn (i) : Rack w n := ⟨li i, hi.fits i⟩
  let atOut (i) : Rack w n := ⟨lo i, ho.fits i⟩
  have ho' : Function.Injective atOut :=
    fun _ _ h => ho.inj (congrArg Subtype.val h)
  refine ⟨Rack w n, Subtype.val, _, atIn, atOut,
    Fintype.card F.I + (tasks P).card,
    hb.roomy Subtype.val_injective (fun i => i.property), rfl, rfl,
    fun _ _ h => hi.inj (congrArg Subtype.val h), ho',
    ho.rects.regions hf, by omega, ?_⟩
  obtain ⟨atKey, hk⟩ := allocate hi.laid hn (m := tasks P) (by omega)
    fun e he => (valid e he).1
  apply Reach.imp (fill_leaf hk)
  apply run_tasks hk.toStored (ready_tasks _) (fun e he =>
    ⟨(mem_tasks.mp he).2, (valid e he).2⟩)
  apply copy_out hk.toStored (ho'.comp tout.injective) ho.rects
  intro k j q he
  have hh := hk.high (live_of_mem (wrap_task P k)) trivial j
  rw [← he] at hh
  exact (ho.half (tout q)).not_ge hh

end Render

/-!
## Script compiler

Turn an expression schedule (`Reach`) into a desk, by induction
over its suffixes. Each instruction occupies an actual shelf
operation. It emits with light read off the current state; and when
no proxy was supplied, use the proxy of that emission in the
gauge/Vox update. Thus, throughout, the state is evolved without
access to the payload signals.
-/

open scoped LocalizedVorticity.Finance

namespace Render

variable {c : LocalizedVorticity.Caps} {Γ : Ctx} {F : Fam} {C X Y : Type}
  {E a b : ℝ} {A : Set R3} {z : R3} {i k n w : ℕ}

/-- Allowed payload size after `i` instructions. -/
def size (c : LocalizedVorticity.Caps) (i : ℕ) := 8 ^ i * c.u 20

structure Room (c : LocalizedVorticity.Caps) (E : ℝ) (i : ℕ) : Prop where
  allows : c.Allows E
  margin : Margin E i
  cap : size c i ≤ cap c

theorem room [c.Funds] (hb : Bench c E A z w n) (hi : i ≤ n) : Room c E i where
  allows := hb.allows
  margin := by
    have h := hb.allows.1
    have hl : (i : ℝ) ≤ _ := (Nat.cast_le.mpr hi).trans hb.lanes
    constructor
    · pay [h]
    · pay [h]
    · unfold ε; pay [h]
    · unfold drift ε; pay [h, hl]
  cap := by
    have h : (8 : ℝ) ^ i ≤ c.u 2 :=
      (pow_le_pow_left₀ (by norm_num) (by finance []) i).trans
        ((hb.few (hi.trans (Nat.le_succ _))).price 1 2 (by decide))
    unfold size
    finance [h]

theorem size_pos (c : LocalizedVorticity.Caps) (i) :
    0 < size c i := by unfold size Caps.u; positivity

/-! ### Instruction suffixes as desks -/

abbrev Head (Γ : Ctx) (C : Type) := Desk C C (Bulletin Γ) (State Γ C) (State Γ C)
abbrev Tail (Γ : Ctx) (C Y : Type) (F : Fam) :=
  Desk C Y (Bulletin Γ) (State Γ C) (Voice Γ F)

/-- Desk for a single move. -/
structure UnitSpec (c : LocalizedVorticity.Caps) (E : ℝ) (i : ℕ) (pos : C → R3)
    (m n : Mark Γ C) (D : Head Γ C) : Prop extends
    Warm c E D (Ok E i) Checks Checks where
  ok {e f q x} : Pass c E D.score e f q → Ok E i x →
    Ok E (i + 1) (D.run e f q x).data
  bit e f q x : (D.run e f q x).data.vox.bit = x.vox.bit
  secure : Secure D Twin Twin
  shadow {e f x s p} : Pass c E D.score e f none → Ok E i x →
    m x s p → (∀ j, ‖p j‖ ≤ size c i) →
    let r := D.run e f none x
    ∃ p', n r.data s p' ∧ (∀ j, ‖p' j‖ ≤ size c (i + 1)) ∧
      LocalizedVorticity.Shadow c D.score (c.cut E pos)
        (c.cut E pos) e (encode f p)
        (encode (D.profile e) p') r.J
          (price c) (cost c)

/-- Desk for a suffix: `i` instructions already completed,
`k` scheduled instructions left (plus the final Keeper).
Shadow reads out the final script output from any payloads
establishing the precondition (within budget). -/
structure Suffix (c : LocalizedVorticity.Caps) (E : ℝ) (i k : ℕ) (pos : C → R3)
    (tag : F.Slot ≃ Y) (out : Y → C) (P : Prog Γ F)
    (m : Mark Γ C) (D : Tail Γ C Y F) : Prop extends
    Warm c E D (Ok E i) Checks Voice.Tested where
  fresh {e f q x} : Pass c E D.score e f q → Ok E i x →
    (D.run e f q x).data.Fresh E x.vox.bit
  secure : Secure D Twin Voice.Same
  shadow {e f x s p} : Pass c E D.score e f none → Ok E i x →
    m x s p → (∀ j, ‖p j‖ ≤ size c i) →
    let r := D.run e f none x
    LocalizedVorticity.Shadow c D.score (c.cut E pos)
      (c.cut E (pos ∘ out)) e (encode f p)
      (encode (D.profile e) (unroll tag (r.data.reply P s)))
      r.J ((price c) ^ (k + 1)) ((cost c) ^ (k + 1))

variable {tag : F.Slot ≃ Y} {out : Y → C} {P : Prog Γ F} {m m' : Mark Γ C}
  {pos : C → R3} {loc : C → Place}

theorem Suffix.seq [c.Funds] {L : Head Γ C} {R : Tail Γ C Y F}
    (hl : UnitSpec c E i pos m m' L)
    (hr : Suffix c E (i + 1) k pos tag out P m' R)
    (j : Consecutive L.score R.score) :
    Suffix c E i (k + 1) pos tag out P m (L.seq R id (fun _ v => v)) where
  toWarm := Warm.seq j hl.toWarm hr.toWarm hl.ok (fun h => h) (fun _ h => h)
  fresh {e f q x} h hx := by
    rw [← hl.bit e f q x]
    exact hr.fresh (Packet.Book.Consecutive.snd j hl.toPolished h)
      (hl.ok (Packet.Book.Consecutive.fst j h) hx)
  secure := hl.secure.seq hr.secure (fun h => h) (fun _ h => h)
  shadow h hx hm hp := by
    obtain ⟨p', hm', hp', hs⟩ := hl.shadow (Packet.Book.Consecutive.fst j h) hx hm hp
    have ht := hr.shadow (Packet.Book.Consecutive.snd j hl.toPolished h)
      (hl.ok (Packet.Book.Consecutive.fst j h) hx) hm' hp'
    rw [pow_succ' (price c)
      (k + 1), pow_succ' (cost c) (k + 1)]
    exact hs.seq ht j.eq

/-! ### Interpreting one instruction -/

namespace Note

variable (c) (r : Note Γ C) (D : Solver C)

/-- Supplied gears use the closed proxy if none given, in either case
cutting proxy to half-open instruction interval. -/
def gears e f q x :=
  D.gears e f (feed c D.score q (D.emission e f (r.light x)))

/-- Use Book solver. Emission computed without even supplying gears!
Data is the updated state; here use gears from either supplied proxy
or the proxy of this same emission. -/
def head : Head Γ C where
  toTip := D.toTip
  owner _ := r.badge
  run e f q x := ⟨D.emission e f (r.light x), r.update x (r.gears c D e f q x)⟩

theorem gears_same {v w} (h : EqOn v w D.score.J) (e f x) :
    r.gears c D e f (some v) x = r.gears c D e f (some w) x :=
  congrArg _ (feed_same c h _)

variable {c r D} [c.Funds]
variable (proxy : Shield.ProxyLaw c) (hm : Render.Move loc m m' r)
  (hd : Sound c E pos r.step D) (hi : Room c E i) (hi' : Room c E (i + 1))

include proxy hd hi

theorem feed_ok {e f q x} (h : Pass c E D.score e f q) (hx : Ok E i x) :
    c.Proxy D.score.I (feed c D.score q (D.emission e f (r.light x))) :=
  feed_proxy proxy hi.allows h.accept
    (hd.emission h.mild h.profiles (r.light_le hx hi.margin)).toRadiant

theorem gears_good {e f q x} (h : Pass c E D.score e f q) (hx : Ok E i x) :
    (r.gears c D e f q x).Good (ε E) :=
  hd.gears h.mild h.profiles (feed_ok proxy hd hi h hx)

include hm hi'

theorem after {e f q x} (h : Pass c E D.score e f q) (hx : Ok E i x) :
    Ok E (i + 1) (r.update x (r.gears c D e f q x)) :=
  r.ok_update hm.proper hx (gears_good proxy hd hi h hx) hi.margin hi'.margin

theorem unit : UnitSpec c E i pos m m' (r.head c D) where
  toPolished := hd.toPolished
  plain h hx := hd.emission h.mild h.profiles (r.light_le hx hi.margin)
  pace h hx := hd.pace h.mild h.profiles (r.light_le hx hi.margin)
  test te tf tq tx h hx := by
    have l := r.checks_light tx
    have mild z hz := (h z hz).mild
    have profiles z hz := (h z hz).profiles
    have bound z hz := r.light_le (hx z hz) hi.margin
    have tj := hd.test_emission te tf l mild profiles bound
    have tp := feed_test proxy tq tj (fun z hz =>
      (hd.emission (mild z hz) (profiles z hz) (bound z hz)).toRadiant)
    exact ⟨tj, r.checks_update tx
      (hd.test_gears te tf tp l mild profiles
        (fun z hz => feed_ok proxy hd hi (h z hz) (hx z hz)) bound)
      (fun z hz => (after proxy hm hd hi hi' (h z hz) (hx z hz)).nonzero hi'.margin)⟩
  plug {e f x q} _ _ he := by
    change EqOn q (c.proxyOf (D.emission e f (r.light x))) D.score.J at he
    simp only [head, gears, feed_plug he]
  same he := by
    intros
    simp only [head, r.gears_same c D he]
  ok := after proxy hm hd hi hi'
  bit _ _ _ _ := rfl
  secure _ e f v _ _ hxy :=
    ⟨r.twin_update hxy (D.gears e f (D.score.J.indicator v)),
     fun t h => congrArg (fun l => D.emission e f l t) (r.light_eq hxy h)⟩
  shadow {e f x s p} h hx hm0 hsize := by
    have hgear := gears_good proxy hd hi h hx
    have light := r.light_le hx hi.margin
    have hnext := after proxy hm hd hi hi' h hx
    refine ⟨_, hm.act hm0 _ (hnext.nonzero hi'.margin), ?_, ?_⟩
    · have he : ε E ≤
        1 := by unfold ε; pay [hi.allows.1]
      rw [show size c (i + 1) = 8 * size c i by rw [size, size, pow_succ', mul_assoc]]
      exact hm.valid.eval_le he hgear light (size_pos _ _).le hsize
    · exact hd.shadow h.mild h.profiles (feed_ok proxy hd hi h hx) light (hm.lit hm0)
        (fun j => (hsize j).trans hi.cap) (feed_agrees ..)

end Note

/-! ### Finishing a schedule -/

/-- End of schedule: Keep just the outlets, conclude based on `Goal`. -/
def finish (tag : F.Slot ≃ Y) (out : Y → C) (P : Prog Γ F) (D : Keeper C Y) :
    Tail Γ C Y F where
  toTip := D.toTip
  owner _ := none
  run e f _ x := ⟨0, read P (out ∘ tag) x (fun k j => D.gain e f (tag ⟨k, j⟩))⟩

theorem finish_suffix [c.Funds] [KernelTheory]
    (hi : Room c E i) (hm : m ≤ Goal P (out ∘ tag)) {D : Keeper C Y}
    (hd : Keeps c E pos out D) (hl : c.Length (D.score.b - D.score.a)) :
    Suffix c E i 0 pos tag out P m (finish tag out P D) where
  toPolished := hd.toPolished
  plain _ _ := .zero hl (by pay [hi.allows.1])
  pace _ _ _ hb _ := pace_zero (by pay [hb.1])
  test te tf _ tx h _ :=
    ⟨.zero, tx.read _ _ (fun _ _ => hd.test_gain te tf
      (fun z hz => (h z hz).mild) (fun z hz => (h z hz).profiles) _)⟩
  plug _ _ _ := rfl
  same _ := rfl
  fresh h hx := hx.read _ _ hi.margin
    (fun _ _ => (hd.gain h.mild h.profiles _).trans
      (by unfold ε; pay [hi.allows.1]))
  secure _ _ _ _ _ _ hxy := ⟨hxy.read _ _ _, fun _ _ => rfl⟩
  shadow {e f x s p} h _ hm0 hp := by
    let r := (finish tag out P D).run e f none x
    have he : unroll tag (r.data.reply P s) = fun j => D.gain e f j * p (out j) :=
      unroll_eq_iff.mpr fun k j =>
        (reply_read ..).trans (congrArg _ (hm _ _ _ hm0 k j).symm)
    dsimp only
    rw [he, pow_one, pow_one]
    exact (hd.shadow h.mild h.profiles
      (fun j => ((hp j).trans hi.cap).trans (by finance))).mono (by finance) (by finance)

/-- Allocate time and invoke Book solvers. -/
theorem realize [c.Funds] [KernelTheory] [Fintype Y]
    (hb : Bench c E A z w n) (proxy : Shield.ProxyLaw c)
    (hs : Stock c E A pos n loc)
    (ho : Function.Injective out) (hr : Regions n (range (loc ∘ out)))
    (h : Render.Reach loc (Goal P (out ∘ tag)) m k)
    (hk : i + k ≤ n) (hl : Steps (tick c) (k + 1) a b) :
    ∃ D, Suffix c E i k pos tag out P m D ∧ Paid c A a b D.score := by
  induction h generalizing i a with
  | done hm =>
    obtain ⟨D, hd, hp⟩ := hs.keep hl.one ho hr
    have hdlen : c.Length (D.score.b - D.score.a) := by
      rw [hp.1, hp.2.1]
      exact ⟨le_trans (by pay []) hl.one.1, hl.one.2⟩
    exact ⟨_, finish_suffix (room hb hk) hm hd hdlen, hp⟩
  | cons hm _ ih =>
    rw [Nat.add_comm _ 1] at hl
    obtain ⟨t, l, r⟩ := hl.split (by pay [])
    obtain ⟨D, hd, hp⟩ := hs.solve l.one hm.valid
    obtain ⟨R, hR, hp'⟩ := ih (i := i + 1) (by omega) r
    have hh := Note.unit proxy hm hd (room hb (i := i) (by omega)) (room hb (by omega))
    exact ⟨_, Suffix.seq hh hR (hp.consecutive hp'), hp.seq hp'⟩

/-! ### Entering a schedule -/

variable {tin : Γ.family.Slot ≃ X} {atIn : X → C}

theorem pad_size [c.Funds]
    {x : Value Γ.b} (hx : FitsBox 1.5 x)
    {s : Value Γ.s} (hs : FitsBox (c.u 20) s) (j : C) :
    ‖Function.extend atIn (Γ.ports tin x s) 0 j‖ ≤ size c 0 := by
  have hu : 1.5 ≤ c.u 20 := by finance []
  have bound (k : X) : ‖Γ.ports tin x s k‖ ≤ c.u 20 := by
    obtain ⟨⟨b, j⟩, rfl⟩ := tin.surjective k
    rw [Ctx.ports, unroll_tag]
    cases b
    · exact (hx _ j).trans hu
    · exact hs _ j
  rw [size, pow_zero, one_mul]
  unfold Function.extend
  split
  · exact bound _
  · rw [Pi.zero_apply, norm_zero]; pay []

/-- Start with inlet values. Use these same inlet slots as
sources of padding profiles for all other cells. -/
def enter (D : Tail Γ C Y F) (source : C → X) : Script X Y Γ F :=
  (D.trim source).map (start C) id id

theorem enter_scripted [c.Funds]
    {D : Tail Γ C Y F} (hd : Suffix c E 0 k pos tag out P (Entry tin atIn) D)
    (hm : Margin E 0) (hk : Few c (k + 1))
    {source} (hs : Function.LeftInverse source atIn) :
    Scripted c E (pos ∘ atIn) (pos ∘ out) tin tag P (enter D source) where
  toWarm := (hd.toWarm.trim source).map (ok_start hm) checks_start (fun h _ => h)
  secure vis e f v _ _ h := hd.secure vis e (f ∘ source) v (twin_start h)
  fresh h hx := hd.fresh (h.trim source) (ok_start hm hx)
  shadow {e f x s} h hx hs0 := by
    let p := Function.extend atIn (Γ.ports tin x s) 0
    have hp : Entry tin atIn (start C x) s p :=
      ⟨x, rfl, funext (fun _ => (hs.injective.extend_apply ..).symm)⟩
    have hh := hd.shadow (h.trim source) (ok_start hm hx) hp (pad_size hx hs0)
    exact (shadow_trim hs hh).mono (hk.price _ _ (by decide)) (hk.price _ _ (by decide))

theorem translator [c.Funds] [KernelTheory]
    (proxy : Shield.ProxyLaw c) : Translator c := by
  intro X Y _ Γ F P tin tout inlet outlet E A z w n a b hb hl hi ho hp
  obtain ⟨C, loc, pos, atIn, out, k, hs, rfl, rfl, hin, hout, hr, hk, h⟩ :=
    schedule hb hi ho hp
  have hf := hb.few (Nat.succ_le_succ hk)
  let : Fintype Y := Fintype.ofEquiv _ tout
  obtain ⟨D, hd, hpd⟩ := realize hb proxy hs hout hr h (i := 0) (by omega) (hf.ticks hl)
  obtain ⟨source, hs⟩ := hin.hasLeftInverse
  exact ⟨_, enter_scripted hd (room hb (Nat.zero_le _)).margin hf hs, hpd⟩

end Render

/-! ## Conclusion -/

/-- Script engine and restoration. -/
public theorem engine [KernelTheory]
    {c : LocalizedVorticity.Caps} [c.Funds] (proxy : Shield.ProxyLaw c) :
    PacketExpression.Engine c :=
  Cubic.engine (Render.translator proxy)

end StableCascade.PacketExpression

end

end OAI.MathematicalPhysics.NavierStokes
