module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Wire
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands

/-!
# Budget passed to the copy

Where a slot entry witnesses an E label, it gives a copy in G labels.
This is formed by reading invoices in the E witness and writing
particular payments into G, changing knot, tick and mask digits.
It's not a label invariant. It *is* paid: if the witness meets its
budget level, then the copy at that same level meets the G budget.
(Recall the distinction between E digit and raw G digit budgets; cf.
`Aurora.Stage`.)

Here we compute the purse on single rays at cut/star roots, show the
inheritance of budget and also that a G budget implies the tight
bounds. See `Shear` for how the difference from the copy can be
tracked along shifts. Budgets and payments are used to show strict
restrictions on this difference via shifts invisible on the E side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
@[expose] public section

open ZoomCalc Place G.Head
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom]

namespace Purse
variable {m : Menu} (t : Target m)

lemma embed_ne (z : K) {p} (ne : p ≠ t.pool) : t.embed z p = 0 :=
  Pi.single_eq_of_ne ne _

lemma embed_self (z : K) : t.embed z t.pool = Label.single t.vertex z :=
  by simp [Target.embed]

lemma embed_eq (z : K) (p i) :
    t.embed z p i = 0 ∨ t.embed z p i = z ∨ t.embed z p i = -z := by
  by_cases e : p = t.pool
  · rw [e, embed_self, Label.single, Label.ofCounts]
    split <;> split <;> simp
  · exact .inl (congrFun (embed_ne _ _ e) i)

lemma embed_teeth (z : K) (p) (hs : solo p) (i) (hi : i ≠ 0) :
    t.embed z p i = 0 := by
  by_cases hp : p = t.pool
  · subst p
    have hv : t.vertex = 0 := by
      have : t.vertex ∈ vertexSet t.pool := t.2.2.property
      simpa only [vertexSet, ite_eq_left hs, Finset.mem_singleton] using this
    have ne : i.castSucc ≠ 0 := (Fin.castSucc_injective _).ne hi
    rw [embed_self, Label.single, Label.ofCounts, hv, ite_eq_right ne.symm, ite_eq_right (by decide), sub_zero]
  · exact congrFun (embed_ne _ _ hp) i

lemma embed_int {z : K} (hz : IntK z) (p i) :
    IntK (t.embed z p i) := by
  rcases embed_eq t z p i with h|h|h <;> rw [h]
  · exact .zero
  · exact hz
  · exact hz.neg

lemma embed_little {z w : K} (hz : z ≺ₖ₀ w) (p i) :
    t.embed z p i ≺ₖ₀ w := by
  rcases embed_eq t z p i with h|h|h <;> rw [h]
  · exact .zero
  · exact hz
  · exact hz.neg

lemma copy_cut (y : Slate m K) (h) :
    (Job.cut t).copy y h =
      if h = t.hue then t.copy (Slate.cut t y) else 0 :=
  Pi.single_apply ..

lemma owned_put (r : Ray m) (x : Chit m K) :
    (r.put x).Owned r.node.job := by
  intro s hs
  rw [Ray.put_apply] at hs
  split at hs
  · subst s; rfl
  · exact (hs rfl).elim

end Purse

section
open Purse
variable {b : Book} {a : Atlas b} {g : Roll b.page K} {σ : ℝ}

lemma Budget.copy_row {t} {x}
    (hx : Budget a g σ (.cut t) x) : Raw b.f g σ t.hue (t.copy x) where
  knot_int := embed_int t (hx.int (0,.knot))
  tick_int := embed_int t (hx.int (0,.tick))
  mask_int := by
    change IntK (∑ γ, x (0,.foil γ))
    exact Finset.sum_induction _ IntK (fun _ _ => IntK.add) .zero fun _ _ => hx.int _
  teeth p hs i hi := ⟨embed_teeth _ _ _ hs _ hi, embed_teeth _ _ _ hs _ hi⟩
  knot := embed_little t ((hx _).knot rfl rfl)
  tick := embed_little t ((hx _).tick rfl rfl)
  mask := by
    change Price _ (∑ γ, x (0,.foil γ))
    exact Price.sum fun _ _ => (hx _).mask rfl rfl

/-- `pot` as a Fund. -/
abbrev purse (a : Atlas b) (g : Roll b.page K) (σ : ℝ) (j : Job b.page) :
    Fund b.page :=
  pot a g σ j

variable {j : Job b.page} {y : Slate b.page K}

lemma Purse.copy [Wire] (hy : (purse a g σ j).Backs y) (oy : y.Owned j) :
    RawBudget b.f g σ (Slate.copy y) := by
  rw [Wire.law.copy_owned oy]
  intro h
  cases j with
  | cut t =>
    rw [copy_cut]
    split
    · subst h
      have : Budget a g σ (.cut t) (Slate.cut t y) := Wire.law.funded_cut hy t
      exact this.copy_row
    · exact .zero
  | star | loom => exact Raw.zero

lemma Budget.copy_put [Wire] {x : Chit b.page K} {r : Ray b.page}
    (hx : Budget a g σ r.node.job x) :
    RawBudget b.f g σ (Slate.copy (r.put x)) := by
  have : (purse a g σ r.node.job).Has x := hx
  exact Purse.copy (this.put r) (owned_put r x)

namespace Program.Witness

variable {s : Program a} {c : a.Cell} {p : KV 4}
  (w : s.Witness g c j p y)
include w

lemma owned : y.Owned j := fun _ ne => (w.hit ne).job

lemma backs : (purse a g s.level j).Backs y := w.budget

lemma copy [Wire] : RawBudget b.f g s.level (Slate.copy y) :=
  Purse.copy w.backs w.owned

end Program.Witness
end

namespace Raw

variable {m : Menu} {g : Roll m K} {f σ : ℝ} {h : G.Hue m} {x : Row m K}

omit [Request] [Design] [Forecast] in
private lemma small {x y : K} (hy : 0 ≤ y) (h : x ≺ₖ₀ y) :
    Roll.Small x y :=
  (abs_of_nonneg hy).symm ▸ klittle_base_iff.mp h

lemma tight (hx : Raw f g σ h x) (hl : KHuge g.limit)
    (hm : 0 ≤ g.tau * g.mesh h) (hs : σ ∈ Set.Icc 0 1) :
    g.Tight h x.hard :=
  let le := (knob_lt hl hs).bound
  ⟨hx.knot_int, hx.tick_int,
   fun p i => small hl.pos.le ((hx.knot p i).trans_bound le),
   fun p i => small (mul_nonneg hm hl.pos.le)
     ((hx.tick p i).trans_bound ((KBound.refl _).mul le)),
   hx.teeth⟩

lemma harmonic (hx : Raw f g σ h x) (hf : 0 < f) (hs : σ ≤ 1) :
    Roll.Harmonic f h x.mask :=
  ⟨hx.mask_int, hx.mask.mono (neg_le_neg (by
    rw [G.Band.cap, mul_comm 512, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hf.le h.band.gap_pos.le)))⟩

end Raw

/-! ## The purse of a single payer at a root -/

namespace Purse
variable {m : Menu}

omit [Zoom] in
lemma hit_root {a b : Ask m} (kind : a.node.kind = .cut ∨ a.node.kind = .star)
    {p q : Part} (e : a.hit p = b.hit q) :
    a = b ∧ p = q := by
  have pq : p = q :=
    (dims.part_hit a.edge p).symm.trans ((congrArg Ray.part e).trans (dims.part_hit ..))
  subst q
  refine ⟨?_, rfl⟩
  rcases a with ⟨n,i⟩
  rcases b with ⟨n',j⟩
  have : n = n' := congrArg Ray.node e
  subst n'
  congr 1
  have h : dims.hit i p = dims.hit j p := eq_of_heq (Ray.mk.inj e).2
  have ck : n.kind = .cut ∨ n.kind = .star := kind
  clear kind e
  revert i j
  rcases ck with k|k <;> rw [k]
  · exact fun _ _ hp => congrArg Prod.fst hp
  · exact fun _ _ _ => rfl

omit [Zoom] in
private lemma date_eq {n : Node m} (kind : n.kind = .cut ∨ n.kind = .star) :
    n.date = n.job.date := by
  cases n using Node.cases
  · rfl
  · rcases kind with h|h <;> cases h

noncomputable def owner (n : Node m) (i : Index m) : Part :=
  (tagAt n.date i).elim dims.mark (fun γ => dims.badge γ)

/-- Digits spent on the receipt. -/
noncomputable def takes (n : Node m) (p : Part) (x : Chit m K) : Chit m K :=
  fun i => if n.Live i ∧ p = owner n i then x i else 0

lemma takes_plain (n : Node m) (p : Part) (x : Chit m K) {d}
    (hd : tagAt n.date (n.date,d) = none) :
    takes n p x (n.date,d) = if p = dims.mark then x (n.date,d) else 0 := by
  simp only [takes, Node.Live, le_refl, true_and, owner, hd]; rfl

lemma takes_foil (n : Node m) (p : Part) (x : Chit m K) (γ) :
    takes n p x (n.date,.foil γ) =
      if p = dims.badge γ then x (n.date,.foil γ) else 0 := by
  simp only [takes, Node.Live, le_refl, true_and, owner, tagAt_foil]; rfl

variable [Wire]

lemma tap_put (a : Ask m) (kind : a.node.kind = .cut ∨ a.node.kind = .star)
    (p : Part) (x : Chit m K) (b) :
    tap ((a.hit p).put x) b = if b = a then takes a.node p x else 0 := by
  funext i
  by_cases node : b.node = a.node
  · by_cases live : b.node.Live i
    · rw [Wire.law.tap_ok.mark _ _ (node.symm ▸ kind) _ _ live]
      · change (a.hit p).put x (b.hit (owner b.node i)) i = _
        rw [Ray.put_apply]
        by_cases e : b = a
        · subst b
          rw [ite_eq_left rfl, takes]
          by_cases he : p = owner a.node i
          · subst p
            have sees : (a.hit (owner a.node i)).Sees i := by
              refine ⟨live, ?_⟩
              change held (dims.part (dims.hit a.edge _)) (tagAt a.node.date i)
              rw [Dim.part_hit, owner]
              cases tagAt a.node.date i
              · trivial
              · exact dims.sees_badge _
            rw [ite_eq_left rfl, Ray.cap_at, ite_eq_left sees, ite_eq_left ⟨live,rfl⟩]
          · rw [ite_eq_right (fun ea => he (hit_root kind ea.symm).2),
              ite_eq_right (fun h => he h.2)]; rfl
        · rw [ite_eq_right (fun ea => e (hit_root kind ea.symm).1.symm), ite_eq_right e]
      · rintro r _ gt
        rw [Ray.put_apply, ite_eq_right]
        rintro rfl
        exact gt.ne (congrArg Node.date node)
    rw [(Wire.law.tap_ok.reduced _ b).1 i live]
    split
    · subst b
      rw [takes, ite_eq_right (fun h => live h.1)]
    · rfl
  · rw [ite_eq_right (fun e => node (congrArg Ask.node e))]
    refine Wire.law.tap_ok.band _ _ _ ⊥ ?_
    rintro r hj hr
    rw [Ray.put_apply, ite_eq_right]
    · rfl
    · rintro rfl
      rcases hr with he|lt
      · exact node he.symm
      change a.node.job = _ at hj
      change b.node.date < a.node.date at lt
      rw [date_eq kind, hj] at lt
      exact lt.not_ge b.node.birth

lemma cash_put (a : Ask m) (kind : a.node.kind = .cut ∨ a.node.kind = .star)
    (p : Part) (x : Chit m K) :
    Slate.cash ((a.hit p).put x) = if p = dims.mark then x (a.node.date,.cash) else 0 := by
  change ∑ b, tap _ b (b.node.date,.cash) = _
  rw [Fintype.sum_eq_single a]
  · rw [tap_put a kind, ite_eq_left rfl, takes_plain]
    rfl
  · intro b ne
    rw [tap_put a kind, ite_eq_right ne]
    rfl

lemma cut_put (t : Target m) (e : Bool) (p : Part) (x : Chit m K) :
    let n := Node.root (.cut t)
    Slate.cut t (((n.ask e).hit p).put x) = takes n p x := by
  intro n
  change ∑ i : Bool, tap _ (n.ask i) = _
  rw [Fintype.sum_eq_single e]
  · rw [tap_put _ (.inl rfl), ite_eq_left rfl]
  · intro i ne
    erw [tap_put _ (.inl rfl), ite_eq_right (fun h => ne (eq_of_heq (Ask.mk.inj h).2))]

lemma copy_put (t : Target m) (e : Bool) (p : Part) (x : Chit m K) (h) :
    let n := Node.root (.cut t)
    Slate.copy (((n.ask e).hit p).put x) h =
      if h = t.hue then t.copy (takes n p x) else 0 := by
  intro n
  rw [Wire.law.copy_owned (owned_put _ _)]
  change (Job.cut t).copy _ _ = _
  rw [copy_cut, cut_put]

end Purse

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
