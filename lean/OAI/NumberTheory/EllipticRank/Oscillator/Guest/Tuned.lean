module
public import OAI.NumberTheory.EllipticRank.Oscillator.Guest.Note
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Joint

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

open Stove

namespace Console

variable {I : Obj.{0}} (c : Console E V)

def row (f : I ⟶ᵢ Session E) (i : I) (j : ℕˢ) := c.center + c.note (f i j)

/-- All distances within horizontal forest stable
against any swift session playing on next fresh room. -/
structure Tuned (f : I ⟶ᵢ Session E) : Prop where
  swift : ∀ i, Swift short (f i)
  safe {u} : Swift full u → Stable (c.row f) (update full (c.bump c.n u))

variable [Oven V]

open Menu

/-- Can tune for a small given horizontal ensemble. -/
theorem tune [Compact I] [Forge V] (q : Quarry E V)
    (f : I ⟶ᵢ Session E) (g : ∀ i, Swift short (f i)) :
    ∃ c : Console E V, c.toQuarry = q ∧ c.Tuned f := by
  obtain ⟨m⟩ := menu E
  let grid (s : m.Stay) i j := q.home s + q.note (f i j)
  obtain ⟨s,p,h⟩ := haven grid (by unfold grid; legal)
    (fun s => ⟨q.home s,fun i j hj => q.plus_note_small _ (g i j hj)⟩)
    len (by legal) length (vacant m)
  refine ⟨q.console s p,rfl,g,?_⟩
  intro u b
  obtain ⟨t,l,e⟩ := q.home_extend s p b
  change Stable (grid s) (update full (q.bump (len s) u))
  refine h t l _ ⟨by legal,dry_update (by legal) le_rfl,fun i j hj => ?_⟩
  unfold grid
  rw [q.bump_update b (p.trans_le limit_rooms) le_rfl (g i j hj).wide (q.warm_home s),e]
  rfl

variable {c} {f : I ⟶ᵢ Session E} {d : ℕˢ} {u : Session E}

omit [Oven V] in
theorem Tuned.chart (h : c.Tuned f) : Chart (c.row f) :=
  ⟨by unfold row; legal, c.center, fun i j hj => c.plus_note_small _ (h.swift i j hj)⟩

theorem Tuned.any (h : c.Tuned f) (a : d ≤ full) (g : Swift d u) :
    Stable (c.row f) (update d (c.bump c.n u)) := by
  let v : Session E := opack fun j => u (lo d j)
  have t j : v j = u (lo d j) := by standardize; rfl
  have k : Swift full v := by intro j _; rw [t]; exact g _ (lo_lt ..)
  have e : update full (c.bump c.n v) = update d (c.bump c.n u) := by
    funext x
    unfold update
    rw [show c.bump c.n v = fun j => c.bump c.n u (lo d j) by
      funext j; simp only [Quarry.bump,t]]
    exact bake_pad le_rfl a (f:=fun j => x + c.bump c.n u j) (by legal)
  rw [← e]; exact h.safe k

theorem Tuned.ready (h : c.Tuned f) (g : Swift short u) :
    Ready (c.row f) (c.bump c.n u) := by
  refine ⟨by legal, fun _ hj => c.bump_small g c.next hj,fun r => ?_⟩
  let v : Session E := opack fun i => u (r.j+2^r.k*i)
  have t i : v i = u (r.j+2^r.k*i) := by standardize; rfl
  rw [shear_eq,show (fun i => c.bump c.n u (r.j+2^r.k*i)) = c.bump c.n v by
    funext i; simp only [Quarry.bump,t]]
  apply h.any (le_trans (by standardize; omega) short_full)
  intro i hi; rw [t]; apply g
  have a := r.le
  simpa only [show r.k+(short-r.k)=short by standardize with a; omega] using join_lt r.lt hi

theorem Tuned.mix (h : c.Tuned f) {v} (g : Swift short u) (k : Swift short v) :
    Stable (c.row f) (mix (update short (c.bump c.n u)) (update short (c.bump c.n v))) := by
  rw [mix_update (by legal) (by legal)]
  let w : Session E := opack fun i => if lo 1 i = 0 then u (hi 1 i) else v (hi 1 i)
  have t i : w i = if lo 1 i = 0 then u (hi 1 i) else v (hi 1 i) := by
    standardize; rfl
  convert h.any (d:=short+1) (u:=w) (by exact_mod_cast (show (short:ℝˢ)+1 ≤ full by trop)) ?_ using 2
  · funext i; simp only [Quarry.bump,t]; split <;> rfl
  · intro i p; rw [t]
    rw [show short+1=1+short by standardize; omega] at p
    split <;> [apply g;apply k] <;> exact hi_lt p
