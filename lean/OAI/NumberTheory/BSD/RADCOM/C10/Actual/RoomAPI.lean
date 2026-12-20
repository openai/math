module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomRep
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product

/-! # More on Kit realizations: trials, capacities, fees -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {I ι : Type} [Fintype I]

namespace Kit
variable (s : Kit)

section
variable {A B : Atom I} {v : Ind I} {k : ℕ}

lemma boardRest_grow (t : I ↪ ℕ) (g : A.Grow B v k) :
    s.boardRest t g.e = s.full v k := by
  have hr : offRange g.e.ind = {g.pos} := by
    ext i
    rw [Finset.mem_singleton, mem_offRange]
    exact ⟨fun h => (g.image i).resolve_right h,
      fun h ⟨j, hj⟩ => g.ne j (hj.trans h)⟩
  rw [boardRest, offRange_empty Function.surjective_id, panelRest, hr, offRange_empty g.spr]
  simp only [ancOn, plateOn, trayOn, Finset.ten_empty, one_mul, Finset.ten_singleton,
    g.ink, g.ind]

lemma board_grow [s.PlugLaw] (t : I ↪ ℕ) (g : A.Grow B v k) :
    s.board t B = s.board t A * s.full v k := by
  rw [s.board_emb t g.pres, s.boardRest_grow t g]; rfl

lemma board_apart_grow [s.PlugLaw] (t : I ↪ ℕ) (g : A.Grow B v k) :
    (s.board t A).Apart (s.full v k) := by
  rw [← s.boardRest_grow t g]
  exact s.board_apart_rest t g.pres

end

lemma len_trial_empty [s.N.Complete] [IsEmpty ι] (X Y : s.N.Ob) (v : Ind I) (k)
    {C} (hc : C ≤ (X * s.full v k).full) (p : Pens ι s.N.Cut) (lo) :
    len (s.trial X Y v k C p lo) = len C * Y.rk := by
  rw [trial, meets_empty, Arr.Mono.len_map, Cut.len_mul hc le_rfl, Ob.len_full]
  · wt
  · rw [Arr.src_mul, Ob.src_id, Ob.src_swap, ← mul_assoc, Ob.full_mul]
    exact mul_le_mul' hc le_rfl

end Kit

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)

section
variable [r.QueryLaw]

lemma due_nonneg (x) (p : I → Pulse) : 0 ≤ r.due x p :=
  Finset.sum_nonneg fun _ _ => r.toll_nonneg ..

lemma due_zero (x) : r.due x (0 : I → Pulse) = 0 := by simp [due, toll_zero]

lemma due_rt (x) (p : I → Pulse) (z : Z G) :
    r.due x (fun i => (p i).rt z) = z.R * r.due x p := by
  simp only [due, toll_rt, Finset.mul_sum]

lemma indWidth_eq (v : Ind I) (x) :
    r.fees.indWidth v x = v.b + r.due x (fun i => (v.ask i).val x) := by
  simp [Fees.indWidth, Finset.sum_apply, due, indFee_eq]

end

lemma query_capacity [r.Atoms] [r.TrialLaw]
    (x) (t : I ↪ ℕ) {A B : Atom I} {v : Ind I} {k : ℕ} (g : A.Grow B v k)
    (q : I → Pulse) (hq : ∀ i, (v.ask i).val x = q i) (Y : W.N.Ob) :
    ((W.D ((r.kit x).board t A * Y).widen).restrict
        (· ≤ r.query x t A q * (W.νη.ob Y).full)).P .empty (v.b + r.due x q) =
      len ((r.kit x).atom t B) * Y.rk := by
  have he : Pens.empty.map W.νη.cut = Pens.empty := by ext i <;> cases i
  rw [← he, r.query_pressure x t g _ hq Y _ (fun i => Empty.elim i) (lo := 0)]
  · apply Kit.len_trial_empty
    rw [← (r.kit x).board_grow t g]
    exact (r.kit x).atom_le ..
  · constructor <;> intro i <;> exact Empty.elim i

lemma query_capacity_one [r.Atoms] [r.TrialLaw]
    (x) (t : I ↪ ℕ) {A B : Atom I} {v : Ind I} {k : ℕ} (g : A.Grow B v k)
    (q : I → Pulse) (hq : ∀ i, (v.ask i).val x = q i) :
    ((W.D ((r.kit x).board t A).widen).restrict (· ≤ r.query x t A q)).P
      .empty (v.b + r.due x q) = len ((r.kit x).atom t B) := by
  simpa only [W.νη.ob_one, Ob.full_one, Ob.rk_one, mul_one] using
    r.query_capacity x t g q hq 1

variable [UPTheory] [r.Atoms]

local notation "Rob" => UP.RepOb (U := NW.ul) (C := fun _ => W.N)
local notation "Rarr" => UP.RepArr (U := NW.ul) (C := fun _ => W.N)
local notation "Rcut" => UP.RepCut (U := NW.ul) (C := fun _ => W.N)

lemma rep_desk (d : Desk) : Rob (fun x => d.board (r.kit x)) (d.board r.limit) :=
  r.rep_board ..

lemma rep_core (d : Desk) : Rcut (fun x => d.core (r.kit x)) (d.core r.limit) :=
  (r.rep_atom ..).inf (r.rep_desk d).full

lemma rep_desk_retag {d d'} (e : Desk.Iso d d') :
    Rarr (fun x => e.retag (r.kit x)) (e.retag r.limit) :=
  .mul (.ten fun _ _ => r.rep_retag ..)
    (.ten fun j _ => r.rep_retag _ _ (r.fees.sprPlug d.P j 1))

lemma rep_trial [Finite ι]
    {x y : NW → W.N.Ob} {X Y} (hx : Rob x X) (hy : Rob y Y)
    (v : Ind I) (k)
    {c C} (hc : Rcut c C) (p : Pens ι r.limit.N.Cut)
    {u : NW → ι → W.N.Cut}
    (hu : ∀ j, Rcut (fun i => u i j) (p.tgt j)) (lo) :
    Rcut (fun i => (r.kit i).trial (x i) (y i) v k (c i) ⟨p.w, u i⟩ lo)
      (r.limit.trial X Y v k C p lo) := by
  unfold Kit.trial
  exact UP.RepCut.meets
    ((hx.id.mul ((r.rep_full v k).swap hy)).map (hc.mul hy.full))
    fun j =>
      ((hx.id.mul hy.id).mul (r.rep_project v k (lo j) (lo j + p.w j))).comap
        ((hu j).mul (r.rep_window v k (lo j) (lo j + p.w j)).full)

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
