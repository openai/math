module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Required
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Density
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Return

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open Filter OAI.NumberTheory.HeckeWeil.AR

/-! ### The greedy principle -/

/-- x is drawn from some menu before u, and at most ε more costly
than any choice at u. -/
def Offer {X : Type*} (menu : ℕ → Set X) (cost : X → ℝ)
    (ε : ℝ) (u : ℕ) (x : X) : Prop :=
  (∃ v < u, x ∈ menu v) ∧ ∀ y ∈ menu u, cost x ≤ cost y + ε

lemma pick_offer {ι : Type*} {X : ι → Type*} [∀ n, Nonempty (X n)]
    {U : Ultrafilter ι} {menu : ∀ n, ℕ → Set (X n)} {cost : ∀ n, X n → ℝ}
    (exists_zero : ∀ᶠ n in U, (menu n 0).Nonempty)
    {M ε : ℝ} (bound : ∀ n x, cost n x ∈ Set.Icc 0 M) (pos : 0 < ε) :
    ∃ x : ∀ n, X n, ∀ᶠ u in atTop, ∀ᶠ n in U, Offer (menu n) (cost n) ε u (x n) := by
  classical
  let cuts : Set ℝ := {a | ∃ v : ℕ, ∀ᶠ n in U, ∃ x ∈ menu n v, cost n x ≤ a}
  have exists_cut : cuts.Nonempty := by
    refine ⟨M, 0, ?_⟩
    filter_upwards [exists_zero] with n ⟨x,hx⟩ using ⟨x,hx,(bound n x).2⟩
  have bounded : BddBelow cuts := by
    use 0
    rintro a ⟨v,h⟩
    obtain ⟨n,x,_,b⟩ := h.exists
    exact (bound n x).1.trans b
  obtain ⟨a,⟨v,h⟩,lt⟩ := exists_lt_of_csInf_lt exists_cut (lt_add_of_pos_right _ pos)
  let x (n) : X n := Classical.epsilon (fun y => y ∈ menu n v ∧ cost n y ≤ a)
  use x
  filter_upwards [eventually_gt_atTop v] with u hu
  have bad : ∀ᶠ n in U, ¬ ∃ y ∈ menu n u, cost n y ≤ a - ε :=
    Ultrafilter.eventually_not.mpr fun low =>
      (sub_lt_iff_lt_add.mpr lt).not_ge (csInf_le bounded ⟨u,low⟩)
  filter_upwards [h, bad] with n good no
  have hx : x n ∈ menu n v ∧ cost n (x n) ≤ a := Classical.epsilon_spec good
  refine ⟨⟨v,hu,hx.1⟩, fun y hy => hx.2.trans ?_⟩
  exact sub_le_iff_le_add.mp (lt_of_not_ge fun e => no ⟨y,hy,e⟩).le

/-! ### Greedy specification -/

variable {g n k l : ℕ}

def menu (n k : ℕ) (i : Axis g) (u : ℕ) : Set (Shape n i) :=
  {s | ∃ (z : Bin n) (t : ℕ), t ≤ k ∧ s = (Ruler.mk (k := k) u).pre z t}

lemma menu_zero (k : ℕ) (i : Axis g) :
    ∀ᶠ n in hyperfilter ℕ, (menu n k i 0).Nonempty := by
  filter_upwards [(eventually_gt_atTop 0).filter_mono Nat.hyperfilter_le_atTop]
    with n hn using ⟨_,⟨0,hn⟩,0,k.zero_le,rfl⟩

/-- Rate clipping for layouts of uncertain validity. -/
def clip (k : ℕ) (r : ℝ) : ℝ := max 0 (min r (bandwidth k))

lemma clip_bound (h : Fine g k) (r : ℝ) : clip k r ∈ Set.Icc 0 (bandwidth k) :=
  ⟨le_max_left .., max_le (zero_le_one.trans h.bandwidth) (min_le_right ..)⟩

lemma clip_eq {r : ℝ} (h : r ∈ Set.Icc 0 (bandwidth k)) : clip k r = r := by
  rw [clip, min_eq_left h.2, max_eq_right h.1]

namespace Layout

variable {L : Type 1} [RankLat L] (p : Layout g n k L) (c : L → ℝ)

def Commit (i : Axis g) (b : Fin k) (u : ℕ) : Prop :=
  ∀ x, Offer (menu n k i) (clip k ∘ p.rate c i x b) (η k) u (p.plan i b x)

def Planted (l : ℕ) : Prop :=
  ∀ i : Axis g, i.val < l → ∀ b, p.Commit c i b (p.j i)

variable {p c} {q : Layout g n k L} {i : Axis g}

lemma Commit.transfer {b u} (a : p.Commit c i b u) (e : p.Before q i.val)
    (plan : ∀ d ≤ b, p.plan i d = q.plan i d) : q.Commit c i b u := by
  intro x
  rw [← e.rate c x _ (fun d lt => plan d (show d < b from lt).le), ← plan _ le_rfl]
  exact a x

lemma Planted.transfer (a : p.Planted c l) (e : p.Before q l) : q.Planted c l := by
  intro i lt b
  rw [← e.scale i lt]
  exact (a i lt b).transfer (e.mono lt.le) (fun _ _ => congrFun (e.plan i lt) _)

lemma Planted.next (a : p.Planted c i.val) (commit : ∀ b, p.Commit c i b (p.j i)) :
    p.Planted c (i.val+1) := by
  intro j lt
  rcases (show j ≤ i from Nat.le_of_lt_succ lt).lt_or_eq with h|rfl
  · exact a j h
  · exact commit

lemma Planted.rich (a : p.Planted c (g+1)) (env : EnvJ n k p.j) (atlas : p.A.Ok)
    (one : total L = 1) (rent : Rent c (bandwidth k)) : p.Rich c := by
  have v : p.Valid := by
    refine ⟨env, atlas, one, fun i b x => ?_⟩
    obtain ⟨u,lt,z,t,le,eq⟩ := (a i i.isLt b x).1
    rw [eq]
    exact (env.ready i).suitable lt z le
  refine ⟨v, rent, ?_⟩
  intro i x b z t le
  have h := (a i i.isLt b x).2 ((p.rule i).pre z t) ⟨z,t,le,rfl⟩
  dsimp only [Function.comp_apply] at h
  rwa [clip_eq (v.rate_spec i x rent _ (v.suitable ..).ok).1,
    clip_eq (v.rate_spec i x rent _ ((env.ready i).pre_ok z le)).1] at h

/-- Through a number of blocks at the current axis, relative to prospective
scale index u. -/
def Through (p : Layout g n k L) (c : L → ℝ) (i : Axis g) (B u : ℕ) : Prop :=
  p.Planted c i.val ∧ ∀ b : Fin k, b.val < B → p.Commit c i b u

def insert (P : Plan g n k) (i : Axis g) (b : Fin k) (z : Hist k i.val → Shape n i) :
    Plan g n k :=
  Function.update P i (Function.update (P i) b z)

lemma Through.insert_block {b : Fin k} {u} (a : p.Through c i b u) {z}
    (off : ∀ x, Offer (menu n k i) (clip k ∘ p.rate c i x b) (η k) u (z x)) :
    ({p with plan := insert p.plan i b z}).Through c i (b.val+1) u := by
  let q := {p with plan := insert p.plan i b z}
  have e : p.Before q i.val := ⟨rfl, fun _ _ => rfl,
    fun j lt => (Function.update_of_ne (show j < i from lt).ne ..).symm⟩
  have plan (d) (lt : d < b) : p.plan i d = q.plan i d := by simp [q, insert, lt.ne]
  refine ⟨a.1.transfer e, fun d lt => ?_⟩
  rcases (show d ≤ b from Nat.le_of_lt_succ lt).lt_or_eq with prev|eq
  · exact (a.2 d prev).transfer e (fun _ le => plan _ (le.trans_lt prev))
  · subst d
    change q.Commit c i b u
    intro x
    rw [← e.rate c x _ plan, show q.plan i b = z by simp [q, insert]]
    exact off x

lemma Through.finish {u} (a : p.Through c i k u) :
    ({p with j := Function.update p.j i u}).Planted c (i.val+1) := by
  let q := {p with j := Function.update p.j i u}
  have e : p.Before q i.val :=
    ⟨rfl, fun j lt => (Function.update_of_ne (show j < i from lt).ne ..).symm, fun _ _ => rfl⟩
  refine (a.1.transfer e).next (fun b => ?_)
  rw [show q.j i = u from Function.update_self ..]
  exact (a.2 b b.isLt).transfer e (fun _ _ => rfl)

end Layout

/-! ### Constructing plans -/

namespace Plant

variable {L : ℕ → Type 1} [∀ n, RankLat (L n)] (k : ℕ)
    (A : ∀ n, Atlas g n (L n)) (c : ∀ n, L n → ℝ)

/-- Plan through l axes. -/
def Can (l : ℕ) (j : Scale g) : Prop :=
  ∃ P : ∀ n, Plan g n k, ∀ᶠ n in hyperfilter ℕ,
    (Layout.mk (A n) j (P n)).Planted (c n) l

/-- Can commit through B blocks in advance (of setting the current scale). -/
def Early (i : Axis g) (j : Scale g) (B : ℕ) : Prop :=
  ∃ P : ∀ n, Plan g n k, ∀ᶠ u in atTop, ∀ᶠ n in hyperfilter ℕ,
    (Layout.mk (A n) j (P n)).Through (c n) i B u

lemma zero (j) : Can k A c 0 j :=
  ⟨fun _ _ _ _ => .empty, Eventually.of_forall fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩

variable {k A c} (fine : Fine g k) {i : Axis g} {j : Scale g}
include fine

lemma step (b : Fin k) (e : Early k A c i j b) : Early k A c i j (b.val+1) := by
  obtain ⟨P,h⟩ := e
  let cost (x) (n) := clip k ∘ (Layout.mk (A n) j (P n)).rate (c n) i x b
  have : ∀ n, Nonempty (Shape n i) := fun _ => ⟨.empty⟩
  choose z off using fun x =>
    pick_offer (cost := cost x) (menu_zero k i) (fun _ _ => clip_bound fine _) fine.ηpos
  refine ⟨fun n => Layout.insert (P n) i b (fun x => z x n), ?_⟩
  filter_upwards [h, eventually_all.mpr off] with u a bnd
  filter_upwards [a, eventually_all.mpr bnd] with n p q
  exact p.insert_block q

lemma early (can : Can k A c i.val j) {B} (le : B ≤ k) : Early k A c i j B := by
  induction B with
  | zero =>
    obtain ⟨P,h⟩ := can
    exact ⟨P, Eventually.of_forall fun _ =>
      h.mono fun _ a => ⟨a, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩⟩
  | succ B ih => exact step fine ⟨B,le⟩ (ih (Nat.le_of_succ_le le))

lemma next (can : Can k A c i.val j) :
    ∀ᶠ u in hyperfilter ℕ, Can k A c (i.val+1) (Function.update j i u) := by
  obtain ⟨P,h⟩ := early fine can le_rfl
  exact (h.filter_mono Nat.hyperfilter_le_atTop).mono fun _ hu =>
    ⟨P, hu.mono fun _ a => a.finish⟩

variable (A c)

lemma along (le : l ≤ g+1) :
    ∀ᶠ s in (axisUF l).toFilter, ∃ j, Can k A c l j ∧ ∀ b, j (Fin.castLE le b) = s b := by
  induction l with
  | zero => exact Eventually.of_forall fun _ => ⟨_, zero k A c (fun _ => 0), fun b => Fin.elim0 b⟩
  | succ l ih =>
    apply eventually_axisUF_succ.mpr
    filter_upwards [ih (Nat.le_of_succ_le le)] with s ⟨j,h,eq⟩
    filter_upwards [next fine (i := ⟨l,le⟩) h] with u can
    refine ⟨_,can,?_⟩
    intro b
    cases b using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact Function.update_self ..
    | cast b =>
      have lt : Fin.castLE le b.castSucc < (⟨l,le⟩ : Axis g) := b.isLt
      rw [Fin.snoc_castSucc, Function.update_of_ne lt.ne]
      exact eq b

lemma eventually_planted :
    ∀ᶠ y in searches g, ∃ P : Plan g y.2 k,
      (Layout.mk (A y.2) y.1 P).Planted (c y.2) (g+1) := by
  apply eventually_findUF.mpr
  filter_upwards [along A c fine le_rfl] with s ⟨j,⟨P,h⟩,eq⟩
  obtain rfl : j = s := funext eq
  exact h.mono fun n a => ⟨P n,a⟩

end Plant

/-! ### Putting it together -/

lemma Stage.funded [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {L R : Type 1} [RankLat L] [RankLat R]
    {j : Scale g} (S : Stage L R n k j) {P : Plan g n k}
    (a : (Layout.mk S.A j P).Planted S.rent (g+1)) : S.Funded :=
  let p := Layout.mk S.A j P
  have h : p.Rich S.rent := a.rich S.env S.input.atlas S.one (S.pays.mono_width S.width)
  have law : ShapeLaw p.A p.j S.f := ⟨S.input.cap, fun _ _ _ {_} hs => S.input.level _ _ _ hs.1⟩
  ⟨p.book, h.book_ok law, h.high_yield⟩

theorem yield_done [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] : HighYield := by
  intro g k fine L R _ _ A c
  filter_upwards [Plant.eventually_planted A c fine] with y ⟨P,h⟩ S atlas rent
  exact S.funded (P := P) (by rw [atlas, rent]; exact h)

/-- Search bound: the integrated gap estimate. -/
public theorem search [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] : Statement :=
  statement_of_yield yield_done

public theorem required : Required :=
  ⟨search⟩

end OAI.NumberTheory.BSD.RADCOM.Find.Search
