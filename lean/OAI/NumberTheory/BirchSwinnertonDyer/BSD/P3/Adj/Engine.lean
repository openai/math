module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Forcing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Orbit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Column

/-!
# Diagonal amplifier

A `Pressure` engine is the consequence we need of the diagonal argument:
every column permissible with a certain budget can be *extended*, with a
fresh marker, by a whole family of rows, at fractional cost. Its budget
dominates its weight on the measured contact. This interface frees the local
jump / recovery argument from any need to handle longer windows or towers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker
open scoped NNReal

attribute [-simp] End.one_def End.mul_def

section Algebra
variable {p : Nat.Primes} {R S : Type*} [Ring R] [Ring S]
variable {L H : WindowActions p R} {F : Profile} {o : Ori}

variable {a b : R}

/-- Free to use a marker and time. -/
structure Free (L : WindowActions p R) (o : Ori) (b : R) : Prop where
  repl (a I) : Commute b (L.marker.repl o a I)
  time (B) : Commute b (L.time B)

namespace Free

lemma tay (h : Free L o b) (a d) : Commute b (L.marker.tay o a d) :=
  h.repl ..

lemma clear (h : L.Clear b) : Free L o b := ⟨h.repl o, h.time⟩

lemma mul (h : Free L o a) (k : Free L o b) : Free L o (a*b) :=
  ⟨fun _ _ => (h.repl ..).mul_left (k.repl ..), fun _ => (h.time _).mul_left (k.time _)⟩

lemma map (h : Free L o a) (f : R →+* S) : Free (L.map f) o (f a) :=
  ⟨fun _ _ => (h.repl ..).map f, fun _ => (h.time _).map f⟩

end Free

structure Fresh (L H : WindowActions p R) (o : Ori) (b : R) : Prop where
  left : Free L o b
  right : Free H o b

structure Inert (L H : WindowActions p R) (b : R) : Prop where
  left : L.Clear b
  right : H.Clear b

lemma row_map (f : R →+* S) (d) (u : Pair F) :
    row (L.map f) (H.map f) o d u = f (row L H o d u) := by simp [row]

lemma Fresh.row_comm (h : Fresh L H o b) (d) (u : Pair F) :
    Commute b (row L H o d u) := (h.right.tay ..).mul_right (h.left.tay ..)

lemma Fresh.mul (h : Fresh L H o a) (k : Fresh L H o b) : Fresh L H o (a * b) :=
  ⟨h.left.mul k.left, h.right.mul k.right⟩

lemma Fresh.map (h : Fresh L H o a) (f : R →+* S) :
    Fresh (L.map f) (H.map f) o (f a) := ⟨h.left.map f, h.right.map f⟩

namespace Inert

lemma fresh (h : Inert L H b) (o) : Fresh L H o b := ⟨.clear h.left, .clear h.right⟩

lemma row_comm (h : Inert L H b) (o d) (u : Pair F) :
    Commute b (row L H o d u) := (h.fresh _).row_comm ..

lemma mul (h : Inert L H a) (k : Inert L H b) : Inert L H (a * b) :=
  ⟨h.left.mul k.left, h.right.mul k.right⟩

lemma pow (h : Inert L H a) (n : ℕ) : Inert L H (a ^ n) :=
  ⟨h.left.pow n, h.right.pow n⟩

lemma add (h : Inert L H a) (k : Inert L H b) : Inert L H (a + b) :=
  ⟨h.left.add k.left, h.right.add k.right⟩

lemma sub (h : Inert L H a) (k : Inert L H b) : Inert L H (a - b) :=
  ⟨h.left.sub k.left, h.right.sub k.right⟩

lemma map (h : Inert L H a) (f : R →+* S) :
    Inert (L.map f) (H.map f) (f a) := ⟨h.left.map f, h.right.map f⟩

end Inert

lemma clear_calm (h : L.Clear b) : L.Calm b :=
  ⟨fun _ => (h.t _).symm, fun _ => (h.time _).symm⟩

private lemma calm_mul (h : L.Calm a) (k : L.Calm b) : L.Calm (a*b) :=
  ⟨fun _ => (h.t _).mul_right (k.t _), fun _ => (h.time _).mul_right (k.time _)⟩

private lemma row_calm (h : L.Joint H) (d) (u : Pair F) :
    L.Calm (row L H o d u) :=
  calm_mul (clear_calm (h.symm.clear_tay _ _ _))
    ⟨fun _ => h.left.t_tay .., fun _ => h.left.time_tay ..⟩

private lemma fresh_row (h : L.Joint H) {v : Ori} (ne : o.marker ≠ v.marker)
    (d) (u : Pair F) : Fresh L H v (row L H o d u) :=
  ⟨Free.mul (.clear (h.symm.clear_tay _ _ _))
    ⟨fun _ _ => h.left.marker.repl_comm ne .., fun _ => (h.left.time_tay ..).symm⟩,
   Free.mul ⟨fun _ _ => h.right.marker.repl_comm ne .., fun _ => (h.right.time_tay ..).symm⟩
    (.clear (h.clear_tay _ _ _))⟩

end Algebra

/-- A funded k² grid plan: m tiles at diagonal depth on each axis.
After extending by a family the budget scales by J/m². -/
structure Plan (B : ℝ) (k : ℕ) where
  d : ℝ
  width : ℚ
  m : ℕ
  J : ℕ
  d_pos : 0 < d
  m_pos : 0 < m
  k_pos : 0 < k
  tiles : m * (4*d) = (width : ℝ)
  fund : Funding B d width J
  ratio : 128 * (J : ℝ) ≤ (k : ℝ)^2

lemma Plan.width_pos {B k} (pl : Plan B k) : 0 < pl.width := by
  have := pl.m_pos; have := pl.d_pos
  apply Rat.cast_pos (K := ℝ) |>.mp
  rw [← pl.tiles]; positivity

section Weight
variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] {V : C}
variable {L H : WindowActions p (End V)} {F : Profile} {o : Ori}

variable {κ : Type} [Fintype κ]

lemma wt_row (h : L.Joint H) (g : κ → End V)
    (fresh : ∀ i, Fresh L H o (g i))
    {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (ha : n * d = o.aperture) (u : Pair F) :
    wt g = (n : ℝ)^2 * wt (fun i => row L H o d u * g i) := by
  rw [wt_marker punit_one h.left.marker o g (fun i => (fresh i).left.repl) hd ha u.a,
    wt_marker punit_one h.right.marker o (fun i => L.marker.tay o u.a d * g i)
      (fun i _ _ => ((h.clear_tay _ _ _).repl ..).mul_left ((fresh i).right.repl ..)) hd ha u.b]
  simp only [row, pow_two, ← mul_assoc]

private lemma wt_diag (h : L.Joint H) (g : κ → End V)
    (fresh : ∀ i, Fresh L H o (g i))
    {B k} (pl : Plan B k) (ha : o.aperture = pl.width) (F : Profile) :
    wt (fun t : κ × Fin pl.J =>
      row L H o (4*pl.d) (Pair.diag F t.2.val) * g t.1) ≤
        pl.J / (pl.m : ℝ)^2 * wt g := by
  apply (wt_groups _).trans
  rw [div_mul_eq_mul_div]
  have := pl.m_pos; have := pl.d_pos
  rw [le_div_iff₀' (by positivity), Finset.mul_sum]
  simp only [← wt_row h g fresh (show 0 ≤ 4*pl.d by positivity) (pl.tiles.trans ha.symm)]
  simp

/-- Engine for extending a test column within a reduced weight budget.
Initial column: event e, itself. -/
structure Pressure (L H : WindowActions p (End V)) (F : Profile) (B : ℝ) (e : End V) where
  joint : L.Joint H
  inert : Inert L H e
  idem : IsIdempotentElem e
  ok {κ : Type} [Fintype κ] : (κ → End V) → ℝ → Prop
  start : ok (fun _ : Unit => e) (rk e.coeHom)
  bound {κ : Type} [Fintype κ] {g : κ → End V} {r} : ok g r → wt g ≤ r
  next {κ σ : Type} [Fintype κ] [Fintype σ] {g : κ → End V} {r}
      (h : ok g r) {k} (pl : Plan B k) (u : σ → Pair F) :
    ∃ o : Ori, o.aperture = pl.width ∧ (∀ i, Fresh L H o (g i)) ∧
      ok (fun t : κ × σ => row L H o pl.d (u t.2) * g t.1) (pl.J / (pl.m : ℝ)^2 * r)

end Weight

-- Keep a common ambient context (e.g. pole hypotheses) on auxiliary lemmas

variable {p : Nat.Primes}
variable {I P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]
  [Finite I] [LinearOrder I]
  [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

local notation "T" => Twist I P Seam
variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A}
  [Q.Additive] [PreservesFiniteLimits Q]
  {c : ℝ} (S : Sounder X Q c)
  {i j : I} (ij : Twins i j) {E : Cut Seam}

local notation "Op" => TowerEnd X (pairAxes p i j)
variable {L H : WindowActions p (TowerEnd X (pairAxes p i j))}

/-- Diagonal input for a pair of window actions. -/
structure Weld (L H : WindowActions p Op) : Prop where
  joint : L.Joint H
  clean : CleanContact S p ij
  shift : ShiftContact S p ij L H
  ink (o) : Nonempty (InkPair L H o)

variable (hE : E.val.Compact)
local notation "rr" => S.rowRank p ij.ne hE
local notation "view" => S.wire p ij.ne hE
variable {κ σ : Type} [Fintype κ] [Fintype σ]
variable {B : ℝ}

omit [PreservesFiniteLimits Q] in
private lemma rr_wt [PreservesFiniteLimits Q]
    {c : ℝ} (S : Sounder X Q c) {i j : I} (ij : Twins i j) {E : Cut Seam}
    (hE : E.val.Compact) {κ : Type} [Fintype κ]
    (s x) (g : κ → TowerEnd X (pairAxes p i j)) :
    S.rowRank p ij.ne hE s x g = wt (fun i => S.wire p ij.ne hE s x (g i)) := rfl

namespace Weld

variable {S ij} (h : Weld S ij L H)
  {k : ℕ} (pl : Plan B k)
  {o : Ori} (ha : o.aperture = pl.width)

private def family (u : σ → Pair E.val) (g : κ → Op) (L H : WindowActions p Op)
    (o : Ori) (d : ℝ) (t : κ × σ) : Op :=
  row L H o d (u t.2) * g t.1

include h ha in
private lemma rr_diag (g : κ → Op) (fresh : ∀ i, Fresh L H o (g i)) (s x) :
    rr s x (family (E := E) (fun t : Fin pl.J => Pair.diag E.val t.val) g L H o (4*pl.d)) ≤
      pl.J / (pl.m : ℝ)^2 * rr s x g := by
  rw [rr_wt S ij, rr_wt S ij]
  simp only [family, map_mul, ← row_map]
  exact wt_diag (h.joint.map _) _ (fun i => (fresh i).map _) pl ha E.val

variable (hb : Bounded E.val B) (u : σ → Pair E.val)

local notation "rows" => fun g => family (E := E) u g L H o pl.d
local notation "ρ" => rent P i j o E.val pl.J

include h ha hb in
private lemma rr_edge (g : κ → Op) (fresh : ∀ i, Fresh L H o (g i))
    (s x) [Epi (S.fromEdge p ij.ne E s x)] :
    rr s x (rows g) ≤ pl.J / (pl.m : ℝ)^2 * rr s x g +
      Fintype.card κ * (pl.J * len (kernel (S.fromEdge p ij.ne E s (x+ρ)))) := by
  obtain ⟨R⟩ := h.ink o
  obtain ⟨m,hm⟩ := R.forcing S ij.ne B (ha.symm ▸ pl.fund) hb hE s x
  apply le_trans _ (add_le_add (h.rr_diag hE pl ha g fresh s x) le_rfl)
  rw [rr_wt S ij, rr_wt S ij]
  simp only [family,map_mul]
  let f (d : ℝ) (a : Pair E.val) := (view s x (row L H o d a)).coeHom
  simpa only [Fintype.card_fin] using! col_batch (fun r => f pl.d (u r))
    (fun r : Fin pl.J => f (4*pl.d) (Pair.diag E.val r.val))
    (S.fromEdge p ij.ne E s x) (S.fromEdge p ij.ne E s (x+ρ)) m
    (fun Z z => ⟨(hm Z z).1,fun hz r => (hm Z z).2 hz (u r)⟩)
    (fun i => (view s x (g i)).coeHom)

omit [PreservesFiniteLimits Q] in
private lemma calm [PreservesFiniteLimits Q]
    {c : ℝ} {S : Sounder X Q c} {i j : I} {ij : Twins i j} {E : Cut Seam}
    {L H : WindowActions p (TowerEnd X (pairAxes p i j))}
    {κ σ : Type} [Fintype κ] [Fintype σ] {B : ℝ} (h : Weld S ij L H)
    {k : ℕ} (pl : Plan B k) {o : Ori} (u : σ → Pair E.val)
    (g : κ → TowerEnd X (pairAxes p i j)) (hg : ∀ i, L.Calm (g i)) (t) :
    L.Calm ((fun g => family (E := E) u g L H o pl.d) g t) :=
  calm_mul (row_calm h.joint ..) (hg _)

include h ha hb in
private lemma rr_rough (g : κ → Op) (fresh : ∀ i, Fresh L H o (g i))
    (hg : ∀ i, L.Calm (g i)) (x : T) :
    ∃ b, ∀ s, rr s x (rows g) ≤ pl.J / (pl.m : ℝ)^2 * rr s x g + b := by
  obtain ⟨v,M,hM⟩ := h.clean.budget hE ρ x
  refine ⟨Fintype.card κ * (pl.J * M), fun s => ?_⟩
  obtain ⟨hv,epi,_,hM'⟩ := hM s
  let y := x + v.val + (window p i s : Cut T).val
  have e {τ : Type} [Fintype τ] (a : τ → Op) (ac : ∀ i, L.Calm (a i)) :
      rr s y a = rr s x a :=
    (h.shift.rowRank_shift hE s _ a ac s).trans (h.clean.rowRank_inc hE s x a v hv)
  rw [← e _ (h.calm pl u g hg), ← e _ hg]
  apply (h.rr_edge hE pl ha hb u g fresh s y).trans
  gcongr

private lemma amplify {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (c / (a-b))
  rw [div_lt_iff₀ (sub_pos.mpr lt)] at hn
  linarith [h n]

include h ha hb in
/-- Diagonal rank amplifier. -/
private lemma rr_extend (g : κ → Op) (fresh : ∀ i, Fresh L H o (g i))
    (hg : ∀ i, L.Calm (g i)) (s x) {r : ℝ}
    (hr : ∀ n : ℕ, rr (n • s) x g ≤ n * r) (n : ℕ) :
    rr (n • s) x (rows g) ≤ n * (pl.J / (pl.m : ℝ)^2 * r) := by
  obtain ⟨b,hb⟩ := h.rr_rough hE pl ha hb u g fresh hg x
  apply amplify (c := b)
  intro m
  apply (h.shift.rowRank_nsmul hE _ _ _ (h.calm pl u g hg) m).trans
  rw [← mul_smul]
  apply (hb _).trans
  refine add_le_add ?_ le_rfl
  apply le_trans (mul_le_mul_of_nonneg_left (hr _) (by positivity))
  rw [Nat.cast_mul]; exact le_of_eq (by ring)

private def Ready (s x) (G : κ → End (S.contact p ij.ne E s x)) (r : ℝ)
    (L H : WindowActions p Op) : Prop :=
  ∃ g : κ → Op, G = (fun i => view s x (g i)) ∧
    (∀ i, L.Calm (g i)) ∧
    (∀ n : ℕ, rr (n • s) x g ≤ n * r) ∧
    ∃ m, ∀ o : Ori, m ≤ o.marker.tag → ∀ i, Fresh L H o (g i)

include h hb in
lemma engine (s x) (e : Op) (he : Inert L H e) (hi : IsIdempotentElem e) :
    Nonempty (Pressure (L.map (view s x)) (H.map (view s x)) E.val B (view s x e)) := by
  refine ⟨⟨h.joint.map _,he.map _,hi.map _,fun G r =>
    Ready (ij := ij) hE s x G r L H,?_,?_,?_⟩⟩
  · refine ⟨fun _ => e,rfl,fun _ => clear_calm he.left,fun n => ?_,0,fun _ _ _ => he.fresh _⟩
    rw [rr_wt S ij, wt_const]
    exact le_of_eq (h.shift.rank_nsmul hE s x e hi (clear_calm he.left) n)
  · rintro κ _ _ r ⟨g,rfl,_,hr,_⟩
    rw [← rr_wt S ij]; simpa using hr 1
  · rintro κ σ _ _ _ r ⟨g,rfl,cg,hr,m,hm⟩ k pl u
    let v := Marker.ori ⟨pl.width,pl.width_pos,m⟩
    refine ⟨v,rfl,fun i => (hm v le_rfl i).map _,_,?_,h.calm (o := v) pl u g cg,
      h.rr_extend hE pl rfl hb u g (hm v le_rfl) cg s x hr,m+1,?_⟩
    · simp only [row_map,family,map_mul]
    · intro w hw t
      have ne : v.marker ≠ w.marker :=
        fun eq => (show v.marker.tag < w.marker.tag from hw).ne (congrArg Marker.tag eq)
      exact (fresh_row h.joint ne ..).mul (hm w (by omega) _)

end Weld
end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
