module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Game
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Taking expansions to completion

Two completion principles:

* nonlinear (`Sheet`): if we can advance at any point, we can mix (using
  finite grids) to get families at every accuracy, then capture evaluated
  data by saturation;
* linear (`Thread`): once the nonlinear family is captured we approximate
  it by good histories, advance to any order over these backgrounds,
  and saturate to get actual data for the linear expansion.

In combining these with matching games we apply them to the **system as a
whole**, not to a single cell.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section

open SmoothBranching.Ultra

set_option genInjectivity false
set_option genSizeOf false

variable {K : Key}

namespace Key

lemma Tighten.trans {T U V : ℝ} (a : K.Tighten T U) (b : K.Tighten U V) :
    K.Tighten T V :=
  ⟨a.large, b.small, b.lt.trans a.lt⟩

lemma Range.room {U : ℝ} (r : K.Range U) : ∃ T, K.Tighten T U :=
  let ⟨T,l,t⟩ := exists_between r.2
  ⟨T, ⟨r.1.trans l.le,t⟩, r, l⟩

lemma Tighten.split {T U : ℝ} (a : K.Tighten T U) :
    ∃ V, K.Tighten T V ∧ K.Tighten V U :=
  let ⟨V,m,l⟩ := exists_between a.lt
  have r : K.Range V := ⟨a.small.1.trans m.le, l.trans a.large.2⟩
  ⟨V, ⟨a.large,r,l⟩, r,a.small,m⟩

lemma slack (pos : 0 < K.fleet.L) : K.Tighten K.middle K.low :=
  have h : K.low < K.middle := mul_lt_mul_of_pos_right (by norm_num) pos
  have m : K.Range K.middle := ⟨h.le,mul_lt_mul_of_pos_right (by norm_num) pos⟩
  ⟨m,⟨le_rfl,h.trans m.2⟩,h⟩

end Key

variable {P R : Type*} [NormedAddCommGroup P]
  [AddCommGroup R]

namespace Sheet

/-- Ability to step at a single point (zero history input for first step). -/
def Advances (S : Sheet P R) (K : Key) : Prop :=
  ∀ {n T U} {p : Hy P} {x : Hist R}, 1 ≤ n → Limited p → K.Tighten T U →
    S.Good n T p x →
    (n = 1 → @x = (fun _ => 0 : Hist R)) →
    ∃ y : Hist R, S.Good (n+1) U p y ∧ S.Shift n U (y-x)

variable [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Module ℝ R]
  {S : Sheet P R}
  (L : S.Laws K)
include L

lemma Laws.clean_restrict {n : ℕ} {T U} {g} {x : HistFam P R}
    (h : S.Clean n T g x) (hn : 1 ≤ n) (tu : K.Tighten T U) :
    S.Clean n U g x :=
  { h with good := fun p hp => L.restrict hn hp tu (h.good p hp) }

lemma Laws.clean_lower {m n : ℕ} {T} {g} {x : HistFam P R}
    (h : S.Clean n T g x) (hm : 3 ≤ m) (le : m ≤ n) (r : K.Range T) :
    S.Clean m T g x :=
  { h with good := fun p hp => L.lower hm le hp r (h.good p hp) }

private lemma family_step (a : S.Advances K)
    {n T U} {g G : Grid P} (hn : 1 ≤ n) (tu : K.Tighten T U) (next : g.Next n G)
    {x : HistFam P R} (h : S.Clean n T g x)
    (init : n = 1 → ∀ [UIdx], x = 0)
    (orig : ∀ [UIdx], x 0 = 0) :
    ∃ y : HistFam P R, (∀ [UIdx], y 0 = 0) ∧ S.Clean (n+1) U G y ∧
      ∀ p : Hy P, Limited p → S.Shift n U (y p - x p) := by
  have step (p : P) :
      ∃ z : Hist R, (p = 0 → ∀ [UIdx], z = 0) ∧
        S.Good (n+1) U p z ∧ S.Shift n U (z - x p) := by
    by_cases hp : p = 0
    · subst p
      refine ⟨0, fun _ => rfl, L.origin (Nat.succ_pos _) tu.small, ?_⟩
      simpa only [orig, sub_self] using L.zero hn tu.small
    · have b : Limited (p : Hy P) := Bound.const _
      obtain ⟨z,both⟩ := a hn b tu (h.good p b) fun e => by
        funext
        rw [init e]; rfl
      exact ⟨z,fun e => (hp e).elim,both⟩
  choose z zo zg zs using step
  let y : HistFam P R := G.mix (fun i => z (G.node i))
  have yo [UIdx] : y 0 = 0 := by
    rw [← G.node_zero]
    unfold y
    rw [G.mix_node, G.node_zero]
    exact zo _ rfl
  have reps : Ev (G.Reps y) := .of_forall (G.reps_mix _)
  have both := L.mix hn tu.small next (L.clean_restrict h hn tu)
    (fun e => .of_forall (init e)) reps
    (fun j => by simp only [y, G.mix_node]; exact zg _)
    (fun j => by simp only [y, G.mix_node]; exact zs _)
  exact ⟨y, yo, ⟨reps, .of_forall yo, fun p hp => (both p hp).1⟩, fun p hp => (both p hp).2⟩

omit L in
private structure Page (S : Sheet P R) (K : Key) (n : ℕ) where
  T : ℝ
  room : K.Tighten T K.middle
  g : Grid P
  x : HistFam P R
  clean : S.Clean n T g x
  init : n = 1 → ∀ [UIdx], x = 0
  orig : ∀ [UIdx], x 0 = 0

omit L in
private def val {n : ℕ} (page : S.Page K n) : Hy (P → R) := K.evalFam page.x

variable (pos : 0 < K.fleet.L)
include pos

private lemma first : Nonempty (S.Page K 1) := by
  let g : Grid P := default
  obtain ⟨T,h⟩ := (Key.slack pos).large.room
  refine ⟨T,h,g,0,⟨.of_forall ?_,.of_forall rfl,?_⟩,fun _ => rfl,rfl⟩
  · intro; exact Grid.Reps.const 0
  · exact fun _ hp => L.initial h.large hp

private lemma next_page (a : S.Advances K)
    {n} (hn : 1 ≤ n) (p : S.Page K n) :
    ∃ q : S.Page K (n+1), ∀ k ≤ n, 5 ≤ n → S.Close k (val p) (val q) := by
  obtain ⟨U,tu,room⟩ := p.room.split
  obtain ⟨G,next⟩ := p.g.exists_next n
  obtain ⟨y,yo,yc,shift⟩ := family_step L a hn tu next p.clean p.init p.orig
  refine ⟨⟨U,room,G,y,yc,by intro h; omega,yo⟩,fun k le high => ?_⟩
  have u := room.trans (Key.slack pos)
  exact L.close high le next
    (L.clean_restrict p.clean hn (tu.trans u)) (L.clean_restrict yc (Nat.succ_pos _) u)
    (fun r hr => L.shrink hn u (shift r hr))

private lemma pages (a : S.Advances K) :
    ∃ p : (n : ℕ) → S.Page K (n+1),
      ∀ n k, k ≤ n+1 → 5 ≤ n+1 → S.Close k (val (p n)) (val (p (n+1))) := by
  choose next h using fun (n : ℕ) => next_page L pos a (Nat.succ_pos n)
  obtain ⟨p₀⟩ := first L pos
  exact ⟨Nat.rec p₀ next, fun n => h n _⟩

lemma capture (a : S.Advances K) : ∃ u : Hy (P → R), S.Captured K u := by
  obtain ⟨p,step⟩ := pages L pos a
  let v (n : ℕ) : Hy (P → R) := val (p (n+4))
  have close {k n} (h : k ≤ n) : S.Close k (v k) (v n) := by
    induction h with
    | refl => exact (L.equivalence k).refl _
    | @step j hj ih =>
      exact (L.equivalence k).trans ih (step (j+4) k (Nat.le_trans hj (by omega)) (by omega))
  have tests (k : ℕ) : Plateau (fun u : Hy (P → R) =>
      Ev (u 0 = 0) ∧ S.Rate k u ∧ S.Close k (v k) u) :=
    (Plateau.ev (fun u => u 0 = 0)).and ((L.plateau_rate k).and (L.plateau_close k _))
  obtain ⟨u,hu⟩ := Plateau.diag tests (fun n => by
    refine ⟨v n,fun k h => ⟨.of_forall ?_,?_, close h⟩⟩
    · intro
      change (p _).x 0 _ = _
      rw [(p _).orig]; rfl
    · let q := p (n+4)
      have c := L.clean_restrict q.clean (by omega) (q.room.trans (Key.slack pos))
      exact L.eval (by omega) (by omega) c)
  refine ⟨u,(hu 0).1, fun k => (hu k).2.1, ?_⟩
  intro n hn
  let q := p (n+4)
  have c := L.clean_restrict q.clean (by omega) q.room
  exact ⟨_,_,L.clean_lower c hn (by omega) q.room.small, fun k h =>
    (L.equivalence k).trans ((L.equivalence k).symm (close h)) (hu k).2.2⟩

end Sheet

namespace Thread

variable {A : Type*}

omit [NormedAddCommGroup P] [AddCommGroup R] in
/-- Ability to step for an active history over a fixed background. -/
def Advances (L : Thread R A) (S : Sheet P R) (K : Key) (start : ℕ) (p : Hy P) : Prop :=
  ∀ {n T U} {bg : Hist R} {x : Hist A}, start ≤ n → K.Tighten T U →
    S.Good (n+1) T p bg → L.Good n T bg x →
    ∃ y : Hist A, L.Good (n+1) U bg y

variable [Zero A] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [Module ℝ R]
  {L : Thread R A} {S : Sheet P R} {start : ℕ} {p : Hy P}
  (s : S.Laws K) (l : L.Laws S K start p)
  (a : L.Advances S K start p)
  (hp : Limited p)
  (bs : 2 ≤ start)
include s l a hp bs

private lemma step_to {bg : Hist R} {n T U}
    (hn : start ≤ n) (tu : K.Tighten T U) (g : S.Good (n+1) T p bg) :
    ∃ y : Hist A, L.Good n U bg y := by
  induction n, hn using Nat.le_induction generalizing U with
  | base =>
    exact ⟨0,l.initial tu.small (s.restrict (by omega) hp tu g)⟩
  | succ n hn ih =>
    obtain ⟨V,tv,vu⟩ := tu.split
    have r := s.lower (show 3 ≤ n+1 by omega) (Nat.le_succ _) hp tu.large g
    obtain ⟨x,hx⟩ := ih tv r
    exact a hn vu (s.restrict (by omega) hp tv r) hx

lemma capture (pos : 0 < K.fleet.L)
    {u : Hy (P → R)} (c : S.Captured K u) :
    ∃ v : Hy A, L.AllRates (u p) v := by
  have tests (k : ℕ) : Plateau (fun z : Hy ((P → R) × A) =>
      (Ev (z.1 0 = 0) ∧ S.Rate k z.1 ∧ S.Close k u z.1) ∧ L.Rate k (z.1 p) z.2) :=
    (((Plateau.ev fun u => u 0 = 0).and ((s.plateau_rate k).and
      (s.plateau_close k u))).pull Prod.fst).and
      ((l.plateau_rate k).pull fun z => (z.1 p,z.2))
  obtain ⟨z,hz⟩ := Plateau.diag tests (fun n => by
    let m := n + start + 5
    have hn : n ≤ m := by unfold m; omega
    have hs : start ≤ m := by unfold m; omega
    have high : 5 ≤ m := by unfold m; omega
    obtain ⟨g,x,h,near⟩ := c.approximate (m+1) (by omega)
    have d := Key.slack pos
    obtain ⟨y,hy⟩ := step_to s l a hp bs hs d (h.good p hp)
    have res := s.clean_restrict h (by omega) d
    refine ⟨(K.evalFam x,y K.ω.a),fun k hk => ⟨⟨?_,?_,?_⟩,?_⟩⟩
    · exact h.origin.mono fun e => congrFun e _
    · exact s.eval (by omega) (by omega) res
    · exact (s.equivalence k).symm (near k (by omega))
    · exact l.eval hs high (hk.trans hn) res hy)
  have cz : S.Captured K z.1 := by
    refine ⟨(hz 0).1.1, fun k => (hz k).1.2.1, ?_⟩
    intro n hn
    obtain ⟨g,x,h,near⟩ := c.approximate n hn
    exact ⟨_,_,h,fun k hk => (s.equivalence k).trans (near k hk) (hz k).1.2.2⟩
  exact ⟨z.2,l.stable cz c (fun k => (s.equivalence k).symm (hz k).1.2.2) (fun k => (hz k).2)⟩

end Thread

/-! ## Matching -/

namespace Key

section
variable {i : Fin K.count} {T : ℝ} {n : ℕ} {S S' : Hy View}

lemma SendF.change {f : Hy MeanFn} (h : K.SendF i T n S f) (he : Ev (S = S')) :
    K.SendF i T n S' f :=
  { h with
    edge := by
      filter_upwards [h.edge, he] with _ hh he
      rw [← he]
      exact hh }

lemma PhaseAt.change {s} {g : Hy MeanFn} {ψ : Hy PhaseFn}
    (h : K.PhaseAt i T S s g ψ) (he : Ev (S = S')) :
    K.PhaseAt i T S' s g ψ :=
  { h with
    eqn := by
      filter_upwards [h.eqn, he] with _ hh he
      rw [← he]
      exact hh }

lemma WaveDriven.change {s} {B : Hy WaveFn} (h : K.WaveDriven i T n S s B) (he : Ev (S = S')) :
    K.WaveDriven i T n S' s B :=
  { h with
    eqn := by
      filter_upwards [h.eqn, he] with _ hh he
      rw [← he]
      exact hh }

end

variable {T : ℝ} {n : ℕ} {s : Stage} {C : Cast K.count}
variable {S S' : Slot K → Hy View}
variable {winE : (Slot K → Hist View) → Prop} {winI : Slot K → Hist View → Prop}

private lemma match_free (he : ∀ q, Ev (S q = S' q))
    (ins : ∀ q : Slot K, K.IFree q.1 T n (C.role q.1 q.2) (S q) (winI q))
    (ext : K.EFree T n C S' winE) :
    ∃ u : Slot K → Hist View, winE u ∧ ∀ q, winI q (u q) := by
  unfold IFree at ins
  choose f hf wins using ins
  obtain ⟨g,hg,use⟩ := ext f fun q => (hf q).change (he q)
  choose ψb ψo hb ho hw using fun q => wins q (g q) (hg q)
  exact ⟨_, use ψb ψo (fun q => (hb q).change (he q)) (fun q => (ho q).change (he q)), hw⟩

private lemma match_drive (he : ∀ q, Ev (S q = S' q))
    (ins : ∀ q : Slot K, K.IDrive q.1 T n (S q) (winI q))
    (ext : K.EDrive T n S' winE) :
    ∃ u : Slot K → Hist View, winE u ∧ ∀ q, winI q (u q) := by
  obtain ⟨B,hB,use⟩ := ext
  choose O hO hw using fun q => ins q (B q) ((hB q).change ((he q).mono Eq.symm))
  exact ⟨_, use O (fun q => (hO q).change (he q)), hw⟩

private lemma match_send
    (ins : ∀ q : Slot K, K.ISend q.1 T n (winI q))
    (ext : K.EReceive T n winE) :
    ∃ u : Slot K → Hist View, winE u ∧ ∀ q, winI q (u q) := by
  unfold ISend at ins
  choose O hO hw using ins
  exact ⟨_, ext O hO, hw⟩

variable {ρ : Slot K → Receipt} {χ : Exchange K} {Γ : Fin K.count → Hy WaveFn}

private lemma match_pin (he : ∀ q, Ev (S q = S' q))
    (hT : K.Range T) (med : Mediates K ρ χ)
    (ins : ∀ q : Slot K, K.IPin q.1 T n (C.role q.1 q.2) (Γ q.1) (ρ q) (S q) (winI q))
    (ext : K.EPin T n C Γ χ S' winE) :
    ∃ u : Slot K → Hist View, winE u ∧ ∀ q, winI q (u q) := by
  unfold IPin at ins
  choose f ψp hf hp clear wins using ins
  have exchange := ext f ψp (fun q => (hf q).change (he q)) (fun q => (hp q).regular) clear
  obtain ⟨d,⟨hb,use⟩,hd⟩ := med T hT f ψp _
    (fun q => (hf q).regular) (fun q => (hp q).regular) exchange
  choose ψo B ho hB hw using fun q =>
    wins q (d q) (hd q) ((hb q).change ((he q).mono Eq.symm))
  exact ⟨_, use ψo B (fun q => (ho q).change (he q)) hB, hw⟩

lemma meet (he : ∀ q, Ev (S q = S' q)) (hT : K.Range T)
    (med : C.kind = .pin → Mediates K ρ χ)
    (ins : ∀ q : Slot K, K.IGame q.1 T n s (C.role q.1 q.2) (Γ q.1) (ρ q) (S q) (winI q))
    (ext : K.EGame T n s C Γ χ S' winE) :
    ∃ u : Slot K → Hist View, winE u ∧ ∀ q, winI q (u q) := by
  have kind (i) (b) : (C.role i b).kind = C.kind := rfl
  cases s with
  | a =>
    by_cases even : Even n
    · by_cases pin : C.kind = .pin
      · simp only [IGame, EGame, kind, even, pin, ↓reduceIte] at ins ext
        exact match_pin he hT (med pin) ins ext
      · simp only [IGame, EGame, kind, even, pin, ↓reduceIte] at ins ext
        exact match_free he ins ext
    · simp only [IGame, EGame, ite_eq_right even] at ins ext
      exact ⟨_,ext,ins⟩
  | b =>
    by_cases eq : n = 2
    · simp only [IGame, EGame, ite_eq_left eq] at ins ext
      exact ⟨_,ext,ins⟩
    · simp only [IGame, EGame, ite_eq_right eq] at ins ext
      exact match_drive he ins ext
  | c =>
    by_cases eq : n = 2
    · simp only [IGame, EGame, ite_eq_left eq] at ins ext
      exact ⟨_,ext,ins⟩
    · simp only [IGame, EGame, ite_eq_right eq] at ins ext
      exact match_send ins ext

end Key

namespace Session

/-- From single-game matching to compatible ends of sessions. -/
lemma meet {Q M : Type*} [Fintype Q]
    {ie : ℝ → ((Q → M) → Prop) → Prop} {ii : Q → ℝ → (M → Prop) → Prop}
    {fe : (d : ℕ) → (Fin (d+1) → Q → M) → Prop}
    {fi : Q → (d : ℕ) → (Fin (d+1) → M) → Prop}
    (ins : ∀ q, Session (ii q) (fi q)) (ext : Session ie fe)
    (step : ∀ ℓ {winI : Q → M → Prop} {winE : (Q → M) → Prop},
      (∀ q, ii q ℓ (winI q)) → ie ℓ winE →
      ∃ u, winE u ∧ ∀ q, winI q (u q)) :
    ∃ d u, fe d u ∧ ∀ q, fi q d (fun j => u j q) := by
  obtain ⟨de,we,pe,se⟩ := ext
  unfold Session at ins
  choose di wi pi si using ins
  let d := max de (Finset.univ.sup di)
  have hi (q) : di q ≤ d :=
    le_trans (Finset.le_sup (f := di) (Finset.mem_univ q)) (le_max_right ..)
  choose u ue ui using fun j : Fin (d+1) =>
    step j.val (fun q => pi q j.val) (pe j.val)
  exact ⟨d,u,se d (le_max_left ..) u ue, fun q => si q d (hi q) _ (fun j => ui j q)⟩

end Session

end

end

/-!
# The matching engine

Run all cells simultaneously:

* view a product of cells with matching built in as a single sheet,
  whose laws descend from those of each cell;
* similarly for threads;
* show the cell games imply the sheet and thread advancement hypotheses.

This lets us use the completion results in Solo to obtain matched solutions;
see `Company.build`, `Company.respond`.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section

open SmoothBranching.Ultra

set_option genInjectivity false
set_option genSizeOf false

lemma limited_iff {P : Type*} [NormedAddCommGroup P] (p : Hy P) :
    Limited p ↔ ∃ n : ℕ, Ev (‖p‖ ≤ n) := by
  unfold Limited Bound
  simp only [abs_norm, abs_one, mul_one]
  constructor
  · rintro ⟨c, _, hc⟩
    obtain ⟨n,e⟩ := exists_nat_gt c
    exact ⟨n,hc.mono fun h => h.trans e.le⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,by positivity,h.mono fun le => le.trans (le_add_of_nonneg_right zero_le_one)⟩

lemma plateau_unlimited {P : Type*} [NormedAddCommGroup P] :
    Plateau (fun p : Hy P => ¬Limited p) := by
  refine ⟨fun n p => ¬‖p‖ ≤ n, fun p => ?_⟩
  simp only [limited_iff, not_exists, ev_not]

/-- Company of cells. -/
structure Company (K : Key) (P E I J : Type) [AddCommGroup E] [AddCommGroup I]
    [Module ℝ E] [Module ℝ I] where
  ext : ECell K P E J
  inn : Fin K.count → ICell P I
  nl : Hy P → J
  nonlinear : Hy P → Chorus K.count
  seed : Fin K.count → Hy WaveFn

namespace Company

variable {K : Key} {P E I J : Type} [AddCommGroup E] [AddCommGroup I]
  [Module ℝ E] [Module ℝ I] (d : Company K P E I J)

/-- Product raw data. -/
abbrev Raw (_ : Company K P E I J) := E × (Fin K.count → I)

abbrev Pair := Bool → d.Raw

def out (i : Fin K.count) : d.Raw →ₗ[ℝ] View :=
  d.ext.view i ∘ₗ LinearMap.fst ..

def into (i : Fin K.count) : d.Raw →ₗ[ℝ] View :=
  (d.inn i).view ∘ₗ LinearMap.proj i ∘ₗ LinearMap.snd ..

/-- Matching. -/
def Met (x : Hy d.Raw) : Prop :=
  ∀ i, Ev (K.Face i K.low (d.into i x) (d.out i x))

/-- Matching histories. -/
def Meet (T : ℝ) (x : Hist d.Raw) : Prop :=
  ∀ i, K.Seen i T (fun b => d.into i (x b)) (fun b => d.out i (x b))

lemma met_plateau : Plateau d.Met :=
  Plateau.countable fun i => Plateau.ev fun x => K.Face i K.low (d.into i x) (d.out i x)

lemma meet_mono {T U} {x : Hist d.Raw} (h : d.Meet T x) (le : U ≤ T) : d.Meet U x :=
  fun i => (h i).restrict le

lemma meet_zero (T : ℝ) : d.Meet T 0 :=
  fun i => .of_ev (.of_forall fun _ => (map_zero (d.into i)).trans (map_zero (d.out i)).symm)

lemma met_eval {x : Hist d.Raw} (h : d.Meet K.low x) : d.Met (x K.ω.a) :=
  fun i => (h i).eval

def Ready (p : Hy P) (n : ℕ) (s : Stage) (T : ℝ) (x : Hist d.Raw) : Prop :=
  d.ext.Ready (d.nl p) n s T 0 (fun b _ => (x b).1) ∧
  (∀ i, (d.inn i).Ready ((d.nonlinear p).role i) n s T 0 (fun b => (x b).2 i)) ∧
  d.Meet T x

def Shift (n : ℕ) (T : ℝ) (x : Hist d.Raw) : Prop :=
  d.ext.Shift n T (fun b => (x b).1) ∧
  ∀ i, (d.inn i).Shift n T (fun b => (x b).2 i)

def sheet [NormedAddCommGroup P] : Sheet P d.Raw where
  Good n T p := d.Ready p n .a T
  Shift := d.Shift
  Rate k u :=
    d.ext.NRate k (fun p => (u p).1) ∧
    (∀ i, (d.inn i).NRate k (fun p => (u p).2 i)) ∧
    ∀ p : Hy P, Limited p → d.Met (u p)
  Close k u v :=
    d.ext.Close k (fun p => (u p).1) (fun p => (v p).1) ∧
    ∀ i, (d.inn i).Close k (fun p => (u p).2 i) (fun p => (v p).2 i)

def Primed (j : J) (C : Cast K.count) (n : ℕ) (s : Stage) (T : ℝ) (bg : Hist d.Raw)
    (x : Hist d.Pair) : Prop :=
  d.ext.Ready j n s T (fun b => (bg b).1) (fun b r => (x b r).1) ∧
  (∀ q : Slot K, (d.inn q.1).Ready (C.role q.1 q.2) n s T
    (fun b => (bg b).2 q.1) (fun b => (x b q.2).2 q.1)) ∧
  (∀ r, d.Meet T (fun b => x b r)) ∧
  (n = C.kind.start → s = .a → Ev (x = 0))

def thread (j : J) (C : Cast K.count) : Thread d.Raw d.Pair where
  Good n := d.Primed j C n .a
  Rate k u v :=
    d.ext.LRate j k u.1 (fun r => (v r).1) ∧
    (∀ q : Slot K, (d.inn q.1).LRate (C.role q.1 q.2) k (u.2 q.1) ((v q.2).2 q.1)) ∧
    ∀ r, d.Met (v r)

/-! ## Play one stage -/

private lemma keep_meet {T} {x y : Hist d.Raw} (hx : d.Meet T x)
    (h : d.Meet T (y-x)) : d.Meet T y := by
  intro i
  filter_upwards [hx i,h i] with _ h h' b hb
  have add := (h' b hb).add (h b hb)
  rw [← map_add, ← map_add, Pi.sub_apply, sub_add_cancel] at add
  exact add

private lemma stage (core : K.Core)
    {ρ : Slot K → Receipt} {χ : Exchange K}
    {j : J} {C : Cast K.count} {n : ℕ} {s : Stage} {T}
    {bg : Hist d.Raw} {x : Hist d.Pair}
    (hT : K.Range T) (hb : d.Meet T bg) (hx : ∀ r, d.Meet T (fun b => x b r))
    (med : C.kind = .pin → Mediates K ρ χ)
    (outer : d.ext.Plays d.seed j C χ n s T (fun b => (bg b).1)
      (fun b r => (x b r).1))
    (inner : ∀ q : Slot K, (d.inn q.1).Plays K q.1 (d.seed q.1) (C.role q.1 q.2)
      (ρ q) n s T (fun b => (bg b).2 q.1) (fun b => (x b q.2).2 q.1)) :
    ∃ y : Hist d.Pair,
      d.ext.Ready j (s.nextRow n) s.next T (fun b => (bg b).1) (fun b r => (y b r).1) ∧
      (∀ q : Slot K, (d.inn q.1).Ready (C.role q.1 q.2) (s.nextRow n) s.next T
        (fun b => (bg b).2 q.1) (fun b => (y b q.2).2 q.1)) ∧
      (∀ r, (C.kind = .nonlinear → r = false) → d.Meet T (fun b => y b r)) ∧
      (C.kind = .nonlinear → ECell.Twin (fun b r => (y b r).1) ∧
        d.Shift n T (fun b => y b false - x b false)) := by
  obtain ⟨_,_,⟨o,hout,sout,vout⟩,hi⟩ := Session.meet inner outer
    (fun _ _ _ ig eg => Key.meet
      (fun q => core.radar_congr hT (hb q.1) (hx q.2 q.1) _ _ _) hT med ig eg)
  choose u hin sin' vin using hi
  refine ⟨(fun b r => (o b r, fun i => u (i,r) b)), hout, hin, ?_, ?_⟩
  · intro r hr
    apply d.keep_meet (hx r)
    exact fun i => (vin (i,r)).trans (vout (i,r) hr).symm
  · exact fun h => ⟨(sout h).1, (sout h).2, fun i => sin' (i,false) h⟩

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

structure Builds : Prop where
  core : K.Core
  kind (p : Hy P) : Limited p → (d.nonlinear p).kind = .nonlinear
  outer : d.ext.Builds d.seed d.nl d.nonlinear
  inner (i : Fin K.count) : (d.inn i).Builds K i (d.seed i) (fun p => (d.nonlinear p).role i)

structure Responds (j : J) (C : Cast K.count) (ρ : Slot K → Receipt) (χ : Exchange K) (p : Hy P) :
    Prop where
  limited : Limited p
  kind : C.kind ≠ .nonlinear
  med : C.kind = .pin → Mediates K ρ χ
  outer : d.ext.Responds d.seed d.nl p j C χ
  inner (q : Slot K) :
    (d.inn q.1).Responds K q.1 (d.seed q.1) (fun p => (d.nonlinear p).role q.1) p (C.role q.1 q.2) (ρ q)

/-! ## Sheet laws -/

private lemma reps_out {g : Grid P} {x : HistFam P d.Raw} (h : Ev (g.Reps x)) :
    Ev (g.Reps fun p b => (x p b).1) :=
  h.mono fun e => .pi fun b => (e.apply b).map (LinearMap.fst ℝ E _)

private lemma reps_in (i : Fin K.count)
    {g : Grid P} {x : HistFam P d.Raw} (h : Ev (g.Reps x)) :
    Ev (g.Reps fun p b => (x p b).2 i) :=
  h.mono fun e => .pi fun b => ((e.apply b).map (LinearMap.snd ℝ E _)).apply i

section
variable {n : ℕ} {T : ℝ} {g : Grid P} {x : HistFam P d.Raw}

private lemma clean_out (h : d.sheet.Clean n T g x) :
    (d.ext.sheet d.nl).Clean n T g (fun p b => (x p b).1) :=
  ⟨d.reps_out h.reps, h.origin.mono fun e =>
    funext fun b => congrArg Prod.fst (congrFun e b), fun p hp => (h.good p hp).1⟩

private lemma clean_in (i : Fin K.count) (h : d.sheet.Clean n T g x) :
    ((d.inn i).sheet (fun p => (d.nonlinear p).role i)).Clean n T g (fun p b => (x p b).2 i) :=
  ⟨d.reps_in i h.reps, h.origin.mono fun e =>
    funext fun b => congrArg (fun z => z.2 i) (congrFun e b), fun p hp => (h.good p hp).2.1 i⟩

private lemma meet_reps (h : Ev (g.Reps x)) (l : ∀ j, d.Meet T (x (g.node j)))
    (p : Hy P) : d.Meet T (x p) := by
  intro i
  have all : Ev (∀ j b, SmallB K.ω.a b →
      K.Face i T (d.into i (x (g.node j) b)) (d.out i (x (g.node j) b))) :=
    eventually_all.mpr fun j => l j i
  filter_upwards [h,all] with _ e hall b hb
  replace e := e.apply b
  refine Eq.mp (congrArg₂ (K.Face i T) ((e.map (d.into i)) p) ((e.map (d.out i)) p)) ?_
  exact .sum fun j _ => (hall j b hb).smul _

end

section
variable (b : d.Builds)
include b

private lemma mix {n T} {g G : Grid P} {x y : HistFam P d.Raw}
    (hn : 1 ≤ n) (hT : K.Range T) (next : g.Next n G)
    (hx : d.sheet.Clean n T g x) (init : n = 1 → Ev (x = 0))
    (hy : Ev (G.Reps y))
    (good : ∀ j, d.sheet.Good (n+1) T (G.node j) (y (G.node j)))
    (shift : ∀ j, d.Shift n T (y (G.node j) - x (G.node j)))
    (p : Hy P) (hp : Limited p) :
    d.sheet.Good (n+1) T p (y p) ∧ d.Shift n T (y p - x p) := by
  have o := b.outer.laws.mix hn hT next (d.clean_out hx)
    (fun e => (init e).mono fun l => funext fun z => funext fun r =>
      congrArg Prod.fst (congrFun (congrFun l z) r))
    (d.reps_out hy) (fun j => (good j).1) (fun j => (shift j).1) p hp
  have a (i) := (b.inner i).laws.mix hn hT next (d.clean_in i hx)
    (fun e => (init e).mono fun l => funext fun z => funext fun r =>
      congrArg (fun w => w.2 i) (congrFun (congrFun l z) r))
    (d.reps_in i hy) (fun j => (good j).2.1 i) (fun j => (shift j).2 i) p hp
  exact ⟨⟨o.1, fun i => (a i).1, d.meet_reps hy (fun j => (good j).2.2) p⟩,
    o.2, fun i => (a i).2⟩

private lemma equiv (k : ℕ) : Equivalence (d.sheet.Close k) :=
  let o := b.outer.laws.equivalence k
  let a (i) := (b.inner i).laws.equivalence k
  { refl := fun _ => ⟨o.refl _, fun i => (a i).refl _⟩
    symm := fun h => ⟨o.symm h.1, fun i => (a i).symm (h.2 i)⟩
    trans := fun h l => ⟨o.trans h.1 l.1, fun i => (a i).trans (h.2 i) (l.2 i)⟩ }

private lemma plateau_rate (k : ℕ) : Plateau (d.sheet.Rate k) := by
  apply Plateau.and
  · exact (b.outer.laws.plateau_rate k).pull fun (u : P → d.Raw) p => (u p).1
  apply Plateau.and
  · apply Plateau.countable
    exact fun i => ((b.inner i).laws.plateau_rate k).pull fun (u : P → d.Raw) p => (u p).2 i
  apply Plateau.all
  apply Plateau.imp
  · exact plateau_unlimited.pull Prod.snd
  · exact d.met_plateau.pull fun z : (P → d.Raw) × P => z.1 z.2

private lemma plateau_close (k : ℕ) (u : Hy (P → d.Raw)) : Plateau (d.sheet.Close k u) := by
  apply Plateau.and
  · exact (b.outer.laws.plateau_close k (fun p => (u p).1)).pull fun (v : P → d.Raw) p => (v p).1
  apply Plateau.countable
  exact fun i =>
    ((b.inner i).laws.plateau_close k (fun p => (u p).2 i)).pull fun (v : P → d.Raw) p => (v p).2 i

lemma laws : d.sheet.Laws K :=
  let o := b.outer.laws
  let a (i) := (b.inner i).laws
  { origin := fun h r => ⟨o.origin h r, fun i => (a i).origin h r, d.meet_zero _⟩
    initial := fun r p => ⟨o.initial r p, fun i => (a i).initial r p, d.meet_zero _⟩
    restrict := fun h p t g =>
      ⟨o.restrict h p t g.1, fun i => (a i).restrict h p t (g.2.1 i),
        d.meet_mono g.2.2 t.lt.le⟩
    lower := fun h le p r g =>
      ⟨o.lower h le p r g.1, fun i => (a i).lower h le p r (g.2.1 i), g.2.2⟩
    zero := fun h r => ⟨o.zero h r, fun i => (a i).zero h r⟩
    add := fun h r x y => ⟨o.add h r x.1 y.1, fun i => (a i).add h r (x.2 i) (y.2 i)⟩
    shrink := fun h t x => ⟨o.shrink h t x.1, fun i => (a i).shrink h t (x.2 i)⟩
    mix := d.mix b
    eval := fun h le c =>
      ⟨o.eval h le (d.clean_out c), fun i => (a i).eval h le (d.clean_in i c),
        fun p hp => d.met_eval (c.good p hp).2.2⟩
    close := fun h le next x y s =>
      ⟨o.close h le next (d.clean_out x) (d.clean_out y) (fun p hp => (s p hp).1), fun i =>
        (a i).close h le next (d.clean_in i x) (d.clean_in i y) (fun p hp => (s p hp).2 i)⟩
    equivalence := d.equiv b
    plateau_rate := d.plateau_rate b
    plateau_close := d.plateau_close b }

/-! ## Sheet advancement -/

private lemma kick {T} {p : Hy P} (hT : K.Range T) (hp : Limited p) :
    ∃ x : Hist d.Raw, d.Ready p 2 .a T x ∧ d.Shift 1 T x := by
  obtain ⟨o,go,so,ho⟩ := b.outer.kick hT hp
  choose u gi si hi using fun i => (b.inner i).kick hT hp
  exact ⟨(fun t => (o t,fun i => u i t)), ⟨go,gi,fun i => (hi i).trans (ho i).symm⟩, so,si⟩

private lemma advance_stage {T U n s} {p : Hy P} {x : Hist d.Raw}
    (hn : 2 ≤ n) (hp : Limited p) (tu : K.Tighten T U) (g : d.Ready p n s T x) :
    ∃ y : Hist d.Raw, d.Ready p (s.nextRow n) s.next U y ∧ d.Shift n U (y-x) := by
  have k : (d.nonlinear p).dup.kind = .nonlinear := b.kind p hp
  have np : (d.nonlinear p).dup.kind ≠ .pin := by rw [k]; decide
  let ρ : Slot K → Receipt := fun _ _ _ _ _ => True
  let χ : Exchange K := fun _ _ _ _ => True
  obtain ⟨y,yo,yi,m,h⟩ := d.stage b.core (C := (d.nonlinear p).dup)
    (ρ := ρ) (x := fun t _ => x t) tu.small (d.meet_zero _)
    (fun _ => d.meet_mono g.2.2 tu.lt.le) (fun pin => (np pin).elim)
    (b.outer.plays χ hn hp tu (x := fun t => (x t).1) g.1)
    (fun q => (b.inner q.1).plays (ρ q) hn hp tu (g.2.1 q.1))
  obtain ⟨twin,shift⟩ := h k
  refine ⟨(fun t => y t false), ⟨?_, fun i => yi (i,false), m false (fun _ => rfl)⟩, shift⟩
  have eq : (fun t r => (y t r).1 : Hist (Bool → E)) =
      (fun t _ => (y t false).1 : Hist (Bool → E)) := by
    funext _ t r; exact twin t r
  exact eq ▸ yo

lemma advances : d.sheet.Advances K := by
  intro n T U p x one hp tu g init
  rcases one.eq_or_lt with eq | two
  · subst n
    have e := init rfl
    subst x
    obtain ⟨y,h,s⟩ := d.kick b tu.small hp
    refine ⟨y,h,?_⟩
    change d.Shift 1 U (y - 0)
    simpa only [sub_zero] using s
  obtain ⟨V,tv,vu⟩ := tu.split
  obtain ⟨W,vw,wu⟩ := vu.split
  obtain ⟨y,h,hy⟩ := d.advance_stage b two hp tv g
  obtain ⟨z,h,hz⟩ := d.advance_stage b two hp vw h
  obtain ⟨w,h,hw⟩ := d.advance_stage b two hp wu h
  refine ⟨w,h,?_⟩
  have l := d.laws b
  simpa only [sub_add_sub_cancel] using l.add one tu.small hw
    (l.add one tu.small (l.shrink one wu hz) (l.shrink one vu hy))

theorem build : ∃ u : Hy (P → d.Raw), d.sheet.Captured K u :=
  Sheet.capture (d.laws b) b.core.geometry.L_pos (d.advances b)

end

/-! ## Projection of captured solutions -/

section
variable {u : Hy (P → d.Raw)}

lemma captured_out (c : d.sheet.Captured K u) :
    (d.ext.sheet d.nl).Captured K (fun p => (u p).1) where
  origin := c.origin.mono fun e => congrArg Prod.fst e
  rate k := (c.rate k).1
  approximate n hn :=
    let ⟨_,_,h,l⟩ := c.approximate n hn
    ⟨_,_,d.clean_out h,fun k le => (l k le).1⟩

lemma captured_in (i : Fin K.count) (c : d.sheet.Captured K u) :
    ((d.inn i).sheet (fun p => (d.nonlinear p).role i)).Captured K (fun p => (u p).2 i) where
  origin := c.origin.mono fun e => congrArg (fun z => z.2 i) e
  rate k := (c.rate k).2.1 i
  approximate n hn :=
    let ⟨_,_,h,l⟩ := c.approximate n hn
    ⟨_,_,d.clean_in i h,fun k le => (l k le).2 i⟩

lemma captured_met (c : d.sheet.Captured K u) {p : Hy P} (hp : Limited p) :
    d.Met (u p) :=
  (c.rate 0).2.2 p hp

end

/-! ## Threads -/

section
variable {j : J} {C : Cast K.count} {x : Hy d.Raw} {v : Hy d.Pair}
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

lemma rates_out (h : (d.thread j C).AllRates x v) :
    (d.ext.thread j).AllRates x.1 (fun r => (v r).1) :=
  fun k => (h k).1

lemma rates_in (q : Slot K) (h : (d.thread j C).AllRates x v) :
    ((d.inn q.1).thread (C.role q.1 q.2)).AllRates (x.2 q.1) ((v q.2).2 q.1) :=
  fun k => (h k).2.1 q

lemma rates_met (h : (d.thread j C).AllRates x v) (r : Bool) : d.Met (v r) :=
  (h 0).2.2 r

end

variable (b : d.Builds) {j : J} {C : Cast K.count} {ρ : Slot K → Receipt} {χ : Exchange K}
  {p : Hy P} (a : d.Responds j C ρ χ p)
include a

lemma thread_laws : (d.thread j C).Laws d.sheet K C.kind.start p where
  initial t bg :=
    ⟨a.outer.laws.initial t bg.1, fun q => (a.inner q).laws.initial t (bg.2.1 q.1),
      (fun _ => d.meet_zero _), (fun _ _ => .of_forall rfl)⟩
  eval hn high le x y :=
    ⟨a.outer.laws.eval hn high le (d.clean_out x) y.1, fun q =>
      (a.inner q).laws.eval hn high le (d.clean_in q.1 x) (y.2.1 q),
      fun r => d.met_eval (y.2.2.1 r)⟩
  plateau_rate k := by
    apply Plateau.and
    · exact (a.outer.laws.plateau_rate k).pull fun z : d.Raw × d.Pair =>
        (z.1.1, fun r => (z.2 r).1)
    apply Plateau.and
    · apply Plateau.countable
      exact fun q => ((a.inner q).laws.plateau_rate k).pull fun z : d.Raw × d.Pair =>
        (z.1.2 q.1, (z.2 q.2).2 q.1)
    · apply Plateau.countable
      exact fun r => d.met_plateau.pull fun z : d.Raw × d.Pair => z.2 r
  stable c c' close h :=
    fun k =>
      ⟨a.outer.laws.stable (d.captured_out c) (d.captured_out c')
          (fun n => (close n).1) (d.rates_out h) k,
        fun q => (a.inner q).laws.stable (d.captured_in q.1 c) (d.captured_in q.1 c')
          (fun n => (close n).2 q.1) (d.rates_in q h) k,
        d.rates_met h⟩

include b

private lemma thread_stage {T U n s} {bg : Hist d.Raw} {x : Hist d.Pair}
    (hn : C.kind.start ≤ n) (tu : K.Tighten T U)
    (h : d.sheet.Good (n+1) T p bg) (g : d.Primed j C n s T bg x) :
    ∃ y : Hist d.Pair, d.Primed j C (s.nextRow n) s.next U bg y := by
  obtain ⟨y,yo,yi,m,_⟩ := d.stage b.core (x := x) tu.small
    (d.meet_mono h.2.2 tu.lt.le) (fun r => d.meet_mono (g.2.2.1 r) tu.lt.le)
    a.med (a.outer.plays hn tu h.1 g.1)
    (fun q => (a.inner q).plays hn tu (h.2.1 q.1) (g.2.1 q)
      (fun e f => (g.2.2.2 e f).mono fun h =>
        congrArg (fun z : ℝ → d.Pair => fun b => (z b q.2).2 q.1) h))
  refine ⟨y,yo,yi,(fun r => m r fun nl => (a.kind nl).elim),?_⟩
  cases s <;> simp [Stage.nextRow, Stage.next]
  omega

lemma thread_advances : (d.thread j C).Advances d.sheet K C.kind.start p := by
  intro n T U bg x hn tu h g
  obtain ⟨V,tv,vu⟩ := tu.split
  obtain ⟨W,vw,wu⟩ := vu.split
  have l := d.laws b
  obtain ⟨_,g⟩ := d.thread_stage b a hn tv h g
  obtain ⟨_,g⟩ := d.thread_stage b a hn vw (l.restrict (Nat.succ_pos _) a.limited tv h) g
  exact d.thread_stage b a hn wu (l.restrict (Nat.succ_pos _) a.limited (tv.trans vw) h) g

theorem respond {u : Hy (P → d.Raw)} (c : d.sheet.Captured K u) :
    ∃ v : Hy d.Pair, (d.thread j C).AllRates (u p) v := by
  have bs (k : Kind) (ne : k ≠ .nonlinear) : 2 ≤ k.start := by
    cases k
    · contradiction
    all_goals decide
  exact Thread.capture (d.laws b) (d.thread_laws a) (d.thread_advances b a)
    a.limited (bs _ a.kind) b.core.geometry.L_pos c

end Company

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
