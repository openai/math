module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# From walks to layouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding
open CategoryTheory Filter
open Common TruncPath
open scoped Topology Analytic unitInterval

variable {D : Desk}

/-!
## Reachability calculus
-/

section

def Combine (P Q : Plan D) : Plan D where
  ι := P.ι ⊕ Q.ι
  sheet := Sum.elim P.sheet Q.sheet
  zone := Sum.rec P.zone Q.zone
  safe := Sum.rec P.safe Q.safe
  K := P.K ∪ Q.K
  compact := P.compact.union Q.compact

variable {P Q : Plan D}

structure Leg (P : Plan D) where
  i : P.ι
  a : P.zone i
  b : P.zone i

/-- One step obeying all constraints and drawn from the palette. -/
def Hop (γ : ArchSector) (s : Set (Leg P)) (r : ℝ) (a b : D.Pose) : Prop :=
  a ∈ P.K ∧ b ∈ P.K ∧ ∃ l ∈ s, Step D (P.sheet l.i) γ l.a l.b r a b

def WalkN {X : Type*} (R : X → X → Prop) (n : ℕ) (x y : X) : Prop :=
  ∃ w : ℕ → X, w 0 = x ∧ w n = y ∧ ∀ i < n, R (w i) (w (i+1))

section

variable {X : Type*} {R S : X → X → Prop} {m n : ℕ} {x y z : X}

lemma WalkN.mono (h : WalkN R n x y) (f : ∀ a b, R a b → S a b) :
    WalkN S n x y :=
  let ⟨w, hx, hy, h⟩ := h
  ⟨w, hx, hy, fun i hi => f _ _ (h i hi)⟩

lemma WalkN.trans (h : WalkN R m x y) (g : WalkN R n y z) :
    WalkN R (m + n) x z := by
  obtain ⟨v, hx, hy, h⟩ := h
  obtain ⟨w, hy', hz, g⟩ := g
  let u i := if i < m then v i else w (i - m)
  have l i (hi : i ≤ m) : u i = v i := by
    rcases hi.eq_or_lt with rfl | lt
    · simp [u, hy, hy']
    · exact _root_.ite_eq_left lt
  have r j : u (m + j) = w j := by simp [u]
  refine ⟨u, (l _ (Nat.zero_le _)).trans hx, (r _).trans hz, fun i hi => ?_⟩
  rcases lt_or_ge i m with hl | hr
  · rw [l i hl.le, l (i+1) hl]
    exact h _ hl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [r, Nat.add_assoc, r]
    exact g _ (by omega)

end

/-- Palette size bound at subdivision count `n`. -/
def Tiny (s : Set (Leg P)) (n : ℕ) (C : ℝ) : Prop :=
  s.Finite ∧ s.ncard ≤ C * n^4

variable {G : Sheet D.XΩ → Prop} {U V : Set ArchSector} {x y z : D.Pose}

/-- Dyadic length `N` itinerary, crossings of diameter `O(1/N)`, palette of
size `O(N^4)`. Uniform in the sector set `U`. -/
def Reach (G : Sheet D.XΩ → Prop) (U : Set ArchSector) (x y : D.Pose) : Prop :=
  ∃ P : Plan D, (∀ i, G (P.sheet i)) ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k : ℕ in atTop, let N : ℕ := 2^k
      ∃ s : Set (Leg P), Tiny s N C ∧
      ∀ γ ∈ U, WalkN (Hop γ s (C/N)) N x y

lemma Reach.mono (h : Reach G U x y) (s : V ⊆ U) : Reach G V x y := by
  obtain ⟨P, g, C, c, h⟩ := h
  refine ⟨P, g, C, c, ?_⟩
  filter_upwards [h] with k hk
  obtain ⟨t, f, w⟩ := hk
  exact ⟨t, f, fun γ e => w γ (s e)⟩

lemma step_mono {γ : ArchSector} {S : Sheet D.XΩ} {a b} {r r' : ℝ}
    (h : Step D S γ a b r x y) (e : r ≤ r') : Step D S γ a b r' x y :=
  let ⟨f, ⟨c, u, v, d⟩, h⟩ := h
  ⟨f, ⟨c, u, v, fun i j => (d i j).trans e⟩, h⟩

/-- Tiny palettes join; we allow doubling cost constant, so this also
works when doubling the length budget. -/
private lemma Tiny.join {s : Set (Leg P)} {t : Set (Leg Q)} {m n : ℕ} {C C' : ℝ}
    (h : Tiny s m C) (h' : Tiny t m C') (cm : 0 < m) (c : 0 < C) (c' : 0 < C')
    (a : m ≤ n) (b : n ≤ 2*m) :
    let L := 2 * (C+C')
    ∃ u : Set (Leg (Combine P Q)), Tiny u n L ∧ ∀ γ,
      (∀ x y, Hop γ s (C/m) x y → Hop γ u (L/n) x y) ∧
      (∀ x y, Hop γ t (C'/m) x y → Hop γ u (L/n) x y) := by
  intro L
  let l (x : Leg P) : Leg (Combine P Q) := ⟨.inl x.i, x.a, x.b⟩
  let r (x : Leg Q) : Leg (Combine P Q) := ⟨.inr x.i, x.a, x.b⟩
  have e : (C+C')/m ≤ L/n := by
    have cn := cm.trans_le a
    calc
      _ = L / (2 * m) := (mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)).symm
      _ ≤ _ := div_le_div_of_nonneg_left (by unfold L; positivity) (by positivity)
        (by exact_mod_cast b)
  refine ⟨_, ⟨(h.1.image l).union (h'.1.image r), ?_⟩, fun γ => ⟨?_, ?_⟩⟩
  · calc
      _ ≤ (s.ncard : ℝ) + t.ncard := by
        exact_mod_cast (Set.ncard_union_le _ _).trans (Nat.add_le_add
          (Set.ncard_image_le (f := l) h.1) (Set.ncard_image_le (f := r) h'.1))
      _ ≤ (C+C') * m^4 := by rw [add_mul]; exact add_le_add h.2 h'.2
      _ ≤ _ := by
        have : C+C' ≤ L := by unfold L; linarith
        gcongr
  · rintro x y ⟨hx, hy, z, hz, h⟩
    exact ⟨Or.inl hx, Or.inl hy, l z, Or.inl ⟨z, hz, rfl⟩, step_mono h
      (le_trans (by gcongr; linarith) e)⟩
  · rintro x y ⟨hx, hy, z, hz, h⟩
    exact ⟨Or.inr hx, Or.inr hy, r z, Or.inr ⟨z, hz, rfl⟩, step_mono h
      (le_trans (by gcongr; linarith) e)⟩

lemma Reach.union (h : Reach G U x y) (h' : Reach G V x y) :
    Reach G (U ∪ V) x y := by
  obtain ⟨P, g, C, c, h⟩ := h
  obtain ⟨Q, g', C', c', h'⟩ := h'
  refine ⟨Combine P Q, Sum.rec g g', 2*(C+C'), by positivity, ?_⟩
  filter_upwards [h, h'] with k hk hk'
  obtain ⟨_, f, w⟩ := hk
  obtain ⟨_, f', w'⟩ := hk'
  obtain ⟨_, b, u⟩ := f.join f' (by positivity) c c' le_rfl (by omega)
  refine ⟨_, b, fun γ e => ?_⟩
  rcases e with e|e
  · exact (w _ e).mono (u γ).1
  · exact (w' _ e).mono (u γ).2

lemma Reach.trans (h : Reach G U x y) (h' : Reach G U y z) :
    Reach G U x z := by
  obtain ⟨P, g, C, c, h⟩ := h
  obtain ⟨Q, g', C', c', h'⟩ := h'
  refine ⟨Combine P Q, Sum.rec g g', 2*(C+C'), by positivity, ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h.and h')
  refine eventually_atTop.mpr ⟨n+1, ?_⟩
  rintro (_|k) hk
  · omega
  obtain ⟨⟨_, f, w⟩, ⟨_, f', w'⟩⟩ := hn k (by omega)
  rw [pow_succ, mul_two]
  obtain ⟨_, b, u⟩ := f.join f' (n := 2^k + 2^k) (by positivity) c c' (by simp) (by omega)
  exact ⟨_, b, fun γ e => ((w _ e).mono (u γ).1).trans ((w' _ e).mono (u γ).2)⟩

def Around (G : Sheet D.XΩ → Prop) (γ : ArchSector) (x y : D.Pose) : Prop :=
  ∃ U ∈ 𝓝 γ, Reach G U x y

lemma Around.trans {γ} (h : Around G γ x y) (h' : Around G γ y z) :
    Around G γ x z :=
  let ⟨_, m, r⟩ := h
  let ⟨_, m', r'⟩ := h'
  ⟨_, inter_mem m m', (r.mono Set.inter_subset_left).trans (r'.mono Set.inter_subset_right)⟩

lemma reach_univ (h : ∀ γ, Around G γ x y) : Reach G Set.univ x y := by
  apply isCompact_univ.induction_on (p := fun U => Reach G U x y)
  · obtain ⟨_, _, r⟩ := h 1
    exact r.mono (Set.empty_subset _)
  · exact fun _ _ e r => r.mono e
  · exact fun _ _ => Reach.union
  · simpa only [Set.mem_univ, true_implies, nhdsWithin_univ, Around] using h

end

/-!
## Dispatching walks to layouts
-/

section

def Lands (P : Plan D) : Set (D.XΩ.pts Ω) :=
  ({D.aΩ} ∪ {D.bΩ}) ∪ ⋃ i, (P.sheet i).φ.onPts Ω '' P.zone i

lemma land_safe (P : Plan D) : Safe (Lands P) :=
  ((Safe.singleton _).union (Safe.singleton _)).union
    (Safe.iUnion fun i => (P.safe i).image _)

def down (P : Plan D) (i : P.ι) (a : P.zone i) : Lands P :=
  ⟨_, Or.inr (Set.mem_iUnion.mpr ⟨i, _, a.property, rfl⟩)⟩

def wire {P : Plan D} (n : ℕ) {s : Set (Leg P)} (h : s.Finite) : Lines where
  Vertex := ℕ × Lands P
  Edge := Fin n × s
  edges := by have := h.fintype; infer_instance
  src e := (e.1, down P _ e.2.1.a)
  tgt e := ((e.1+1 : ℕ), down P _ e.2.1.b)
  start := (0, ⟨_, Or.inl (Or.inl rfl)⟩)
  finish := (n, ⟨_, Or.inl (Or.inr rfl)⟩)

variable {γ : ArchSector} {P : Plan D} {s : Set (Leg P)} {n : ℕ} {p : D.Way}

private lemma spot_injective : Function.Injective (D.spot γ) := by
  intro x y e
  apply Sch.support_injective
  rw [← Sch.support_map (em γ) rfl x, ← Sch.support_map (em γ) rfl y]
  rw [show D.XΩ.map (em γ) rfl x = D.XΩ.map (em γ) rfl y
    from (D.sect γ).symm.injective e]

private lemma spots {l : Leg P} {r : ℝ} {x y : D.Pose}
    (h : Step D (P.sheet l.i) γ l.a l.b r x y) :
    x.proj = D.spot γ (down P _ l.a) ∧ y.proj = D.spot γ (down P _ l.b) := by
  obtain ⟨f, ⟨_, a, b, _⟩, g, h⟩ := h
  constructor
  · have e := h 0
    rw [Path.source, a] at e
    exact e.trans (D.project_geometric ..)
  · have e := h 1
    rw [Path.target, b] at e
    exact e.trans (D.project_geometric ..)

/-- Given a walk, fill in poses coherently even at off-trail vertices. -/
lemma complete (h : s.Finite) {K : Set D.Pose}
    (hk : ∀ x : Lands P, ∃ u ∈ K, u.proj = D.spot γ x)
    {r R : ℝ} (hr : r ≤ R) (hn : 0 < n)
    (w : WalkN (Hop γ s r) n D.root (D.tip p)) :
    let L := wire n h
    ∃ pose : L.Vertex → D.Pose,
      (∀ v, pose v ∈ P.K ∪ K) ∧ (∀ v, (pose v).proj = D.spot γ v.2) ∧
      pose L.start = D.root ∧ pose L.finish = D.tip p ∧
      ∃ t : L.Trail n,
        ∀ e ∈ Set.range t.edge, let l := e.2.val
          Step D (P.sheet l.i) γ l.a l.b R (pose (L.src e)) (pose (L.tgt e)) := by
  intro L
  obtain ⟨u, ha, hb, w⟩ := w
  choose h₁ h₂ leg mem ok using fun i : Fin n => w i i.isLt
  let Matches (j : ℕ) (v : L.Vertex) : Prop :=
    v.1 = j ∧ (u j).proj = D.spot γ v.2
  let e (i : Fin n) : L.Edge := (i, ⟨leg i, mem i⟩)
  have src i : Matches (i : Fin n) (L.src (e i)) := ⟨rfl, (spots (ok i)).1⟩
  have tgt i : Matches ((i : Fin n).val+1) (L.tgt (e i)) := ⟨rfl, (spots (ok i)).2⟩
  have start : Matches 0 L.start := ⟨rfl, by rw [ha]; exact D.root_spot γ⟩
  have finish : Matches n L.finish := ⟨rfl, by rw [hb]; exact D.tip_spot p γ⟩
  have key : ∀ i : Fin (n+1), ∃ v, Matches i v ∧ u i ∈ P.K := by
    intro i; cases i using Fin.cases with
    | zero => exact ⟨_, start, h₁ ⟨0, hn⟩⟩
    | succ i => exact ⟨_, tgt i, h₂ i⟩
  choose v vm vu using key
  have uniq {i : Fin (n+1)} {a} (h : Matches i a) : a = v i :=
    Prod.ext (h.1.trans (vm i).1.symm)
      (Subtype.ext (spot_injective (h.2.symm.trans (vm i).2)))
  let t : L.Trail n :=
    ⟨v, e, fun i => uniq (src i), fun i => uniq (tgt i), (uniq start).symm, (uniq finish).symm⟩
  have fill (a : L.Vertex) : ∃ q ∈ P.K ∪ K, q.proj = D.spot γ a.2 ∧
      ∀ i, t.along i = a → q = u i := by
    by_cases h : a ∈ Set.range v
    · obtain ⟨i, rfl⟩ := h
      exact ⟨_, Or.inl (vu i), (vm i).2, fun j e => congrArg u
        ((vm i).1.symm.trans ((congrArg Prod.fst e.symm).trans (vm j).1))⟩
    · obtain ⟨_, m, o⟩ := hk a.2
      exact ⟨_, Or.inr m, o, fun i e => (h ⟨i, e⟩).elim⟩
  choose pose m o f using fill
  refine ⟨pose, m, o, (f _ _ t.start).trans ha, (f _ _ t.finish).trans hb, t, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [f _ _ (t.src i).symm, f _ _ (t.tgt i).symm]
  exact step_mono (ok i) hr

open Real

private lemma budget (C : ℝ) (k₀ : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ s : ℝ, 0 ≤ s → ∃ k ≥ k₀,
      let n : ℝ := ↑(2^k : ℕ)
      C/n ≤ exp (-s) ∧ C ≤ n ∧ n^6 ≤ exp (c*(1+s)) := by
  let x : ℝ := max C (2^k₀)
  have hx : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) (le_max_right _ _)
  refine ⟨6*(2*x), by linarith, fun s hs => ?_⟩
  have y : x ≤ x * exp s := le_mul_of_one_le_right (by linarith) (one_le_exp hs)
  obtain ⟨k, a, b⟩ := exists_nat_pow_near (hx.trans y) (show (1:ℝ) < 2 by norm_num)
  have h := y.trans b.le
  refine ⟨k+1, (pow_right_strictMono₀ (show (1:ℝ)<2 by norm_num)).le_iff_le.mp
    (le_trans (le_max_right _ _) h), ?_⟩
  push_cast
  refine ⟨?_, le_trans (le_max_left _ _) h, ?_⟩
  · rw [exp_neg, ← one_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le).trans b.le
  · rw [mul_assoc, show (6:ℝ) = ↑(6:ℕ) from rfl, exp_nat_mul]
    gcongr
    calc
      _ ≤ (2*x)*exp s := by rw [pow_succ]; linarith
      _ ≤ exp (2*x+s) := by rw [exp_add]; gcongr; linarith [add_one_le_exp (2*x)]
      _ ≤ _ := by gcongr; nlinarith

theorem dispatch (G : Sheet D.XΩ → Prop)
    (h : Reach G Set.univ D.root (D.tip p)) :
    ∃ P : Plan D, (∀ i, G (P.sheet i)) ∧
    ∃ c : ℝ, 1 ≤ c ∧ ∀ s, 0 ≤ s → Nonempty (Layout P p c s) := by
  obtain ⟨P, good, C, _, h⟩ := h
  obtain ⟨k₀, h⟩ := eventually_atTop.mp h
  obtain ⟨K, hK, hk⟩ := Safe.exists_compact D (land_safe P)
  let Q := { P with K := P.K ∪ K, compact := P.compact.union hK }
  obtain ⟨c, hc, b⟩ := budget C k₀
  refine ⟨Q, good, c, hc, fun s hs => ?_⟩
  obtain ⟨k, kl, hr, hl, hu⟩ := b s hs
  let N := 2^k
  obtain ⟨t, f, w⟩ := h k kl
  choose pose mem proj root tip trail step using fun γ =>
    complete f.1 (fun x => hk γ _ x.property) hr (by positivity) (w γ trivial)
  refine ⟨{
    L := wire N f.1
    card := ?_
    x v := v.2
    start := rfl
    finish := rfl
    i e := e.2.1.i
    a e := e.2.1.a
    b e := e.2.1.b
    src _ := rfl
    tgt _ := rfl
    n := N
    length := ?_
    pose, mem, proj, root, tip, trail, step
  }⟩
  · change (Nat.card (Fin N × t) : ℝ) ≤ _
    rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, Nat.cast_mul]
    calc
      _ ≤ (N:ℝ)*(N*N^4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact f.2.trans (mul_le_mul_of_nonneg_right hl (by positivity))
      _ = (N:ℝ)^6 := by ring
      _ ≤ _ := hu
  · exact le_trans (le_self_pow₀ (by exact_mod_cast (show 0 < N by positivity)) (by decide)) hu

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Boarding
