module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Green
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Join.Journey

/-!
# Lifting the tiny joins to depth cuts

Choose depth levels by finite descending induction on face sizes (or
similar ranks). Along a sufficiently large positive shift a uniform
input threshold suffices to reach any requested output depth. This is
the mechanism for ghost killing in Synthetic II.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
namespace Join
open DC Function Finset

variable {R : Type} [Ring R]

variable {h U : ℝ} {b : ℕ → ℝ} {X : Germ R h} {V : Vault X}

open Filter

def Lift (V : Vault X) (U low : ℝ) : Prop :=
  ∀ target, ∀ᶠ d in atTop, V.Guard U d low target

theorem lift (g : V.Deep b) (p : 0 < U) : ∃ low, Lift V U low :=
  g.lift U p

theorem relax {u d s t s' t'} (h : V.Guard u d s t) (source : s ≤ s')
    (target : t' ≤ t) :
    V.Guard u d s' t' :=
  fun _ n a b _ hx ↦ V.anti _ target (h _ n a b (V.anti _ source hx))

/-- A schedule of descending depths, guarding the cost of a root
change at each strict increase in rank. -/
structure Stair (V : Vault X) (U : ℝ) (N : ℕ) where
  d : ℕ → ℝ
  anti : Antitone d
  guard {i j : ℕ} (lt : i < j) (le : j ≤ N) : V.Guard U 0 (d i) (d j)

namespace Stair

variable {N : ℕ} (z : Stair V U N)

theorem high (g : V.Deep b) (p : 0 < U) (N) (low : ℝ) :
    ∃ z : Stair V U N, ∀ i, low ≤ z.d i := by
  choose f hf using g.backward U p
  let d (i : ℕ) := (fun t ↦ max t (f t))^[i] low
  have step i : d (i+1) = max (d i) (f (d i)) := iterate_succ_apply' ..
  have m : Monotone d := monotone_nat_of_le_succ fun i ↦ by rw [step]; exact le_max_left ..
  refine ⟨⟨fun i ↦ d (N-i), fun _ _ l ↦ m (by omega), ?_⟩,
    fun _ ↦ m (Nat.zero_le _)⟩
  intro i j lt le
  exact relax (hf (d (N-j)))
    ((show _ ≤ d ((N-j)+1) by rw [step]; exact le_max_right ..).trans (m (by omega))) le_rfl

theorem low (g : V.Deep b) (p : 0 < U) (N) (hi : ℝ) :
    ∃ z : Stair V U N, ∀ i, z.d i ≤ hi := by
  choose f hf using g.forward U p
  let d (i : ℕ) := (fun t ↦ min t (f t))^[i] hi
  have step i : d (i+1) = min (d i) (f (d i)) := iterate_succ_apply' ..
  have m : Antitone d := antitone_nat_of_succ_le fun i ↦ by rw [step]; exact min_le_left ..
  refine ⟨⟨d,m,?_⟩, fun i ↦ m (Nat.zero_le i)⟩
  intro i j lt _
  exact relax (hf (d i)) le_rfl
    ((m (show i+1 ≤ j from lt)).trans (by rw [step]; exact min_le_right ..))

theorem move {i j} (l : i ≤ j) (n : j ≤ N) {A B : ShortFan h}
    (p : A ≤ B)
    (change : A.val.root ≠ B.val.root →
      i < j ∧ (A.val.win B.val.root).Bounds U U) :
    (⟨A,z.d j⟩ : V.Key) ≤ ⟨B,z.d i⟩ := by
  refine ⟨p,?_⟩
  by_cases e : A.val.root = B.val.root
  · exact fun _ hx ↦ V.anti _ (z.anti l) (V.fixed p e _ hx)
  obtain ⟨lt,a⟩ := change e
  exact z.guard lt n p e a.high (fun x hx ↦ by simpa using a.range x hx)

end Stair

variable {I K : Finset ℕ} {F : FanPlan I} {G : FanPlan K}

def Bounded (F : FanPlan I) (U : ℝ) :=
  ∀ s p, (F.fan s p).Bounds U U

abbrev Brief.atFan (sh : Brief F h) (s) (p : Play I s) : ShortFan h :=
  ⟨F.fan s p, sh s p⟩

def Safe (V : Vault X) {F : FanPlan I} (sh : Brief F h) (cut : Finset ℕ → ℝ) : Prop :=
  ∀ ⦃s t⦄ (p : Play I s) (q : Play I t), s ⊆ t →
    (⟨sh.atFan t q,cut t⟩ : V.Key) ≤ ⟨sh.atFan s p,cut s⟩

theorem Stair.safe {N} (z : Stair V U N)
    (g : Bounded F U) (sh : Brief F h)
    (rank : Finset ℕ → ℕ)
    (le : ∀ s, Play I s → rank s ≤ N)
    (mono : ∀ ⦃s t⦄ (p : Play I s) (q : Play I t), s ⊆ t →
      rank s ≤ rank t ∧ ((F.fan t q).root ≠ (F.fan s p).root → rank s < rank t)) :
    Safe V sh (fun s ↦ z.d (rank s)) := by
  intro s t p q sub
  obtain ⟨l,v⟩ := mono p q sub
  have a := F.anti p q sub
  apply z.move l (le _ q) a
  exact fun n ↦ ⟨v n, g t q _ (mem_erase.mpr ⟨Ne.symm n,a.1 (F.fan s p).rooted⟩)⟩

theorem safe_high (g : V.Deep b) (sh : Brief F h) (low : ℝ) :
    ∃ cut, Safe V sh cut ∧ ∀ s, low ≤ cut s := by
  obtain ⟨A,p,bd⟩ := board_bound F
  obtain ⟨z,l⟩ := Stair.high g p I.card low
  refine ⟨_, z.safe bd sh card (fun s q ↦ card_le_card q.sub) ?_, fun s ↦ l _⟩
  intro s t _ _ sub
  refine ⟨card_le_card sub, fun n ↦ ?_⟩
  rcases eq_or_ssubset_of_subset sub with rfl|lt
  · exact (n rfl).elim
  exact card_lt_card lt

variable {sh : Brief F h} {cut : Finset ℕ → ℝ}

abbrev Safe.board (a : Safe V sh cut) : Board V.Key I where
  area s p := ⟨sh.atFan s p, cut s⟩
  anti p q := a p q

namespace Trip

/-- Depth cube for adding arms. -/
abbrev tailCube (V : Vault X) {σ} (r : Rack σ)
    (sm : ∀ t, t ⊆ I → (r.fan t).Short h) (d : ℝ) : Cube V.Key I where
  area t p := ⟨⟨r.fan t,sm t p⟩,d⟩
  anti _ _ sub := ⟨r.anti sub,by apply V.fixed; rfl⟩

theorem tail_sharp (g : V.Deep b) {σ} (r : Rack σ)
    (disj : Disjoint σ I) (sm : ∀ t, t ⊆ I → (r.fan t).Short h)
    (m : ∀ i ∈ I, b i < (r.win i).mass)
    (d : ℝ) : V.slot.Sharp (tailCube V r sm d) := by
  have hi : V.slot.High (V.ins (r.fan I) I (sm _ Subset.rfl) d) I.card :=
    g.inserts _ _ _ (r.leaves disj) m _
  refine hi.of (fun _ ↦ .rfl) ?_
  intro t p q
  have e : (tailCube V r sm d).area t p = (V.ins (r.fan I) I (sm _ Subset.rfl) d).area t q :=
    congrArg (fun h ↦ (⟨h,d⟩ : V.Key)) (Subtype.ext (r.prune disj p).symm)
  exact ⟨e.le,e.ge⟩

variable {S : Spring F.plan b h U} (T : Trip S G)
  (gs : Brief G h) (a : Safe V sh cut)
  {σ τ t : Finset ℕ} (n : ℕ)

include gs in
theorem mixed_short (l : Play K σ) (ht : t ⊆ I) :
    ((T.rack n 0 l).fan t).Short h := by
  intro i hi
  obtain ⟨ne,k⟩ := mem_erase.mp hi
  rcases mem_union.mp k with j|j
  · change ((T.rack n 0 l).win i).Short h
    unfold rack
    rw [Bed.inside _ _ _ j]
    exact gs σ l i (mem_erase.mpr ⟨ne,(G.face l).ge j⟩)
  exact T.short_arm n 0 l i (ht j)


theorem liftArch (g : V.Deep b) {low} (lift : Lift V U low)
    (deep : ∀ s, Play I s → low ≤ cut s) (level : ℝ) :
    ∃ n, ∃ A : Arch a.board K, A.Active V.slot ∧
      (∀ t p, (T.bridge n 0).area t p = (A.area t p).fan.val.area) ∧
      (∀ σ (l : Play K σ),
        (⟨gs.atFan σ l,level⟩ : V.Key) ≤ A.area σ (l.right I)) := by
  obtain ⟨H,pos,r⟩ := board_bound G
  obtain ⟨z,high⟩ := Stair.high g pos K.card level
  obtain ⟨n,guard⟩ := (T.tends.eventually (lift (z.d 0))).exists
  let row σ (l : Play K σ) : Cube V.Key I :=
    tailCube V (T.rack n 0 l) (fun _ ht ↦ T.mixed_short gs n l ht) (z.d σ.card)
  have nest {σ τ} (l : Play K σ) (m : Play K τ) (sub : σ ⊂ τ) (t ht) :
      (row τ m).area t ht ≤ (row σ l).area t ht := by
    have many := card_lt_card sub
    apply z.move many.le (card_le_card m.sub) (T.nested n 0 l m sub ht)
    intro ne
    let i := (G.fan σ l).root
    have hi : i ∈ τ := sub.1 (bed G l).root
    refine ⟨many,?_⟩
    change ((T.rack n 0 m).win i).Bounds H H
    unfold rack
    rw [Bed.inside _ _ _ hi]
    exact r τ m i (mem_erase.mpr ⟨Ne.symm ne,(G.face m).ge hi⟩)
  have land {σ} (l : Play K σ) (t) (p : Play I t) :
      (row σ l).area t p.sub ≤ a.board.area t p := by
    refine ⟨Fan.area_le_area.mp ((T.bridge n 0).land l t p), ?_⟩
    let i := (F.fan t p).root
    have hi : i ∈ I := p.sub (bed F p).root
    have ne : (G.fan σ l).root ≠ i :=
      ne_of_mem_of_not_mem (bed G l).root (disjoint_right.mp (T.away l) hi)
    have win (x) : (T.rack n 0 l).win i x ≤ S.pad i (x - T.d n) := by
      rw [T.arm n 0 l i hi]
      exact T.le _ i hi _
    refine relax guard (deep t p) (z.anti (Nat.zero_le _)) _ ne ?_ ?_
    · exact fun x ↦ (win x).trans ((S.bound i hi).high _)
    · exact fun x hx ↦ (S.bound i hi).range _ (hx.trans_le (win x))
  let A : Arch a.board K := ⟨T.disj,row,nest,land⟩
  refine ⟨n,A,fun σ l ↦
    tail_sharp g _ (T.away l) _ (T.mass_arm n 0 l) _,?_,?_⟩
  · apply both
    · intro t p
      rw [A.left p,(T.bridge n 0).left p]
    · intro τ l t ht
      rw [A.mix l ht,(T.bridge n 0).mix l ht]
      rfl
  · intro σ l
    rw [A.corner l]
    have le : gs.atFan σ l ≤ ((A.row σ l).area ∅ (empty_subset I)).fan :=
      Fan.area_le_area.mp ((T.bridge n 0).base σ l).ge
    exact ⟨le,fun _ hx ↦ V.anti _ (high _) (V.fixed le rfl _ hx)⟩

end Trip
end Join
end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
