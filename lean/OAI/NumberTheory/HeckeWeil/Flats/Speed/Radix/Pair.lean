module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Peel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I J : Type}

lemma Link.Matches.pop {r : Link I J} {a b} (h : r.Matches a b) :
    pop a = pop b := by
  rw [← h.dom, ← h.ran]
  exact h.matching.pop

lemma Almost.done [Finite I] {r : Link I I} {p} (h : Almost r p) (small : sparse I = 0) :
    r.Matches p.1 p.2 := by
  have z := h.few
  rw [small, Nat.le_zero] at z
  exact ⟨h.matching,
    le_antisymm h.dom (fun i a => by_contra fun b => pop_zero.mp z i ⟨a, b⟩),
    le_antisymm h.ran (fun j a => by_contra fun b =>
      pop_zero.mp (h.eq.symm.trans z) j ⟨a, b⟩)⟩

/-- Exact partial matching by recursing on separately packed residual masks. -/
lemma pair [Finite I] :
    ∃ (f : Fabric I I) (pick : PairMask I → f.Knob),
      f.toll ≤ 2 ^ shield 1000 * Nat.card I ∧
      Gates pick (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) ∧
      ∀ p, pop p.1 = pop p.2 → (f.get (pick p)).Matches p.1 p.2 := by
  induction hh : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    subst n
    obtain ⟨f, u, ft, ug, fu⟩ := greedy (I := I)
    by_cases small : sparse I = 0
    · exact ⟨f, u, by oom, ug.le (by oom), fun p h => (fu p h).done small⟩
    have pos := Nat.pos_of_ne_zero small
    have : Nonempty (Fin (children I)) := ⟨⟨0, by oom [pos]⟩⟩
    obtain ⟨g, v, gt, vg, gv⟩ := peel (Nat.card_fin (children I))
    obtain ⟨h, w, ht, wg, hw⟩ := ih _ (by oom [pos]) (I := Fin (children I)) rfl
    -- Knob settings for greedy, pack left,
    -- recursive fabric and unpack right.
    let pick (p : PairMask I) :=
      let k := u p
      let dom := (f.get k).dom
      let ran := (f.get k).ran
      let x := v (fun i => p.1 i ∧ ¬ dom i)
      let y := v (fun j => p.2 j ∧ ¬ ran j)
      (k, x, w ((g.get x).ran, (g.get y).ran), y)
    have gates : Gates pick (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
      unfold pick
      wire [ug, vg, wg]
      oom
    refine ⟨f.join (g.seq (h.seq g.flip)), pick, by oom, gates, fun p hp => ?_⟩
    have m := fu p hp
    have x := gv _ m.few
    have y := gv _ (m.eq.symm.trans_le m.few)
    have z := hw (_, _) (x.pop.symm.trans (m.eq.trans y.pop))
    exact m.matching.fill m.dom m.ran (x.seq (z.seq y.flip))

variable {C α : Type}

/-- Same color populations. -/
def balanced (a b : I → C) :=
  ∀ c, pop (fun i => a i = c) = pop (fun j => b j = c)

/-- Combine partial matchings by color; use identity if unbalanced. -/
lemma glue [Finite I] (a b : I → C) (r : C → Link I I)
    (h : balanced a b → ∀ c, (r c).Matches (fun i => a i = c) (fun j => b j = c)) :
    ∃ e : Equiv.Perm I, (balanced a b → ∀ i, b (e i) = a i) ∧
      ∀ i j, (if balanced a b then ∃ c, (r c).pairs i j else i = j) ↔ e i = j := by
  by_cases bal : balanced a b
  case neg => exact ⟨.refl _, by simp [bal], by simp [bal]⟩
  simp only [bal, true_implies, ite_true]
  have hl c i j (p : (r c).pairs i j) : a i = c := by
    have : (r c).dom i := ⟨j, p⟩; rw [(h bal c).dom] at this; exact this
  have hr c i j (p : (r c).pairs i j) : b j = c := by
    have : (r c).ran j := ⟨i, p⟩; rw [(h bal c).ran] at this; exact this
  choose f hf using show ∀ i, ∃ j, (r (a i)).pairs i j from by
    intro i; change (r _).dom i; rw [(h bal _).dom]
  have eq i j (p : ∃ c, (r c).pairs i j) : f i = j := by
    obtain ⟨c, p⟩ := p; cases hl _ _ _ p
    exact (h bal _).matching.right_unique (hf i) p
  have surj : Function.Surjective f := by
    intro j
    have : (r (b j)).ran j := by rw [(h bal _).ran]
    obtain ⟨i, p⟩ := this
    exact ⟨i, eq _ _ ⟨_, p⟩⟩
  refine ⟨.ofBijective f ((Finite.surjective_iff_bijective).mp surj),
    fun i => hr _ _ _ (hf i), fun i j => ⟨eq _ _, ?_⟩⟩
  rintro rfl
  exact ⟨_, hf i⟩

/-- Transport a bit mask through the glued permutation. -/
private lemma pre_glue (flag : Prop) (r : C → Link I I) (f : I → I)
    (h : ∀ i j, (if flag then ∃ c, (r c).pairs i j else i = j) ↔ f i = j)
    (y : I → Prop) (i) :
    (if flag then ∃ c, (r c).pre y i else y i) ↔ y (f i) := by
  by_cases b : flag
  · simp only [ite_eq_left b] at *
    constructor
    · rintro ⟨c, j, p, a⟩
      rw [(h i j).mp ⟨c, p⟩]; exact a
    · intro a
      obtain ⟨c, p⟩ := (h i _).mpr rfl
      exact ⟨c, _, p, a⟩
  · simp only [ite_eq_right b] at *
    rw [(h i i).mp rfl]

variable [Finite I] [Bus C] [Finite (Pin C)] [Bus α] [Finite (Pin α)]

/-- Bitwise transports done in batch; pay once for the controls. -/
private lemma transport
    (f : Fabric I I) (u : PairMask I → f.Knob)
    (ft : f.toll ≤ 2 ^ shield 1000 * Nat.card I)
    (ug : Gates u (2 ^ shield 1000 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))))
    (π : (I → C) → (I → C) → Equiv.Perm I)
    (h : ∀ a b i j, (if balanced a b then
        ∃ c, (f.get (u ((fun s => a s = c), (fun t => b t = c)))).pairs i j
      else i = j) ↔ π a b i = j) :
    Gates (fun p : (I → C) × (I → C) × (I → α) =>
      (fun i => p.2.2 (π p.1 p.2.1 i))) (pairCost I C α) := by
  let := Bus.finite C
  let := Bus.finite α
  have gates : Gates (fun p : (I → C) × (I → C) × (I → α) =>
      let k c := u ((fun s => p.1 s = c), (fun t => p.2.1 t = c))
      let fl := balanced p.1 p.2.1
      let y (d : Pin α) i := send (p.2.2 i) d = true
      let z := fun d =>
        let all := fun c => (f.get (k c)).pre (y d)
        fun i => if fl then ∃ c, all c i else y d i
      fun t : Pin (I → α) => decide (z t.2 t.1)) (pairCost I C α) := by
    wire [ug, balanced]
    oom
  unfold Gates; rw [← cost_send]
  refine gates.congr ?_
  intro p; funext t
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact pre_glue _ _ _ (h _ _) (fun i => send (p.2.2 i) t.2 = true) t.1

/-- Color matching and transport. -/
instance pairAPI : PairAPI where
  pair := by
    intro I C _ _ _
    obtain ⟨f, u, ft, ug, fu⟩ := pair (I := I)
    let r (a b : I → C) c := f.get (u ((fun i => a i = c), (fun j => b j = c)))
    choose π hπ edge using fun a b => glue a b (r a b) (fun h c => fu (_, _) (h c))
    refine ⟨π, hπ, ?_⟩
    intro α _ _
    refine ⟨transport f u ft ug π edge, transport f.flip u ft ug (fun a b => (π a b).symm) ?_⟩
    intro a b i j
    rw [Equiv.symm_apply_eq, eq_comm (a := i) (b := j)]
    exact (edge a b j i).trans eq_comm

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
