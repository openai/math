module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit.Memory

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit

open Dial Function Exec
open scoped Classical

variable {d : ℕ} {s : Stock d} {b : Bench s}

namespace Live

variable (H : Live b)
include H

theorem finite_tok : Finite s.Tok := H.config.finite_tok

theorem two : 2 ≤ resolution s.n :=
  le_trans (by omega : 2 ≤ 16 + 8*s.n) H.resolution_lb

theorem budget (k) : Budget s.n k (cap s.n k) := ⟨H.two, le_rfl⟩

theorem small {a : ℕ} (h : a ≤ resolution s.n) : Budget s.n 1 a :=
  ⟨H.two, h.trans_eq (cap.base _).symm⟩

theorem unit : Budget s.n 1 1 :=
  H.small (le_trans (by decide) H.two)

end Live

variable {X Y Z : Type}

/-! ## Arbitrary recoding -/

/-- We can route in parallel, in the specified slot allowance. -/
def Can (b : Bench s) (k : ℕ) (f g : X → s.Record) : Prop :=
  ∃ ts : List s.Tok, ts.length ≤ k ∧ (∀ t ∈ ts, s.internal t) ∧
    ∀ x, s.sealed ts (b.place (f x)) (b.place (g x))

namespace Can

variable {k j : ℕ} {f g h : X → s.Record}

lemma refl (f : X → s.Record) : Can b 0 f f :=
  ⟨[], le_rfl, List.forall_mem_nil _, fun _ => Steps.nil _⟩

lemma trans (h₁ : Can b k f g) (h₂ : Can b j g h) : Can b (k+j) f h := by
  obtain ⟨l, hl, al, pl⟩ := h₁
  obtain ⟨r, hr, ar, pr⟩ := h₂
  exact ⟨l ++ r, List.length_append.trans_le (Nat.add_le_add hl hr),
    List.forall_mem_append.mpr ⟨al, ar⟩, fun x => (pl x).append (pr x)⟩

lemma mono (h : Can b k f g) (e : k ≤ j) : Can b j f g := by
  obtain ⟨l, hl, a⟩ := h
  exact ⟨l, hl.trans e, a⟩

lemma pre (h : Can b k f g) (i : Y → X) : Can b k (f ∘ i) (g ∘ i) := by
  obtain ⟨l, hl, a, p⟩ := h
  exact ⟨l, hl, a, fun y => p (i y)⟩

lemma final (h₁ : Can b k f g) (h₂ : ∀ x, g x = h x) : Can b k f h :=
  (funext h₂) ▸ h₁

end Can

namespace Live

variable (H : Live b) {m : X × Y → s.Record}
include H

lemma exchange [DecidableEq X] (hm : Sends (free ×ᵥ free) s.wires m)
    (hi : Injective m) (a a' : X) :
    Can b (resolution s.n) m (fun p => m (Equiv.swap a a' p.1, p.2)) := by
  obtain ⟨l, h, v, e⟩ := H.swap hm hi a a'
  exact ⟨l, h, v, fun p => e p.1 p.2⟩

/-- Recode `f` to `g` in one factor if they differ only on a finite set.
One swap per element suffices. -/
theorem recode (hm : Sends (free ×ᵥ free) s.wires m) (hi : Injective m)
    {f g : Z → X} (hf : Injective f) (hg : Injective g)
    (v : Finset Z) (h : ∀ z ∉ v, f z = g z) :
    Can b (resolution s.n * v.card)
      (fun p : Z × Y => m (f p.1, p.2)) (fun p => m (g p.1, p.2)) := by
  induction v using Finset.induction_on generalizing f with
  | empty =>
    rw [show f = g from funext (fun _ => h _ (Finset.notMem_empty _)),
      Finset.card_empty, Nat.mul_zero]
    exact Can.refl _
  | insert z v hz ih =>
    rw [Finset.card_insert_of_notMem hz, Nat.mul_succ, Nat.add_comm]
    let σ := Equiv.swap (f z) (g z)
    exact ((H.exchange hm hi (f z) (g z)).pre
      (fun p : Z × Y => (f p.1, p.2))).trans <|
      ih (σ.injective.comp hf) (by
        intro i hi
        change σ (f i) = _
        by_cases e : i = z
        · subst i
          exact Equiv.swap_apply_left ..
        · have eq := h i (mt Finset.mem_insert.mp (not_or.mpr ⟨e, hi⟩))
          exact (Equiv.swap_apply_of_ne_of_ne
            (hf.ne e) (eq.trans_ne (hg.ne e))).trans eq)

end Live

/-! ## Pulses on drums -/

namespace Sends

variable {a : Wires X} {c : Wires Z}

lemma via {f : X → Y} {w : Wires Y}
    (h : Sends a a _root_.id → Sends a w f) : Sends a w f := h Sends.id

lemma then_any {f : X → Y} (h : Sends a free f) (g : Y → Z) :
    Sends a c (g ∘ f) := Sends.any.comp h

lemma loosen {f : X → Z} (h : Sends a free f) : Sends a c f :=
  h.then_any (c := c) _root_.id

end Sends

/-- Step the first factor for a finite set of values of the second. -/
def jump (a : Drum X) (back : Bool) (u : Finset Y) (x : X) (y : Y) :=
  if y ∈ u then orient back a.next x else x

/-- Fast stepping, at cost `N^k` per trigger value, in any memory layout with
the indicated chunking. `Y` triggers; `Z` stays inert. -/
def Pulse (b : Bench s) (a : Drum X) (w : Wires X) (k : ℕ) : Prop :=
  ∀ ⦃Y Z : Type⦄ {m : X × Y × Z → s.Record},
    Sends (w ×ᵥ free ×ᵥ free) s.wires m → Injective m →
    ∀ (back : Bool) (u : Finset Y),
      Can b (cap s.n k * u.card) m (fun p => m (jump a back u p.1 p.2.1, p.2))

namespace Pulse

variable {a : Drum X} {w : Wires X} {k j : ℕ}

/-- One chunk: recode all triggered states. -/
theorem chunk (H : Live b) (a : Drum X) (hx : Nat.card X ≤ cap s.n k) :
    Pulse b a free (1+k) := by
  have := a.finite
  let := Fintype.ofFinite X
  intro Y Z m hs hi t u
  let e := Equiv.prodAssoc X Y Z
  have he : Sends (free ×ᵥ free) (free ×ᵥ free ×ᵥ free) e :=
    Sends.via fun h =>
      (h.fst.then_any Prod.fst).pair ((h.fst.then_any Prod.snd).pair h.snd)
  let g (p : X × Y) := (jump a t u p.1 p.2, p.2)
  have hg : Injective g := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain rfl : y = y' := congrArg Prod.snd h
    have hx : jump a t u x y = jump a t u x' y := congrArg Prod.fst h
    refine Prod.ext ?_ rfl
    unfold jump at hx
    split at hx
    · exact (orient t _).injective hx
    · exact hx
  refine ((H.recode (hs.comp he) (hi.comp e.injective) injective_id hg
    (Finset.univ ×ˢ u) ?_).pre e.symm).mono ?_
  · intro p hp
    have hn : p.2 ∉ u := fun h => hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
    exact Prod.ext (ite_eq_right hn).symm rfl
  · rw [Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← cap.mul, cap.base, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)

theorem all (h : Pulse b a w k) {m : X × Y → s.Record}
    (hs : Sends (w ×ᵥ free) s.wires m) (hi : Injective m) (t : Bool) :
    Can b (cap s.n k) m (fun p => m (orient t a.next p.1, p.2)) := by
  let e (p : X × Unit × Y) := (p.1, p.2.2)
  have he : Sends (w ×ᵥ free ×ᵥ free) (w ×ᵥ free) e :=
    Sends.via fun h => h.fst.pair h.snd.snd
  let r (p : X × Y) := (p.1, (), p.2)
  have hl : LeftInverse r e := fun _ => rfl
  have c := h (hs.comp he) (hi.comp hl.injective) t {()}
  rw [Finset.card_singleton, Nat.mul_one] at c
  refine (c.pre r).final fun p => congrArg m (Prod.ext ?_ rfl)
  exact ite_eq_left (Finset.mem_singleton_self ())

variable {c : Drum Y} {v : Wires Y}

private def carry (c : Drum Y) (back : Bool) : Y :=
  if back then c.first else c.next.symm c.first

private lemma prod_jump (t : Bool) (u : Finset Z) (x : X) (y : Y) (z : Z) :
    jump (a.prod c) t u (x, y) z =
      (jump a t ({carry c t} ×ˢ u) x (y, z), jump c t u y z) := by
  simp only [jump, Finset.mem_product, Finset.mem_singleton]
  by_cases hz : z ∈ u
  · simp only [hz, ↓reduceIte, and_true]
    cases t with
    | true => rfl
    | false =>
      refine Prod.ext ?_ rfl
      change (if c.next y = c.first then a.next x else x) = _
      rw [← Equiv.eq_symm_apply]
      rfl
  · simp only [hz, ↓reduceIte, and_false]

/-- Two clocks with carry. Most significant first; cost essentially adds. -/
theorem prod (H : Live b) (ha : Pulse b a w k) (hc : Pulse b c v j) :
    Pulse b (a.prod c) (w ×ᵥ v) (max k j + 1) := by
  intro K Z m hs hi t u

  -- Most significant: augment key by checking the low clock for carry.
  let send : X × (Y × K) × Z ≃ (X × Y) × K × Z :=
    ⟨fun (x, (y, i), z) => ((x, y), i, z),
     fun ((x, y), i, z) => (x, (y, i), z), fun _ => rfl, fun _ => rfl⟩
  have se : Sends (w ×ᵥ free ×ᵥ free) ((w ×ᵥ v) ×ᵥ free ×ᵥ free) send :=
    Sends.via fun h =>
      (h.fst.pair (h.snd.fst.then_any Prod.fst)).pair
        ((h.snd.fst.then_any Prod.snd).pair h.snd.snd)
  let u' := ({carry c t} : Finset Y) ×ˢ u
  let g : (X × Y) × K × Z → (X × Y) × K × Z :=
    fun ((x, y), i, z) => ((jump a t u' x (y, i), y), i, z)
  have fst : Can b (cap s.n k * u.card) m (m ∘ g) := by
    have h := ha (hs.comp se) (hi.comp send.injective) t ({carry c t} ×ˢ u)
    rw [Finset.card_product, Finset.card_singleton, Nat.one_mul] at h
    exact h.pre send.symm

  -- Then least significant; other clock now inert.
  let low : Y × K × X × Z ≃ (X × Y) × K × Z :=
    ⟨fun (y, i, x, z) => ((x, y), i, z),
     fun ((x, y), i, z) => (y, i, x, z), fun _ => rfl, fun _ => rfl⟩
  have lo : Sends (v ×ᵥ free ×ᵥ free) ((w ×ᵥ v) ×ᵥ free ×ᵥ free) low :=
    Sends.via fun h =>
      ((h.snd.snd.then_any Prod.fst).pair h.fst).pair
        (h.snd.fst.pair (h.snd.snd.then_any Prod.snd))
  have snd := (hc (hs.comp lo) (hi.comp low.injective) t u).pre (low.symm ∘ g)

  refine ((fst.trans snd).final ?_).mono ?_
  · rintro ⟨⟨x, y⟩, i, z⟩
    exact congrArg m (Prod.ext (prod_jump t u x y i).symm rfl)
  · rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ ((H.budget k).add (H.budget j)).le

theorem relabel (h : Pulse b a w k) {e : X ≃ Y} (he : Sends w v e) :
    Pulse b (a.relabel e) v k := by
  intro K Z m hs hi t u
  let g := e.prodCongr (.refl (K × Z))
  have hg : Sends (w ×ᵥ free ×ᵥ free) (v ×ᵥ free ×ᵥ free) g :=
    Sends.via fun h => (he.comp h.fst).pair h.snd
  have c := (h (hs.comp hg) (hi.comp g.injective) t u).pre g.symm
  rw [comp_assoc, Equiv.self_comp_symm, comp_id] at c
  refine c.final fun p => congrArg m (Prod.ext ?_ rfl)
  change e (jump a t u (e.symm p.1) p.2.1) = jump _ _ _ _ _
  unfold jump
  split
  · cases t <;> rfl
  · exact e.apply_symm_apply _

end Pulse

/-! ## Pulses for our label system -/

namespace Live

variable (H : Live b)
include H

theorem pulse_chunk (k) : Pulse b (Dial.small s.n k) free (1+k) :=
  Pulse.chunk H _ (card_chunk _ _).le

theorem pulse_col : Pulse b (col s.n) colW 1203 :=
  (Pulse.prod H (Pulse.prod H (H.pulse_chunk 1200) (H.pulse_chunk 1200)) (H.pulse_chunk 64) :)

theorem pulse_row : Pulse b (row s.n) rowW 1205 :=
  (Pulse.prod H (H.pulse_chunk 1) (Pulse.prod H (H.pulse_chunk 1) H.pulse_col) :)

theorem pulse_dial : Pulse b (dial s.n) (highW ×ᵥ lowW) 1207 := by
  have h : Sends (free ×ᵥ rowW ×ᵥ colW) (highW ×ᵥ lowW) (label s.n) :=
    Sends.via fun h => (h.snd.fst.pair h.snd.snd.fst).pair (h.fst.pair h.snd.snd.snd)
  exact Pulse.relabel (Pulse.prod H (H.pulse_chunk 1) (Pulse.prod H H.pulse_row H.pulse_col)) h

end Live

/-! ## Homes and route operations -/

namespace Stock

variable (s : Stock d)

def blank (n) : Color n := (dark n, dark n)

/-- Home record in the small fields. -/
def base (x : s.cfg.Small) : s.Bank :=
  (x.1.low, (x.1.reg, x.2), x.1.cache, 0, blank s.n, none)

/-- Home record. -/
def cell (x : s.cfg.Addr) : s.Record := (x.1, s.base x.2)

lemma base_inj : Injective s.base :=
  LeftInverse.injective
    (g := fun p => (⟨p.1, p.2.2.1, p.2.1.1⟩, p.2.1.2)) (fun _ => rfl)

lemma cell_inj : Injective s.cell :=
  fun _ _ h =>
    let he := congrArg Prod.fst h
    Prod.ext he (s.base_inj (congrArg Prod.snd h))

lemma work_cell (x) : s.work (s.cell x) := rfl

/-- Generalization of `cell` with scratch; layout for shifting and scanning. -/
def stash (x : Label s.n × Reg s.n × s.cfg.Bin × Option s.Tok × Tag s.n) : s.Record :=
  (x.1.1, x.1.2, (x.2.1, x.2.2.1), x.2.2.2.1, x.2.2.2.2, blank s.n, none)

theorem stash_sends :
    Sends ((highW ×ᵥ lowW) ×ᵥ free ×ᵥ free ×ᵥ free ×ᵥ free) s.wires s.stash :=
  Sends.via fun h =>
    h.fst.fst.pair <| h.fst.snd.pair <| (h.snd.fst.pair h.snd.snd.fst).pair <|
      h.snd.snd.snd.fst.pair <| h.snd.snd.snd.snd.pair <|
        h.snd.fst.then_any (fun _ => (blank s.n, none))

theorem stash_inj : Injective s.stash :=
  LeftInverse.injective
    (g := fun x => ((x.1, x.2.1), x.2.2.1.1, x.2.2.1.2, x.2.2.2.1, x.2.2.2.2.1))
    (fun _ => rfl)

end Stock

namespace Live

variable (H : Live b)
include H

private def fields (s : Stock d) :
    s.cfg.Small ≃ Low s.n × Option s.Tok × Reg s.n × s.cfg.Bin where
  toFun x := (x.1.low, x.1.cache, x.1.reg, x.2)
  invFun p := (⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2)

lemma finite_small : Finite s.cfg.Small := by
  have := H.finite_tok
  exact Finite.of_equiv _ (fields s).symm

lemma cardCache : Nat.card (Option s.Tok) + 1 ≤ resolution s.n := by
  have := H.finite_tok
  rw [Finite.card_option]
  exact H.alphabet

lemma cardSmall : Budget s.n 667 (Nat.card s.cfg.Small) := by
  have hc := H.small ((Nat.le_succ _).trans H.cardCache)
  rw [Nat.card_congr (fields s), Nat.card_prod, card_low, Nat.card_prod,
    Nat.card_prod, card_chunk, Nat.card_fin]
  exact (H.budget 65).mul (hc.mul ((H.budget 600).mul (H.small H.lanes)))

/-- Arbitrary recoding on small fields, independent of High. -/
theorem rewrite_bank {f g : s.cfg.Small → s.Bank} (hf : Injective f) (hg : Injective g) :
    Can b (cap s.n 668) (fun x : s.cfg.Addr => (x.1, f x.2)) (fun x => (x.1, g x.2)) := by
  let e := Equiv.prodComm s.Bank (High s.n)
  have he : Sends (free ×ᵥ free) s.wires e :=
    Sends.via fun h => h.snd.loosen.pair h.fst.loosen
  have := H.finite_small
  let := Fintype.ofFinite s.cfg.Small
  refine ((H.recode he e.injective hf hg Finset.univ
    (fun _ h => (h (Finset.mem_univ _)).elim)).pre Prod.swap).mono ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact ((H.small le_rfl).mul H.cardSmall).le

theorem route (σ : Equiv.Perm s.cfg.Small) :
    Can b (cap s.n 668) s.cell (fun x => s.cell (x.1, σ x.2)) :=
  H.rewrite_bank s.base_inj (s.base_inj.comp σ.injective)

/-- Conditional shift; `stash` with zero scratch will give the operation
on home addresses. -/
theorem shift (back : Bool) (keys : Set (Reg s.n)) :
    Can b (cap s.n 1807) s.stash (fun p =>
      s.stash (if p.2.1 ∈ keys then orient back (dial s.n).next p.1 else p.1, p.2)) := by
  have he : Sends ((highW ×ᵥ lowW) ×ᵥ free ×ᵥ free) s.wires s.stash :=
    s.stash_sends.comp (Sends.via fun h => h.fst.pair <| h.snd.fst.pair h.snd.snd.loosen)
  refine ((H.pulse_dial he s.stash_inj back keys.toFinset).final ?_).mono ?_
  · intro p
    simp only [jump, Set.mem_toFinset]
  · have h := Finset.card_le_univ keys.toFinset
    rw [← Nat.card_eq_fintype_card, card_chunk] at h
    exact (Nat.mul_le_mul_left _ h).trans_eq (cap.mul ..)

/-- Recode entire records, paying for a finite set on which they may differ. -/
theorem rewrite_all {f g : Z → s.Record} (hf : Injective f) (hg : Injective g)
    (v : Finset Z) (h : ∀ z ∉ v, f z = g z) :
    Can b (resolution s.n * v.card) f g := by
  let m : s.Record × Unit → s.Record := Prod.fst
  have hm : Sends (free ×ᵥ free) s.wires m := Sends.via fun h => h.fst.loosen
  exact (H.recode hm (fun _ _ h => Prod.ext h rfl) hf hg v h).pre (fun z => (z, ()))

end Live

/-! ## Call staging -/

namespace Stage

variable (a : Call s.cfg)

def selected (x : s.cfg.Small) (c : Color s.n) :=
  a.selects x.1 c ∧ x.2 ∈ a.bins

def send (c : Color s.n) (i : s.cfg.Bin) : s.Bank :=
  (0, (0, i), none, 0, c, some none)

lemma send_ne (c : Color s.n) (i : s.cfg.Bin) (y : s.cfg.Small) :
    send c i ≠ s.base y :=
  fun e => Option.some_ne_none _ (show some none = none from congrArg
    (fun p : s.Bank => p.2.2.2.2.2) e)

/-- Parallel recoding for staging the call. -/
def place (x : s.cfg.Small) : s.Bank :=
  if h : ∃ c, selected a x c then send h.choose x.2 else s.base x

lemma inj : Injective (place a) := by
  intro x y e
  unfold place at e
  split at e <;> split at e
  · rename_i hx hy
    have hc : hx.choose = hy.choose :=
      congrArg (fun p : s.Bank => p.2.2.2.2.1) e
    have hi := congrArg (fun p : s.Bank => p.2.1.2) e
    exact Prod.ext (a.inj (hc ▸ hx.choose_spec.1) hy.choose_spec.1) hi
  · exact (send_ne _ _ _ e).elim
  · exact (send_ne _ _ _ e.symm).elim
  · exact s.base_inj e

def stage (x : s.cfg.Addr) : s.Record := (x.1, place a x.2)

lemma skip (x : s.cfg.Addr) (hn : ¬ a.participates x) :
    stage a x = s.cell x := by
  have h : ¬∃ c, selected a x.2 c :=
    fun ⟨c, hc⟩ => hn ⟨⟨c, hc.1⟩, hc.2⟩
  exact Prod.ext rfl (dite_eq_right h)

lemma bay (h : s.cfg.High) {k c} (hc : a.selects k c) {i} (hi : i ∈ a.bins) :
    stage a (h, k, i) = s.bay (h, c) i := by
  have e : ∃ y, selected a (k, i) y := ⟨c, hc, hi⟩
  unfold stage place
  rw [dite_eq_left e, a.unique e.choose_spec.1 hc]
  rfl

lemma deploy (H : Live b) :
    Can b (cap s.n 668) s.cell (stage a) :=
  H.rewrite_bank s.base_inj (inj a)

lemma recover (H : Live b) :
    Can b (cap s.n 668) (stage a) s.cell :=
  H.rewrite_bank (inj a) s.base_inj

end Stage

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Digit
