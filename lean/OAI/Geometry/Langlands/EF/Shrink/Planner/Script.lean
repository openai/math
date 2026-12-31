module

public import OAI.Geometry.Langlands.EF.Shrink.Planner.Normal
public import OAI.Geometry.Langlands.EF.Shrink.Links.LinkOps
import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Normal form along a script

Pure mathematics.
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Planner

open Page Filter

namespace Step
open scoped Classical

variable {s : Scale} {a b : Bank s} {p : ℕ}
variable (u : Step a b)

abbrev Triple := a.X × u.C × b.X

/-- Fixed-width representation of own label, witness and next label. -/
structure Codec where
  word : u.Triple ↪ RString s
  width (v) : (word v).1.val = slotWidth s

lemma codec (h : u.Good) (hw : slotWidth s ≤ s.b^80) : Nonempty u.Codec := by
  have bound : Fintype.card u.Triple ≤ Fintype.card (Fin (slotWidth s) → Bool) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    refine (Nat.mul_le_mul h.source (Nat.mul_le_mul h.witness h.target)).trans ?_
    have eq : slotWidth s = s.b^6 + (s.b^6 + s.b^6) := by unfold slotWidth; omega
    rw [← pow_add, ← pow_add, eq]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  refine ⟨⟨⟨fun v => ⟨⟨_, Nat.lt_succ_iff.mpr hw⟩, e v⟩, ?_⟩, fun _ => rfl⟩⟩
  exact fun _ _ eq => e.injective (eq_of_heq (congr_arg_heq Sigma.snd eq))

abbrev Extra := u.S ⊕ Unit

def delta := Fintype.card (Cell s) * Fintype.card u.Extra * slotWidth s

variable (e : u.Codec) (v : Form b p)

def Valid (t : u.T) (r : Row s) (x : a.X)
    (o i : u.Extra → Cord) (w : u.Triple) : Prop :=
  w.1 = x ∧ (∀ j, o j = forget (e.word w)) ∧
    ∃ ws : u.S → u.Triple, (∀ j, i (.inl j) = forget (e.word (ws j))) ∧ u.audit t r w ws

def cons : Form a p where
  D := u.D × v.D
  S := u.Extra ⊕ v.S
  P := v.P
  T := u.T × v.T
  cap := v.cap + u.delta
  ok x d := u.ok x d.1 && v.ok (u.next x d.1) d.2
  j x d := v.j (u.next x d.1) d.2
  tag x d n := (u.tag x d.1 n, v.tag (u.next x d.1) d.2 n)
  links x d := ((u.links x d.1).addL Links.emptyL).addL (v.links (u.next x d.1) d.2)
  pins x d := v.pins (u.next x d.1) d.2
  tab t r x q o i :=
    if h : ∃ w, u.Valid e t.1 r x (o ∘ Sum.inl) (i ∘ Sum.inl) w then
      v.tab t.2 r h.choose.2.2 q (o ∘ Sum.inr) (i ∘ Sum.inr)
    else 0

lemma cons_tab (t : u.T) (t' : v.T) (r) (w : u.Triple) (ws : u.S → u.Triple)
    (q) (o i : u.Extra ⊕ v.S → Cord)
    (ho : ∀ j, o (.inl j) = forget (e.word w))
    (hi : ∀ j, i (.inl (.inl j)) = forget (e.word (ws j))) :
    (u.cons e v).tab (t, t') r w.1 q o i =
      if u.audit t r w ws then v.tab t' r w.2.2 q (o ∘ Sum.inr) (i ∘ Sum.inr) else 0 := by
  dsimp [cons]
  split
  next h =>
    obtain ⟨-, ho', ws', hi', ha⟩ := h.choose_spec
    have he : h.choose = w :=
      e.word.injective (forget_inj ((ho' (.inr ())).symm.trans (ho _)))
    have hs : ws' = ws :=
      funext fun j => e.word.injective (forget_inj ((hi' j).symm.trans (hi j)))
    rw [he, hs] at ha
    rw [he, ite_eq_left ha]
  next h =>
    rw [ite_eq_right (fun ha => h ⟨w, rfl, ho, ws, hi, ha⟩)]

variable (z : Fin p → Packet s) (x : a.State)

def trip (q : u.Choice) (c : Cell s) : u.Triple :=
  (x.2 c, q.2.1 c, q.2.2 c)

def check (q : u.Choice) (c : Cell s) : Prop :=
  u.audit (u.tag x.1 q.1 c.1) c.2 (u.trip x q c)
    (fun i => u.trip x q ((u.links x.1 q.1).src (c, i)).1)

lemma pass_iff (q) : u.pass x q ↔ u.ok x.1 q.1 ∧ ∀ c, u.check x q c := Iff.rfl

def embed (r : u.Choice × v.Index) : (u.cons e v).Index :=
  ((r.1.1, r.2.1), fun c =>
    Sum.elim (fun _ => e.word (u.trip x r.1 c.1)) (fun j => r.2.2 (c.1, j)) c.2)

lemma inj : Function.Injective (u.embed e v x) := by
  rintro ⟨q, d⟩ ⟨q', d'⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have he (c) : u.trip x q c = u.trip x q' c :=
    e.word.injective (congrFun h₂ (c, .inl (.inr ())))
  have hq := congrArg Prod.fst h₁
  have hd := congrArg Prod.snd h₁
  exact Prod.ext (Prod.ext hq
    (Prod.ext (funext fun c => congrArg (·.2.1) (he c)) (funext fun c => congrArg (·.2.2) (he c))))
    (Prod.ext hd (funext fun c => congrFun h₂ (c.1, .inr c.2)))

lemma image_nonzero (r : (u.cons e v).Index) (h : (u.cons e v).term z x r ≠ 0) :
    r ∈ Set.range (u.embed e v x) := by
  have hw (c) : ∃ w : u.Triple, w.1 = x.2 c ∧ ∀ j, r.2 (c, .inl j) = e.word w := by
    have nz := (u.cons e v).row_ne z x h c
    dsimp [Form.row, cons] at nz
    split at nz
    next h => exact ⟨h.choose, h.choose_spec.1, fun j => forget_inj (h.choose_spec.2.1 j)⟩
    exact (nz rfl).elim
  choose w hw ho using hw
  let q : u.Choice := (r.1.1, fun c => (w c).2.1, fun c => (w c).2.2)
  have eq (c) : u.trip x q c = w c := Prod.ext (hw c).symm rfl
  refine ⟨(q, r.1.2, fun c => r.2 (c.1, .inr c.2)), Prod.ext rfl (funext ?_)⟩
  rintro ⟨c, j|j⟩
  · rw [ho, ← eq]
    rfl
  · rfl

variable (q : u.Choice) (d : v.Index)

lemma row_embed (c) :
    (u.cons e v).row z x (u.embed e v x (q, d)) c =
      if u.check x q c then v.row z (u.dest x q) d c else 0 := by
  exact u.cons_tab e v _ _ _ (u.trip x q c)
    (fun i => u.trip x q ((u.links x.1 q.1).src (c, i)).1) _ _ _ (fun _ => rfl) (fun _ => rfl)

lemma weight_embed :
    weight (u.embed e v x (q, d)).2 = weight d.2 + u.delta := by
  let f : Messages s (u.Extra ⊕ v.S) := (u.embed e v x (q, d)).2
  change weight f = _
  rw [weight, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type (α₁ := u.Extra)]
  rw [Finset.sum_add_distrib, add_comm, weight, Fintype.sum_prod_type (α₁ := Cell s)]
  refine congrArg (Nat.add _) ?_
  have hw (c j) : (f (c, .inl j)).1.val = slotWidth s := e.width _
  simp [hw, delta, mul_assoc]

lemma term_embed :
    (u.cons e v).term z x (u.embed e v x (q, d)) =
      if u.pass x q then v.term z (u.dest x q) d else 0 := by
  by_cases hc : ∀ c, u.check x q c
  · have eprod : (∏ c, (u.cons e v).row z x (u.embed e v x (q, d)) c) =
        ∏ c, v.row z (u.dest x q) d c :=
      Finset.prod_congr rfl (fun c _ => by rw [row_embed, ite_eq_left (hc c)])
    rw [Form.term, weight_embed, eprod, Form.term]
    rw [← ite_and]
    refine if_ctx_congr ?_ (fun _ => rfl) (fun _ => rfl)
    simp [pass_iff, hc, cons, embed, dest, and_assoc]
  · rw [ite_eq_right (fun hp => hc ((u.pass_iff ..).mp hp).2)]
    obtain ⟨c, hc⟩ := not_forall.mp hc
    by_contra h
    exact (u.cons e v).row_ne z x h c (by rw [row_embed, ite_eq_right hc])

lemma cons_eval :
    u.op (v.eval z) = (u.cons e v).eval z := by
  funext x
  unfold op Form.eval
  simp_rw [if_sum]
  rw [← Fintype.sum_prod_type']
  refine @Fintype.sum_of_injective ℚ _ _ ?_ ?_ _ (u.embed e v x) (u.inj e v x)
    _ _ (fun r hr => ?_) (fun _ => (u.term_embed e v z x _ _).symm)
  exact not_ne_iff.mp (fun h => hr (u.image_nonzero e v z x r h))

end Step

variable {s : Scale}

section

variable {S T : Type}

/-- Combine two sets of links independently. -/
def mergeLinks (a : LinkCode s S) (b : LinkCode s T) : LinkCode s (S ⊕ T) :=
  fun v i => match i with
  | .inl j => ((a v j).1, Sum.elim (a v j).2.1 (fun _ => false), (a v j).2.2)
  | .inr j => ((b v j).1, Sum.elim (fun _ => false) (b v j).2.1, (b v j).2.2)

set_option backward.isDefEq.respectTransparency.types false in
lemma merge_encode (l : Links s S) (r : Links s T) :
    mergeLinks (encodeLinks l) (encodeLinks r) = encodeLinks (l.addL r) := by
  funext v i
  cases i <;>
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl) <;>
    cases j <;>
    simp [mergeLinks, encodeLinks, Links.pull_addL_inl, Links.pull_addL_inr]

private lemma at_wire {α ι β : Type} [Bits α] [Finite ι] [Bits β] {f : α → ι → β}
    (i) (h : Rewire f) : Rewire (fun x => f x i) :=
  (Rewire.eval (A := fun _ => β) i).comp h

lemma merge_rewire [Finite S] [Finite T] :
    Rewire (fun x : LinkCode s S × LinkCode s T => mergeLinks x.1 x.2) := by
  refine .pi fun v => .pi ?_
  rintro (i|j)
  · have h : Rewire (fun x : LinkCode s S × LinkCode s T => x.1 v i) :=
      at_wire i (at_wire v .fst)
    refine .pair (.comp .fst h) (.pair (.pi ?_) (.comp .snd (.comp .snd h)))
    rintro (k|k)
    · exact at_wire k (.comp .fst (.comp .snd h))
    · exact .const _
  · have h : Rewire (fun x : LinkCode s S × LinkCode s T => x.2 v j) :=
      at_wire j (at_wire v .snd)
    refine .pair (.comp .fst h) (.pair (.pi ?_) (.comp .snd (.comp .snd h)))
    rintro (k|k)
    · exact .const _
    · exact at_wire k (.comp .fst (.comp .snd h))

lemma merge_tc [Finite S] [Finite T] :
    TC 0 (fun x : LinkCode s S × LinkCode s T => mergeLinks x.1 x.2) :=
  .rewire merge_rewire

end

variable {p len low k : ℕ}
variable {a b : Bank s} (u : Step a b) (e : u.Codec) (v : Form b p)

-- Large product Bits instance in this lemma
set_option synthInstance.maxSize 256 in
private lemma cheap (hu : u.Good) (hv : v.Good len low k) :
    Via (fun x => (a.enc x.1, x.2)) (s.tiny 80 + (1+len)*(s.tiny 80+2)) (u.cons e v).coarse := by
  obtain ⟨f, hf, ef⟩ := hu.cheap
  obtain ⟨g, hg, eg⟩ := hv.cheap
  change Via (fun x : a.Γ × u.D × v.D => (a.enc x.1, x.2)) _ ((u.cons e v).coarse :
    a.Γ × (u.D × v.D) → Bool × s.Cost × (Node s → u.T × v.T) ×
      LinkCode s (u.Extra ⊕ v.S) × PinCode s v.P)
  refine ⟨fun x =>
    let y := f (x.1, x.2.1)
    let z := g (y.2.1, x.2.2)
    (y.1 && z.1, z.2.1, fun n => (y.2.2.1 n, z.2.2.1 n),
     mergeLinks (mergeLinks y.2.2.2 (encodeLinks Links.emptyL)) z.2.2.2.1, z.2.2.2.2), ?_, ?_⟩
  · tvolume [hf, hg, @merge_tc]
    simp [add_mul]
    omega
  · rintro ⟨x, d, j⟩
    dsimp only
    rw [ef (x, d)]
    dsimp only [Step.coarse]
    rw [eg (u.next x d, j)]
    dsimp only [Form.coarse]
    rw [merge_encode, merge_encode]
    rfl

lemma cons_good (hu : u.Good) (hv : v.Good len low k) :
    (u.cons e v).Good (1+len) low k where
  coin := by
    change width (u.D × v.D) ≤ _
    rw [width_prod, add_mul, one_mul]
    exact Nat.add_le_add hu.coin hv.coin
  tag := by
    change width (u.T × v.T) ≤ _
    rw [width_prod, add_assoc, add_mul, one_mul]
    exact Nat.add_le_add hu.tag hv.tag
  slot := by
    change Fintype.card (u.Extra ⊕ v.S) ≤ _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, add_mul, one_mul]
    have := hu.slot
    have := hv.slot
    omega
  pin := hv.pin
  cheap := cheap u e v hu hv
  bound := by
    change v.cap + u.delta ≤ _
    rw [add_comm 1, add_mul, one_mul, ← add_assoc]
    refine Nat.add_le_add hv.bound (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
    rw [Fintype.card_sum, Fintype.card_unit]
    exact Nat.add_le_add_right hu.slot _
  support _ _ h := hv.support _ _ (Bool.and_eq_true _ _ |>.mp h).2
  small _ _ _ _ _ _ := by
    dsimp [Step.cons]
    split
    · exact hv.small ..
    · simp

lemma prepend (hw : slotWidth s ≤ s.b^80) {l : ℕ} {f : Op a b} (hf : Script a b l f)
    (hv : v.Good len low k) :
    ∃ w : Form a p, w.Good (l+len) low k ∧ ∀ z, f (v.eval z) = w.eval z := by
  induction hf generalizing len with
  | refl => exact ⟨v, by simpa using hv, fun _ => rfl⟩
  | step u hu =>
    obtain ⟨e⟩ := u.codec hu hw
    exact ⟨_, cons_good u e v hu hv, u.cons_eval e v⟩
  | comp _ _ ih jh =>
    obtain ⟨u, hu, eu⟩ := jh v hv
    obtain ⟨w, hw, ew⟩ := ih u hu
    rw [add_assoc]
    exact ⟨w, hw, fun z => by rw [Function.comp_apply, eu, ew]⟩

lemma normal_form (hw : slotWidth s ≤ s.b^80) {f : Op a b} (hf : Script a b len f)
    {t : Terminal b p} (ht : t.Good k) (low : ℕ) :
    ∃ w : Form a p, w.Good len low k ∧ ∀ z, f (t.finish low z) = w.eval z := by
  obtain ⟨w, hw, ew⟩ := prepend _ hw hf (t.normal_good low ht)
  exact ⟨w, hw, fun z => by rw [t.normal_eval low ht z, ew]⟩

end OAI.Geometry.Langlands.EF.Shrink.Planner
