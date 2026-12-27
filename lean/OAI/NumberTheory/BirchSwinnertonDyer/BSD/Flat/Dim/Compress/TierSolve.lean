module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BitSeen

/-!
# Unique-solution recovery

Recovers a function as the unique solution of checkable equations, using the
fact that we can try the verifier on an arbitrary guess and obtain sound
tests on the restriction to genuine guesses. The verifier itself can use
`Reads` (not needing stronger notions).

Also some recovery lemmas useful when paying to ensure a successfully
tested fake actually decodes an array.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

variable {Ω α β : Type} {c d : ℕ}

/-- Encoding f; we can pay to enforce that decoded values are in its image. -/
def ImageCheck [View β] (c : ℕ) (f : α → β) (y : Ω → α) : Prop :=
  Tests c
    (fun g => ∃ a, g.Sees (fun ω => f (y ω)) (f a))
    (fun g ω => g.Sees (fun w => f (y w)) (f (y ω)))

theorem recover_unique {γ δ : Type} [View β] [View γ] [View δ]
    (x : Ω → γ) (y : Ω → α) (f : α → β)
    (hc : ImageCheck c f y)
    (check : Ω × α → δ × δ)
    (hd : Reads d (fun p => (x p.1, f p.2)) check)
    (ok : ∀ ω a, (check (ω,a)).1 = (check (ω,a)).2 ↔ a = y ω) :
    Reads (c+d) x (fun ω => f (y ω)) := by
  apply (Tests.and hc (hd.atAll (fun ω => (ω,y ω)))).weaken
  rintro g ⟨⟨a, ha⟩, chk⟩
  have eq : (fun ω => (check (ω,y ω)).1) = fun ω => (check (ω,y ω)).2 :=
    funext (fun ω => (ok _ _).mpr rfl)
  have read (ω : Ω) (hx : g.Sees x (x ω)) :
      g.Sees (fun w => f (y w)) (f (y ω)) := by
    have h := chk (ω,a) ((Fake.sees_prod ..).mpr ⟨hx,ha⟩)
    obtain ⟨h₁,h₂⟩ := (Fake.sees_prod ..).mp h
    rw [eq] at h₁
    rw [← (ok ..).mp (h₁.unique h₂)]
    exact ha
  exact ⟨read, fun ω hx => ⟨read ω hx, (Fake.sees_prod ..).mpr ⟨hx, read ω hx⟩⟩⟩

namespace ImageCheck
variable [View β] {f : α → β} {y : Ω → α}

theorem mono (h : ImageCheck c f y) (le : c ≤ d) : ImageCheck d f y :=
  Tests.mono h le

theorem pi {I : Type} [Fintype I] {y : Ω → I → α}
    (h : ∀ i, ImageCheck c f (fun ω => y ω i)) :
    ImageCheck (Fintype.card I*c) (fun a i => f (a i)) y := by
  apply ((Tests.all h).mono (by simp)).weaken
  intro g hg
  choose a ha using hg
  exact ⟨⟨a,(Fake.sees_pi ..).mpr ha⟩, fun _ k i => k.app i⟩

theorem pair {γ δ : Type} [View δ] {e : γ → δ} {z : Ω → γ}
    (h : ImageCheck c f y) (k : ImageCheck d e z) :
    ImageCheck (c+d) (Prod.map f e) (fun ω => (y ω,z ω)) :=
  (Tests.and h k).weaken fun _ ⟨⟨a,ha⟩,⟨v,hv⟩⟩ =>
    ⟨⟨(a,v),(Fake.sees_prod ..).mpr ⟨ha,hv⟩⟩, fun _ t => (Fake.sees_prod ..).mp t⟩


/-- Enforce membership in a more restrictive image by reading (relative
to arbitrary candidates in the wider image) a pair of checks whose equality
ensures membership. -/
theorem restrict {α' γ : Type} [View γ] (e : α' → α) (x : Ω → α')
    (h : ImageCheck c f (fun ω => e (x ω)))
    (check : α → γ × γ) (read : Reads d f check)
    (sound : ∀ a, (check a).1 = (check a).2 → ∃ a', f a = f (e a'))
    (ok : ∀ ω, (check (e (x ω))).1 = (check (e (x ω))).2) :
    ImageCheck (c+d) (fun a => f (e a)) x := by
  apply (Tests.and h (read.atAll (fun ω => e (x ω)))).weaken
  rintro g ⟨⟨a,ha⟩,check⟩
  refine ⟨?_, fun _ t => ⟨t,t⟩⟩
  obtain ⟨u,v⟩ := (Fake.sees_prod ..).mp (check a ha)
  rw [funext ok] at u
  obtain ⟨z,hz⟩ := sound a (u.unique v)
  rw [hz] at ha
  exact ⟨z,ha⟩


/-- Via a range check. Encoding into a finite interval. -/
theorem index {w n : ℕ} (e : α ≃ Fin n) (hn : n < 2^w) (y : Ω → α) :
    ImageCheck (64*(w+1)) (fun a => (e a).val) y := by
  let i : α → Fin (2^w) := fun a => ⟨(e a).val, (e a).isLt.trans hn⟩
  have cw : ImageCheck 0 Fin.val (fun ω => i (y ω)) := by
    apply Tests.free
    intro g
    obtain ⟨v,hv,h⟩ := g.sees_nat_exists (x := fun ω => (i (y ω)).val) (fun _ => Fin.isLt _)
    exact ⟨⟨v,hv⟩,h⟩
  refine (restrict i y cw
    (fun a => (decide (a.val < n),true)) (d := 64*(w+1)) ?_ ?_ ?_).mono (by simp)
  · have rd : Reads (64*(w+1)) (Fin.val (n := 2^w)) (fun a => decide (a.val < n)) :=
      ((Reads.wired Fin.val (Wired.id.pair (.const n))).trans
        (Honors.nat_lt (fun a => a.isLt) (fun _ => hn)).reads).mono (by simp)
    exact rd.map (Wired.id.pair (.const true))
  · intro a ha
    have ha' : a.val < n := of_decide_eq_true ha
    exact ⟨e.symm ⟨_,ha'⟩, by simp [i]⟩
  · intro ω
    exact decide_eq_true (e _).isLt


theorem rank {w : ℕ} [Finite α] (h : Nat.card α < 2^w) (y : Ω → α) :
    ImageCheck (64*(w+1)) num y := by
  rw [funext (num_eq (α := α))]
  exact index _ h y

theorem array {I : Type} [Finite I] [Finite α] (b : Board) (y : Ω → I → α)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    ImageCheck (b.tier 0) (fun a i => num (a i)) y := by
  let := Fintype.ofFinite I
  refine (pi (fun _ => rank (sα.trans_lt b.bits) _)).mono ?_
  exact b.tier_low (Board.card_as_nat hI) (by board_size)
end ImageCheck

namespace Source
variable {b : Board} {s : Source b Ω} {I : Type} {t u : ℕ}

/-- Source enlarged with arbitrary candidate register-array guess. -/
@[instance_reducible] def guess (s : Source b Ω) (I α : Type) :
    Source b (Ω × (I → α)) :=
  Source.of b (fun p => (s.key p.1, fun i => num (p.2 i)))

lemma guess_y (s : Source b Ω) (I α : Type) : (s.guess I α).Reg 0 (fun p => p.2) :=
  (s.guess I α).input.snd

lemma Got.guess [View β] {x : Ω → β} (hx : s.Got t x) (I α : Type) :
    (s.guess I α).Got t (fun p => x p.1) :=
  ((Reads.wired _ Wired.id.fst).trans ((hx.pull Prod.fst).reads)).mono (by simp)


lemma Reg.guess {J : Type} {x : Ω → J → β} (hx : s.Reg t x) (I α : Type) :
    (s.guess I α).Reg t (fun p => x p.1) := hx.got.guess I α

variable [Finite α] [Finite I]

/-- To recover y from source s, enlarge with arbitrary candidate a.
Recover equation sides l,r such that l=r iff a is genuine. -/
lemma solve [View β] (y : Ω → I → α) {l r : Ω × (I → α) → β}
    (hl : (s.guess I α).Got t l) (hr : (s.guess I α).Got u r)
    (ok : ∀ ω a, l (ω,a) = r (ω,a) ↔ a = y ω)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (max t u + 2) y :=
  (recover_unique s.key y _ (ImageCheck.array b y hI sα) _ (hl.pair hr).reads ok).mono
    ((b.tier_add ..).trans (b.tier_mono (by tier_le)))

lemma solveReg {J : Type} [Finite β] (y : Ω → I → α) {l r : Ω × (I → α) → J → β}
    (hl : (s.guess I α).Reg t l) (hr : (s.guess I α).Reg u r)
    (ok : ∀ ω a, l (ω,a) = r (ω,a) ↔ a = y ω)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (max t u + 2) y := by
  refine solve y hl.got hr.got ?_ hI sα
  intro ω a
  rw [← ok]
  simp [funext_iff,num_inj.eq_iff]


lemma Reg.inverse {e : Ω → I ≃ α} (he : s.Reg t (fun ω i => e ω i))
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (t+4) (fun ω j => (e ω).symm j) := by
  have a := s.guess_y α I
  refine (solveReg _ ((he.guess α I).gather a) ((s.guess α I).static id) ?_).up
  intro ω q
  change (fun j => e ω (q j)) = id ↔ _
  rw [funext_iff,eq_comm (a := q),funext_iff]
  exact forall_congr' fun j => eq_comm.trans (e ω).symm_apply_eq.symm


/-! ## Partial bijections -/

omit [Finite α] [Finite I] in
lemma Reg.orElse {x : Ω → I → α} (hx : s.Reg t x) (d : α) :
    s.Reg t (fun ω i => Option.elim i d (x ω)) := by
  refine ((hx.got.map (Wired.pi (f := fun a i => Option.elim i (num d) a) ?_)).cong ?_)
  · rintro (_|i)
    · exact Wired.const _
    · exact Wired.id.app i
  · intro ω; funext i; cases i <;> rfl

lemma Reg.bind [Finite β] {x : Ω → I → Option α} {r : Ω → α → Option β}
    (hx : s.Reg t x) (hr : s.Reg u r)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card (Option α) ≤ b.L := by board_size)
    (sβ : Nat.card (Option β) ≤ b.L := by board_size) :
    s.Reg (max t u + 2) (fun ω i => (x ω i).bind (r ω)) := by
  refine ((hr.orElse none).gather hx).up.cong ?_
  intro ω i
  cases x ω i <;> rfl


lemma Reg.mask [Finite β] {x : Ω → I → Option α} (hx : s.Reg t x) (g : I → β)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card (Option α) ≤ b.L := by board_size)
    (sβ : Nat.card (Option β) ≤ b.L := by board_size) :
    s.Reg (t+5) (fun ω i => (x ω i).map (fun _ => g i)) := by
  refine ((s.static (fun i => some (g i))).branch (s.static (fun _ => none))
    (hx.test Option.isSome)).up.cong ?_
  intro ω i
  cases x ω i <;> rfl

omit [Finite α] [Finite I] in
private lemma check_mask (x : I → Option α) (y : α → Option I) :
    (∀ i, (x i).bind y = (x i).map (fun _ => i)) ↔ (∀ i a, x i = some a → y a = some i) := by
  constructor
  · intro h i a ha
    exact (ha ▸ h i : (some a).bind y = _)
  · intro h i
    cases ha : x i with
    | none => rfl
    | some a => exact h i a ha

omit [Finite I] in
private lemma check_num (x y : I → Option α) :
    (fun i => num (x i)) = (fun i => num (y i)) ↔ (∀ i, x i = y i) := by
  simp [funext_iff,num_inj.eq_iff]


/-- Inverting a partial bijection specified using options. -/
lemma Reg.inverse_partial {x : Ω → I → Option α} (hx : s.Reg t x)
    (y : Ω → α → Option I)
    (partial_inv : ∀ ω i a, x ω i = some a ↔ y ω a = some i)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size)
    (oI : Nat.card (Option I) ≤ b.L := by board_size)
    (oα : Nat.card (Option α) ≤ b.L := by board_size) :
    s.Reg (t+10) y := by
  have c := hx.guess α (Option I)
  have d := s.guess_y α (Option I)
  refine (solve _ ((c.bind d).got.pair (d.bind c).got)
    ((c.mask id).got.pair (d.mask id).got) ?_).up
  intro ω a
  simp only [Prod.mk.injEq, check_num, id_eq, check_mask, partial_inv]
  constructor
  · rintro ⟨h,k⟩
    funext j
    cases hi : y ω j with
    | some i => exact h i j hi
    | none =>
      cases hj : a j with
      | none => rfl
      | some i =>
        have kh := k j i hj
        rw [hi] at kh
        contradiction
  · rintro rfl
    exact ⟨fun _ _ => id, fun _ _ => id⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source
