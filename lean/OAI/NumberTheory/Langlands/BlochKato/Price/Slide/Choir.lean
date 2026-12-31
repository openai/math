module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Slide.Panel

/-!
# Adding a moving leg
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  (P : Pre O K s)
variable {α β γ L Ω : Type}

/-- A collection, closed in certain ways, of families of coupons.
We think of families as sets of terms of a sum, indexed also by an
"experiment". -/
structure Choir (Ω : Type) where
  has {α : Type} : (Option Ω → α → P.V) → Prop
  fixed {α : Type} (T : α → P.V) : has (fun _ => T)
  reindex {α β : Type} {X} : has X → (f : β → α) → has (fun w b => X w (f b))
  mul {α : Type} {X Y} (hx : has X) (hy : has Y) :
    has (fun w (a : α) => P.t (X w a) (Y w a))

namespace Choir

def first (Ω : Type) : Choir P Ω where
  has X := ∀ w, X w = X none
  fixed _ _ := rfl
  reindex h f w := by simp only [h w]
  mul hx hy w := by simp only [hx w, hy w]

variable {P}

def Fair (q : Charge P) [Fintype Ω] (μ : Mass Ω) (B : Choir P Ω) : Prop :=
  ∀ {α : Type} [Fintype α] {X : Option Ω → α → P.V}, B.has X →
    let c w := q.h (∑ a, X w a)
    0 < c none →
      (∀ ω, 0 < c (some ω)) ∧
      Real.log (c none) ≤ ∑ ω, μ.wt ω * Real.log (c (some ω))

lemma fair_first (q : Charge P) [Fintype Ω] (μ : Mass Ω) :
    Fair q μ (first P Ω) := by
  intro α _ X h
  change ∀ w, X w = X none at h
  dsimp
  simp only [show ∀ ω, X (some ω) = X none from fun _ => h _,
    ← Finset.sum_mul, μ.total, one_mul]
  exact fun hp => ⟨fun _ => hp, le_rfl⟩

variable (B : Choir P Ω) (loc : Option Ω → s)

def Adds (X : Option Ω → α → P.V) : Prop :=
  ∃ (Y : Option Ω → α → P.V) (_hy : B.has Y) (ι : Type) (_ : Fintype ι) (j : α → ι),
    ∀ w, P.note (X w) = P.note (fun a => P.t (sticker P (loc w) (j a)) (Y w a))

lemma Adds.up {X : Option Ω → α → P.V} (h : B.has X) : B.Adds loc X :=
  ⟨X,h, Unit, inferInstance, fun _ => (), fun _ => by simp [sticker]⟩

def extra : Choir P Ω where
  has := B.Adds loc
  fixed T := Adds.up B loc (B.fixed T)
  reindex := by
    rintro α β X ⟨Y, h, ι, _, j, e⟩ f
    exact ⟨_, B.reindex h f, ι, ‹_›, j ∘ f, fun w => Pre.note_pre (e w) f⟩
  mul := by
    rintro α X X' ⟨Y, h, ι, _, j, e⟩ ⟨Z, h', ν, _, k, f⟩
    refine ⟨_, B.mul h h', ι × ν, inferInstance, fun a => (j a, k a), fun w => ?_⟩
    simp only [P.note_t, e, f]
    have g := pin_pair P (loc w) j k
    unfold pin at g
    rw [g]
    exact mul_mul_mul_comm ..

lemma up {X : Option Ω → α → P.V} (h : B.has X) : (B.extra loc).has X :=
  Adds.up B loc h

lemma marked [Fintype β] (j : α → β) :
    (B.extra loc).has (fun w a => sticker P (loc w) (j a)) :=
  ⟨_, B.fixed (fun _ => P.u), β, inferInstance, j, fun w => by simp⟩

lemma tprod (p : Finset L) {X : Option Ω → α → L → P.V}
    (h : ∀ l, B.has (fun w a => X w a l)) :
    B.has (fun w a => P.tprod p (X w a)) := by
  unfold Pre.tprod
  induction p.toList with
  | nil => simpa using B.fixed (fun _ : α => P.u)
  | cons l _ ih => simpa using B.mul (h l) ih

end Choir

variable {P}

section
variable [DecidableEq I]

def Leg.loc {q : Charge P} [Fintype Ω] {μ : Mass Ω} (A : Leg q μ) :
    Option Ω → s
  | none => A.z
  | some ω => A.corner ω

def Step (q : Charge P) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (μ : Mass Ω) (A : Leg q μ) (B : Choir P Ω),
    B.Fair q μ → (B.extra A.loc).Fair q μ

theorem Step.coupling {q : Charge P} (step : Step q) : Coupling q := by
  intro L Ω α β _ _ _ _ μ A j T
  classical
  have ex (legs : Finset L) : ∃ B : Choir P Ω, B.Fair q μ ∧
      ∀ l ∈ legs, B.has (fun w a => sticker P ((A l).loc w) (j l a)) := by
    induction legs using Finset.induction with
    | empty => exact ⟨_, Choir.fair_first q μ, by simp⟩
    | @insert l _ _ ih =>
      obtain ⟨B,h,g⟩ := ih
      refine ⟨_, step μ (A l) B h, fun l' hl => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact B.marked _ _
      · exact B.up _ (g _ hl)
  obtain ⟨B,h,g⟩ := ex .univ
  let X (w) (a : α) l := sticker P ((A l).loc w) (j l a)
  exact h (B.mul (B.tprod .univ (X := X) (fun l => g l (Finset.mem_univ _))) (B.fixed T))

end

/-- A family with a mobile leg. -/
structure Lot (B : Choir P Ω) where
  α : Type
  ι : Type
  [finite : Fintype α]
  [sizes : Fintype ι]
  T : Option Ω → α → P.V
  has : B.has T
  j : α → ι

attribute [instance] Lot.finite Lot.sizes

namespace Lot

variable {B : Choir P Ω} (l : Lot B) (q : Charge P)

def showAt (w : Option Ω) (z : s) : P.V :=
  board P l.j (l.T w) z

def cost (w) (z) := q.h (l.showAt w z)
def log (w) (z) := Real.log (l.cost q w z)

lemma fixed [Fintype Ω] {μ : Mass Ω} (h : B.Fair q μ) (z : s)
    (hp : 0 < l.cost q none z) :
    (∀ ω, 0 < l.cost q (some ω) z) ∧
    l.log q none z ≤ ∑ ω, μ.wt ω * l.log q (some ω) z :=
  h (B.mul (B.fixed (fun a => sticker P z (l.j a))) l.has) hp

lemma fair_extra [Fintype Ω] (μ : Mass Ω) (loc : Option Ω → s)
    (h : ∀ l : Lot B, 0 < l.cost q none (loc none) →
      (∀ ω, 0 < l.cost q (some ω) (loc (some ω))) ∧
      l.log q none (loc none) ≤ ∑ ω, μ.wt ω * l.log q (some ω) (loc (some ω))) :
    (B.extra loc).Fair q μ := by
  rintro α _ X ⟨Y,hy,ι,_,j,hX⟩

  let l : Lot B := ⟨α,ι,Y,hy,j⟩
  have e w : q.h (∑ a, X w a) = l.cost q w (loc w) :=
    q.bill_eq (sum_bill P (hX w))
  dsimp
  simp only [e]
  exact h l

def child {R : Type} [Fintype R] (x y : s) (wt : Pattern l.ι R) : Lot B where
  α := l.α × l.ι × R × R
  ι := l.ι
  T w e := P.t (garnish P x y l.j wt e) (l.T w e.1)
  has := B.mul (B.fixed _) (B.reindex l.has Prod.fst)
  j e := e.2.1

def double : Lot B where
  α := l.α × l.α
  ι := l.ι × l.ι
  T w a := P.t (l.T w a.1) (l.T w a.2)
  has := B.mul (B.reindex l.has Prod.fst) (B.reindex l.has Prod.snd)
  j a := (l.j a.1, l.j a.2)

lemma cost_double (w z) :
    l.double.cost q w z = l.cost q w z * l.cost q w z := by
  rw [cost, cost, ← q.prod]
  apply q.bill_eq
  have h : P.note (fun a : l.α × l.α =>
      P.t (sticker P z (l.double.j a)) (l.double.T w a)) =
      P.note (fun a => P.t (P.t (sticker P z (l.j a.2)) (l.T w a.2))
        (P.t (sticker P z (l.j a.1)) (l.T w a.1))) := by
    simp only [double, P.note_t]
    have g := pin_pair P z (fun a : l.α × l.α => l.j a.1) (fun a => l.j a.2)
    simp only [pin] at g
    rw [g]
    ac_rfl
  refine (sum_bill P h).trans ?_
  simp [Fintype.sum_prod_type, showAt, board]

def Here (p : Finset I) : Prop :=
  ∀ a, P.Lives p (l.T none a)

lemma Here.double {p} (h : l.Here p) : l.double.Here p :=
  fun a => (h a.1).t (h a.2)

lemma here_some (x y z : s) :
    ∃ p, Active s p ∧ x.val ∈ p ∧ y.val ∈ p ∧ z.val ∈ p ∧ l.Here p := by
  classical
  obtain ⟨p, h, e⟩ := P.lives_all (l.T none)
  let r := insert x.val (insert y.val (insert z.val p))
  refine ⟨r, ?_, by simp [r], by simp [r], by simp [r], fun a => (e a).mono ?_⟩
  · simp [Active, r, Set.insert_subset_iff, h]
  · simp [r]
    grind

lemma log_double (w z) :
    l.double.log q w z = 2 * l.log q w z := by
  rw [log, log, cost_double, ← sq, Real.log_pow]
  norm_num

lemma amplify {p} (hp : l.Here p) (z) (hz : 0 < l.cost q none z)
    {ε : ℝ} (he : 0 < ε) (u : ℝ) :
    ∃ (k : Lot B) (a : ℝ), 0 < a ∧ u ≤ a * ε ∧ k.Here p ∧
      0 < k.cost q none z ∧ ∀ w y, k.log q w y = a * l.log q w y := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u / ε) (by norm_num : (1:ℝ) < 2)
  have hu := (div_lt_iff₀ he).mp hn

  suffices ∃ k : Lot B, k.Here p ∧ 0 < k.cost q none z ∧
      ∀ w y, k.log q w y = 2 ^ n * l.log q w y by
    obtain ⟨k,h⟩ := this
    exact ⟨k, _, pow_pos (by norm_num : (0:ℝ)<2) n, hu.le, h⟩
  clear hu hn
  induction n with
  | zero => exact ⟨l, hp, hz, by simp⟩
  | succ n ih =>
    obtain ⟨k,h,g,e⟩ := ih
    refine ⟨k.double, Here.double k h, ?_, fun w y => ?_⟩
    · rw [cost_double]; positivity
    · rw [log_double, e, pow_succ', mul_assoc]

end Lot
end Slide
end OAI.NumberTheory.Langlands.BlochKato.Price
