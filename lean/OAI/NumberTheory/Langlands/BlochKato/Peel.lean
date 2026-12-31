module

public import OAI.NumberTheory.Langlands.ReplicationSign
public import OAI.NumberTheory.Langlands.BlochKato.Tone.ChimeGrade
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Peeling digits to pay for longitude

Paper 9 SW R3. Test a subset of the active alphabet against the thermal
references; use this to pay lower price on a digit quotient, the upper
price coming from catalyst caps. Grade recursively on kernel; we can use
a different quotient and different challenge subset at each step.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Function

variable {A B L H Q : ALab finiteKit} {G : Geo finiteKit}

attribute [local instance] finite_control

def challenge (A B : ALab finiteKit) (S : Set A) (t : Tone (A.prod B).lab) : ℝ :=
  ⨅ x : S, t (x,0) (0,0)

@[simp] theorem challenge_zero (A B) (S) : challenge A B S 0 = 0 := by
  unfold challenge
  change (⨅ _ : S, (0:ℝ)) = _
  cases isEmpty_or_nonempty S <;> simp

theorem challenge_le (S : Set A) (t : Tone (A.prod B).lab) {x : A} (hx : x ∈ S) :
    challenge A B S t ≤ t (x,0) (0,0) :=
  ciInf_le (Set.finite_range _).bddBelow (⟨x,hx⟩ : S)

theorem le_challenge {S : Set A} (hs : S.Nonempty) {t : Tone (A.prod B).lab} {r : ℝ}
    (h : ∀ x ∈ S, r ≤ t (x,0) (0,0)) : r ≤ challenge A B S t :=
  have : Nonempty S := hs.to_subtype
  le_ciInf fun x => h x.val x.property

/-- Dual prices: a fixed upper price, and lower prices determined by a tone
through challenges. -/
abbrev Quote (A B : ALab finiteKit) := ℝ × Tone (A.prod B).lab

def Quote.price (A B : ALab finiteKit) (p : Bool) (S : Set A) (q : Quote A B) :=
  if p then q.1 else challenge A B S q.2

/-- Two types of slots. -/
inductive Slot (G : Geo finiteKit) (A B : ALab finiteKit) (ℓ : ℕ) :
    Quote A B → State G (A.prod B).lab → Prop
  | cat (u : ℝ) (x : Em G A) (h : ShellCaps ℓ u A x.state) : Slot G A B ℓ (u,0) (x.state ⊗ₑ 0)
  | veil (t) (h : Tone.Veil A B t) (g : t.Good) : Slot G A B ℓ (0,t) (Tone.state G t)

/-- Every step can pay for a nontrivial digit quotient. -/
def Peels (A : ALab finiteKit) (ℓ : ℕ) (pays : Set A → Prop) : Prop :=
  ∀ L : ALab finiteKit, Nontrivial L → ∀ e : L →+ A, Injective e →
    ∃ (H Q : ALab finiteKit) (l : ALab.Flag H L Q) (S : Set A),
       Nontrivial Q ∧ (∀ q : Q, ℓ • q = 0) ∧
       (∀ x : L, l.p x ≠ 0 → e x ∈ S) ∧ pays S

theorem Peels.mono {ℓ : ℕ} {f g} (h : Peels A ℓ f)
    (k : ∀ S : Set A, S.Nonempty → f S → g S) :
    Peels A ℓ g := by
  intro L n e he
  obtain ⟨H,Q,l,S,hq,hℓ,mem,hf⟩ := h L n e he
  obtain ⟨q,hq'⟩ := exists_ne (0 : Q)
  obtain ⟨x,rfl⟩ := l.surjective q
  exact ⟨H,Q,l,S,hq,hℓ,mem, k S ⟨_, mem x hq'⟩ hf⟩

private def Live (A B : ALab finiteKit) (ℓ : ℕ) (p : Bool) {L : ALab finiteKit} (e : L →+ A)
    (q : Quote A B) (z : Em G L) :=
  (ShellCaps ℓ q.1 L z.state ∧ q.2 = 0) ∨
    (if p then z = Em.c _ _ q.1 else
      ∃ u, Tone.Chime L u ∧ z.state = Tone.state G u ∧
        (∀ x, u x 0 = q.2 (e x,0) (0,0)))

variable [EmHeatTheorem] [Split G] {p : Bool} {ℓ : ℕ} {q : Quote A B}

private theorem live0 (x) (hx : Slot G A B ℓ q x) :
    ∃ z : Em G (A.prod B), z.state = x ∧
      Live A B ℓ true (AddMonoidHom.id _) q (z.quot (.split A B)) ∧
      Live A B ℓ false (AddMonoidHom.id _) q (z.ker (.right A B)) := by
  cases hx with
  | cat u y h =>
    refine ⟨y.pair 0,rfl,Or.inl ⟨?_,rfl⟩,Or.inl ⟨?_,rfl⟩⟩
    · rw [(Em.quot_ker_of_push _ (y.pair 0) y 0 ?_).1]
      · exact h
      · rw [ALab.Flag.split_coord, push_refl, Em.state_pair]
    · rw [(Em.quot_ker_of_push _ (y.pair 0) 0 y ?_).2]
      · exact h
      · rw [ALab.Flag.right_coord, Em.state_pair, push_swap]
  | veil t h g =>
    have u := h.toBright.chime g
    refine ⟨(u.emitsPos G).em,rfl,Or.inr ?_,Or.inr ?_⟩
    · apply Em.ext
      change (grade (push _ (Tone.state G t))).1 = anchor _ _ 0
      rw [u.grade_flag, h.quot_zero g, anchor_zero]
      simp
    · refine ⟨_, u.ker_chime (.right A B), ?_, fun _ => rfl⟩
      exact congrArg Prod.snd (u.grade_flag _ G)

private theorem peel {z : Em G L} {e} (h : Live A B ℓ p e q z) (l : ALab.Flag H L Q)
    (hℓ : ∀ x : Q, ℓ • x = 0) (S : Set A) (mem : ∀ x : L, l.p x ≠ 0 → e x ∈ S) :
    Live A B ℓ p (e.comp l.i.addHom) q (z.ker l) ∧
      if p then z.quot l ≤ Em.c G Q (q.price A B p S)
      else Em.c G Q (q.price A B p S) ≤ z.quot l := by
  rcases h with ⟨h,h0⟩|h
  · refine ⟨Or.inl ⟨h.ker l,h0⟩, ?_⟩
    have h' := (Em.caps_iff (z.quot l) ..).mp ((h.quot l).caps hℓ)
    unfold Quote.price
    rw [h0, challenge_zero]
    split
    · exact h'.2.2
    · exact h'.2.1
  · cases p
    · obtain ⟨u,g,hz,hu⟩ := h
      refine ⟨Or.inr ⟨_, g.ker_chime l, ?_, ?_⟩, ?_⟩
      · rw [Em.state_ker,hz]
        exact congrArg Prod.snd (g.grade_flag l G)
      · intro x
        change u (l.i x) (l.i 0) = _
        rw [map_zero]
        exact hu _
      change Em.c G Q (challenge A B S q.2) ≤ _
      apply le_trans (Em.c_le_c _ _ (le_max_left _ 0))
      rw [Em.le_def, Em.state_c, Em.state_quot, hz]
      change Emits _ (grade _).1 _
      rw [g.grade_flag]
      refine (g.quot_chime l).low G (le_max_right ..) (fun a b hab => ?_)
      refine max_le ?_ ((g.quot_chime l).nonneg a b)
      rw [← (g.quot_chime l).trans a b (-b), add_neg_cancel, ← sub_eq_add_neg, ← map_zero l.p]
      obtain ⟨x,hx,eq⟩ := g.lift_eq l (a-b) 0
      rw [eq, hu]
      exact challenge_le _ _ (mem x (hx.symm ▸ sub_ne_zero.mpr hab))
    · change z = _ at h
      subst z
      rw [Em.quot_c, Em.ker_c]
      exact ⟨Or.inr rfl, le_rfl⟩

namespace Family.Works

variable [IsCone G]
  {f : Family G} {T : Test G} [∀ i, Split (T.H i)]
  (h : f.Works T) (κ : T.ι → Quote A B)
  {c : ℝ} (hi : (∑ i, T.w i * (κ i).1) ≤ c)
  (lo : Peels A ℓ fun S => c ≤ ∑ i, T.w i * challenge A B S (κ i).2)

include h hi lo

private theorem signed_peels {e : L →+ A} (he : Injective e) (z : T.Choir L)
    (hz : ∀ i, Live A B ℓ p e (κ i) (z i)) :
    f.Signed T c p L z := by
  induction hcard : Nat.card L using Nat.strong_induction_on generalizing L with
  | h n ih =>
    cases subsingleton_or_nontrivial L with
    | inl hl =>
      intro x _ _
      let g : Gate L.lab finiteKit.unit := ⟨⟨fun _ => (), fun _ => (0:L),
        fun _ => hl.allEq .., fun _ => rfl⟩, .const ..⟩
      have hx : x.state = 0 := push_injective g (Subsingleton.elim ..)
      rw [hx, h.aug_zero, lon_zero, mul_zero]
    | inr hl =>
      obtain ⟨H,Q,l,S,hq,hℓ,mem,bound⟩ := lo L hl e he
      have lt : Nat.card H < n := by
        rw [← hcard]
        let := Fintype.ofFinite H
        let := Fintype.ofFinite L
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        apply Fintype.card_lt_of_injective_not_surjective _ l.injective
        obtain ⟨q,hq'⟩ := exists_ne (0 : Q)
        obtain ⟨x,rfl⟩ := l.surjective q
        exact fun h => hq' ((l.exact' x).mpr (h x))

      have hp i := peel (hz i) l hℓ S mem
      refine h.signed_of_flag l z (h.signed_caps _ _ (fun i => (hp i).2) ?_) ?_
      · cases p
        · exact bound
        · exact hi
      · exact ih _ lt (e := e.comp l.i.addHom) (he.comp l.injective) _
          (fun i => (hp i).1) rfl

theorem passive_peels (u : T.Refs (A.prod B).lab)
    (slots : ∀ i, Slot (T.H i) A B ℓ (κ i) (u i))
    (x : State G A.lab) (hx : x ⊗ₑ 0 ∈ (f (A.prod B).lab).dom) :
    f.aug T u (x ⊗ₑ 0) ≤ c * lon x := by
  choose z hz h₁ h₂ using fun i => live0 _ (slots i)
  rw [← show Test.Choir.refs z = u from funext hz]
  exact h.passive z (h.signed_peels κ hi lo injective_id _ h₁)
    (h.signed_peels κ hi lo injective_id _ h₂) x hx

end Family.Works
end OAI.NumberTheory.Langlands.BlochKato
