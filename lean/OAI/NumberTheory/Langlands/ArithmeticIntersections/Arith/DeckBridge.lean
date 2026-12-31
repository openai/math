module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UltraConeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeckBridge.DeckTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest.Signature
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory.Existence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strict.Strict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize

/-!
# Instantiation of abstract EC in framed systems
-/


noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeckBridge
open Restrict ECTest Saturation

structure AModel where
  sys : Arith
  full : Full sys
  trimmed : Trimmed sys
  deck : Deck sys

attribute [instance] AModel.full AModel.trimmed

def th (D : Language) : Theory where
  Model := AModel
  Tok A := A.sys.Token
  nonempty_tok _ := ⟨.obj .c 0⟩
  Sym n := D.sym n ⊕ PLift (n = 5)
  rel {A} {n} s := s.elim (fun t => D.rel t A.sys) fun (h : PLift (n = 5)) =>
    h.down.symm ▸ Displays A.deck

open Theory

variable {κ : Cardinal.{0}} (rest : Principle) {D : Language} (ok : D.Good) {A B : AModel}

include ok

theorem small : SmallSignature (th D) := by
  intro n
  change #(D.sym n ⊕ PLift (n = 5)) ≤ _
  rw [mk_sum]
  rw [lift_id, lift_id]
  exact add_le_of_le aleph0_lt_continuum.le (ok.small n)
    ((mk_le_aleph0 ..).trans aleph0_lt_continuum.le)

theorem ahom (m : Map A.sys B.sys) (h : m.Strong) (d : m.Decked A.deck B.deck) :
    @Hom (th D) A B m.token := by
  rintro n (s | ⟨⟨rfl⟩⟩) v
  · exact (ok.ok m h s v).go
  · exact (displays_decked m).mpr d v

theorem detects {f} (h : @Hom (th D) A B f) :
    ∃ m : Map A.sys B.sys, m.Strong ∧ m.Decked A.deck B.deck ∧ m.token = f := by
  obtain ⟨m, s, rfl⟩ := ok.detects (R := A.sys) (S := B.sys) f fun _ t v => @h _ (.inl t) v
  exact ⟨m, s, (displays_decked m).mp (@h _ (.inr ⟨rfl⟩)), rfl⟩

theorem emb (m : Map A.sys B.sys) (h : m.Strong) (d : m.Decked A.deck B.deck)
    (i : Injective m.token) : @Emb (th D) A B m.token := by
  refine ⟨ahom ok m h d, i, ?_⟩
  rintro n (s | ⟨⟨rfl⟩⟩) v
  · exact (ok.ok m h s v).back ⟨trivial, i⟩
  · exact displays_reflect m d i

omit ok in
theorem rich (A : AModel) : ∀ᶠ X in club A.sys.Token, Rich A.deck X := by
  unfold Rich
  apply Ranges.diag (Ranges.token (by intro _ _ e; cases e; rfl))
  intro P
  obtain ⟨w, rfl, e⟩ := Witness.presenting A.deck P
  have h : ∀ᶠ X in club A.sys.Token, ∀ i, w.code i ∈ X :=
    eventually_all.mpr fun _ => Reflects.memorial trivial
  exact h.mono fun _ k _ => ⟨w, rfl, e, k⟩

include rest

theorem als (k : Suitable κ) : LS (th D) κ := by
  intro (A : AModel) X sz
  obtain ⟨Y, i, ys, r, S, w, v, m, s, j, e⟩ := k.hull ((rich A).and (rest A.sys).1) sz
  subst Y
  obtain ⟨a, d⟩ := descend m j r
  exact ⟨⟨S, w, v, a⟩, m.token, @emb _ ok ⟨S, w, v, a⟩ A m s d j,
    (mk_range_eq _ j).ge.trans ys, i⟩

theorem arest : Restrictions (th D) := by
  intro (A : AModel) X ret
  have man : Nonempty (Maneuver (R := A.sys) X) := by
    apply maneuver
    intro Z i c
    obtain ⟨f, h, a, b⟩ := ret Z i c
    obtain ⟨m, s, -, rfl⟩ := detects ok h
    exact ⟨m, s, a, b⟩
  have r : Rich A.deck X := by
    intro P hp
    obtain ⟨w, rfl, e⟩ := Witness.presenting A.deck P
    obtain ⟨f, h, a, b⟩ := ret _ (singleton_subset_iff.mpr hp) (countable_singleton _)
    obtain ⟨m, -, d, rfl⟩ := detects ok h
    refine ⟨w.push m, ?_, ?_, ?_⟩
    · exact eq_of_heq ((Token.obj.inj (b _ rfl)).2)
    · exact (w.frame_push m).symm.trans (e.symm ▸ d w.P)
    · rw [Witness.code_push]; exact fun _ => a _
  obtain ⟨S, w, v, m, s, j, e⟩ := (rest A.sys).2 man
  subst X
  obtain ⟨a, d⟩ := descend m j r
  exact ⟨⟨S, w, v, a⟩, m.token, @emb _ ok ⟨S, w, v, a⟩ A m s d j, rfl⟩

omit rest in
theorem cones [UltraConeAPI] : Ultracones (th D) := by
  intro I u ci (R : I → AModel)
  obtain ⟨S, w, v, b, f, congr, cone⟩ :=
    UltraConeAPI.cone u ci (fun i => (R i).sys) fun i => (R i).deck
  refine ⟨⟨⟨S, w, v, b⟩, f, fun h => congr _ _ h, ?_⟩⟩
  intro (A : AModel) g h
  let p (i) := @Hom (th D) A (R i) (g i)
  choose m s d me using fun i (hi : p i) => detects ok hi
  obtain ⟨n, ns, nd, a⟩ := cone A.sys A.deck p h m s d
  have : n.token = (fun t => f fun i => g i t) := funext fun t =>
    a t _ (Eventually.of_forall fun i hi => congrFun (me i hi) t)
  rw [← this]
  exact @ahom _ ok A ⟨S, w, v, b⟩ n ns nd

omit ok

public theorem existsECAPI [UltraConeAPI] : ExistsECAPI := by
  obtain ⟨D, ok⟩ := exists_language
  constructor
  intro R _ _ κ h sz
  let s : Saturation.Scale := ⟨κ, h.strongLimit, h.cof_gt⟩
  let A : AModel := ⟨R, inferInstance, inferInstance, Deck.ofTrim R⟩
  have k : Suitable 𝔠 := ⟨le_rfl,
    power_aleph0_of_le_continuum ((by simp : (2 : Cardinal) ≤ ℵ₀).trans aleph0_lt_continuum.le) le_rfl⟩
  obtain ⟨B, bsz, ec, g, gok⟩ := Theory.exists_ec (T := th D) (A := A) s (small ok)
    (cones ok) (als rest ok k) (als rest ok ⟨h.continuum_lt.le, h.power_aleph0⟩)
    (arest rest ok) (sz.token s.inf)
  change AModel at B
  obtain ⟨n, ns, -⟩ := detects ok gok
  refine ⟨B.sys, ⟨B.full, B.trimmed, sizeLE_of_token bsz, h, ?_⟩, n, ns⟩
  intro S _ m ms t z
  refine UltraConeAPI.returns h B.deck ?_ S z m ms
  intro S _ _ b z m ms d
  let C : AModel := ⟨S, inferInstance, inferInstance, b⟩
  refine Strict.returns (isRegular_cof (isSuccLimit_ord s.inf)) m ?_
  intro Z k
  obtain ⟨f, w, a⟩ := ec C m.token (z.token s.inf) (@ahom _ ok B C m ms d) Z k
  obtain ⟨r, rs, -, rfl⟩ := detects ok w
  exact ⟨r, rs, a⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeckBridge
