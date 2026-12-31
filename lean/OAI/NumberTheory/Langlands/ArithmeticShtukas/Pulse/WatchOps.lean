module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Watch
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen

/-!
# Stability of activation and monitoring

Independent noise may be added.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open LatticeModifications Period

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι]
  {Λ : Period ι} {A A' : Lab finiteKit}

namespace Watch

variable (z : Watch Λ A) (z' : Watch Λ A')

@[simp] lemma join_read (a) :
    (z.join z').read a = z.read a.1 + z'.read a.2 := rfl

@[simp] lemma pull_read (f : A' → A) (a) : (z.pull f).read a = z.read (f a) := rfl

@[simp] lemma join_phys (a) : (z.join z').phys a = z.phys a.1 + z'.phys a.2 := map_add ..

@[simp] lemma pull_phys (f : A' → A) (a) : (z.pull f).phys a = z.phys (f a) := rfl

variable {p : ℕ} [Fact p.Prime]

@[simp] lemma join_view (b : GL ι ℚ_[p]) (a) :
    (z.join z').view b a = z.view b a.1 + z'.view b a.2 := by
  rw [view, view, view, ← map_add]
  apply congrArg
  exact Subtype.ext (map_add ..)

@[simp] lemma pull_view (f : A' → A) (b : GL ι ℚ_[p]) (a) :
    (z.pull f).view b a = z.view b (f a) := rfl

/-- `z'` retains the generator bits and translation symmetries of `z`. -/
structure Grows : Prop where
  bit {g} : z.Bit g → z'.Bit g
  even {p : ℕ} [Fact p.Prime] {b : GL ι ℚ_[p]} : z.Even b → z'.Even b

lemma Grows.refl : z.Grows z := ⟨fun h => h, fun h => h⟩

lemma grows_join : z.Grows (z.join z') := by
  constructor
  · rintro g ⟨f, hf, h⟩
    exact ⟨fun a => (f a.1,a.2), fun a => Prod.ext (hf _) rfl, fun a => by simpa using h a.1⟩
  · intro p _ b h d
    obtain ⟨f,hf⟩ := h d
    refine ⟨f.prodCongr (.refl A'), fun a => ?_⟩
    rw [join_view, join_view, add_right_comm _ _ d, ← hf]
    rfl

lemma grows_pull (e : A' ≃ A) : z.Grows (z.pull e) := by
  constructor
  · rintro g ⟨f, hf, h⟩
    exact ⟨fun a => e.symm (f (e a)), fun a => by simp [hf _], fun a => by simpa using h (e a)⟩
  · intro p _ b h d
    obtain ⟨f,hf⟩ := h d
    exact ⟨e.trans (f.trans e.symm), fun a => by simpa using hf (e a)⟩

lemma Grows.trans {A'' : Lab finiteKit} {z : Watch Λ A} {z' : Watch Λ A'} {z'' : Watch Λ A''}
    (h : Grows z z') (h' : Grows z' z'') : Grows z z'' :=
  ⟨fun hg => h'.bit (h.bit hg), fun he => h'.even (h.even he)⟩

lemma join_flip : z.join z' =
    (z'.join z).pull (A' := A.prod A') (Equiv.prodComm A A') :=
  Watch.ext (funext fun _ => add_comm ..)

lemma grows_join' : z'.Grows (z.join z') := by
  rw [join_flip]
  exact (z'.grows_join z).trans ((z'.join z).grows_pull (A' := A.prod A') (Equiv.prodComm A A'))

variable {z z'}

lemma Bits.mono (h : z.Bits) (hg : z.Grows z') : z'.Bits :=
  top_unique ((le_of_eq h.symm).trans (AddSubgroup.closure_mono fun _ => hg.bit))

lemma Even.larger {b b' : GL ι ℚ_[p]} (h : z.Even b) (le : lat b ≤ lat b') :
    z.Even b' := by
  intro d
  obtain ⟨x,rfl⟩ := relMono_surjective le d
  obtain ⟨f,hf⟩ := h x
  have e a : relMono le_rfl le (z.view b a) = z.view b' a := relMono_digit ..
  exact ⟨f,fun a => by rw [← e, ← e, hf, map_add]⟩

variable {R R' : ℝ}

lemma Bound.join (h : z.Bound R) (h' : z'.Bound R') :
    (z.join z').Bound (R + R') := by
  intro a
  rw [join_phys]
  exact (norm_add_le ..).trans (add_le_add (h _) (h' _))

lemma Bound.mono (h : z.Bound R) (le : R ≤ R') : z.Bound R' := fun a => (h a).trans le

lemma Bound.nonneg (h : z.Bound R) : 0 ≤ R :=
  (norm_nonneg _).trans (h (Classical.ofNonempty))

lemma bound (z : Watch Λ A) : ∃ R, z.Bound R :=
  (Set.finite_range (fun a => ‖z.phys a‖)).bddAbove.imp fun _ h a => h ⟨a,rfl⟩

end Watch

namespace Scene
variable [Field E] [NumberField E] [IsGalois ℚ E] [Fintype κ]
  {s : Scene ι E κ} {z : Watch s.Λ A} {z' : Watch s.Λ A'}
  {r r' : ℝ} {p : Nat.Primes} {v : AbovePrime E p} {S : Sheet ι κ}

lemma MonitorAt.mono (h : s.MonitorAt z r v) (hg : z.Grows z') :
    s.MonitorAt z' r v := by
  obtain ⟨good,b,hb,he⟩ := h
  exact ⟨good,b,hb,hg.even he⟩

lemma FedAt.mono (h : s.FedAt z r) (hg : z.Grows z') :
    s.FedAt z' r := by
  refine ⟨h.1.mono hg, fun g => ?_⟩
  obtain ⟨q,w,hw,hm⟩ := h.2 g
  exact ⟨q,w,hw,hm.mono hg⟩

lemma WideAt.mono (h : s.WideAt z r) (hg : z.Grows z') :
    s.WideAt z' r :=
  fun σ => (h σ).mono hg

lemma MonitorAt.adjust (h : s.MonitorAt z r v)
    (hc : s.S.color = S.color) (hl : ∀ i, S.len i + r' ≤ s.S.len i + r) :
    (s.change S).MonitorAt z r' v := by
  obtain ⟨good,b,hb,he⟩ := h
  exact ⟨good.change S,b,hb.adjust hc hl,he⟩

lemma FedAt.adjust (h : s.FedAt z r)
    (hc : s.S.color = S.color) (hl : ∀ i, S.len i + r' ≤ s.S.len i + r) :
    (s.change S).FedAt z r' := by
  refine ⟨h.1, fun g => ?_⟩
  obtain ⟨q,w,hw,hm⟩ := h.2 g
  exact ⟨q,w,hw,hm.adjust hc hl⟩

lemma WideAt.adjust (h : s.WideAt z r)
    (hc : s.S.color = S.color) (hl : ∀ i, S.len i + r' ≤ s.S.len i + r) :
    (s.change S).WideAt z r' :=
  fun σ => (h σ).adjust (congrArg ((s.L.perm σ) ∘ ·) hc) hl

lemma MonitorAt.translate (h : s.MonitorAt z r v) (x : κ → ℝ) :
    (s.translate x).MonitorAt z r v :=
  h.adjust (S := s.S.translate x) rfl (by simp)

lemma FedAt.translate (h : s.FedAt z r) (x : κ → ℝ) :
    (s.translate x).FedAt z r :=
  h.adjust (S := s.S.translate x) rfl (by simp)

lemma WideAt.translate (h : s.WideAt z r) (x : κ → ℝ) :
    (s.translate x).WideAt z r :=
  h.adjust (S := s.S.translate x) rfl (by simp)

lemma MonitorAt.lower (h : s.MonitorAt z r v) (le : r' ≤ r) :
    s.MonitorAt z r' v :=
  h.adjust rfl fun _ => by gcongr

lemma FedAt.lower (h : s.FedAt z r) (le : r' ≤ r) :
    s.FedAt z r' :=
  h.adjust rfl fun _ => by gcongr

lemma WideAt.lower (h : s.WideAt z r) (le : r' ≤ r) :
    s.WideAt z r' :=
  h.adjust rfl fun _ => by gcongr

lemma WideAt.fed (h : s.WideAt z r) : s.FedAt z r :=
  (h 1).adjust (S := s.S) (by simp [recolor, change, Sheet.recolor]) fun _ => le_rfl

lemma WideAt.recolor (h : s.WideAt z r) (σ : Gal(E/ℚ)) :
    (s.recolor σ).WideAt z r := fun τ =>
  (h (τ * σ)).adjust (S := ((s.recolor σ).recolor τ).S)
    (by ext; simp [Scene.recolor, change, Sheet.recolor]) fun _ => le_rfl

lemma FedAt.monitor (h : s.FedAt z r) : ∃ (p : Nat.Primes) (v : AbovePrime E p),
    s.MonitorAt z r v := by
  obtain ⟨q,w,_,hm⟩ := h.2 1
  exact ⟨q,w,hm⟩

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
