module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MigrationFleet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short

/-!
# Dropping routes

Distinct cuts in a legal route cannot collide except at zero, almost everywhere.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type}
variable {c l : Set (HD I K)} {c' l' : RowSeq I (Set (Paint K))}
variable {d e : HD I K} {d' e' : RowSeq I (Paint K)}


namespace Studio
namespace Job

def drop (w : Job (HP I K) (HS I K)) : RowSeq I (Job (Pole K) (Seam K)) :=
  match w with
  | .tag i p => fun n r => .tag i (reps p n r)
  | .edge i j x => fun n r => .edge i j (reps x n r)

lemma payer_drop (w : Job (HP I K) (HS I K)) (n : ℕ) (r : I n) :
    (w.drop n r).payer = w.payer := by cases w <;> rfl

lemma used_drop (w : Job (HP I K) (HS I K)) (n : ℕ) (r : I n) :
    (w.drop n r).used = w.used := by cases w <;> rfl

lemma draw_val (w : Job (HP I K) (HS I K)) : Draw w.val (fun n i => (w.drop n i).val) := by
  cases w with
  | tag i p => exact (draw p).mark i
  | edge i j x => exact (draw x).seam i j

lemma Legal.drop {w : Job (HP I K) (HS I K)} (hw : w.Legal (hRoad I K)) :
    ∀ᶠ n in uf.f, ∀ r, (w.drop n r).Legal (shortRoad K) := by
  cases w with
  | tag i p => exact (draw_zero.le (draw p)).mp hw
  | edge i j x =>
    obtain ⟨hne,hx,hs⟩ := hw
    filter_upwards [(draw_zero.le (draw x)).mp hx, HS.Short.compact hs (draw x)] with n hx hs r
    exact ⟨hne, hx r, hs r⟩

end Job
namespace Route

def drop : Route (HP I K) (HS I K) → RowSeq I (Route (Pole K) (Seam K))
  | .nil => fun _ _ => .nil
  | .cons w l => fun n r => .cons (w.drop n r) (l.drop n r)

variable {L : Route (HP I K) (HS I K)}

lemma pay_drop (L : Route (HP I K) (HS I K)) (n : ℕ) (i : I n) :
    (L.drop n i).pay = L.pay := by
  induction L <;> simp [drop, Job.payer_drop, *]

lemma used_drop (L : Route (HP I K) (HS I K)) (n : ℕ) (i : I n) :
    (L.drop n i).used = L.used := by
  induction L <;> simp [drop, Job.used_drop, *]

lemma Legal.drop (h : L.Legal (hRoad I K)) :
    ∀ᶠ n in uf.f, ∀ r, (L.drop n r).Legal (shortRoad K) := by
  induction L with
  | nil => filter_upwards; intros; trivial
  | cons w L ih =>
    obtain ⟨hw, hp, hL⟩ := h
    filter_upwards [hw.drop, ih hL] with n hw hL r
    rw [Route.drop, Legal, used_drop, Job.payer_drop]
    exact ⟨hw r, hp, hL r⟩

lemma Legal.cart (h : L.Legal (hRoad I K)) :
    Cart L.cuts (fun n i => (L.drop n i).cuts) := by
  induction L with
  | nil => exact Cart.empty
  | cons w L ih =>
    obtain ⟨hw, -, hL⟩ := h
    exact (ih hL).insert w.draw_val hw.nonneg

lemma Legal.rigid (h : L.Legal (hRoad I K)) :
    ∀ᶠ n in uf.f, ∀ i, ∀ d ∈ L.cuts, ∀ e ∈ L.cuts,
      reps d n i ≠ 0 → reps d n i = reps e n i → d = e := by
  induction L with
  | nil => simp
  | cons w L ih =>
    obtain ⟨hw, hp, hL⟩ := h
    filter_upwards [ih hL, w.draw_val.eventually, hL.cart.eventually] with n h hw hL i
    have hp' : (w.drop n i).payer ∉ (L.drop n i).used := by
      rwa [Job.payer_drop, used_drop]
    have fresh : reps w.val n i ≠ 0 → reps w.val n i ∉ dropCuts L.cuts n i := by
      rw [hw, hL]
      exact fun hn => Job.notMem_cuts hn hp'
    rintro d (rfl | hd) e (rfl | he) hn eq
    · rfl
    · exact (fresh hn ⟨_, he, eq.symm⟩).elim
    · exact (fresh (eq ▸ hn) ⟨_, hd, eq⟩).elim
    · exact h i _ hd _ he hn eq

end Route

lemma Forest.drop (h : Forest (hRoad I K) c) (hc : Cart c c') :
    ∀ᶠ n in uf.f, ∀ i, Forest (shortRoad K) (c' n i) := by
  obtain ⟨L,hL,rfl⟩ := h
  filter_upwards [hL.drop, hL.cart.eq hc] with n h e i
  exact ⟨_, h i, e i⟩

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP
