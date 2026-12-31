module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Till
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Copy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Shell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Grid.Frame

/-!
# Basic packet laws

Entropy bounds, singleton, weakening.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

open NumberField Ridge
open Real (log)

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {A : Stack V L} {T : Teller V} {c : ℝ} {x : Code L} [SaveAPI]
  {P : Palette} {o : Pole} {C : Cone} {m N : ℕ} {a b : ℝ}


omit [Nonempty L] [SaveAPI] in
lemma View.Covers.join {s : Raster V L} {w : View V} {N : ℕ} {c : ℝ} {X : Type}
    {y : L → Fin N → X} {a}
    (h : ∀ i, w.Covers s (dot a (info (col y i))) c) :
    w.Covers s (dot a (info y)) (N*c) := by
  rw [info_col y,dot_iSup]
  simpa [finsum_eq_sum_of_fintype] using iSup h

variable {n : ℕ}

lemma Purse.box_cut {d : Clock} {y : L → Fin n → 𝓞 P.F} {e}
    (p : Purse T A {⟨⟨d,o⟩,info y,e⟩} c)
    (box : ∀ i, P.Box (col y i) N) (hn : 0 < N) (typed : ∀ w : View V, w.Typed (focus A d) o C (info y))
    (ha : 0 < a) (hb : a ≤ b) (tag : ∀ w : View V, ∀ i, w.Tag (focus A d) P o a b m (col y i))
    (q : Nat.Primes) (hq : b ≤ q.val * a) (div : q.val ^ m ∣ N) :
    e ≤ n * (C.arch * (P.d * log N - m * log (b/a))) := by
  obtain ⟨i,k⟩ := p.budget.choose_spec.warm q
  have h := Ready.bill (R := 0) (a := ⟨⟨d,o⟩,info y,e⟩) p.ready k
    (View.Covers.join fun i =>
      ((typed _).mono (col_le y i)).box zero_le_one ha hb hq hn div (box i) (tag _ i))
  rw [one_mul,one_mul] at h
  exact h


lemma Purse.box {d : Clock} {y : L → Fin n → 𝓞 P.F} {e}
    (p : Purse T A {⟨⟨d,o⟩,info y,e⟩} c)
    (box : ∀ i, P.Box (col y i) N) (hn : 0 < N) (typed : ∀ w : View V, w.Typed (focus A d) o C (info y)) :
    e ≤ n * (C.arch * (P.d * log N)) := by
  have h (w : View V) : ∀ i, w.Tag (focus A d) P o 1 1 0 (col y i) :=
    fun i => ⟨((typed w).mono (col_le y i)).home,fun _ g => False.elim (lt_asymm g.2.1 g.2.2)⟩
  simpa using p.box_cut box hn typed one_pos le_rfl h two (by norm_num [two]) (by simp)

lemma Till.box {d : Clock} {y : L → Fin n → 𝓞 P.F}
    (p : Till T A ⟨d,o⟩ x c) (le : info y ≤ x)
    (box : ∀ i, P.Box (col y i) N) (hn : 0 < N) (typed : ∀ w : View V, w.Typed (focus A d) o C (info y)) :
    energy A ⟨d,o⟩ (info y) ≤ n * (C.arch * (P.d * log N)) := by
  obtain ⟨_,_,k,r⟩ := p.sub le
  exact r.box box hn (k.typed le_rfl typed)

namespace Leaf
variable {r : Leaf} {Y : Report}

lemma Has.ent_nonneg (h : r.Has T Y) : 0 ≤ Y.entropy := by
  obtain ⟨_,pos,_,_,_,_,_,_,_,p,e⟩ := h.open_till one_pos
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right
    (p.energy_nonneg.trans_eq e) (by positivity)) r.C.arch_pos


lemma Has.ent_le (h : r.Has T Y) (hn : 0 < r.N) :
    Y.entropy ≤ r.P.d * log r.N := by
  obtain ⟨_,pos,_,_,_,_,_,k,p⟩ := h.unpack one_pos
  exact le_of_mul_le_mul_left (by
      rw [mul_comm _ Y.entropy]
      exact le_of_mul_le_mul_left (p.box k.box hn k.typed) (by positivity))
    r.C.arch_pos

lemma Has.cut (h : r.Has T Y) (hn : 0 < r.N)
    (ha : 0 < r.a) (hb : r.a ≤ r.b) (q : Nat.Primes) (hq : log (r.b/r.a) ≤ log q.val)
    (div : q.val ^ r.m ∣ r.N) :
    Y.entropy ≤ r.P.d * log r.N - r.m * log (r.b/r.a) := by
  obtain ⟨_,pos,_,_,_,_,_,k,p⟩ := h.unpack one_pos
  have bq := (div_le_iff₀ ha).mp
    ((Real.log_le_log_iff (div_pos (ha.trans_le hb) ha)
      (by exact_mod_cast q.prop.pos)).mp hq)
  apply le_of_mul_le_mul_left _ r.C.arch_pos
  rw [mul_comm _ Y.entropy]
  exact le_of_mul_le_mul_left (p.box_cut k.box hn k.typed ha hb k.tag q bq div) (by positivity)

lemma Has.weaken (h : r.Has T Y) (ha : r.a ≤ a) (hb : b ≤ r.b) (hm : m ≤ r.m)
    (hn : r.N ≤ N) :
    Has { r with m := m, a := a, b := b, N := N } T Y := by
  let s : Leaf := { r with m := m, a := a, b := b, N := N }
  let t := s.ticket (Y.entropy * r.C.arch)
  have aux (ε : ℝ) (he : 0 < ε) :
      t.Available T ∧ T.credit t ≤ Y.height * r.C.arch + ε := by
    obtain ⟨_,g,_,_,_,A,y,k,p⟩ := h.unpack he
    have k' : s.Written (focus A 0) y :=
      ⟨fun i => (k.box i).weaken hn,k.typed,fun _ i => (k.tag _ i).weaken ha hb hm⟩
    exact ⟨p.available (k'.on g _), le_of_mul_le_mul_left (p.bill (k'.on g _)) (by positivity)⟩
  exact ⟨(aux _ one_pos).1, le_of_forall_pos_le_add fun _ he => (aux _ he).2⟩


lemma zero (hn : 0 < r.N) : r.Has T ⟨0,0⟩ := by
  let A : Stack V Unit := ⊥
  have k : Writes r (focus A 0) (fun _ => 0) :=
    ⟨Grid.box_const _ hn,fun w => by rw [info_const]; exact w.typed_bot _ _ _,
      fun _ => View.tag_const _⟩
  have o := k.on 0
  rw [info_const] at o
  have p := Purse.nil T r.o
  simpa [Has] using And.intro (p.available o) (p.bill o)

/-- Normalize a written signal in grid coordinates. -/
lemma Writes.normalize {s : Raster V L} {y} (h : r.Writes s y) :
    ∃ z, info z = info y ∧ r.P.Base z r.N ∧ r.Writes s z := by
  obtain ⟨c,hc⟩ := h.box.translate
  have e : info (y-fun _ => c) = info y :=
    Setoid.ext fun _ _ => sub_left_inj
  exact ⟨_,e,hc,hc.box,by rw [e]; exact h.typed, fun w => (h.tag w).sub (View.tag_const _)⟩

lemma Written.normalize {s : Raster V L} {y : L → Fin n → 𝓞 r.P.F}
    (h : r.Written s y) :
    ∃ z, info z = info y ∧ (∀ i : Fin n, r.P.Base (col z i) r.N) ∧ r.Written s z := by
  choose z e box k using fun i => (h.lane i).normalize
  exact ⟨col z, by rw [info_col (col z),info_col y]; exact iSup_congr e, box, .join k⟩

end Leaf

namespace Teller
variable {l h : ℝ} {Y : Report}

lemma zero (v : Valid l h m a b N) : T.pack P o l h m a b N ⟨0,0⟩ :=
  fun _ => Leaf.zero v.side

lemma ent_nonneg (v : Valid l h m a b N) (hy : T.pack P o l h m a b N Y) : 0 ≤ Y.entropy :=
  (hy v.sector).ent_nonneg

lemma ent_le (v : Valid l h m a b N) (hy : T.pack P o l h m a b N Y) :
    Y.entropy ≤ P.d * log N :=
  (hy v.sector).ent_le v.side

lemma exact_ent (v : Valid l h m a b N) (hy : T.pack P o l h m a b N Y)
    {q : ℕ} (hq : q = 2 ∨ q = 3) (ht : log (b/a) ≤ log q) (hd : q^m ∣ N) :
    Y.entropy ≤ P.d * log N - m * log (b/a) :=
  (hy v.sector).cut v.side v.start v.band.le
    ⟨q,by rcases hq with rfl|rfl <;> decide⟩ ht hd

lemma weaken (hy : T.pack P o l h m a b N Y)
    {a' b' : ℝ} {m' N' : ℕ} (ha : a ≤ a') (hb : b' ≤ b) (hm : m' ≤ m) (hn : N ≤ N') :
    T.pack P o l h m' a' b' N' Y :=
  fun k => (hy k).weaken ha hb hm hn

end Teller

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
