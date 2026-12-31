module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.PerformanceInsert
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Banks and storage

Arrows coming from raw matrices can be assigned support.
The supports let us pass fresh matrix resolutions through
even infinite families of test arrows.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Active

open scoped Ac

variable {A C : Ac} [Tensor A] {F : AF A C}
  (D : Active F) (S : Store)

/-- Arrows with controlled supports (not necessarily all arrows).
Only the consequences for commutation are retained. -/
structure Vault where
  bank : S.Region → D.Bank
  mono {r t} (h : r ≤ t) {a b : A} (f : Mor (F a) (F b)) :
    (bank r).ok f → (bank t).ok f
  tiny {r} {a b : A} (f : Mor (F a) (F b)) :
    (bank r).ok f → ∃ t, t ≤ r ∧ S.Tiny t ∧ (bank t).ok f
  commute {r t} {a b u v : A} {f : Mor (F a) (F b)} {g : Mor (F u) (F v)} :
    (bank r).ok f → (bank t).ok g → Disjoint r t → D.Commute f g

namespace Vault
variable {D S} (V : D.Vault S)

abbrev holds (s) {a b : A} (f : Mor (F a) (F b)) := (V.bank s).ok f

/-- Active isomorphisms are available at equal rank. -/
structure Deep (l : A → ℝ) : Prop where
  unit : l (tUnit A) = 1
  bip (a b) : l (bip a b) = l a + l b
  width (x : ℝ) : 0 ≤ x → ∃ a, l a = x
  iso {a b} {r} : S.Bank r → l a = l b →
    ∃ e : IsoA (F a) (F b), V.holds r e.hom ∧ V.holds r e.inv

variable {M : Type}

/-- Control a family of arrows on the intersection with the seed region s. -/
def Thin (s : S.Region) {U W : M → A} (p : M → Prop)
    (f : ∀ m, Mor (F (U m)) (F (W m))) : Prop :=
  ∃ r, S.Tiny r ∧ ∀ m, p m → V.holds (r ⊔ sᶜ) (f m)

namespace Deep
variable {V} {l} (d : V.Deep l) {s : S.Region} (hs : S.Bank s)

include d
private lemma tower (B : D.Bank) (a : A) (P : Mor (F a) (F a) → Prop)
    (add : ∀ f g, P f → P g → P (f+g))
    (cell : ∀ (p : Out F a) (q : In F a), B.ok p → B.ok q → P (p ≫ₐ q)) (n : ℕ) :
    ∃ b, l b = 1 + n ∧ ∀ (p : Mor (F a) (F b)) (q : Mor (F b) (F a)),
      B.ok p → B.ok q → P (p ≫ₐ q) := by
  induction n with
  | zero => exact ⟨_,by simpa using d.unit,cell⟩
  | succ n ih =>
    obtain ⟨b,e,h⟩ := ih
    refine ⟨Langlands.bip b (tUnit A), by rw [d.bip,e,d.unit,Nat.cast_succ,add_assoc], fun p q hp hq => ?_⟩
    have k := add _ _
      (h _ _ (B.seq hp (B.map bip.fst)) (B.seq (B.map bip.inl) hq))
      (cell _ _ (B.seq hp (B.map bip.snd)) (B.seq (B.map bip.inr) hq))
    rw [Mor.seq_assoc,Mor.seq_assoc p, ← Mor.seq_add,
        ← raₐ% AF.map_seq,← raₐ% AF.map_seq,← Mor.add_seq,
        ← AF.map_add,bip.total,AF.map_aid,Mor.aid_seq] at k
    exact k

include hs

lemma rich : (V.bank s).Rich := by
  intro a P _ add cell
  obtain ⟨n,h⟩ := exists_nat_gt (l a)
  obtain ⟨b,e,t⟩ := d.tower (V.bank s) a P add
    (fun p q i j => cell p q i j trivial) n
  have e' : l a ≤ l b := by
    rw [e]
    exact h.le.trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨c,k⟩ := d.width _ (sub_nonneg.mpr e')
  have hc : l (Langlands.bip a c) = l b := by rw [d.bip,k,add_sub_cancel]
  obtain ⟨_,u,v⟩ := d.iso hs hc
  have i := t _ _ ((V.bank s).seq ((V.bank s).map bip.inl) u)
    ((V.bank s).seq v ((V.bank s).map bip.fst))
  rwa [Mor.seq_assoc,raₐ% IsoA.hom_inv,← AF.map_seq,bip.inl_fst,AF.map_aid] at i

lemma fresh (a : A) (r : S.Region) (hr : S.Tiny r) (P : Out F a → In F a → Prop)
    (k : ∀ p q, V.holds (s \ r) p → V.holds (s \ r) q → P p q) :
    (V.bank s).Split a P := by
  intro _ z f c
  exact d.rich (hs.sdiff hr) a _ z f fun p q hp hq _ =>
    c p q (V.mono sdiff_le _ hp) (V.mono sdiff_le _ hq) (k p q hp hq)

lemma clears {U W : M → A} {p : M → Prop}
    {f : ∀ m, Mor (F (U m)) (F (W m))} (k : V.Thin s p f) : Clears (V.bank s) p f := by
  obtain ⟨r,hr,t⟩ := k
  exact fun a => d.fresh hs a r hr _ fun _ _ _ hq m hm =>
    V.commute (t m hm) hq
      (disjoint_sdiff_self_right.sup_left (disjoint_compl_left.mono_right sdiff_le))

omit d hs in
lemma clean {T : ActionA C A} {z : (ActionA.regular A).ModData T F}
    {V : z.active.Vault S} {x : C} {a : A} (d : V.Deep l) (hs : S.Bank s)
    (i : Mor x (F a)) (j) (e : i ≫ₐ j = aid _) (k : V.holds ⊤ (j ≫ₐ i)) :
    z.Clean (V.bank s) i := by
  obtain ⟨r,-,hr,t⟩ := V.tiny _ k
  exact ⟨j,e,fun b => d.fresh hs b r hr _ fun _ _ hp hq =>
    ⟨V.commute t hp disjoint_sdiff_self_right, V.commute t hq disjoint_sdiff_self_right⟩⟩

end Deep
end Vault
end OAI.NumberTheory.Langlands.Active
