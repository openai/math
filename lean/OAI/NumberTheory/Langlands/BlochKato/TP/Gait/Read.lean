module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Bill

/-!
# Reading ports at pages

Reindexing the limit.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio CX REC Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type}
  {F : Fabric R (HD I K)}
  {a b c : HD I K}

lemma voiceUp_refl (x : Voice F J a) : voiceUp le_rfl x = x := by
  ext j
  change (F.up ∅ le_rfl).H _ _ = _
  have e : F.up ∅ (le_refl a) = (F.slot ∅ a).id := by ext; exact F.up_self ..
  rw [e,DC.id_H]
  rfl

lemma voiceUp_comp (p : a ≤ b) (q : b ≤ c) (x : Voice F J a) :
    voiceUp q (voiceUp p x) = voiceUp (p.trans q) x :=
  funext fun _ => up_comp ..

namespace Desk

variable {d : Desk K} {x : ℕ}

local notation "house " n:arg => nest d.S (offset I d.v) x n

lemma atPrice_eq (u : d.Rollup F J x) {n} (p : house n ≤ a) :
    d.atPrice x a u = voiceUp p (u.val n) := by
  have h : ∃ n, house n ≤ a := ⟨_,p⟩
  rw [atPrice,dite_eq_left h]
  change voiceUp h.choose_spec (u.val _) = _
  have g {n m} (nm : n ≤ m) (p : house n ≤ a) :
      voiceUp p (u.val n) = voiceUp ((nest_anti _ _ _ nm).trans p) (u.val m) := by
    have k : voiceUp (nest_anti _ _ _ nm) (u.val m) = u.val n :=
      funext (u.property _)
    rw [← k, voiceUp_comp]
  rcases le_total h.choose n with i|i
  · exact g i _
  · exact (g i _).symm

lemma atPrice_up (u : d.Rollup F J x) (g : ∃ n, house n ≤ a) (p : a ≤ b) :
    voiceUp p (d.atPrice x a u) = d.atPrice x b u := by
  obtain ⟨_,g⟩ := g
  rw [atPrice_eq u g, voiceUp_comp]
  exact (atPrice_eq u (g.trans p)).symm

lemma atPrice_nest (u : d.Rollup F J x) (n) :
    d.atPrice x (house n) u = u.val n := by
  rw [atPrice_eq u (le_refl (house n)), voiceUp_refl]

variable {k m : ℕ → ℕ}

lemma lower_eq (p : d.bill I x k ≤ d.bill I x m) :
    d.lower (F:=F) (J:=J) x k m = voiceUp p := dite_eq_left p

lemma lower_refl (x k) (y : d.Mark F J x k) :
    d.lower x k k y = y := by rw [lower_eq le_rfl, voiceUp_refl]

lemma lower_comp {n} (hk : swift k) (hm : swift m) (hn : swift n)
    (mk : m ≤ᶠ[uf.f] k) (nm : n ≤ᶠ[uf.f] m) (y : d.Mark F J x k) :
    d.lower x m n (d.lower x k m y) = d.lower x k n y := by
  have p := d.bill_anti I x hk hm mk
  have q := d.bill_anti I x hm hn nm
  rw [lower_eq p, lower_eq q, lower_eq (p.trans q), voiceUp_comp]

lemma Valid.series (v : d.Valid) (u : d.Rollup F J x) :
    d.Series (fun k => d.peek x k u) := by
  intro k m hk hm mk
  rw [lower_eq (d.bill_anti I x hk hm mk)]
  exact atPrice_up u (v.roof_bill I _ hk) _

lemma Valid.lower_peek (v : d.Valid) (u : d.Rollup F J x)
    (hk : swift k) (hm : swift m) (mk : m ≤ᶠ[uf.f] k) :
    d.lower x k m (d.peek x k u) = d.peek x m u :=
  v.series u _ _ hk hm mk

lemma Valid.peek_ext (v : d.Valid) {u t : d.Rollup F J x}
    (eq : ∀ k, swift k → d.peek x k u = d.peek x k t) : u = t := by
  apply Subtype.ext
  funext n
  obtain ⟨k,hk,p⟩ := v.bill_cofinal I x n
  rw [← atPrice_nest, ← atPrice_nest,
    ← atPrice_up u (v.roof_bill I _ hk) p, ← atPrice_up t (v.roof_bill I _ hk) p]
  exact congrArg _ (eq k hk)

variable {f : ∀ k, d.Mark F J x k}

private lemma agree (s : d.Series f) (hk : swift k) (hm : swift m)
    (p : d.bill I x k ≤ a) (q : d.bill I x m ≤ a) :
    voiceUp p (f k) = voiceUp q (f m) := by
  have h := hk.sup hm
  rw [← s _ _ h hk (Eventually.of_forall fun _ => le_max_left _ _)]
  rw [← s _ _ h hm (Eventually.of_forall fun _ => le_max_right _ _)]
  rw [lower_eq (d.bill_anti I x h hk (Eventually.of_forall fun _ => le_max_left _ _)),
      lower_eq (d.bill_anti I x h hm (Eventually.of_forall fun _ => le_max_right _ _)),
      voiceUp_comp, voiceUp_comp]

lemma Valid.series_eq (v : d.Valid) (s : d.Series f) :
    ∃! u : d.Rollup F J x, ∀ k, swift k → d.peek x k u = f k := by
  choose k hk p using v.bill_cofinal I x
  let u : d.Rollup F J x := ⟨fun n => voiceUp (p n) (f (k n)), by
    intro n m h
    have e : voiceUp h (voiceUp (p n) (f (k n))) = voiceUp (p m) (f (k m)) := by
      rw [voiceUp_comp]
      exact agree s (hk _) (hk _) _ _
    exact congrFun e⟩
  have read (m) (hm : swift m) : d.peek x m u = f m := by
    obtain ⟨n,h⟩ := v.roof_bill I x hm
    rw [peek, atPrice_eq u h]
    change voiceUp h (voiceUp (p n) _) = _
    rw [voiceUp_comp, agree s (hk _) hm _ le_rfl, voiceUp_refl]
  exact ⟨u,read,fun _ h => v.peek_ext fun m hm => (h m hm).trans (read m hm).symm⟩

end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
