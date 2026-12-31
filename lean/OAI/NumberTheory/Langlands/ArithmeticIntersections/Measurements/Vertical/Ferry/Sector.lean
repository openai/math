module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Launch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Desk

/-!
# Through extensions when the root has demands depending on sectors

Consider pricing by a narrow policy coming from a root sale S.
The Narrow world we start at can omit some demands of S (if S not
common to a family of scenes).

Here are the connections for reading the prices literally (including
for further world extensions in Narrow). For world kit K, testing is
unchanged if incorporating S again; so are Bands of price increments.
Thus can use the literal criteria for the appended pages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N L M : Type}

open Narrow

namespace Sector

/-- If pages have the same oscillators and records with possibly
different demands (e.g., samples coming from sectors), a literal
extension at one sample can be prolonged. Keep the entire new tail
of demands the same in every sample. -/
theorem prolong {I : Type*} {R : I → Page s p N L}
    {i : I} {P : Page s p N L}
    (hg : ∀ j, (R j).Good) (ho : ∀ j, (R j).osc = (R i).osc)
    (hr : ∀ j, (R j).recs = (R i).recs)
    (hp : P.Good) (hs : (R i).Sub P) :
    ∃ ds,
      let Q := fun j => { P with wants := (R j).wants ++ ds }
      Q i = P ∧ ∀ j, (Q j).Good ∧ (R j).Sub (Q j) := by
  obtain ⟨ds,hds⟩ := hs.wants
  refine ⟨ds, by dsimp only; rw [hds], fun j => ?_⟩
  have h : (R j).osc.Sub P.osc := by rw [ho j]; exact hs.osc
  refine ⟨⟨hp.valid, ?_⟩, ⟨h, by rw [hr j]; exact hs.recs, _, rfl⟩⟩
  intro d hd
  rcases List.mem_append.mp hd with h₁ | h₁
  · exact ((hg j).legit d h₁).extend h (hg j).valid.toValid hp.valid.toValid
  · exact hp.legit d (by rw [← hds]; exact List.mem_append.mpr (.inr h₁))

variable {c : LocalScene p N} {S : Sale o c.s p N L} {K J : Kit c.s p N L} {d : Desk c L}

local notation "K₀" => S.kit c.frame

abbrev Looks (S : Sale o c.s p N L) (d : Desk c L) :=
  d.Tests (S.literal c) S.pins

lemma root (h : Looks S d K) : Looks S d K₀ :=
  (S.tests_policy c _ _).mpr ⟨h.pins,h.allows⟩

theorem through (hs : K.Sub K₀) :
    Looks S d K ↔ Looks S d K₀ :=
  ⟨root, fun h => h.mono hs⟩

lemma tests (ho : (K₀).osc.Sub K.osc) :
    Looks S d ((K₀).union K) ↔ Looks S d K := by
  refine ⟨fun h => h.mono (Kit.Compat.sub_union_right ho.compat), ?_⟩
  intro h
  exact { h with sub := by rw [Desk.image_union]; exact (root h).sub.union h.sub }

lemma osc (ho : (K₀).osc.Sub K.osc) : ((K₀).union K).osc = K.osc :=
  ho.union_left

lemma apart (ho : (K₀).osc.Sub K.osc) (ho' : (K₀).osc.Sub J.osc) :
    d.Open ((K₀).union K) ((K₀).union J) ↔ d.Open K J := by
  simp only [Desk.Open, Desk.image, Kit.Apart, Kit.pull_osc, Kit.rename_osc, osc ho, osc ho']

lemma append (ho : (K₀).osc.Sub K.osc) (hk : K.Good) (hj : J.Good)
    (hs : K.Sub J) (ha : Append c K J) :
    Append c ((K₀).union K) ((K₀).union J) := by
  have hg := (S.kit_good _).union hk ho.compat
  have hc : ((K₀).union K).Compat J := by
    rw [Kit.Compat, osc ho]; exact hs.compat
  have := ha.union (Kit.Compat.sub_union_right ho.compat) hg hj hc
  rwa [Kit.union_assoc, hs.union_left] at this

/-- Whenever measuring a Narrow extension price (Append, both kits good),
Band can equally be read at these kits enlarged by the whole root. -/
lemma band (ho : (K₀).osc.Sub K.osc) (hk : K.Good) (hj : J.Good)
    (hs : K.Sub J) (ha : Append c K J) (a b : ℝ) :
    Band (S.literal c) S.pins K J a b ↔
      Band (S.literal c) S.pins ((K₀).union K) ((K₀).union J) a b := by
  have ho' := ho.trans hs.osc
  constructor <;> intro h
  · refine ⟨(S.kit_good _).union hk ho.compat, (S.kit_good _).union hj ho'.compat, ?_,
      append ho hk hj hs ha, ?_⟩
    · exact Kit.sub_union_left.union (hs.trans (Kit.Compat.sub_union_right ho'.compat))
    · intro d hd op
      rw [(root hd).after_union]
      exact h.bounds ((tests ho).mp hd) ((apart ho ho').mp op)
  · refine ⟨hk,hj,hs,ha,fun hd op => ?_⟩
    have hb := h.bounds ((tests ho).mpr hd) ((apart ho ho').mpr op)
    rwa [(root hd).after_union] at hb

variable {P Q : Page c.s p N L}

local notation "join" => S.page.append

theorem merged_osc (ho : S.page.osc.Sub P.osc) :
    (join P).osc = P.osc := ho.union_left

theorem good (ho : S.page.osc.Sub P.osc) (hp : P.Good) :
    (join P).Good :=
  S.good.append hp ho.compat

theorem sub (ho : S.page.osc.Sub P.osc) (hs : P.Sub Q) :
    (join P).Sub (join Q) :=
  ⟨by rw [merged_osc ho, merged_osc (ho.trans hs.osc)]; exact hs.osc,
   (List.prefix_append_right_inj _).mpr hs.recs,
   (List.prefix_append_right_inj _).mpr hs.wants⟩

variable [Process] [Helpers]

/-- Band iff literal pricing, using the merged pages. -/
theorem merged_band (ho : S.page.osc.Sub P.osc) (hp : P.Good) (hq : Q.Good)
    (hs : P.Sub Q) (ha : Append c (P.kit c.frame) (Q.kit c.frame)) {a b : ℝ} :
    Band (S.literal c) S.pins (P.kit c.frame) (Q.kit c.frame) a b ↔
      ∀ (u : Dock c o (join P)) (e), u.Fresh (join Q) e →
        u.price S u.H + a ≤ u.price S (u.add (join Q) e) ∧
        u.price S (u.add (join Q) e) ≤ u.price S u.H + b := by
  have ha' : Append c ((join P).kit c.frame) ((join Q).kit c.frame) := by
    rw [Page.kit_append, Page.kit_append]
    exact append ho (hp.kit _) (hq.kit _) (hs.kit _) ha
  rw [← band_iff (good ho hp) (good (ho.trans hs.osc) hq) (sub ho hs)
    Page.sub_append ha', Page.kit_append, Page.kit_append]
  exact band (c := c) (S := S) (K := P.kit c.frame) ho (hp.kit _) (hq.kit _) (hs.kit _) ha a b

end Sector


end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
