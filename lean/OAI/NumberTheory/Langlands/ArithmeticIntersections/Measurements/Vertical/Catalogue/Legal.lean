module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Page

/-!
# Pages: legality for kit and filled stamp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC
open scoped NNRat

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

variable {K : Kit s p N L}

section allStock

variable {α : Type*} {g : α → Set (Offer s p N L)} {xs : List α}

lemma mem_allStock {a} :
    a ∈ allStock g xs ↔ ∃ x ∈ xs, a ∈ g x := by simp [allStock]

lemma sub_allStock {x} (h : x ∈ xs) :
    g x ⊆ allStock g xs := fun _ ha => mem_allStock.mpr ⟨x, h, ha⟩

lemma legal_allStock (h : ∀ x ∈ xs, K.Legal (g x)) :
    K.Legal (allStock g xs) := by
  intro a ha
  obtain ⟨x, hx, hxa⟩ := mem_allStock.mp ha
  exact h x hx a hxa

variable (g xs)

@[simp] lemma allStock_nil : allStock g [] = ∅ := by ext; simp [mem_allStock]

lemma allStock_cons (x : α) :
    allStock g (x :: xs) = allStock g xs ∪ g x := by
  ext; simp [mem_allStock, or_comm]

lemma allStock_append (ys : List α) :
    allStock g (xs ++ ys) = allStock g xs ∪ allStock g ys := by
  ext; simp [mem_allStock, or_and_right, exists_or]

end allStock

variable {point : Bool} {M : Osc p L} {T : Stamp s p N L}

lemma Icon.agrees {x l k} {r : Icon N L}
    (hs : r.stock ⊆ K.stock) (h : K.Rel x l k) : r.Agrees x l k := by
  cases r with
  | symbol y v =>
    rintro rfl
    exact Kit.control_slate hs h
  | bit y u =>
    rintro rfl
    exact h u (hs (Set.mem_singleton _))

lemma Icon.legal (r : Icon N L) : K.Legal r.stock := by
  cases r with
  | symbol => exact Kit.legal_slate
  | bit => exact Kit.legal_record

lemma legal_recs (rs : List (Icon N L)) : K.Legal (allStock Icon.stock rs) :=
  legal_allStock fun r _ => r.legal

lemma legal_icons (ht : T.Legal M) (rs : List (Icon N L)) :
    (icons rs T).Legal M := by
  induction rs with
  | nil => exact ht
  | cons r rs ih =>
    cases r <;> exact (Stamp.legal_record ..).pair ih

variable {t : ℝ} {v : Waves s p L} (f : Frame s)

lemma Fits.proper (h : Fits M t v) : Proper M v :=
  fun l => Osc.legal_here (h.here l) (h.tame l)

lemma Fits.pow (h : Fits M t v) (n : ℕ) : Fits M t (v ^ n) :=
  ⟨fun l => (h.proper.pow n l).tame, fun l i => (h.here l i).pow n⟩

lemma fits_power {Z : Signal p L} (h : ∀ l, M.Here t l (Z l)) (q : ℚ≥0) :
    Fits M t (power f q Z) := by
  have hz : (⟨M, ∅⟩ : Kit s p Unit L).Open Z := ⟨t, h⟩
  exact ⟨fun l => (hz.power f q l).tame, fun l i => (h l).pow _⟩

namespace Demand

variable {d : Demand s p N L}

lemma Legit.legal (h : d.Legit K.osc) : K.Legal (d.stock f) := by
  cases d with
  | whole =>
    obtain ⟨_, hv⟩ := h
    exact Kit.legal_singleton.mpr hv.proper
  | span => exact Kit.Open.legal_full h

lemma Legit.fits (h : d.Legit M) (m : d.Menu point) :
    ∃ t, ∀ i, Fits M t ((d.tray f m).val i) := by
  cases d with
  | whole =>
    obtain ⟨t, hv⟩ := h
    exact ⟨t, fun i => hv.pow _⟩
  | span =>
    obtain ⟨t, hv⟩ := h
    exact ⟨t, fun i => fits_power f hv _⟩

lemma Legit.tray (h : d.Legit M) (m : d.Menu point) :
    (d.tray f m).Legal M := by
  obtain ⟨_, hm⟩ := h.fits f m
  exact fun i => (hm i).proper

lemma Legit.stamp (h : d.Legit M) (m : d.Menu point) :
    (d.stamp f m).Legal M :=
  (h.tray f m).stamp _

end Demand

lemma legal_requests {ds : List (Demand s p N L)}
    (h : ∀ d ∈ ds, d.Legit M) (m : Menus point ds) (ht : T.Legal M) :
    (requests f ds m T).Legal M := by
  induction ds generalizing T with
  | nil => exact ht
  | cons d ds ih =>
    obtain ⟨m, ms⟩ := m
    simp only [List.forall_mem_cons] at h
    exact ih h.2 ms ((h.1.stamp f m).pair ht)

namespace Page

variable {P : Page s p N L}

@[simp] lemma kit_osc : (P.kit f).osc = P.osc := rfl

lemma agree {x l k} (h : (P.kit f).Rel x l k) :
    Agree P.recs x l k :=
  fun _ hr => Icon.agrees (K := P.kit f) (fun _ ha => Or.inl (sub_allStock hr ha)) h

lemma Good.kit (h : P.Good) : (P.kit f).Good where
  toGood := h.valid.mono fun hx => agree f hx
  legal := (legal_recs P.recs).union (legal_allStock fun d hd => (h.legit d hd).legal f)

lemma Good.filled (h : P.Good) (m : Menus point P.wants) (ht : T.Legal P.osc) :
    (P.filled f m T).Legal P.osc :=
  legal_icons (legal_requests f h.legit m ht) _

end Page

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
