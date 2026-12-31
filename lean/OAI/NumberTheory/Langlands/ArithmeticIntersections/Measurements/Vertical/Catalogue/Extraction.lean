module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Legal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Demand.Menu
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.QuoteRoll

/-!
# Price exactly the literal extraction supremum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC

variable {p : ℕ} [Fact p.Prime] {N L : Type}

variable [Finite L]
variable {c : LocalScene p N} {M : Osc p L}
variable {T : Stamp c.s p N L}

private def factor (c : LocalScene p N) : Icon N L → Probe c.D.data L
  | @Icon.symbol _ _ x _ _ v => (c.D.record x v).val
  | .bit x u => (c.D.record x (bitOf u)).val

variable [Process] [Helpers]

private lemma quote_record {I : Type} [Finite I]
    (hm : M.Valid) (ht : T.Legal M) (x : Book N) (v : L → I) :
    c.frame.quote c.reader M ((Stamp.record x v).pair T) =
      (c.D.record x v).val * c.frame.quote c.reader M T :=
  (Frame.damp_record c.readerLaw _ hm ht x v).trans
    (congrArg (· * _) (c.reader_record ..))

private lemma quote_icon (hm : M.Valid) (ht : T.Legal M) (r : Icon N L) :
    c.frame.quote c.reader M (r.stamp.pair T) =
      factor c r * c.frame.quote c.reader M T := by
  cases r <;> exact quote_record hm ht _ _

private lemma bill_icon {K : Kit c.s p N L} (h : K.Good) (r : Icon N L) :
    bill c (K.add r.stock) .one = factor c r * bill c K .one := by
  cases r with
  | symbol => exact bill_add_slate h Stamp.legal_one _
  | bit => exact bill_add_record h Stamp.legal_one _

private lemma quote_icons (hm : M.Valid) (ht : T.Legal M) (rs : List (Icon N L)) :
    c.frame.quote c.reader M (icons rs T) =
      bill c ⟨.empty, allStock Icon.stock rs⟩ .one * c.frame.quote c.reader M T := by
  induction rs with
  | nil =>
    rw [allStock_nil, show Kit.mk .. = (Kit.empty : Kit c.s p N L) from rfl,
      bill_empty_one, one_mul]
    rfl
  | cons r rs ih =>
    let K : Kit c.s p N L := ⟨.empty, allStock Icon.stock rs⟩
    have h : K.Good :=
      ⟨Osc.good_empty, legal_recs _⟩
    rw [icons, quote_icon hm (legal_icons ht rs), ih, allStock_cons,
      show Kit.mk .. = K.add r.stock from rfl, bill_icon h, mul_assoc]

private lemma base {rs : List (Icon N L)} {K : Kit c.s p N L}
    (h : K.Good) (ht : T.Legal K.osc) (e : K.stock = allStock Icon.stock rs) :
    bill c K T = c.frame.quote c.reader K.osc (icons rs T) := by
  rw [bill_loose h ht (by rw [e]; exact legal_recs _),
    quote_icons h.toValid ht, e, mul_comm]

/-- Exact bill, as a probe (hence also through arbitrary passive backgrounds).
For each choice of finite menus, `filled` specifies one legal stamp (see
`Page.Good.filled`), and `quote` is the supremum over caps of the literal
extraction readings. The `point` flag tells whether we require menus to include
the zero exponent; the result holds either way around. -/
theorem Page.extraction {P : Page c.s p N L} (point : Bool)
    (h : P.Good) (ht : T.Legal P.osc) :
    bill c (P.kit c.frame) T =
      ⨆ m : Menus point P.wants, c.frame.quote c.reader P.osc (P.filled c.frame m T) := by
  obtain ⟨M, rs, ds⟩ := P
  induction ds generalizing T with
  | nil =>
    rw [base (rs := rs) (h.kit _) ht (by simp [kit])]
    exact le_antisymm (le_iSup_of_le PUnit.unit le_rfl) (iSup_le fun _ => le_rfl)
  | cons d ds ih =>
    let Q : Page c.s p N L := ⟨M, rs, ds⟩
    have q : Q.Good :=
      ⟨h.valid, fun _ hx => h.legit _ (List.mem_cons_of_mem d hx)⟩
    have hd := h.legit d (List.mem_cons_self)
    have e : kit ⟨M, rs, d :: ds⟩ c.frame = (Q.kit c.frame).add (d.stock c.frame) :=
      Kit.ext rfl (by simp [kit, Q, allStock_cons, Set.union_assoc])
    rw [e, Demand.expansion point (q.kit _) hd ht]
    change _ = ⨆ _m : d.Menu point × Menus point ds, _
    rw [iSup_prod]
    exact iSup_congr fun m => ih q ((hd.stamp _ m).pair ht)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
