module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Available
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.StateLimit

/-!
Record pricing. A slate of record offers factors out exactly as the corresponding state.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable {s : Scale} {κ : Type} {x : Book N}

/-- Stock to record a key at a site. -/
def slate (x : Book N) (f : L → κ) : Set (Offer s p N L) :=
  Set.range (fun u : Set κ => Offer.record x (f ⁻¹' u))

namespace Kit

variable {K J : Kit s p N L} {f : L → κ}

theorem legal_slate : K.Legal (slate x f) := by
  rintro _ ⟨_,rfl⟩
  exact legal_singleton.mp legal_record

theorem Control.extend (h : K.Control x f) (hs : K.Sub J) : J.Control x f :=
  fun _ _ hr => h (hs.rel hr)

theorem Control.pull (h : K.Control x f) (g : L' → L) :
    (K.pull g).Control x (f ∘ g) :=
  fun _ _ hr => h (pull_rel hr)

theorem control_slate (h : slate x f ⊆ K.stock) : K.Control x f := by
  intro l l' hr
  exact (hr _ (h (Set.mem_range_self ({f l'} : Set κ)))).mpr rfl

theorem control_add_slate : (K.add (slate x f)).Control x f :=
  control_slate Set.subset_union_right

theorem control_bitOf {u} (h : Offer.record x u ∈ K.stock) : K.Control x (bitOf u) :=
  fun _ _ hr => bitOf_eq.mpr (hr _ h)

end Kit

theorem pull_slate (f : L → κ) (g : L' → L) :
    (fun a => a.pull g) '' (slate x f : Set (Offer s p N L)) = slate x (f ∘ g) :=
  (Set.range_comp ..).symm

theorem shift_slate (f : L → κ) (t : ℝ) :
    (fun a => a.shift t) '' (slate x f : Set (Offer s p N L)) =
      slate (higher t x) f :=
  (Set.range_comp ..).symm

private theorem absorb {D : ProbeData} [Finite L] (Q : Probe D L) {ι : Type}
    {σ : ι → State D L} {S : State D L} (h : S ≤ ⨆ i, σ i)
    (ha : ∀ i, (σ i).val * Q ≤ Q) : S.val * Q = Q := by
  apply le_antisymm
  · calc
      _ ≤ (⨆ i, σ i).val * Q := by gcongr
      _ ≤ Q := by
        rw [State.val_iSup,Probe.iSup_mul]
        classical
        refine iSup_le fun t => ?_
        induction t using Finset.induction_on with
        | empty => simp
        | @insert i t _ ih =>
          rw [Finset.sup_insert,State.val_sup,mul_assoc]
          exact le_trans (by gcongr) (ha i)
  · exact (one_mul Q).symm.le.trans (by gcongr; exact S.one_le)

private abbrev bitVal (u : Set L) : Waves s p L := fun l _ => bit u l

private abbrev pair (u : Set L) : Tray s p L where
  I := Bool
  score _ := 0
  val b := if b then bitVal u else 1 - bitVal u

open Classical in
private theorem pair_stamp (u : Set L) :
    (pair u).stamp x = (Stamp.record x (bitOf u) : Stamp s p N L) := by
  refine Stamp.congr (fun _ _ _ => Iff.rfl) rfl ?_
  funext l b i
  cases b <;> by_cases h : l ∈ u <;> simp [bitVal,bit,h]

variable [Process] [Helpers] [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}
variable [Finite κ]

theorem total_token_record (hK : K.Good) (ht : T.Legal K.osc) (u : Set L) :
    total c P K ((Offer.record x u).token.pair T) =
      (c.D.record x (bitOf u)).val * total c P K T := by
  rw [← total_record hK ht, ← pair_stamp, Offer.token_tray]
  simp only [Offer.record]
  let A : Tray c.s p L := Tray.option 0 (bitVal u)
  change total c P K ((A.stamp x).pair T) = _
  have ha : A.Legal K.osc := Tray.legal_option.mpr
    (Kit.legal_singleton.mp (Kit.legal_record (K := K) (x := x) (u := u)))
  have hb : (pair (s := c.s) u).Legal K.osc := by
    rw [← Tray.legal_stamp (x := x),pair_stamp]
    exact Stamp.legal_record _ _
  have pos : (pair (p := p) u).Makes c.frame 0 (bitVal u) := Tray.makes_item (A := pair u) true
  apply le_antisymm
  · refine total_makes hK hb ha ht ?_
    rintro (_|_)
    · have neg : (pair (p := p) u).Makes c.frame 0 (1 - bitVal u) :=
        Tray.makes_item (A := pair u) false
      simpa only [sub_add_cancel] using! neg.add pos
    · exact pos
  · refine total_makes hK ha hb ht ?_
    have pos : A.Makes c.frame 0 (bitVal u) := Tray.makes_item (A := A) true
    have unit : A.Makes c.frame 0 1 := Tray.makes_item (A := A) false
    rintro (_|_)
    · exact unit.sub pos
    · exact pos

/-- A key controlled by records in stock can be factored out. -/
theorem record_mul_total (hK : K.Good) (ht : T.Legal K.osc)
    {f : L → κ} (hf : K.Control x f) :
    (c.D.record x f).val * total c P K T = total c P K T := by
  let I := {u // Offer.record x u ∈ K.stock}
  let g : I → L → Bool := fun u => bitOf u.1
  refine absorb _ (c.D.record_span x g ?_) ?_
  · intro l l' h
    exact hf (fun u hu => bitOf_eq.mp (h ⟨u,hu⟩))
  · rintro ⟨u,hu⟩
    change (c.D.record x (bitOf u)).val * total c P K T ≤ _
    rw [← total_token_record hK ht]
    exact total_token_le hu

theorem bill_record_mul (hK : K.Good) (ht : T.Legal K.osc)
    {f : L → κ} (hf : K.Control x f) :
    (c.D.record x f).val * bill c K T = bill c K T := by
  simpa only [total_one_bg] using record_mul_total (P := 1) hK ht hf

private theorem total_add_record_set (hK : K.Good) (ht : T.Legal K.osc)
    (f : L → κ) (hf : (K.add S).Control x f)
    (hS : ∀ a ∈ S, ∃ u, a = Offer.record x u ∧ c.D.record x (bitOf u) ≤ c.D.record x f) :
    total c P (K.add S) T = (c.D.record x f).val * total c P K T := by
  have hs : K.Legal S := by
    intro a ha
    obtain ⟨u,rfl,_⟩ := hS _ ha
    exact Kit.legal_singleton.mp Kit.legal_record
  rw [← record_mul_total (hK.add hs) ht hf, ← total_mul_bg, ← total_mul_bg]
  refine total_add_absorbed hK hs ?_ ht
  intro a ha U hu
  obtain ⟨u,rfl,h⟩ := hS _ ha
  rw [total_token_record hK hu,total_mul_bg, ← mul_assoc,
    ← State.val_sup, sup_eq_right.mpr h]

theorem total_add_record (hK : K.Good) (ht : T.Legal K.osc) (u : Set L) :
    total c P (K.add {Offer.record x u}) T =
      (c.D.record x (bitOf u)).val * total c P K T :=
  total_add_record_set hK ht _ (Kit.control_bitOf (.inr rfl)) (by rintro _ rfl; exact ⟨_,rfl,le_rfl⟩)

theorem total_add_slate (hK : K.Good) (ht : T.Legal K.osc) (f : L → κ) :
    total c P (K.add (slate x f)) T = (c.D.record x f).val * total c P K T := by
  apply total_add_record_set hK ht _ Kit.control_add_slate
  rintro _ ⟨u,rfl⟩
  exact ⟨_,rfl,c.D.record_le x (by intro _ _ h; simp [h])⟩

theorem bill_add_record (hK : K.Good) (ht : T.Legal K.osc) (u : Set L) :
    bill c (K.add {Offer.record x u}) T =
      (c.D.record x (bitOf u)).val * bill c K T := by
  simpa only [total_one_bg] using total_add_record (P := 1) (x := x) hK ht u

theorem bill_add_slate (hK : K.Good) (ht : T.Legal K.osc) (f : L → κ) :
    bill c (K.add (slate x f)) T = (c.D.record x f).val * bill c K T := by
  simpa only [total_one_bg] using total_add_slate (P := 1) (x := x) hK ht f

theorem Available.of_control (hK : K.Good)
    {u : Set L} (h : K.Control x (bitOf u)) :
    Available c P K (Offer.record x u) := by
  refine .of_token hK (Kit.legal_singleton.mp Kit.legal_record) ?_
  intro M _ g H hg hs T ht
  have h' : H.Control x (bitOf (g ⁻¹' u)) := (h.pull g).extend hs
  rw [Offer.pull_record,total_token_record hg ht, record_mul_total hg ht h']

omit [Finite κ] in
theorem Charge.of_control (hK : K.Good) {f : L → κ} (h : K.Control x f) :
    Charge c P K (slate x f) 0 := by
  refine .of_available hK ?_
  rintro _ ⟨u,rfl⟩
  refine .of_control hK fun _ _ hr => ?_
  simp [h hr]

omit [Finite L] [Helpers] [Process] in
/-- A selector of representatives for the record classes. -/
theorem Kit.exists_rep (K : Kit s p N L) (x : Book N) :
    ∃ key : L → L, K.Control x key ∧ ∀ l, K.Rel x (key l) l := by
  have aux : ∀ u : Set.range (K.code x), ∃ l, K.code x l = u := fun u => u.property
  choose f hf using aux
  exact ⟨f ∘ Set.rangeFactorization (K.code x), fun _ _ hr =>
    congrArg f (Subtype.ext (Kit.code_eq.mpr hr)), fun _ => Kit.code_eq.mp (hf _)⟩

variable {I J : Type} [Finite I] [Finite J] {d : ℝ}

/-- Tile processing by a record-controlled matrix. -/
theorem controlled_tile {D : Rack c.s p L} {R : Tag N} {α : I → ℝ} {β : J → ℝ}
    {v : I → R.Val → Waves c.s p L} {w : J → R.Val → Waves c.s p L}
    (hK : K.Good)
    (hv : (tile D x R α v).Legal K.osc) (hw : (tile D x R β w).Legal K.osc)
    (m : L → J → I → c.s.ι → QpBar p) (hc : K.Control x m)
    (hm : ∀ l j i, Rate c.frame (m l j i) (β j - α i - d))
    (he : ∀ l j r, ∀ᶠ n in c.s.U,
      w j r l n = ∑ᶠ i, m l j i n • v i r l n) :
    total c P K (tile D x R β w) ≤ (total c P K (tile D x R α v)).shift d := by
  obtain ⟨key,hkey,hrel⟩ := K.exists_rep x
  rw [← record_mul_total hK hv hkey]
  refine total_control hK hv hw key m hm fun l j r => ?_
  rw [hc (hrel l)]
  exact he l j r

theorem controlled_tray {A B : Tray c.s p L} (hK : K.Good)
    (ha : A.Legal K.osc) (hb : B.Legal K.osc) (ht : T.Legal K.osc)
    (m : L → B.I → A.I → c.s.ι → QpBar p) (hc : K.Control x m)
    (hm : ∀ l j i, Rate c.frame (m l j i) (B.score j - A.score i - d))
    (he : ∀ l j, ∀ᶠ n in c.s.U,
      B.val j l n = ∑ᶠ i, m l j i n • A.val i l n) :
    total c P K ((B.stamp x).pair T) ≤
      (total c P K ((A.stamp x).pair T)).shift d := by
  obtain ⟨key,hkey,hrel⟩ := K.exists_rep x
  rw [← record_mul_total hK ((ha.stamp x).pair ht) hkey]
  refine total_tray_control hK ha hb ht key m hm fun l j => ?_
  rw [hc (hrel l)]
  exact he l j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
