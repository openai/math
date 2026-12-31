module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Tray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp.Same
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Stamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Frame.QuoteTags

/-!
Stock rolls and stamp rearrangement.
Bills and total costs: stock expansion, erasure, shift, face, zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable {s : Scale} {K : Kit s p N L}
variable {T U : Stamp s p N L} {S : Set (Offer s p N L)}
variable {w : List (Offer s p N L)}

lemma rack_roll (w) (T : Stamp s p N L) : (roll w T).rack = T.rack := by
  induction w generalizing T with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem UsesStock.union_split {R} (h : UsesStock (S ∪ R) w) :
    ∃ u v, UsesStock S u ∧ UsesStock R v ∧ w.Perm (u ++ v) := by
  induction w with
  | nil => exact ⟨[],[],by simp⟩
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := usesStock_cons.mp h
    obtain ⟨u,v,hu,hv,hp⟩ := ih hw
    rcases ha with ha|ha
    · exact ⟨a::u,v, by simpa using And.intro ha hu, hv, hp.cons _⟩
    · exact ⟨u,a::v, hu, by simpa using And.intro ha hv,
        (hp.cons _).trans List.perm_middle.symm⟩

theorem UsesStock.map {s' : Scale} {N' : Type} (h : UsesStock S w)
    (f : Offer s p N L → Offer s' p N' L') :
    UsesStock (f '' S) (w.map f) := by
  intro _ hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ⟨_,h _ ha,rfl⟩

theorem UsesStock.of_image {s' : Scale} {N' : Type} {f : Offer s p N L → Offer s' p N' L'}
    {v} (h : UsesStock (f '' S) v) : ∃ u, UsesStock S u ∧ u.map f = v := by
  induction v with
  | nil => exact ⟨[],by simp⟩
  | cons a v ih =>
    obtain ⟨⟨b,hb,rfl⟩,hv⟩ := usesStock_cons.mp h
    obtain ⟨u,hu,rfl⟩ := ih hv
    exact ⟨b::u,usesStock_cons.mpr ⟨hb,hu⟩,rfl⟩

theorem iSup_usesStock_image {s' : Scale} {N' : Type} {α : Type*} [CompleteLattice α]
    (S : Set (Offer s p N L)) (f : Offer s p N L → Offer s' p N' L')
    (g : List (Offer s' p N' L') → α) :
    (⨆ w, ⨆ _ : UsesStock (f '' S) w, g w) =
      ⨆ w, ⨆ _ : UsesStock S w, g (w.map f) := by
  apply le_antisymm
  · refine iSup₂_le fun w hw => ?_
    obtain ⟨u,hu,rfl⟩ := hw.of_image
    exact le_iSup₂_of_le u hu le_rfl
  · exact iSup₂_le fun w hw => le_iSup₂_of_le _ (hw.map f) le_rfl

theorem UsesStock.roll_legal (h : UsesStock S w) (hS : K.Legal S) (ht : T.Legal K.osc) :
    (roll w T).Legal K.osc := by
  induction w generalizing T with
  | nil => exact ht
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := usesStock_cons.mp h
    exact ih hw (((a.token_legal _).mpr (hS _ ha)).pair ht)

theorem roll_same (h : T.Same U) (w) : (roll w T).Same (roll w U) := by
  induction w generalizing T U with
  | nil => exact h
  | cons _ _ ih => exact ih ((Stamp.Same.refl _).pair h)

theorem roll_perm {v} (hw : w.Perm v) (T) : (roll w T).Same (roll v T) := by
  induction hw generalizing T with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap => exact roll_same (.left_comm ..) _
  | trans _ _ ih ih' => exact (ih _).trans (ih' _)

variable (w) (T U)

theorem roll_pair : (roll w (T.pair U)).Same ((roll w T).pair U) := by
  induction w generalizing T with
  | nil => rfl
  | cons _ _ ih =>
    exact (roll_same (Stamp.Same.assoc ..).symm _).trans (ih _)

theorem roll_packet : (roll w T).Same (T.pair (roll w .one)) :=
  (roll_same (.symm (.one_pair _)) _).trans ((roll_pair ..).trans (.comm ..))

theorem pull_roll (g : L' → L) :
    (roll w T).pull g = roll (w.map fun a => a.pull g) (T.pull g) := by
  induction w generalizing T with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem Offer.token_rename (a : Offer s p N L) (e : Equiv.Perm Var) :
    (a.rename e).token = a.token.rename e := by
  refine congrArg₂ (Stamp.mk a.token.tag) ?_ ?_
  · funext l b i
    cases b
    · exact (map_one _).symm
    · rfl
  · exact (Rack.rename_nil e).symm

theorem rename_roll (e : Equiv.Perm Var) :
    (roll w T).rename e = roll (w.map fun a => a.rename e) (T.rename e) := by
  induction w generalizing T with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons,roll,roll,ih,Stamp.rename_pair,Offer.token_rename]

theorem Offer.token_shift (a : Offer s p N L) (t : ℝ) :
    (a.shift t).token = a.token.vertical t := by
  rw [Stamp.vertical, Stamp.retime_nil (by rfl)]
  unfold Offer.token
  rw [Stamp.move_single]
  rfl

theorem vertical_roll (t : ℝ) :
    (roll w T).vertical t =
      roll (w.map fun a => a.shift t) (T.vertical t) := by
  induction w generalizing T with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.map_cons,roll,roll,ih,Stamp.vertical_pair,Offer.token_shift]

namespace Tray

variable (A B : Tray s p L) (x : Book N)

theorem pair_stamp :
    (A.pair B).stamp x = (A.stamp x).pair (B.stamp x) := by
  refine Stamp.congr ?_ rfl rfl
  intro y i j
  simp only [Tensor.Format.single_eqAt,Tensor.Format.prod_eqAt]
  exact ⟨fun h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩,
    fun h e => Prod.ext (h.1 e) (h.2 e)⟩

theorem one_stamp : (one : Tray s p L).stamp x = .one := by
  refine Stamp.congr ?_ rfl rfl
  intro y i j
  simp

end Tray

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}

theorem total_one_bg : total c 1 K T = bill c K T := one_mul _

theorem bill_empty_stock {M : Osc p L} : bill c ⟨M,∅⟩ T = c.frame.quote c.reader M T := by
  simp [bill, roll]

variable [Process] [Helpers]

theorem bill_same (hK : K.Good) (ht : T.Legal K.osc) (h : T.Same U) :
    bill c K T = bill c K U :=
  iSup_congr fun _ => iSup_congr fun hw =>
    Frame.damp_same c.readerLaw _ hK.toValid (hw.roll_legal hK.legal ht) (roll_same h _)

theorem total_same (hK : K.Good) (ht : T.Legal K.osc) (h : T.Same U) :
    total c P K T = total c P K U :=
  congrArg (P * ·) (bill_same hK ht h)

theorem total_assoc {V : Stamp c.s p N L} (hK : K.Good)
    (ht : T.Legal K.osc) (hu : U.Legal K.osc) (hv : V.Legal K.osc) :
    total c P K ((T.pair U).pair V) = total c P K (T.pair (U.pair V)) :=
  total_same hK ((ht.pair hu).pair hv) (.assoc ..)

theorem total_one_pair (hK : K.Good) (ht : T.Legal K.osc) :
    total c P K (Stamp.one.pair T) = total c P K T :=
  total_same hK (Stamp.legal_one.pair ht) (.one_pair _)

theorem total_pair_one (hK : K.Good) (ht : T.Legal K.osc) :
    total c P K (T.pair Stamp.one) = total c P K T :=
  total_same hK (ht.pair Stamp.legal_one) (.pair_one _)

theorem bill_packet (hK : K.Good) (ht : T.Legal K.osc) :
    bill c K T = ⨆ w, ⨆ _ : UsesStock K.stock w,
      c.frame.quote c.reader K.osc (T.pair (roll w .one)) :=
  iSup_congr fun _ => iSup_congr fun hw =>
    Frame.damp_same c.readerLaw _ hK.toValid (hw.roll_legal hK.legal ht) (roll_packet ..)

theorem bill_packet₂ (hK : K.Good) (ht : T.Legal K.osc) (hu : U.Legal K.osc) :
    bill c K (T.pair U) = ⨆ w, ⨆ _ : UsesStock K.stock w,
      c.frame.quote c.reader K.osc (T.pair (U.pair (roll w .one))) := by
  rw [bill_packet hK (ht.pair hu)]
  exact iSup_congr fun _ => iSup_congr fun hw =>
    Frame.damp_same c.readerLaw _ hK.toValid
      ((ht.pair hu).pair (hw.roll_legal hK.legal Stamp.legal_one)) (.assoc ..)

/-- Expand the added stock as words. -/
theorem bill_add_eq (hK : K.Good) (hS : K.Legal S) (ht : T.Legal K.osc) :
    bill c (K.add S) T =
      ⨆ w, ⨆ _ : UsesStock S w, bill c K (roll w T) := by
  apply le_antisymm
  · refine bill_le_iff.mpr fun w hw => ?_
    have hw' : UsesStock (S ∪ K.stock) w := Set.union_comm _ _ ▸ hw
    obtain ⟨u,v,hu,hv,hp⟩ := hw'.union_split
    refine le_iSup₂_of_le u hu ((Frame.damp_same c.readerLaw _ (hK.add hS).toValid
      (hw.roll_legal (hK.add hS).legal ht) (roll_perm hp T)).le.trans ?_)
    rw [roll_append]
    exact roll_le_bill hv
  · exact iSup₂_le fun _ hw =>
      bill_add.trans (bill_roll_le (hw.mono Set.subset_union_right))

theorem total_add_eq (hK : K.Good) (hS : K.Legal S) (ht : T.Legal K.osc) :
    total c P (K.add S) T =
      ⨆ w, ⨆ _ : UsesStock S w, total c P K (roll w T) := by
  simp [total,bill_add_eq hK hS ht]

theorem bill_thin (hK : K.Good) (ht : T.Legal K.osc) (hu : U.Legal K.osc)
    {d} (h : T.Thin U d) :
    bill c K U ≤ (bill c K T).shift d := by
  rw [bill_packet hK hu,bill_packet hK ht]
  simp only [Probe.iSup_shift]
  refine iSup_mono fun _ => iSup_mono fun hw => ?_
  have hw' := hw.roll_legal hK.legal Stamp.legal_one
  exact Frame.damp_thin c.readerLaw _ hK.toValid (ht.pair hw') (hu.pair hw') (h.pair_right _)

theorem total_thin (hK : K.Good) (ht : T.Legal K.osc) (hu : U.Legal K.osc)
    {d} (h : T.Thin U d) :
    total c P K U ≤ (total c P K T).shift d := by
  unfold total
  rw [← Probe.mul_shift]
  gcongr P * ?_
  exact bill_thin hK ht hu h

theorem total_thin_zero (hK : K.Good) (ht : T.Legal K.osc) (hu : U.Legal K.osc)
    (h : T.Thin U 0) :
    total c P K U ≤ total c P K T := by
  simpa using total_thin (P := P) hK ht hu h

theorem total_shift (hK : K.Good) (ht : T.Legal K.osc) (d : ℝ) :
    total c P K (T.shift d) = (total c P K T).shift d := by
  have hs : (T.shift d).Legal K.osc := ht
  refine le_antisymm (total_thin hK ht hs (T.thin_shift _)) ?_
  rw [Probe.shift_le_iff, ← EReal.coe_neg]
  exact total_thin hK hs ht (T.shift_thin _)

theorem total_shift_pair (hK : K.Good) (ht : T.Legal K.osc) (hu : U.Legal K.osc)
    (d : ℝ) :
    total c P K ((T.shift d).pair U) = (total c P K (T.pair U)).shift d := by
  rw [← total_shift hK (ht.pair hu)]
  have : (T.shift d).pair U = (T.pair U).shift d := by
    refine Stamp.congr (fun _ _ _ => Iff.rfl) ?_ rfl
    exact funext fun _ => add_right_comm ..
  rw [this]

theorem bill_zero (hK : K.Good) (ht : T.Legal K.osc)
    (h : ∀ l t, ∀ᶠ i in c.s.U, T.val l t i = 0) :
    bill c K T = ⊥ := by
  rw [bill_packet hK ht]
  simp only [iSup_eq_bot]
  intro w hw
  refine Frame.damp_zero c.readerLaw _ hK.toValid
    (ht.pair (hw.roll_legal hK.legal Stamp.legal_one)) ?_
  intro l t
  filter_upwards [h l t.1] with i hi
  exact mul_eq_zero_of_left hi _

theorem bill_face (hK : K.Good) (ht : T.Legal K.osc)
    (v : T.tag.Val → ℝ) (k : ℝ) (hv : T.tag.fmt.LocalSum v)
    (supp : ∀ l t, ∀ᶠ i in c.s.U, T.val l t i ≠ 0 → k ≤ v t)
    (u : L → T.tag.Val → c.s.ι → Poly p Var)
    (hu : (Stamp.mk T.tag u T.rack).Legal K.osc)
    (eq : ∀ l t, ∀ᶠ i in c.s.U, u l t i = if k = v t then T.val l t i else 0) :
    bill c K ⟨T.tag, u, T.rack⟩ ≤ bill c K T := by
  rw [bill_packet hK hu,bill_packet hK ht]
  refine iSup_mono fun w => iSup_mono fun hw => ?_
  have hw' := hw.roll_legal hK.legal Stamp.legal_one
  refine Frame.damp_face c.readerLaw _ hK.toValid (ht.pair hw') (fun t => v t.1) k
    ?_ ?_ _ (hu.pair hw') ?_
  · simpa using hv.prod (Tensor.Format.LocalSum.const (A := (roll w .one).tag.fmt) 0)
  · intro l t
    filter_upwards [supp l t.1] with i hi
    exact fun h => hi (left_ne_zero_of_mul h)
  · intro l t
    filter_upwards [eq l t.1] with i hi
    simp [hi, ite_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
