module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
Linear combinations in menus.
One-site linear processing, with optional record control.
Singleton stock formula; finite approximations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable {s : Scale} {I J κ : Type}

/-- Legal scalar coefficient, at a specified asymptotic grade. -/
structure Rate (f : Frame s) (z : s.ι → QpBar p) (b : ℝ) : Prop where
  adm : LocalAdm s (fun i => {z i})
  bound : ∀ r < b, ∀ᶠ i in s.U, Grade (z i) (r * f.k i)

namespace Rate

variable {f : Frame s} {z w : s.ι → QpBar p} {b d : ℝ}

theorem mono (h : Rate f z b) (hle : d ≤ b) : Rate f z d :=
  ⟨h.adm, fun _ hr => h.bound _ (hr.trans_le hle)⟩

theorem zero : Rate f (0 : s.ι → QpBar p) b :=
  ⟨LocalAdm.bool.mono (.of_forall fun _ => Set.singleton_subset_iff.mpr (.inl rfl)),
    fun _ _ => .of_forall fun _ => grade_zero⟩

theorem one : Rate f (1 : s.ι → QpBar p) 0 :=
  ⟨LocalAdm.bool.mono (.of_forall fun _ => Set.singleton_subset_iff.mpr (.inr rfl)),
    fun _ hr => .of_forall fun _ =>
      grade_one.mono (mul_nonpos_of_nonpos_of_nonneg hr.le (by positivity))⟩

theorem neg (h : Rate f z b) : Rate f (-z) b := by
  refine ⟨h.adm.closure.mono ?_, fun r hr => (h.bound r hr).mono fun _ hi => hi.neg⟩
  exact .of_forall fun _ =>
    Set.singleton_subset_iff.mpr ((AddSubgroup.closure _).neg_mem
      (AddSubgroup.subset_closure (Set.mem_singleton _)))

theorem add (h : Rate f z b) (h' : Rate f w b) : Rate f (z + w) b := by
  refine ⟨?_, fun r hr => ((h.bound r hr).and (h'.bound r hr)).mono
    fun _ hi => hi.1.add hi.2⟩
  simpa using h.adm.add h'.adm

theorem mul (h : Rate f z b) (h' : Rate f w d) : Rate f (z * w) (b + d) := by
  refine ⟨?_, fun r hr => ?_⟩
  · simpa using h.adm.mul h'.adm
  obtain ⟨t,ht,ht'⟩ := exists_between (sub_lt_iff_lt_add.mpr hr)
  filter_upwards [h.bound t ht',h'.bound (r-t) (by linarith)] with i hi hi'
  simpa [← add_mul] using hi.mul hi'

end Rate

namespace Tray

/-- A row obtainable from the menu by linear combinations, asymptotically.
No key/label control. No legality requirements on-polynomial here. -/
def Makes (A : Tray s p L) (f : Frame s) (b : ℝ) (v : Waves s p L) : Prop :=
  ∃ g : A.I → s.ι → QpBar p,
    (∀ i, Rate f (g i) (b - A.score i)) ∧
    ∀ l, ∀ᶠ n in s.U, v l n = ∑ᶠ i, g i n • A.val i l n

variable {A B : Tray s p L} {f : Frame s} {b b' : ℝ} {v w : Waves s p L}

theorem Makes.pull (h : A.Makes f b v) (g : L' → L) : (A.pull g).Makes f b (v ∘ g) := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,fun l => he (g l)⟩

theorem Makes.mono (h : A.Makes f b v) (hle : b' ≤ b) : A.Makes f b' v := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g, fun i => (hg i).mono (by linarith), he⟩

theorem Makes.congr (h : A.Makes f b v) (he : ∀ l, v l =ᶠ[s.U] w l) : A.Makes f b w := by
  obtain ⟨g,hg,hv⟩ := h
  exact ⟨g,hg,fun l => ((he l).and (hv l)).mono fun _ hi => hi.1.symm.trans hi.2⟩

theorem makes_item (i : A.I) : A.Makes f (A.score i) (A.val i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, fun _ => ?_⟩
  · dsimp only; split
    · subst j; rw [sub_self]; exact Rate.one
    · exact Rate.zero
  · let := Fintype.ofFinite A.I
    simp [finsum_eq_sum_of_fintype, ite_apply, ite_smul]

theorem Covers.makes (h : A.Covers B) (i : B.I) : A.Makes f (B.score i) (B.val i) := by
  obtain ⟨j,hj,he⟩ := h i
  exact ((makes_item j).mono hj).congr fun l => (he l).symm

theorem makes_zero : A.Makes f b 0 :=
  ⟨fun _ => 0, fun _ => .zero, by simp⟩

theorem Makes.add (h : A.Makes f b v) (h' : A.Makes f b w) : A.Makes f b (v + w) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨g',hg',he'⟩ := h'
  refine ⟨g + g', fun i => (hg i).add (hg' i), fun l => ?_⟩
  let := Fintype.ofFinite A.I
  filter_upwards [he l,he' l] with i hi hi'
  simp [hi,hi',finsum_eq_sum_of_fintype,add_smul,Finset.sum_add_distrib]

theorem Makes.neg (h : A.Makes f b v) : A.Makes f b (-v) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨-g, fun i => (hg i).neg, fun l => ?_⟩
  let := Fintype.ofFinite A.I
  filter_upwards [he l] with i hi
  simp [hi,finsum_eq_sum_of_fintype]

theorem Makes.sub (h : A.Makes f b v) (h' : A.Makes f b w) : A.Makes f b (v - w) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem Makes.smul (h : A.Makes f b v) {z : s.ι → QpBar p} (hz : Rate f z b') :
    A.Makes f (b' + b) (fun l i => z i • v l i) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨fun i => z * g i, fun i => ?_, fun l => ?_⟩
  · rw [add_sub_assoc]
    exact hz.mul (hg i)
  · let := Fintype.ofFinite A.I
    filter_upwards [he l] with i hi
    simp [hi,finsum_eq_sum_of_fintype,Finset.smul_sum,mul_smul]

theorem makes_sum {ι : Type*} {S : Finset ι} {x : ι → Waves s p L}
    (h : ∀ i ∈ S, A.Makes f b (x i)) :
    A.Makes f b (∑ i ∈ S, x i) :=
  S.sum_induction x (A.Makes f b) (fun _ _ => Makes.add) makes_zero h

end Tray

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable {s : Scale} {I J κ : Type} [Finite I] [Finite J] [Finite κ]

/-- Stamp with distinguished local axis. -/
abbrev tile (D : Rack s p L) (x : Book N) (R : Tag N) (a : I → ℝ) (v : I → R.Val → Waves s p L) :
    Stamp s p N L :=
  ⟨.pair (.single x a) R, (fun l t => v t.1 t.2 l), D⟩

private abbrev tensor (R : Tag N) (v : I → R.Val → Waves s p L) (T : Stamp s p N L) :
    I → (R.pair T.tag).Val → Waves s p L :=
  fun i r l => v i r.1 l * T.val l r.2

private theorem assoc_same (D : Rack s p L) (x : Book N) (R : Tag N) (a : I → ℝ)
    (v : I → R.Val → Waves s p L) (T : Stamp s p N L) :
    ((tile D x R a v).pair T).Same (tile (D.join T.rack) x (R.pair T.tag) a (tensor R v T)) :=
  ⟨.refl _, .prodAssoc .., fun _ _ _ => and_assoc, fun _ => add_assoc .., fun _ _ => rfl⟩

variable [Process] [Helpers] [Finite L]
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {x : Book N}

section

variable {R : Tag N} {a : I → ℝ} {b : J → ℝ}
variable {v : I → R.Val → Waves c.s p L} {w : J → R.Val → Waves c.s p L}
variable {d : ℝ} {D : Rack c.s p L}

private theorem bill_tile (hK : K.Good) (hv : (tile D x R a v).Legal K.osc) :
    bill c K (tile D x R a v) =
      ⨆ u, ⨆ _ : UsesStock K.stock u,
        c.frame.quote c.reader K.osc
          (tile (D.join (roll u Stamp.one).rack) x (R.pair (roll u Stamp.one).tag) a
            (tensor R v (roll u .one))) := by
  rw [bill_packet hK hv]
  exact iSup_congr fun _ => iSup_congr fun hu =>
    Frame.damp_same c.readerLaw _ hK.toValid
      (hv.pair (hu.roll_legal hK.legal Stamp.legal_one)) (assoc_same ..)

/-- Matrix on a single axis, allowed to depend on a record. -/
theorem total_control (hK : K.Good)
    (hv : (tile D x R a v).Legal K.osc) (hw : (tile D x R b w).Legal K.osc)
    (key : L → κ) (m : κ → J → I → c.s.ι → QpBar p)
    (hm : ∀ k j i, Rate c.frame (m k j i) (b j - a i - d))
    (he : ∀ l j r, ∀ᶠ n in c.s.U,
      w j r l n = ∑ᶠ i, m (key l) j i n • v i r l n) :
    total c P K (tile D x R b w) ≤
      ((c.D.record x key).val * total c P K (tile D x R a v)).shift d := by
  unfold total
  rw [mul_left_comm _ P, ← Probe.mul_shift]
  gcongr P * ?_
  rw [bill_tile hK hw, bill_tile hK hv]
  simp only [Probe.mul_iSup,Probe.iSup_shift]
  refine iSup_mono fun u => iSup_mono fun hu => ?_
  have hle (Q) : Q ≤ (c.D.record x key).val * Q := by
    calc
      Q = 1 * Q := (one_mul _).symm
      _ ≤ _ := by gcongr; exact (c.D.record _ _).one_le
  refine (hle _).trans ?_
  rw [← c.reader_record]
  refine Frame.damp_control c.readerLaw _ _ _ _ _ _ _ _
    (fun k n j i => m k j i n) _ hK.toValid ?_ (fun k j i => (hm k j i).adm) ?_ ?_
  · exact (assoc_same ..).legal.mp (hv.pair (hu.roll_legal hK.legal Stamp.legal_one))
  · intro d' hd k j i
    exact (hm k j i).bound _ (by linarith)
  · rintro l j ⟨r,t⟩
    filter_upwards [he l j r] with n hn
    let := Fintype.ofFinite I
    simp [tensor, hn, finsum_eq_sum_of_fintype, Finset.sum_mul]

theorem total_tile (hK : K.Good)
    (hv : (tile D x R a v).Legal K.osc) (hw : (tile D x R b w).Legal K.osc)
    (m : J → I → c.s.ι → QpBar p)
    (hm : ∀ j i, Rate c.frame (m j i) (b j - a i - d))
    (he : ∀ l j r, ∀ᶠ n in c.s.U, w j r l n = ∑ᶠ i, m j i n • v i r l n) :
    total c P K (tile D x R b w) ≤ (total c P K (tile D x R a v)).shift d := by
  simpa using total_control (P := P) hK hv hw (fun _ => ()) (fun _ => m) (fun _ => hm) he

end

variable {A B : Tray c.s p L} {T : Stamp c.s p N L} {d : ℝ}

theorem total_tray_control (hK : K.Good)
    (ha : A.Legal K.osc) (hb : B.Legal K.osc) (ht : T.Legal K.osc)
    (key : L → κ) (m : κ → B.I → A.I → c.s.ι → QpBar p)
    (hm : ∀ k j i, Rate c.frame (m k j i) (B.score j - A.score i - d))
    (he : ∀ l j, ∀ᶠ n in c.s.U,
      B.val j l n = ∑ᶠ i, m (key l) j i n • A.val i l n) :
    total c P K ((B.stamp x).pair T) ≤
      ((c.D.record x key).val * total c P K ((A.stamp x).pair T)).shift d := by
  refine total_control (D := T.rack) (x := x) (R := T.tag)
    (v := fun i t l => A.val i l * T.val l t)
    (w := fun j t l => B.val j l * T.val l t)
    hK ((ha.stamp x).pair ht) ((hb.stamp x).pair ht) key m hm ?_
  intro l j r
  filter_upwards [he l j] with n hn
  let := Fintype.ofFinite A.I
  simp [hn, finsum_eq_sum_of_fintype, Finset.sum_mul]

theorem total_makes_cost (hK : K.Good)
    (ha : A.Legal K.osc) (hb : B.Legal K.osc) (ht : T.Legal K.osc)
    (h : ∀ j, A.Makes c.frame (B.score j - d) (B.val j)) :
    total c P K ((B.stamp x).pair T) ≤
      (total c P K ((A.stamp x).pair T)).shift d := by
  choose m hm he using h
  simpa using total_tray_control (P := P) (x := x) (d := d)
    hK ha hb ht (fun _ => ()) (fun _ => m)
    (fun _ j i => (hm j i).mono (by linarith)) (fun l j => he j l)

theorem total_makes (hK : K.Good)
    (ha : A.Legal K.osc) (hb : B.Legal K.osc) (ht : T.Legal K.osc)
    (h : ∀ j, A.Makes c.frame (B.score j) (B.val j)) :
    total c P K ((B.stamp x).pair T) ≤ total c P K ((A.stamp x).pair T) := by
  simpa using total_makes_cost (P := P) (x := x) (d := 0) hK ha hb ht (by simpa)

theorem total_covers (hK : K.Good)
    (ha : A.Legal K.osc) (hb : B.Legal K.osc) (ht : T.Legal K.osc)
    (h : A.Covers B) :
    total c P K ((B.stamp x).pair T) ≤ total c P K ((A.stamp x).pair T) :=
  total_makes hK ha hb ht h.makes

theorem total_covers_eq (hK : K.Good)
    (ha : A.Legal K.osc) (hb : B.Legal K.osc) (ht : T.Legal K.osc)
    (h : A.Covers B) (h' : B.Covers A) :
    total c P K ((A.stamp x).pair T) = total c P K ((B.stamp x).pair T) :=
  le_antisymm (total_covers hK hb ha ht h') (total_covers hK ha hb ht h)

theorem total_pointed (hK : K.Good)
    (ha : A.Legal K.osc) (ht : T.Legal K.osc) (h : A.Pointed) :
    total c P K T ≤ total c P K ((A.stamp x).pair T) := by
  simpa only [Tray.one_stamp, total_one_pair hK ht] using
    (total_covers (x := x) (P := P) hK ha Tray.legal_one ht h.covers_one)

theorem total_tray_pair (hK : K.Good)
    (ha : A.Legal K.osc) (hb : B.Legal K.osc) (ht : T.Legal K.osc) :
    total c P K (((A.pair B).stamp x).pair T) =
      total c P K ((A.stamp x).pair ((B.stamp x).pair T)) := by
  rw [Tray.pair_stamp]
  exact total_assoc hK (ha.stamp _) (hb.stamp _) ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable [Process] [Helpers] [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}

theorem total_le_token (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc) :
    total c P K T ≤ total c P K (a.token.pair T) := by
  rw [Offer.token_tray]
  exact total_pointed hK (Tray.legal_option.mpr ha) ht Tray.pointed_option

theorem total_le_roll (hK : K.Good) (hS : K.Legal S)
    {w} (hw : UsesStock S w) (ht : T.Legal K.osc) :
    total c P K T ≤ total c P K (roll w T) := by
  induction w generalizing T with
  | nil => exact le_rfl
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := usesStock_cons.mp hw
    have hl := hS a ha
    exact (total_le_token hK hl ht).trans (ih hw (((a.token_legal _).mpr hl).pair ht))

theorem total_le_powers (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc)
    {n} :
    total c P K T ≤ total c P K ((a.powers n).pair T) := by
  rw [Offer.powers_tray]
  exact total_pointed hK (Tray.legal_powers ha) ht Tray.pointed_powers

theorem total_powers_mono (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc)
    {m n} (hle : m ≤ n) :
    total c P K ((a.powers m).pair T) ≤ total c P K ((a.powers n).pair T) := by
  rw [Offer.powers_tray,Offer.powers_tray]
  exact total_covers hK (Tray.legal_powers ha) (Tray.legal_powers ha) ht (Tray.powers_mono hle)

theorem total_powers_zero (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc) :
    total c P K ((a.powers 0).pair T) = total c P K T := by
  rw [Offer.powers_tray,total_covers_eq hK (Tray.legal_powers ha) Tray.legal_one ht
    Tray.pointed_powers.covers_one Tray.one_covers_powers_zero, Tray.one_stamp, total_one_pair hK ht]

theorem total_powers_succ (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc)
    (n : ℕ) :
    total c P K ((a.powers (n+1)).pair T) =
      total c P K (a.token.pair ((a.powers n).pair T)) := by
  rw [Offer.powers_tray,total_covers_eq hK (Tray.legal_powers ha)
    ((Tray.legal_option.mpr ha).pair (Tray.legal_powers ha)) ht
    (Tray.powers_succ_covers _) (Tray.covers_powers_succ _)]
  rw [Offer.token_tray,Offer.powers_tray]
  exact total_tray_pair hK (Tray.legal_option.mpr ha) (Tray.legal_powers ha) ht

theorem total_replicate (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc)
    (n : ℕ) :
    total c P K (roll (List.replicate n a) T) =
      total c P K ((a.powers n).pair T) := by
  induction n generalizing T with
  | zero => exact (total_powers_zero hK ha ht).symm
  | succ n ih =>
    have h := ((a.token_legal _).mpr ha).pair ht
    rw [List.replicate_succ,roll,ih h,total_powers_succ hK ha ht]
    exact total_same hK ((Offer.legal_powers ha).pair h) (.left_comm ..)

/-- Add a single offer: equivalently, sup over pairing finite powers. -/
theorem total_add_singleton
    (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc) :
    total c P (K.add {a}) T = ⨆ n, total c P K ((a.powers n).pair T) := by
  rw [total_add_eq hK (Kit.legal_singleton.mpr ha) ht]
  apply le_antisymm
  · refine iSup₂_le fun w hw => ?_
    have : ∃ n, w = List.replicate n a := by
      induction w with
      | nil => exact ⟨0,rfl⟩
      | cons b w ih =>
        obtain ⟨hb,hw⟩ := usesStock_cons.mp hw
        obtain ⟨n,rfl⟩ := ih hw
        exact ⟨n+1, by rw [List.replicate_succ, Set.mem_singleton_iff.mp hb]⟩
    obtain ⟨n,rfl⟩ := this
    exact le_iSup_of_le n (total_replicate hK ha ht n).le
  · exact iSup_le fun n => le_iSup₂_of_le (List.replicate n a)
      (fun _ hb => (List.mem_replicate.mp hb).2)
      (total_replicate hK ha ht n).symm.le

theorem bill_add_singleton
    (hK : K.Good) (ha : Proper K.osc a.val) (ht : T.Legal K.osc) :
    bill c (K.add {a}) T = ⨆ n, bill c K ((a.powers n).pair T) := by
  simpa only [total_one_bg] using total_add_singleton (P := 1) hK ha ht

/-- Absorption from single token bills, tested with arbitrary legal stamps. -/
theorem total_add_absorbed (hK : K.Good) (hS : K.Legal S)
    (h : ∀ a ∈ S, ∀ T : Stamp c.s p N L, T.Legal K.osc →
        total c P K (a.token.pair T) ≤ total c P K T)
    (ht : T.Legal K.osc) :
    total c P (K.add S) T = total c P K T := by
  refine le_antisymm ?_ total_add
  rw [total_add_eq hK hS ht]
  refine iSup₂_le fun w hw => ?_
  induction w generalizing T with
  | nil => exact le_rfl
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := usesStock_cons.mp hw
    exact (ih (((a.token_legal _).mpr (hS _ ha)).pair ht) hw).trans (h a ha T ht)

omit [Process] [Helpers] in
theorem total_add_le_of_finite {Q : Probe c.D.data L}
    (h : ∀ R ⊆ S, R.Finite → total c P (K.add R) T ≤ Q) :
    total c P (K.add S) T ≤ Q := by
  refine total_le_iff.mpr fun w hw => ?_
  let R := S ∩ {a | a ∈ w}
  have hR : R.Finite := w.finite_toSet.inter_of_right S
  refine le_trans ?_ (h R Set.inter_subset_left hR)
  refine roll_le_total (P := P) (K := K.add R) (T := T) (w := w) ?_
  intro a ha
  rcases hw a ha with hx|hx
  · exact .inl hx
  · exact .inr ⟨hx,ha⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
