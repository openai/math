module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.QuoteTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Scalar

/-!
Functoriality and tensor product for bills.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable [Process] [Finite L] [Finite L']
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}

theorem bill_pull (hK : K.Good) (ht : T.Legal K.osc) (g : L' → L) :
    bill c (K.pull g) (T.pull g) = (bill c K T).pull g := by
  unfold bill
  rw [Kit.pull_stock,iSup_usesStock_image]
  simp only [Probe.pull_iSup, ← pull_roll, Kit.pull_osc]
  exact iSup_congr fun _ => iSup_congr fun hw =>
    Frame.damp_pull c.readerLaw _ g hK.toValid (hw.roll_legal hK.legal ht)

theorem total_pull (hK : K.Good) (ht : T.Legal K.osc) (g : L' → L) :
    total c (P.pull g) (K.pull g) (T.pull g) = (total c P K T).pull g := by
  simp only [total, Probe.pull_mul, bill_pull hK ht]

variable [Helpers]

theorem bill_rename (hK : K.Good) (ht : T.Legal K.osc) (e : Equiv.Perm Var) :
    bill c (K.rename e) (T.rename e) = bill c K T := by
  unfold bill
  rw [Kit.rename_stock,iSup_usesStock_image]
  simp only [← rename_roll, Kit.rename_osc]
  exact iSup_congr fun _ => iSup_congr fun hw =>
    Frame.quote_rename c.readerLaw e hK.toValid (hw.roll_legal hK.legal ht)

theorem total_rename (hK : K.Good) (ht : T.Legal K.osc) (e : Equiv.Perm Var) :
    total c P (K.rename e) (T.rename e) = total c P K T := by
  simp only [total, bill_rename hK ht]

theorem bill_vertical (hK : K.Good) (ht : T.Legal K.osc) (t : ℝ) :
    bill c (K.shift t) (T.vertical t) = c.D.vert t (bill c K T) := by
  unfold bill
  rw [Kit.shift_stock,iSup_usesStock_image]
  simp only [Scene.vert_iSup, ← vertical_roll, Kit.shift_osc]
  exact iSup_congr fun _ => iSup_congr fun hw =>
    Frame.damp_vertical c _ t hK.toValid (hw.roll_legal hK.legal ht)

theorem total_vertical (hK : K.Good) (ht : T.Legal K.osc) (t : ℝ) :
    total c (c.D.vert t P) (K.shift t) (T.vertical t) =
      c.D.vert t (total c P K T) := by
  simp only [total, Scene.vert_mul, bill_vertical hK ht]

section

open Classical
variable {R : Rack c.s p L} {S' : Rack c.s p L'}

theorem bill_push (hK : K.Good) (g : L' → L) {A : Tag N} (hr : R.pull g = S')
    (v : L → A.Val → c.s.ι → Poly p Var) (w : L' → A.Val → c.s.ι → Poly p Var)
    (hv : (Stamp.mk A v R).Legal K.osc)
    (hw : (Stamp.mk A w S').Legal (K.pull g).osc)
    (he : ∀ l t, ∀ᶠ i in c.s.U, v l t i = ∑ᶠ l', if g l' = l then w l' t i else 0) :
    bill c K ⟨A, v, R⟩ = (bill c (K.pull g) ⟨A, w, S'⟩).push g := by
  rw [bill_packet hK hv, bill_packet (hK.pull _) hw, Kit.pull_stock,iSup_usesStock_image]
  have heq (u : List (Offer c.s p N L)) :
      roll (u.map fun a => a.pull g) .one = (roll u .one).pull g :=
    by rw [pull_roll, Stamp.pull_one]
  simp only [heq, Probe.push_iSup, Kit.pull_osc]
  refine iSup_congr fun u => iSup_congr fun hu => ?_
  have hs := hu.roll_legal hK.legal Stamp.legal_one
  refine Frame.damp_push c.readerLaw _ g ?_ _ _ hK.toValid (hv.pair hs) (hw.pair (hs.pull g)) ?_
  · rw [Rack.pull_join, hr]
  rintro l ⟨t,r⟩
  filter_upwards [he l t] with i hi
  let := Fintype.ofFinite L'
  simp only [Pi.mul_apply, hi, finsum_eq_sum_of_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l' _ => ?_
  by_cases h : g l' = l <;> simp [h]

theorem total_push (hK : K.Good) (g : L' → L) {A : Tag N} (hr : R.pull g = S')
    (v : L → A.Val → c.s.ι → Poly p Var) (w : L' → A.Val → c.s.ι → Poly p Var)
    (hv : (Stamp.mk A v R).Legal K.osc)
    (hw : (Stamp.mk A w S').Legal (K.pull g).osc)
    (he : ∀ l t, ∀ᶠ i in c.s.U, v l t i = ∑ᶠ l', if g l' = l then w l' t i else 0) :
    total c P K ⟨A, v, R⟩ = (total c (P.pull g) (K.pull g) ⟨A, w, S'⟩).push g := by
  rw [total, bill_push hK g hr v w hv hw he, total]
  rw [mul_comm (P.pull g), Probe.projection, mul_comm P]

end

theorem bill_empty_one : bill c (Kit.empty (L := L)) .one = 1 := by
  unfold Kit.empty
  rw [bill_empty_stock]
  exact Frame.damp_unit c.readerLaw _

theorem total_empty_one : total c P Kit.empty .one = P := by
  rw [total, bill_empty_one, mul_one]

variable {J : Kit c.s p N L}

/-- Independent prices multiply. -/
theorem bill_union (hK : K.Good) (hJ : J.Good)
    (hd : Disjoint K.osc.dom J.osc.dom)
    (ht : T.Legal K.osc) (hu : U.Legal J.osc) :
    bill c (K.union J) (T.pair U) = bill c K T * bill c J U := by
  have hc := (Kit.empty_apart.mpr hd).compat Kit.empty_sub Kit.empty_sub
  have hg := hK.union hJ hc
  have hp := (Kit.sub_union_left.legal_stamp hK hg ht).pair
    (hc.sub_union_right.legal_stamp hJ hg hu)
  have join {u v} (hx : UsesStock K.stock u) (hy : UsesStock J.stock v) :
      UsesStock (K.union J).stock (u ++ v) :=
    usesStock_append.mpr ⟨hx.mono Set.subset_union_left,hy.mono Set.subset_union_right⟩
  have eq {u v} (hx : UsesStock K.stock u) (hy : UsesStock J.stock v) :
      c.frame.quote c.reader (K.union J).osc (roll (u ++ v) (T.pair U)) =
        c.frame.quote c.reader K.osc (roll u T) * c.frame.quote c.reader J.osc (roll v U) := by
    refine Eq.trans ?_ (Frame.damp_union c.readerLaw _ hK.toValid hJ.toValid hd
      (hx.roll_legal hK.legal ht) (hy.roll_legal hJ.legal hu))
    refine Frame.damp_same c.readerLaw _ hg.toValid ((join hx hy).roll_legal hg.legal hp) ?_
    rw [roll_append]
    exact (roll_same ((roll_pair ..).trans (.comm ..)) _).trans
      ((roll_pair ..).trans (.comm ..))
  simp_rw [bill,Probe.iSup_mul,Probe.mul_iSup]
  apply le_antisymm
  · refine iSup₂_le fun w hw => ?_
    obtain ⟨u,v,hx,hy,hw'⟩ := hw.union_split
    refine le_iSup₂_of_le _ hx (le_iSup₂_of_le _ hy ?_)
    rw [← eq hx hy]
    exact (Frame.damp_same c.readerLaw _ hg.toValid (hw.roll_legal hg.legal hp)
      (roll_perm hw' _)).le
  · exact iSup₂_le fun _ hx => iSup₂_le fun _ hy =>
      le_iSup₂_of_le _ (join hx hy) (eq hx hy).symm.le

theorem bill_union_one (hK : K.Good) (hJ : J.Good)
    (hd : Disjoint K.osc.dom J.osc.dom) (ht : T.Legal K.osc) :
    bill c (K.union J) T = bill c K T * bill c J .one := by
  have hg := hK.union hJ ((Kit.empty_apart.mpr hd).compat Kit.empty_sub Kit.empty_sub)
  rw [← bill_union hK hJ hd ht Stamp.legal_one]
  exact bill_same hg (Kit.sub_union_left.legal_stamp hK hg ht) (.symm (.pair_one _))

theorem total_union_one (hK : K.Good) (hJ : J.Good)
    (hd : Disjoint K.osc.dom J.osc.dom) (ht : T.Legal K.osc) :
    total c P (K.union J) T = total c P K T * bill c J .one := by
  rw [total, bill_union_one hK hJ hd ht, total, mul_assoc]

theorem bill_scalar (hK : K.Good) (ht : T.Legal K.osc)
    {A : Tag N} {v : L → A.Val → c.s.ι → QpBar p}
    (hv : (Stamp.scalar A v).Legal K.osc) :
    bill c K ((Stamp.scalar A v).pair T) =
      c.reader.read .one .one A (fun l t i _ _ => v l t i) * bill c K T := by
  rw [bill_packet₂ hK hv ht, bill_packet hK ht]
  simp only [Probe.mul_iSup]
  exact iSup_congr fun _ => iSup_congr fun hw =>
    Frame.damp_scalar c.readerLaw _ hK.toValid
      (ht.pair (hw.roll_legal hK.legal Stamp.legal_one)) hv

theorem total_scalar (hK : K.Good) (ht : T.Legal K.osc)
    {A : Tag N} {v : L → A.Val → c.s.ι → QpBar p}
    (hv : (Stamp.scalar A v).Legal K.osc) :
    total c P K ((Stamp.scalar A v).pair T) =
      c.reader.read .one .one A (fun l t i _ _ => v l t i) * total c P K T := by
  rw [total,bill_scalar hK ht hv,total,mul_left_comm P]

theorem total_fixed (hK : K.Good) (ht : T.Legal K.osc)
    (A : Tag N) (v : L → A.Val → QpBar p) :
    total c P K ((Stamp.fixed A v).pair T) =
      c.reader.read .one .one A (fun l t _ _ _ => v l t) * total c P K T :=
  total_scalar hK ht (Stamp.legal_fixed v)

theorem total_code (hK : K.Good) (ht : T.Legal K.osc) (A : Tag N) (g : L → A.Val) :
    total c P K ((Stamp.code A g).pair T) =
      c.D.tag A.fmt A.score g * total c P K T := by
  rw [Stamp.code,total_fixed hK ht,c.read_tag]

variable {I : Type} [Finite I]

theorem total_ticket (hK : K.Good) (ht : T.Legal K.osc)
    (x : Book N) (g : L → I) (v : I → ℝ) :
    total c P K ((Stamp.ticket x g v).pair T) =
      c.D.score x g v * total c P K T :=
  total_code hK ht (.single x v) g

theorem total_record (hK : K.Good) (ht : T.Legal K.osc) (x : Book N) (g : L → I) :
    total c P K ((Stamp.record x g).pair T) =
      (c.D.record x g).val * total c P K T :=
  total_ticket hK ht x g 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
