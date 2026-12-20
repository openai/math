module

public import OAI.NumberTheory.BSD.C03.Coord.Squares
public import OAI.NumberTheory.BSD.C03.Form.Twist
import OAI.NumberTheory.BSD.C03.Coord.Measure
import OAI.NumberTheory.BSD.C03.Lit.Approx
import OAI.NumberTheory.BSD.C03.Lit.Consequences
import OAI.NumberTheory.BSD.C03.Form.Shift
import OAI.NumberTheory.BSD.C03.Form.Maps
import OAI.NumberTheory.BSD.C03.Form.Join

namespace OAI.NumberTheory.BSD.C02.CoGraphs
open ShaFiniteness Stage Obj Function HeckeWeil.AR Filter
open AC Graphs Lit Space
open scoped Classical

noncomputable section

variable {F : NF} {A : AC} [A.Tensor] {v : F.Pl → A.Place}
  (c : CoGraphs F v) {d e : Budget F.field} {t : ℝ}

lemma integral_roll {X : A.G.Obj} {L N : A.Form A.G.unit} {s : A.G.unit.End}
    (h : L.Integral N s) (B : A.Form X) :
    (L.twist B).Integral (N.twist B) (roll X s) := by
  rw [Form.twist_eq, Form.twist_eq, Form.transport_integral_iff, ← roll_comm,
    roll_tens, roll_unit]
  exact (Form.integral_transport _ _).comp (h.tens (.id _))

private def p : Nat.Primes := ⟨2,Nat.prime_two⟩

local notation "w" => c.pool p
local notation "b" => Budget.rat (some p)

lemma exists_line (d : Budget F.field) :
    ∃ L : A.Form A.G.unit, L.mass = d.degree ∧
      ∃ (q : A.G.unit ≅ₒ A.G.unit) (z : ℕ+ → ℂ),
        ((w).line d.degree).Integral L q.hom ∧
        L.Integral ((w).line d.degree) q.symm.hom ∧
        c.SRead z q.hom ∧ c.SRead z⁻¹ q.symm.hom ∧
        (Mat.scalar .unit z).Cost (d - d.degree • b) := by
  have h : (d - d.degree • b).degree = 0 := by simp
  obtain ⟨z,hz,hc⟩ := Mat.principal _ h
  obtain ⟨q,hq,hinv⟩ := c.sread_iso hz hc h
  refine ⟨((w).line d.degree).transport q, by simp, q,z,Form.integral_transport _ _,?_,hq,hinv,hc⟩
  rw [Form.transport_integral_iff, Iso.symm_hom_comp]
  exact Form.Integral.id _

public def line (d : Budget F.field) : A.Form A.G.unit :=
  (c.exists_line d).choose

@[simp] public theorem mass_line (d : Budget F.field) : (c.line d).mass = d.degree := by
  rw [line]; exact (c.exists_line d).choose_spec.1

lemma line_rep (d : Budget F.field) :
    ∃ (q : A.G.unit ≅ₒ A.G.unit) (z : ℕ+ → ℂ),
      ((w).line d.degree).Integral (c.line d) q.hom ∧
      (c.line d).Integral ((w).line d.degree) q.symm.hom ∧
      c.SRead z q.hom ∧ c.SRead z⁻¹ q.symm.hom ∧
      (Mat.scalar .unit z).Cost (d - d.degree • b) := by
  rw [line]; exact (c.exists_line d).choose_spec.2

lemma full {i : ℕ} {M : MatrixAt i} {f : c.Arrow i}
    (hf : c.Read M f) (hc : M.Cost (d - t • b)) :
    ((w).shift t (c.B i).form).Integral ((c.line d).twist (c.B i).form) f := by
  obtain ⟨q,z,hq,-,-,hr,hz⟩ := c.line_rep d
  have htarget := integral_roll hq (c.B i).form
  rw [← (w).shift_eq] at htarget

  have hnorm : ((w).shift t (c.B i).form).Integral ((w).shift d.degree (c.B i).form)
      (roll _ q.symm.hom ∘ₒ f) := by
    rw [(w).shift_integral_iff, ← (w).shift_add]
    apply c.normal p ((hr.read i).mul hf)
    rw [Mat.scalar_mul, show (-t + d.degree) • b = -(d - d.degree • b) + (d - t • b) by
      rw [add_smul, neg_smul]; abel]
    exact hc.smul (hz.scalar_inv (by simp))

  have h := htarget.comp hnorm
  rwa [← Hom.assoc, ← roll_mul, Iso.hom_symm_comp, roll_id, Hom.id_comp] at h

public theorem Read.integral {c : CoGraphs F v} {i : ℕ} {M : MatrixAt i} {f : c.Arrow i}
    (hf : c.Read M f) (hc : M.Cost d) :
    (c.B i).form.Integral ((c.line d).twist (c.B i).form) f := by
  have h := c.full (t := 0) (d := d) hf (by simpa)
  rwa [(c.pool p).shift_zero] at h

lemma full_unit {s : A.G.unit.End} {z : ℕ+ → ℂ} (hs : c.SRead z s)
    (hc : (Mat.scalar .unit z).Cost (d - t • b)) :
    ((w).line t).Integral (c.line d) s := by
  have h := c.full (hs.read 0) hc.scalar
  have h := (c.unitIso.hom.formIntegral.twist (c.line d)).comp
    (h.comp ((w).shift_integral t c.unitIso.symm.hom.formIntegral))
  erw [← Hom.assoc, roll_comm, roll_unit, Hom.assoc, Form.twist_unit] at h
  change Form.Integral _ _ (s ∘ₒ c.unitIso.fiber.hom ∘ₒ c.unitIso.fiber.symm.hom) at h
  rw [Iso.hom_symm_comp, Hom.comp_id] at h
  exact h

public theorem line_add (d e : Budget F.field) :
    c.line (d + e) = (c.line d).twist (c.line e) := by
  symm
  refine Form.eq_of_le_of_mass_le ?_ (by simp)
  obtain ⟨q,z,-,hq,hr,-,hz⟩ := c.line_rep d
  obtain ⟨q',z',-,hq',hr',-,hz'⟩ := c.line_rep e
  have hi : ((c.line d).twist (c.line e)).Integral ((w).line (d.degree + e.degree))
      (q'.symm.hom ∘ₒ q.symm.hom) := by
    rw [(w).line_add]
    have hs := integral_roll hq (c.line e)
    rw [roll_unit] at hs
    exact (hq'.twist _).comp hs
  have he : d + e - (d.degree + e.degree) • b = (d - d.degree • b) + (e - e.degree • b) := by
    rw [add_smul]; abel
  have h := c.full_unit (d := d + e) (t := d.degree + e.degree) (hr.mul hr')
    (by rw [he, ← Mat.scalar_mul_scalar]; exact hz.mul hz')
  have h := h.comp hi
  rw [Hom.assoc, ← Hom.assoc q'.hom, Iso.hom_symm_comp, Hom.id_comp, Iso.hom_symm_comp] at h
  exact h

lemma from_unit {s : A.G.unit.End} {z : ℕ+ → ℂ} (hs : c.SRead z s)
    (hc : (Mat.scalar .unit z).Cost d) :
    A.unit.form.Integral (c.line d) s := by
  rw [← (w).line_zero]
  exact c.full_unit hs (by simpa)

@[simp] public theorem line_zero : c.line 0 = A.unit.form := by
  symm
  exact Form.eq_of_le_of_mass_le
    (c.from_unit SRead.one (by rw [Mat.scalar_one]; exact .one)) (by simp)

lemma from_line {s : A.G.unit.End} {z : ℕ+ → ℂ} (hs : c.SRead z s)
    (hc : (Mat.scalar .unit z).Cost (e - d)) :
    (c.line d).Integral (c.line e) s := by
  have h := (c.from_unit hs hc).twist (c.line d)
  rwa [← c.line_add, add_sub_cancel, Form.twist_unit] at h

public theorem line_mono : Monotone c.line := by
  intro d e h
  exact c.from_line SRead.one (by
    rw [Mat.scalar_one]
    exact Mat.Cost.one.mono (sub_nonneg.mpr h))

/-! Compatibility with measured places -/

lemma measured (hd : d ≤ 0) (i : F.Pl)
    (ht : d (Spot.finite (F := F.field) i.2).world ≤ t) :
    c.line d ≤ (v i).line t := by
  have hn := neg_nonneg.mpr hd
  obtain ⟨z,hz,hc,h,_⟩ := clear (i := 0) (Mat.Cost.one.mono hn) hn
  obtain ⟨m,-,hm⟩ := h 0
  obtain ⟨q,hq,hq'⟩ := c.sread_iso hz hc (by simp)
  have hle := (c.line_mono hd).trans_eq c.line_zero

  rw [← neg_neg t]
  apply depth_master (Iso.symm_hom_comp q) hq hc hm hle
  · rw [roll_unit, ← c.line_zero]
    apply c.from_line hq'
    apply (hc.scalar_inv (by simp)).mono
    rw [neg_sub, zero_sub]
    exact sub_le_self _ (fun _ =>
      mul_nonneg (Budget.degree_nonneg hn) (Budget.rat_nonneg _ _))
  · simpa

public theorem line_measured (i : F.Pl) (t : ℝ) (ht : t ≤ 0) :
    c.line (t • (Spot.finite (F := F.field) i.2).budget le_rfl) ≤ (v i).line t := by
  apply c.measured
  · exact fun x => mul_nonpos_of_nonpos_of_nonneg ht (Spot.budget_nonneg _ _ x)
  · simp [Spot.ind]

/-! Join law -/

lemma split_aux (h : d ⊔ e = 0) {L : A.Form A.G.unit}
    (hd : c.line d ≤ L) (he : c.line e ≤ L)
    {k : Budget F.field} (hk : k ≤ 0) (hg : k.degree ≤ (d ⊓ e).degree) :
    c.line k ≤ L := by
  have hu : (Mat.scalar .unit 1).Cost ((d-k) ⊔ (e-k)) := by
    rw [Mat.scalar_one, ← sup_sub, h]
    exact Mat.Cost.one.mono (sub_nonneg.mpr hk)
  obtain ⟨M,h₁,h₂⟩ := hu.split_sup
    (by rw [← inf_sub, Budget.degree_sub]; exact sub_nonneg.mpr hg)
  let z := fun D => M D () ()
  have ez : Mat.scalar .unit z = M := by
    refine Mat.ext fun D => Matrix.ext ?_
    rintro ⟨⟩ ⟨⟩
    rw [Mat.scalar_apply_apply, ite_eq_left rfl]
  rw [← ez] at h₁ h₂
  rw [← Mat.scalar_sub] at h₂
  obtain ⟨r₁,hr₁⟩ := c.exists_sread (h₁.good rfl)
  obtain ⟨r₂,hr₂⟩ := c.exists_sread (h₂.good rfl)
  have hs := hr₂.add hr₁
  rw [sub_add_cancel] at hs
  rw [Form.le_def, ← hs.unique SRead.one]
  exact ((c.from_line hr₂ h₂).mono le_rfl he).add ((c.from_line hr₁ h₁).mono le_rfl hd)

lemma split (h : d ⊔ e = 0) {L : A.Form A.G.unit}
    (hd : c.line d ≤ L) (he : c.line e ≤ L) (hle : L ≤ A.unit.form) :
    L = A.unit.form := by
  obtain ⟨t,ht,hg⟩ : ∃ t, 0 ≤ t ∧ -t ≤ (d ⊓ e).degree :=
    ⟨_, le_max_left _ _, neg_le.mpr (le_max_right _ _)⟩
  let k (P : Nat.Primes) : Budget F.field := (-t) • Budget.rat (some P)
  let K P := c.line (k P)
  have hk P : k P ≤ 0 := fun x =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (Budget.rat_nonneg _ x)
  have hK P : K P ≤ L := c.split_aux h hd he (hk P) (by simpa [k] using hg)
  have hm P : (K P).mass = -t := by simp [K,k]
  have hp P i : K P ≤ (v ⟨P,i⟩).shift (-t) A.unit.form :=
    c.measured (hk P) ⟨P,i⟩ (by simp [k])

  let P := p
  let Q : Nat.Primes := ⟨3,Nat.prime_three⟩
  have close : (K P).Close (K Q) := ⟨L,hK P,hK Q⟩
  have hl := c.loss_two ht (close.meet_le_left.trans ((hK P).trans hle))
    (show P ≠ Q from fun h' => (by decide : (2:ℕ) ≠ 3) (congrArg Subtype.val h'))
    (fun i => close.meet_le_left.trans (hp P i))
    (fun i => close.meet_le_right.trans (hp Q i))
  have mass := close.mass_val
  rw [hm, hm] at mass
  refine Form.eq_of_le_of_mass_le hle (le_trans ?_
    (Form.mass_mono (Form.join_le (hK P) (hK Q))))
  erw [Bundle.form_mass, Bundle.mass_unit] at hl ⊢
  erw [TensorVol.vol_unit] at hl
  linarith only [hl,mass]

public theorem line_join (h : d ⊔ e = 0) :
    ∃ (f : (c.line d).bundle ⟶ᵦ A.unit) (g : (c.line e).bundle ⟶ᵦ A.unit),
      f.fiber = A.G.unit.id ∧ g.fiber = A.G.unit.id ∧ f.obj.range ⊔ g.obj.range = ⊤ := by
  have hd := (c.line_mono (le_sup_left.trans_eq h)).trans_eq c.line_zero
  have he := (c.line_mono (le_sup_right.trans_eq h)).trans_eq c.line_zero
  have close : (c.line d).Close (c.line e) := ⟨_,hd,he⟩
  have eq := c.split h close.le_join_left close.le_join_right (Form.join_le hd he)
  refine ⟨A.unit.lower _ hd,A.unit.lower _ he,rfl,rfl,?_⟩
  rw [Bundle.range_lower, Bundle.range_lower, ← Bundle.observe_join hd he, eq,
    Bundle.observe_form]

end
end OAI.NumberTheory.BSD.C02.CoGraphs
