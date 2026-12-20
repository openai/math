module

public import OAI.NumberTheory.BSD.C03.Coord.Squares
public import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.C03.Form.Embed
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C03.Place.Coprime
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C03.Form.Close
import OAI.NumberTheory.BSD.C03.Lit.Consequences

namespace OAI.NumberTheory.BSD.C02.CoGraphs
open ShaFiniteness Stage Obj Function HeckeWeil.AR Filter
open AC Graphs Lit Space
open scoped Classical

noncomputable section

variable {F : NF} {A : AC} [A.Tensor] {v : F.Pl → A.Place}
  {X : A.G.Obj} {L D : A.Form X} {t : ℝ}

private theorem observe_shift (w : A.Place) (ht : 0 ≤ t) (D : A.Form X) :
    D.bundle.observe (w.shift (-t) D) = (w.proj t D.bundle.obj).ker := by
  simpa [max_eq_left ht] using w.observe_shift_neg_max t D.bundle

/-!
A test for depth: if integrally `L → B → D` with generic composite
identity, and at the middle bundle one has two cuts specializing
equally (one containing the generic image of the first map; the other
annihilated generically by the second), we can conclude.
-/

private theorem depth_test (w : A.Place) (ht : 0 ≤ t) {B : A.Bundle}
    {H J : B.Cut} (e : w.spec t B H = w.spec t B J)
    (a : L.bundle ⟶ᵦ B) (b : B ⟶ᵦ D.bundle)
    (ha : a.fiber.range ≤ H) (hb : J ≤ b.fiber.ker)
    (hc : b.fiber ∘ₒ a.fiber = X.id) :
    L ≤ w.shift (-t) D := by
  have hs := w.shift_le (neg_nonpos.mpr ht) D
  have h := Bundle.integral_iff_range_le_observe (hs.trans_eq D.bundle_form.symm) (b ∘ᵦ a)
  rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_obj, hc, observe_shift w ht] at h
  apply h.mpr
  rw [Hom.range_le_ker, ← w.red_map_comp_proj, AddFun.map_comp]
  have i := w.map_spec_le t (X := ⊤) (Y := H) a (by rwa [Hom.map_top])
  have j := w.map_spec_le t (X := J) (Y := ⊥) b (Hom.gc _ _ _ |>.mpr hb)
  rw [w.spec_top, e, Hom.map_top] at i
  rw [w.spec_bot, Hom.gc] at j
  rw [Hom.range_le_ker.mp (i.trans j), Hom.zero_comp]

/-! Tensor the test by `L` so one can exploit a scalar depth hypothesis
for any forms. -/

private theorem depth_tensor (w : A.Place) (ht : 0 ≤ t) {B : A.Bundle}
    {r s : A.G.unit.End} (hs : s ∘ₒ r = A.G.unit.id)
    (hle : L ≤ D) (hint : L.Integral D (roll X s))
    (u : B ≅ᵦ A.unit)
    (e : w.spec t (B ×ᵦ B) (row (roll B.fiber r)).ker =
      w.spec t (B ×ᵦ B) (fst ..).ker) :
    L ≤ w.shift (-t) D := by
  let q := row (roll B.fiber r)
  let z : B ⊗ᵦ L.bundle ≅ᵦ L.bundle :=
    (u.tens (.refl _)).trans L.bundle.unitLeft
  let a := Bundle.inr B B ⊗ₕᵦ L.bundle.id ∘ᵦ z.symm.hom
  let b := hint.lift ∘ᵦ z.hom ∘ᵦ Bundle.fst B B ⊗ₕᵦ L.bundle.id +
          (Form.le_def.mp hle).lift ∘ᵦ z.hom ∘ᵦ Bundle.snd B B ⊗ₕᵦ L.bundle.id

  have ea : a.fiber = inr B.fiber B.fiber ⊗ₕ X.id ∘ₒ z.fiber.symm.hom := rfl

  have roll_roll :
      (roll X s ∘ₒ z.fiber.hom) ∘ₒ roll B.fiber r ⊗ₕ X.id = z.fiber.hom := by
    erw [Hom.assoc, ← roll_tens, roll_comm r, ← Hom.assoc, ← roll_mul, hs, roll_id, Hom.id_comp]

  have eb : b.fiber = (roll X s ∘ₒ z.fiber.hom) ∘ₒ q ⊗ₕ X.id := by
    change roll X s ∘ₒ z.fiber.hom ∘ₒ fst B.fiber B.fiber ⊗ₕ X.id +
        X.id ∘ₒ z.fiber.hom ∘ₒ snd B.fiber B.fiber ⊗ₕ X.id = _
    have eq : q = fst B.fiber B.fiber + roll B.fiber r ∘ₒ snd B.fiber B.fiber := rfl
    have m := Hom.tens_comp (roll B.fiber r) (snd B.fiber B.fiber) X.id X.id
    rw [Hom.id_comp] at m
    erw [eq, Hom.add_tens, m, Hom.comp_add, Hom.id_comp, ← Hom.assoc,
      ← Hom.assoc _ (roll B.fiber r ⊗ₕ X.id), roll_roll]

  apply depth_test w ht (H := L.bundle.fiber.tensRight.cut (fst B.fiber B.fiber).ker)
    (J := L.bundle.fiber.tensRight.cut q.ker) _ a b
  · rw [ea, AddFun.cut_ker]
    change _ ≤ (fst B.fiber B.fiber ⊗ₕ X.id).ker
    have m : fst B.fiber B.fiber ∘ₒ inr .. = 0 := rfl
    rw [Hom.range_le_ker, ← Hom.assoc, ← Hom.tens_comp, m, Hom.zero_tens, Hom.zero_comp]
  · rw [eb, AddFun.cut_ker]
    intro x hx
    change (q ⊗ₕ X.id) x = 0 at hx
    rw [Hom.mem_ker, Hom.comp_apply, hx, map_zero]
  · have m : q ∘ₒ inr B.fiber B.fiber = roll B.fiber r :=
      DFunLike.ext _ _ fun x => zero_add (roll B.fiber r x)
    erw [ea, eb, Hom.assoc, ← Hom.assoc (q ⊗ₕ X.id), ← Hom.tens_comp, m, Hom.id_comp,
      ← Hom.assoc, roll_roll, Iso.hom_symm_comp]
    rfl
  · unfold q
    rw [w.spec_cyl, w.spec_cyl, e]

public theorem depth_master {c : CoGraphs F v} {r s : A.G.unit.End}
    (hs : s ∘ₒ r = A.G.unit.id)
    {z : ℕ+ → ℂ} (hz : c.SRead z r)
    {d : Budget F.field} (hc : (Mat.scalar .unit z).Cost d)
    {m : Sq F 0} (hm : ∀ᶠ D in dlarge, Mat.scalar (box 0) z D = literal m D)
    (hle : L ≤ D) (hint : L.Integral D (roll X s))
    (p : F.Pl) (ht : d (Spot.finite (F := F.field) p.2).world ≤ -t) :
    L ≤ (v p).shift (-t) D := by
  apply (v p).le_of_forall_pos
  intro x hx
  rw [← (v p).shift_add, show x + -t = -(t-x) by ring]
  rcases le_or_gt (t-x) 0 with h|h
  · exact hle.trans ((v p).le_shift (neg_nonneg.mpr h) D)
  apply depth_tensor (v p) h.le hs hle hint c.unitIso
  rw [Read.unique hz (c.read_sq m hm)]
  exact c.depth h (deeper hc.scalar hm p (ht.trans_lt (by linarith)))

lemma loss {ι : Type} [Fintype ι] (w : ι → A.Place)
    (hc : Pairwise fun i j => (w i).coprime (w j))
    (ht : 0 ≤ t) (hle : L ≤ D) (h : ∀ i, L ≤ (w i).shift (-t) D) :
    L.mass ≤ D.mass - (∑ i, (w i).n) * t * X.vol := by
  let f := Hom.pi fun i => (w i).proj t D.bundle.obj
  have hf : Surjective f := BarePlace.surjective_pi_of_local (fun i => (w i).toBarePlace)
    hc (fun i => (w i).isLocal_red t D.bundle.obj) _ (fun i => (w i).proj_surjective t _)

  have hl := hle.trans_eq D.bundle_form.symm
  have hker : D.bundle.observe L ≤ f.ker := by
    intro x hx
    rw [Hom.mem_ker]
    refine funext fun i => ?_
    suffices D.bundle.observe L ≤ ((w i).proj t D.bundle.obj).ker from this hx
    rw [← observe_shift (w i) ht]
    have hs := (w i).shift_le (neg_nonpos.mpr ht) D
    exact (Bundle.observe_le_observe hl (hs.trans_eq D.bundle_form.symm)).mpr (h i)

  have hg := D.bundle.generic_observe hl
  have hd := A.dlen_le hker (by rw [← D.bundle.len_generic, ← D.bundle.len_generic f.ker,
    D.bundle.generic_eq_top_mono hg hker, hg])

  have e := A.dlen_range_add_ker f
  rw [Hom.range_eq_top.mpr hf, A.dlen_top, A.degree_pi] at e
  rw [← D.bundle.dlen_observe hl]
  refine hd.trans (le_of_eq ?_)
  rw [show D.mass = A.degree D.bundle.obj from rfl, ← e,
    Finset.sum_mul, Finset.sum_mul]
  rw [add_comm, eq_sub_iff_add_eq, add_right_inj]
  apply Finset.sum_congr rfl
  intro i _
  exact ((w i).degree_R t D.bundle).trans (by rw [max_eq_left ht]; rfl) |>.symm

open RankCircuits (FinEmb)
variable (c : CoGraphs F v)
include c

theorem weights (p : Nat.Primes) : ∑ i : FinEmb F p, (v ⟨p,i⟩).n = 1 := by
  simp only [c.weight]
  exact F.sum_wt p

public theorem loss_two (ht : 0 ≤ t) (hle : L ≤ D) {p q : Nat.Primes} (hpq : p ≠ q)
    (hp : ∀ i, L ≤ (v ⟨p,i⟩).shift (-t) D)
    (hq : ∀ i, L ≤ (v ⟨q,i⟩).shift (-t) D) :
    L.mass ≤ D.mass - 2 * t * X.vol := by
  let a : FinEmb F p ⊕ FinEmb F q → F.Pl :=
    Sum.elim (fun i => ⟨p,i⟩) fun i => ⟨q,i⟩
  have ha : Injective a := by
    rintro (i|i) (j|j) <;> simp [a,hpq,hpq.symm]
  have e : ∑ i, (v (a i)).n = 2 := by
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (·+·) (c.weights p) (c.weights q)).trans (one_add_one_eq_two)
  rw [← e]
  apply loss (fun i => v (a i)) (fun _ _ h => c.coprime (ha.ne h)) ht hle
  rintro (i|i)
  · exact hp i
  · exact hq i

/-! Aggregate the lines above one rational prime. -/

omit c in
lemma collect_aux (p : Nat.Primes) (S : Finset (FinEmb F p)) :
    ∃ T : ℝ → A.Form A.G.unit,
      (T 0 = A.unit.form) ∧
      (∀ x y, T (x + y) = (T x).twist (T y)) ∧
      (∀ x, (T x).mass = (∑ i ∈ S, (v ⟨p,i⟩).n) * x) ∧
      Monotone T ∧
      (∀ x, x ≤ 0 → ∀ i ∈ S, T x ≤ (v ⟨p,i⟩).line x) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => A.unit.form, rfl, by simp, by simp, monotone_const, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨T,h0,ha,hm,hmono,h⟩ := ih
    let w := (v ⟨p,i⟩).toBarePlace
    refine ⟨fun x => (w.line x).twist (T x), by simp [h0], fun x y => ?_, fun x => ?_,
      fun _ _ h => Form.twist_le_twist (w.line_mono h) (hmono h), ?_⟩
    · dsimp only
      rw [w.line_add, ha, Form.twist_assoc, Form.twist_assoc, (T x).twist_left_comm]
    · rw [Finset.sum_insert hi, add_mul, Form.mass_twist, w.mass_line,
        TensorVol.vol_unit, mul_one, hm]
    · intro x hx j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (Form.twist_le_twist le_rfl ((hmono hx).trans_eq h0)).trans_eq (Form.twist_unit _)
      · exact (Form.twist_le_twist ((w.line_mono hx).trans_eq w.line_zero)
          (h x hx j hj)).trans_eq (Form.unit_twist _)

lemma collect_exists (p : Nat.Primes) :
    ∃ w : A.BarePlace, w.n = 1 ∧ w.IsMonoidal ∧
      ∀ x, x ≤ 0 → ∀ i, w.line x ≤ (v ⟨p,i⟩).line x := by
  obtain ⟨T,h0,ha,hm,hmono,h⟩ := collect_aux (v := v) p Finset.univ
  rw [c.weights] at hm
  let W : A.PlaceLine := ⟨1,zero_lt_one,T,h0,ha,hm,hmono⟩
  exact ⟨W.place,rfl,inferInstance,fun x hx i =>
    (W.line_place x).trans_le (h x hx i (Finset.mem_univ _))⟩

public section

def pool (p : Nat.Primes) : A.BarePlace :=
  (c.collect_exists p).choose

@[simp] theorem pool_n (p : Nat.Primes) : (c.pool p).n = 1 := by
  rw [pool]; exact (c.collect_exists p).choose_spec.1

instance (p : Nat.Primes) : (c.pool p).IsMonoidal := by
  rw [pool]; exact (c.collect_exists p).choose_spec.2.1

theorem le_pool (p : Nat.Primes) (ht : 0 ≤ t) (hle : L ≤ D)
    (hp : ∀ i, L ≤ (v ⟨p,i⟩).shift (-t) D) :
    L ≤ (c.pool p).shift (-t) D := by
  let M := (c.pool p).shift (-t) D
  have hm : M ≤ D := (c.pool p).shift_le (neg_nonpos.mpr ht) D
  have close : L.Close M := ⟨D,hle,hm⟩
  refine close.le_join_left.trans_eq (Form.eq_of_le_of_mass_le close.le_join_right ?_).symm
  unfold M
  rw [(c.pool p).mass_shift, pool_n, mul_neg, neg_mul, ← sub_eq_add_neg, ← c.weights p]
  apply loss (fun i => v ⟨p,i⟩) _ ht (Form.join_le hle hm)
  · intro i
    apply Form.join_le (hp i)
    unfold M
    rw [(c.pool p).shift_eq, (v _).shift_eq]
    exact Form.twist_le_twist ((c.collect_exists p).choose_spec.2.2 _ (neg_nonpos.mpr ht) i)
      le_rfl
  · exact fun i j hij => c.coprime (by simpa)

end

public theorem sread_iso {z : ℕ+ → ℂ} (hz : ∀ D, z D ≠ 0) {d : Budget F.field}
    (hc : (Mat.scalar .unit z).Cost d) (hd : d.degree = 0) :
    ∃ e : A.G.unit ≅ₒ A.G.unit, c.SRead z e.hom ∧ c.SRead z⁻¹ e.symm.hom := by
  obtain ⟨r,hr⟩ := c.exists_sread (hc.good rfl)
  obtain ⟨s,hs⟩ := c.exists_sread ((hc.scalar_inv hd).good rfl)
  have hl := hs.mul hr
  have hr' := hr.mul hs
  rw [show z⁻¹ * z = 1 from funext fun D => inv_mul_cancel₀ (hz D)] at hl
  rw [show z * z⁻¹ = 1 from funext fun D => mul_inv_cancel₀ (hz D)] at hr'
  have lr : LeftInverse s r := DFunLike.congr_fun (hl.unique SRead.one)
  have rl : RightInverse s r := DFunLike.congr_fun (hr'.unique SRead.one)
  let e := Iso.mk r ⟨lr.injective, rl.surjective⟩
  refine ⟨e,hr,?_⟩
  have he : e.symm.hom = s :=
    (Hom.cancel_right e.surjective).mp ((Iso.symm_hom_comp e).trans (hl.unique SRead.one).symm)
  rw [he]
  exact hs

/-! A low-degree form for a normalized fork row. -/

omit c [A.Tensor] in
private theorem pay (B : A.Bundle) (hb : B.mass = 0) {r s : B.fiber.End}
    (hs : s ∘ₒ r = B.fiber.id) (hr : r ∘ₒ s = B.fiber.id) (f : B.fiber.End)
    (hd : ↑(-t) ≤ ((B ×ᵦ B) ×ᵦ (B ×ᵦ B)).deg (fork r (r ∘ₒ f)).ker) :
    ∃ D, B.form ≤ D ∧ B.form.Integral D s ∧ B.form.Integral D f ∧ D.mass ≤ t := by
  let P := B ×ᵦ B
  let W := P ×ᵦ P
  let g : W.fiber ⟶ₒ B.fiber := s ∘ₒ fork r (r ∘ₒ f)

  let a : B ⟶ᵦ W := Bundle.inl P P ∘ᵦ Bundle.inr B B
  let b : B ⟶ᵦ W := Bundle.inl P P ∘ᵦ Bundle.inl B B
  let u : B ⟶ᵦ W := Bundle.inr P P ∘ᵦ Bundle.inr B B
  have ea : g ∘ₒ a.fiber = B.fiber.id := by
    refine DFunLike.ext _ _ fun x => ?_
    change s ((0 + r x) + row (r ∘ₒ f) 0) = _
    rw [map_zero, zero_add, add_zero]
    exact DFunLike.congr_fun hs x
  have eb : g ∘ₒ b.fiber = s := by
    refine DFunLike.ext _ _ fun x => ?_
    change s ((x + r 0) + row (r ∘ₒ f) 0) = _
    rw [map_zero, map_zero, add_zero, add_zero]
  have eu : g ∘ₒ u.fiber = f := by
    refine DFunLike.ext _ _ fun x => ?_
    change s (row r 0 + (0 + r (f x))) = _
    rw [map_zero, zero_add, zero_add]
    exact DFunLike.congr_fun hs (f x)

  have eg : Surjective g := fun x => ⟨a.fiber x, DFunLike.congr_fun ea x⟩
  have ek : g.ker = (fork r (r ∘ₒ f)).ker := by
    have hl : LeftInverse r s := DFunLike.congr_fun hr
    unfold g
    erw [Hom.ker_comp, Hom.ker_eq_bot.mpr hl.injective]
    rfl
  erw [← ek] at hd
  obtain ⟨hg,hp⟩ := W.coe_le_deg.mp hd
  have hg' := (W.form_good _).mpr hg
  refine ⟨W.form.pushQuot g eg hg', ?_, ?_, ?_, ?_⟩
  · rw [Form.le_def, ← ea]
    exact (W.form.integral_pushQuot g eg hg').comp a.formIntegral
  · exact eb ▸ (W.form.integral_pushQuot g eg hg').comp b.formIntegral
  · exact eu ▸ (W.form.integral_pushQuot g eg hg').comp u.formIntegral
  · have hw : W.mass = 0 := by simp [W,P,hb]
    rw [Form.mass_pushQuot, Bundle.form_mass, hw, Bundle.form_price, zero_sub]
    exact neg_le.mp hp

public theorem normal (p : Nat.Primes) {i : ℕ} {M : MatrixAt i} {f : c.Arrow i}
    (ha : c.Read M f) (hc : M.Cost (t • Budget.rat (some p) : Budget F.field)) :
    (c.B i).form.Integral ((c.pool p).shift t (c.B i).form) f := by
  let d : Budget F.field := t • Budget.rat (some p)
  have ed : d.degree = t := by simp [d]
  rcases lt_or_ge t 0 with ht|ht
  · have h : ∀ᶠ D in dlarge, M D = (0 : MatrixAt i) D :=
      hc.eventually_zero_of_degree_neg (ed.trans_lt ht)
    rw [(ha.congr h).unique Read.zero]
    exact Form.Integral.zero _ _

  have h := clear hc (show 0 ≤ d from fun w => mul_nonneg ht (Budget.rat_nonneg _ w))
  erw [ed] at h
  obtain ⟨z,hz,hcost,hz',n,hn,en⟩ := h
  obtain ⟨m,hm,em⟩ := hz' i
  obtain ⟨e,her,-⟩ := c.sread_iso hz hcost (by simp)

  let r := roll (c.B i).fiber e.hom
  let s := roll (c.B i).fiber e.symm.hom
  have er : c.map i m = r := (c.read_sq m em).unique (her.read i)
  have ef : c.map i n = r ∘ₒ f := by
    apply (c.read_sq n en).unique
    rw [← Mat.scalar_mul]
    exact (her.read i).mul ha

  have fd := c.fork_deg hm hn
  rw [er, ef] at fd
  have hb := (c.neutral i).1.trans (zero_mul _)
  obtain ⟨D,hle,hint,hf,hD⟩ := pay (c.B i) hb (s := s)
    (by dsimp only [r,s]; rw [← roll_mul, Iso.symm_hom_comp, roll_id])
    (by dsimp only [r,s]; rw [← roll_mul, Iso.hom_symm_comp, roll_id]) f fd

  have hlow : (c.pool p).shift t (c.B i).form ≤ D := by
    rw [(c.pool p).shift_le_iff]
    apply c.le_pool p ht hle
    intro j
    obtain ⟨m',-,em'⟩ := hz' 0
    exact depth_master (Iso.symm_hom_comp e) her hcost em' hle hint _ (by simp)
  have eq := Form.eq_of_le_of_mass_le hlow (by
    have ev : (c.B i).fiber.vol = 1 := c.rank i
    rw [(c.pool p).mass_shift, Bundle.form_mass, hb, zero_add, ev, mul_one, pool_n, one_mul]
    exact hD)
  rw [eq]
  exact hf

end
end OAI.NumberTheory.BSD.C02.CoGraphs
