module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Readback
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.FlowPool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Gate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Dues
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Hub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Label
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
# Mark the vanishing Euler factors

Use the trigger criterion for the Tate dual of the shifted EC action.
Local invariants and Euler divisibility via the patch's inertia projectors.
Actual strict cocycles give marked-screen solutions; the ledger pays
enough to ensure this space of solutions has minimum dimension. In
`Ledger.sluice`, independence of the two carried columns forces the space
of strict rational cocycles satisfying the local conditions to have dimension two.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Nat (Primes)

namespace BSD.P6.Patch

open Common Polynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q : Primes}
  {A : Type} [CommRing A]

/-! ## More on labels -/

private theorem held_inv {τ : RepMat Γ ι A} {v : ι → A} (h : Held τ q v) :
    Held τ q (act (τ ((ratPlace q).arithFrob)⁻¹) v) := by
  intro g hg
  let u := (ratPlace q).arithFrob
  have he : u * g * u⁻¹ ∈ (ratPlace q).inertia :=
    (Subgroup.mem_normalizer_iff.mp (ratPlace q).arithFrob_mem_normalizer g).mp hg
  rw [← mul_act, ← map_mul, show g * u⁻¹ = u⁻¹ * (u * g * u⁻¹) by group,
    map_mul, mul_act, h _ he]

private theorem factor (F L : Matrix ι ι A) (h : L * F * L = F * L) :
    (1 - F * L).det ∣ (1 - F).det := by
  have he : (1 - L) * (F * L) = 0 :=
    by rw [sub_mul, one_mul, ← mul_assoc L, h, sub_self]
  have eq : 1 - F = (1 - F * (1 - L)) * (1 - F * L) := by
    rw [mul_sub, sub_mul (1 : Matrix ι ι A) _ (F * L),
      mul_assoc, he, mul_zero, sub_zero, one_mul, mul_one, mul_sub, mul_one]
    abel
  rw [eq, Matrix.det_mul]; exact dvd_mul_left ..

variable {σ : RepMat Γ ι ℤ_[p]} {P : Polynomial ℤ_[p]}

theorem Label.dvd (h : Label σ q P)
    (i : ℤ_[p] →+* A) (hp : IsUnit (p.val : A)) (x : A) :
    P.eval₂ i x ∣ (1 - x • pushM i σ ((ratPlace q).arithFrob)⁻¹).det := by
  obtain ⟨f, rfl⟩ := extend_Qp i hp
  obtain ⟨L, hL, hv, he⟩ := h
  let F := pushM (algebraMap ℤ_[p] ℚ_[p]) σ ((ratPlace q).arithFrob)⁻¹
  have eq : L * F * L = F * L := by
    apply Matrix.mulVec_injective
    funext v
    simp only [← act_eq, mul_act]
    exact hL _ (held_inv (hv _))
  rw [← eval₂_map, he, eval₂_charpolyRev, Matrix.map_mul, ← smul_mul_assoc]
  apply factor
  rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    ← Matrix.map_mul, ← Matrix.map_mul, eq, Matrix.map_mul]

theorem Label.fixed (h : Label σ q P) (x : ℚ_[p])
    (hz : P.eval₂ (algebraMap ℤ_[p] ℚ_[p]) x = 0) :
    let τ := pushM (algebraMap ℤ_[p] ℚ_[p]) σ
    ∃ v : ι → ℚ_[p], v ≠ 0 ∧ Held τ q v ∧ act (x • τ ((ratPlace q).arithFrob)⁻¹) v = v := by
  intro τ
  obtain ⟨L, hL, hv, he⟩ := h
  let F := τ ((ratPlace q).arithFrob)⁻¹
  have ed : (1 - x • (F * L)).det = 0 := by
    apply (eval₂_charpolyRev (F * L) (.id _) x).symm.trans
    rwa [← he, eval₂_map]
  obtain ⟨v, hn, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ed
  rw [← act_eq, sub_act, one_act, sub_eq_zero, smul_act, mul_act] at eq
  have hi : Held τ q v := by
    intro g hg
    rw [eq, act_smul, held_inv (hv v) g hg]
  refine ⟨v, hn, hi, ?_⟩
  rw [hL v hi] at eq
  rw [smul_act]
  exact eq.symm

end BSD.P6.Patch

namespace BSD.Common.EC

open P6 Patch Brand
open scoped PowerSeries.WithPiTopology

variable (E : EC ℚ) (p : Primes) (n : ℕ)

private abbrev stern := twin p (blurM (E.gear p (wind (p := p) n)))

private theorem stern_apply {A : Type} [CommRing A] (f : Λ p →+* A) (g : G) :
    pushM f (stern E p n) g =
      f (wind (p := p) n (blur g)⁻¹) •
      pushM (f.comp (algebraMap _ _)) (arithDual (E.cof.act p)) (blur g) := by
  rw [stern, pushM_apply, twin_apply]
  change (_ • (E.gear p (wind (p := p) n) (blur g⁻¹)).transpose).map f = _
  rw [map_inv, gear_apply, arithDual, pushM_apply, starM_apply]
  ext i j
  simp
  exact mul_left_comm ..

private theorem cash_comp : (cash p n).comp (algebraMap ℤ_[p] _) = algebraMap _ _ :=
  RingHom.ext (cash_base p n)

private theorem det_arithDual (g : Γ) :
    (arithDual (E.cof.act p) g).det = (κ p) g := by
  rw [arithDual, starM_apply, Matrix.det_smul, show Fintype.card E.cof.ι = 2
    from E.card_shape, Matrix.det_transpose, det_cof_act]
  change _ * (κ p) g⁻¹ = _
  rw [sq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem det_stern (g : G) :
    (pushM (cash p n) (stern E p n) g).det =
      (((cyc ℚ p (blur g)).val : ℚ_[p])⁻¹ ^ n) ^ 2 * ((cyc ℚ p (blur g)).val : ℚ_[p]) := by
  have hi (u : ℤ_[p]ˣ) : ((u⁻¹).val : ℚ_[p]) = (u.val : ℚ_[p])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← PadicInt.coe_mul, u.inv_mul, PadicInt.coe_one]
  rw [stern_apply, cash_wind, cash_comp, map_inv, hi, Matrix.det_smul, card_shape]
  congr 1
  exact ((algebraMap ℤ_[p] ℚ_[p]).map_det _).symm.trans
    (congrArg _ (det_arithDual ..))

variable {q : Primes}

private theorem trigger_stern (hn : 0 < n) (hq : q ≠ p)
    (hz : cash p n (E.token p (wind n) q) = 0) :
    Trigger p (pushM (cash p n) (stern E p n)) (tape q) := by
  rw [token, Polynomial.hom_eval₂, cash_comp] at hz
  obtain ⟨v, hv, hi, hf⟩ := (E.patch_bright hq).dual.fixed _ hz
  apply trigger_fixed E.card_shape hv hq
  · intro t ht
    have hc := cyc_inertia (ratPlace q) hq ht.blur
    refine ⟨?_, ?_⟩
    · rw [stern_apply, cash_comp, cash_wind, map_inv, hc, inv_one, Units.val_one,
        PadicInt.coe_one, one_pow, one_smul]
      exact hi _ ht.blur
    · rw [det_stern, hc]
      simp
  · rw [stern_apply, cash_comp, map_inv blur, inv_inv, frob_tape, blur_still]
    exact hf
  · rw [det_stern, frob_tape, blur_still,
      show (cyc ℚ p (ratPlace q).arithFrob).val = q.val from cyc_arithFrob _ hq,
      PadicInt.coe_natCast]
    intro he
    have he := mul_right_cancel₀ (Nat.cast_ne_zero.mpr q.prop.ne_zero) (he.trans (one_mul _).symm)
    rw [← pow_mul, inv_pow, inv_eq_one] at he
    exact ne_of_gt (one_lt_pow₀ q.prop.one_lt (show n * 2 ≠ 0 by omega)) (by exact_mod_cast he)

private theorem cost_stern (hq : q ≠ p)
    {A : Type} [CommRing A] (f : Λ p →+* A) (hp : IsUnit (p.val : A)) :
    f (E.token p (wind n) q) ∣ f (1 - stern E p n (frob (tape q))⁻¹).det := by
  rw [RingHom.map_det, map_sub, map_one]
  change _ ∣ (1 - pushM f (stern E p n) (frob (tape q))⁻¹).det
  rw [stern_apply, map_inv blur, inv_inv, frob_tape, blur_still, token, Polynomial.hom_eval₂]
  exact (E.patch_bright hq).dual.dvd _ hp _

/-! ## Package marking with fullness -/

variable {E p n} {S T : Finset Primes} {y : E.cofShape → ℤ}
  {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}
  {D : Screen (Λ p) (Γ × E.cofShape)} {h : Λ p}

/-- Exchange sets in a minor detecting independence: the ledger accounts
for the S minor, hence its volume already contains the fare locally. -/
private theorem rebate (f : E.Ledger S n y D b z h)
    (hi : LinearIndependent ℚ_[p] (E.carried T n y z)) :
    ∃ r, cash p n r ≠ 0 ∧ r * E.fare p (wind n) S ∈ D.fog.volume := by
  let c : (Γ × E.cofShape → ℚ_[p]) →ₗ[ℚ_[p]] (Γ → E.cofShape → ℚ_[p]) :=
    ⟨⟨Function.curry, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ := (linearIndependent_iff_wedge (fun i =>
    cash p n ∘ E.columns T n y z i)).mp (.of_comp c hi)
  rw [wedge_map] at hu
  refine ⟨_, hu, ?_⟩
  have eq : wedge (E.columns T n y z) u * E.fare p (wind n) S =
      wedge (E.columns S n y z) u * E.fare p (wind n) T := by
    simp [wedge_fin_two, columns, Function.uncurry]
    ring
  rw [eq, f.credit]
  exact D.volume.mul_mem_right _ (D.volume.mul_mem_left _ (D.psi_mem _))

private theorem low_marks (f : E.Ledger S n y D b z h) (hn : 0 < n)
    (hi : LinearIndependent ℚ_[p] (E.carried T n y z)) :
    ∃ B X, Qualified p (grid S) B ∧
      Marked (grid S) (blurM (E.gear p (wind n))) B X ∧
      (X.map (cash p n)).dim = Fintype.card E.cofShape := by
  classical
  have hp := f.kato.eligible.mem
  have ready := f.kato.eligible.ready_wind n
  let P q := cash p n (E.token p (wind n) q) = 0
  let L := (S.erase p).filter P
  have hb : Qualified p (grid S) (grid L) :=
    ⟨Finset.image_subset_image ((Finset.filter_subset ..).trans (Finset.erase_subset ..)),
      by simp [L]⟩
  have tour := ready.tour hp
  obtain ⟨X, hx⟩ := tour.exists_marked hb
  obtain ⟨_, hr, hpay⟩ := rebate f hi
  refine ⟨_, X, hb, hx, hx.low tour hb (f.model.flat ready hp) (E.fare_ne _ _) hr hpay ?_ ?_⟩
  · intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_grid.mp ht
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    exact trigger_stern E p n hn (Finset.mem_erase.mp hq).1 he
  · intro A _ g hg
    have hp' := hg p.val (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr p.prop.ne_zero)
    rw [map_natCast] at hp'
    rw [fare_def, map_prod, grid, Finset.prod_image tape_injective.injOn]
    dsimp only [L]
    rw [Finset.prod_filter]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => ?_)
    split
    · exact cost_stern E p n (Finset.mem_erase.mp hq).1 g hp'
    · rename_i he
      exact (hg _ he).dvd

/-! ## From marked to ordinary -/

private theorem thin_cash {x : Γ → ℚ_[p]} (hx : Continuous x) (n : ℕ) :
    letI := Module.compHom ℚ_[p] (cash p n)
    Thin (Λ p) (x ∘ blur) := by
  let := Module.compHom ℚ_[p] (cash p n)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hx.continuousOn
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[p] C
  have hp : 0 < ‖a‖ := (norm_nonneg _).trans_lt ((hC 1 trivial).trans_lt ha)
  let y (g : Γ) : ℤ_[p] := ⟨x g / a, by
    rw [norm_div, div_le_one hp]; exact (hC g trivial).trans ha.le⟩
  let f : ℤ_[p] →ₛₗ[algebraMap ℤ_[p] (Λ p)] ℚ_[p] :=
    { toFun := fun t => t * a
      map_add' := by simp [add_mul]
      map_smul' := fun r t => by
        change ((↑(r*t)) : ℚ_[p]) * a = cash p n _ * _
        rw [cash_base, PadicInt.coe_mul, mul_assoc] }
  have hy : Continuous y := (hx.div_const a).subtype_mk _
  have he : x ∘ blur = f ∘ (y ∘ blur) :=
    funext fun g => (div_mul_cancel₀ (x (blur g)) (norm_pos_iff.mp hp)).symm
  rw [he]
  exact (Thin.blur hy).mapₛₗ f

variable {x : Γ → E.cofShape → ℚ_[p]}

private theorem sponge_witness (hx : x ∈ (E.cof.shift n).pool p) (hq : q ≠ p) :
    letI := Module.compHom ℚ_[p] (cash p n)
    ∃ v, ∀ g ∈ (ratPlace q).decomp,
      x g = post (E.gear p (wind (p := p) n)) v g := by
  let := Module.compHom ℚ_[p] (cash p n)
  obtain ⟨u, hu, he⟩ := ((E.cof.shift n).mem_dwells p x).mp hx.2 q
  have hz : CRep.H1.mk u = 0 := by
    change CRep.H1.mk u ∈ (E.cof.shift n).sheet p q at hu
    rwa [(E.cof.shift n).sheet_of_ne hq] at hu
  obtain ⟨v, rfl⟩ := (CRep.H1.mk_eq_zero_iff u).mp hz
  refine ⟨v, ?_⟩
  rintro _ ⟨g, rfl⟩
  change _ = post (pushM (cash p n) (E.gear p (wind n))) v _
  rw [cash_gear]
  exact (congrFun he g).symm

private theorem primal_cash (hs : E.Eligible p S)
    (hx : x ∈ (E.cof.shift n).pool p) :
    letI := Module.compHom ℚ_[p] (cash p n)
    Primal (grid S) (blurM (E.gear p (wind (p := p) n))) (x ∘ blur) := by
  let := Module.compHom ℚ_[p] (cash p n)
  have cont : Continuous x := hx.1.1.1
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro g k
    rw [Function.comp_apply, map_mul]
    change _ = x _ + act (pushM (cash p n) (E.gear p (wind n)) (blur g)) (x _)
    rw [cash_gear]
    exact hx.1.1.2 _ _
  · exact fun i => thin_cash ((continuous_apply i).comp cont) n
  · apply Quiet.blur
    intro q hq g hg
    obtain ⟨v, hv⟩ := sponge_witness hx (hs.outside hq)
    rw [hv g ((ratPlace q).inertia_le_decomp hg), post,
      (hs.ready_wind n).quiet q hq g hg, one_act, sub_self]
  · rw [Function.comp_apply, blur_mirror]
    exact hx.1.2

private theorem marked_le {B : Finset Tape}
    {X : Screen (Λ p) (Marks B E.cofShape)} (hs : E.Eligible p S)
    (hb : Qualified p (grid S) B)
    (d : Marked (grid S) (blurM (E.gear p (wind n))) B X) :
    Module.finrank ℚ_[p] ((E.cof.shift n).pool p) ≤ (X.map (cash p n)).dim := by
  let := Module.compHom ℚ_[p] (cash p n)
  let read : ((X.map (cash p n)).space ℚ_[p]) →ₗ[ℚ_[p]] (Γ → E.cofShape → ℚ_[p]) :=
    ⟨⟨fun u => path u.val ∘ still, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (Submodule.finrank_mono ?_).trans read.finrank_range_le
  intro x hx
  have hv (t : B) : ∃ v, Spur (blurM (E.gear p (wind (p := p) n))) (x ∘ blur) t v := by
    obtain ⟨q, _, e⟩ := mem_grid.mp (hb.sub t.2)
    have hn : q ≠ p := by rintro rfl; exact hb.notMem (e.symm ▸ t.2)
    obtain ⟨v, hv⟩ := sponge_witness hx hn
    rw [← e]
    exact ⟨v, fun g hg => hv _ hg.blur⟩
  choose v hv using hv
  exact ⟨⟨marks (x ∘ blur) v, (d.accepts _).mpr ⟨primal_cash hs hx, hv⟩⟩,
    funext fun g => congrArg x (blur_still g)⟩

public theorem sluice_impl (f : E.Ledger S n y D b z h) (hn : 0 < n)
    (hi : LinearIndependent ℚ_[p] (E.carried T n y z)) :
    (E.cof.shift n).Frost p := by
  obtain ⟨_, _, hb, d, dim⟩ := low_marks f hn hi
  exact ((SampleSeed.ell E).ready_iff_rank n hn p).mpr (le_antisymm
    ((marked_le f.kato.eligible hb d).trans_eq dim) ((SampleSeed.ell E).rank_le n hn p))

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
