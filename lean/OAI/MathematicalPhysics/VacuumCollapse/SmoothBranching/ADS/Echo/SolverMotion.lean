module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Item
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI

/-!
# Budgets and motion

To do the accounting in computing defects (etc.) we conveniently often work
at price zero. For instance with sufficiently small metric perturbations
we have price zero for the entire finite jet in the defect formula. The
bounds are in families, including **all** palette conditions.

Here we set up the budgeting for the simpler operations including coframe
changes. The two main ingredients are unit-scale fields and algebra in a
near-background setting.

We apply this to motions about a solution: axial variation and variation
along an analytic arc. This connects pencil families to the detuned
variation and conservation identities (`DetuneTheory`). At one plan, see
`Plan.Metric.axial` and the results on `Plan.Pencil`. Also refinement
rules (`Metric.refine` etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Lab
open scoped Matrix

/-! ## Unit-price products

We repeat the algebraic results here with Face instead of Bulk (as in
`PhaseAPI`). The `r` variants budget the right factor at price zero and
accordingly keep the price of the left, and vice versa for `l`.
-/

namespace Family

variable [Request] [Design] [Block] [Loom] {X R : Type} [Reps X R] {F : Family X}
variable {p q : ℝ} [PhasePaletteTheory]

open Lean in
local macro "both " cmds:command+ " end_both" : command => do
  let rec rename : Name → Name
    | .str p s => .str (rename p) ((s.replace "Bulk" "Face").replace "TField" "WField")
    | n => n
  let face := cmds.map fun cmd => Id.run <| Syntax.replaceM (m := Id) (fun
    | .ident info raw n p => some (.ident info raw (rename n) p)
    | _ => none) cmd.raw
  return ⟨mkNullNode (cmds.map (·.raw) ++ face)⟩

both

namespace Bulk

section

variable {A : Type} [Ring A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {u v : X → TField A}

theorem one [PriceOne A] (hp : F.Valid) : F.Bulk 0 (fun _ _ _ => (1 : A)) :=
  const hp Price.one

variable [IsScalarTower K A A] [SMulCommClass K A A] [PriceMul A]

theorem lmul (h : F.Bulk 0 u) (j : F.Bulk p v) (hp : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x * v a θ x) := by
  simpa only [zero_add] using h.mul j hp

theorem rmul (h : F.Bulk p u) (j : F.Bulk 0 v) (hp : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x * v a θ x) := by
  simpa only [add_zero] using h.mul j hp

theorem pow_zero_price [PriceOne A] (h : F.Bulk 0 u) (hp : F.Valid) (n : ℕ) :
    F.Bulk 0 (fun a θ x => u a θ x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one hp
  | succ n ih => simp only [pow_succ]; exact ih.rmul h hp

end

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {u : X → TField K} {v : X → TField A}

theorem lsmul (h : F.Bulk 0 u) (j : F.Bulk p v) (hp : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x • v a θ x) := by
  simpa only [zero_add] using h.smul j hp

theorem rsmul (h : F.Bulk p u) (j : F.Bulk 0 v) (hp : F.Valid) :
    F.Bulk p (fun a θ x => u a θ x • v a θ x) := by
  simpa only [add_zero] using h.smul j hp

theorem via (h : F.Bulk p v) {j} (d : F.Bulk p (fun a θ x => j a θ x - v a θ x)) :
    F.Bulk p j := by
  simpa only [sub_add_cancel] using d.add h

end

theorem prod_zero_price {ι : Type*} {s : Finset ι} {u : ι → X → TField K}
    (hp : F.Valid) (h : ∀ i ∈ s, F.Bulk 0 (u i)) :
    F.Bulk 0 (fun a θ x => ∏ i ∈ s, u i a θ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact one hp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).rmul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) hp

theorem inv_one {u : X → TField K} (d : F.Bulk p (fun a θ x => u a θ x - 1))
    (hp : F.Valid) (h : 0 < p) : F.Bulk 0 (fun a θ x => (u a θ x)⁻¹) := by
  apply (one hp).via
  simpa only [add_sub_cancel] using (d.inv_one_add hp h).mono h.le

theorem sqrt_one {u : X → TField K} (d : F.Bulk p (fun a θ x => u a θ x - 1))
    (hp : F.Valid) (h : 0 < p) : F.Bulk 0 (fun a θ x => K.sqrt (u a θ x)) := by
  apply (one hp).via
  simpa only [add_sub_cancel] using (d.sqrt_one_add hp h).mono h.le

section

variable {m n : Type} [Finite m]

omit [PhasePaletteTheory] in
theorem transp [Finite n] {u : X → TField (Matrix m n K)}
    (h : F.Bulk p u) : F.Bulk p (fun a θ x => (u a θ x)ᵀ) :=
  matrix (fun i j => h.entry j i)

variable [Fintype n] [DecidableEq n] {u : X → TField (Matrix n n K)}

theorem det (h : F.Bulk 0 u) (hp : F.Valid) : F.Bulk 0 (fun a θ x => (u a θ x).det) := by
  simp only [Matrix.det_apply']
  exact sum (fun _ _ => (const hp (Price.intCast _)).rmul
    (prod_zero_price hp (fun _ _ => h.entry _ _)) hp)

theorem adj (h : F.Bulk 0 u) (hp : F.Valid) :
    F.Bulk 0 (fun a θ x => (u a θ x).adjugate) := by
  refine matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine det (matrix (fun k l => ?_)) hp
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  split_ifs
  · exact one hp
  · exact zero
  · exact h.entry k l

theorem inv_of_det (h : F.Bulk 0 u) (d : F.Bulk 0 (fun a θ x => (u a θ x).det⁻¹))
    (hp : F.Valid) : F.Bulk 0 (fun a θ x => (u a θ x)⁻¹) := by
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using d.lsmul (h.adj hp) hp

end

theorem cross {u v : X → TField (KV 3)} (h : F.Bulk p u) (j : F.Bulk q v)
    (hp : F.Valid) : F.Bulk (p+q) (fun a θ x => cross3 (u a θ x) (v a θ x)) := by
  refine pi fun i => ?_
  fin_cases i <;> exact ((h.apply _).mul (j.apply _) hp).sub ((h.apply _).mul (j.apply _) hp)

end Bulk
end_both

end Family

/-! ## Fixtures: width and price zero, independent of time and phase -/

section

variable [Zoom] {A T : Type} [Reps A T] [Arcs A] [Prices A]

structure Fixture (f : KV 4 → A) : Prop where
  station {x y} : space x = space y → f x = f y
  regular : RegularZ 0 f kTube
  price (x) : x ∈ kThick 0 kTube → Price 0 (f x)

namespace Fixture

variable {f : KV 4 → A}

theorem tube_price (h : Fixture f) (x) (hx : x ∈ kTube) : Price 0 (f x) :=
  h.price x (subset_kThick hx)

theorem D [KmanTheory] [ArcTheory] [AddCommGroup A] [Module K A] [Cart A]
    [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    (h : Fixture f) (i) : Fixture (kDderiv i f) where
  regular := h.regular.difZ_self (.const _)
  station {x y} e := by
    refine difZ_congr_line (Filter.Eventually.of_forall fun _ => h.station ?_)
    exact congrArg (· + space _) e
  price x hx := by
    obtain ⟨y,hy,hx⟩ := hx
    have hv : Price 0 (Pi.single i 1 : KV 4) := by
      intro j; rw [Pi.single_apply]; split_ifs
      · exact Price.one
      · exact Price.zero
    simpa only [kDderiv, add_zero, sub_zero] using
      (h.regular.hol y hy).price_difZ_disc (fun _ he => h.price _ ⟨_,hy,he⟩) hx hv

theorem spatial : Fixture space where
  regular := .pi (fun i => RegularZ.id'.apply i.succ)
  station h := h
  price x hx := by
    obtain ⟨y,hy,hx⟩ := hx
    exact (Trim.space_tube hy).via (fun i => (show High 0 (x-y) from hx).price i.succ)

variable [KmanTheory]

theorem back : Fixture kBg where
  regular := tightZ_kBg.regularZ le_rfl
  station e := by simp only [kBg, e]
  price x hx := (Trim.kBg_crate (spatial.price x hx)).price

theorem depth : Fixture kZ where
  regular := tightZ_kZ.regularZ le_rfl
  station e := by simp only [kZ, e]
  price x hx := (Trim.factor (spatial.price x hx)).price.sub Price.one

end Fixture
end

variable [Request] [Design] [Block] [Loom] {X R : Type} [Reps X R] {F : Family X}
variable {p q : ℝ} {σ : X → Speed}

theorem Fixture.bulk [PaletteTheory] {A T : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A T]
    [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {f} (h : Fixture (A := A) f) (hp : F.Valid) : F.Bulk 0 (fun _ _ => f) := by
  refine hp.unit_scale ⟨fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => h.station ?_⟩ h.regular h.tube_price
  exact (Collar.tail_put ..).trans (Collar.tail_put ..).symm

namespace Family

variable [PhasePaletteTheory]

/-! ## Coframes -/

namespace Bulk

omit [PhasePaletteTheory] in
theorem tx {u : X → TField K} {v : X → TField (KV 3)}
    (h : F.Bulk p u) (j : F.Bulk p v) :
    F.Bulk p (fun a θ x => ktx (u a θ x) (v a θ x)) := by
  refine pi fun i => ?_
  cases i using Fin.cases
  · exact h
  · simpa only [ktx, Fin.cons_succ] using j.apply _

theorem inv_near_one {n : Type} [Fintype n] [DecidableEq n]
    {u : X → TField (Matrix n n K)}
    (h : F.Bulk 0 u)
    (d : ∀ a ∈ F.dom, ∀ θ x, x ∈ kTube → Price p (u a θ x - 1)) (hp : F.Valid)
    (hpos : 0 < p) : F.Bulk 0 (fun a θ x => (u a θ x)⁻¹) := by
  refine h.inv_of_det (inv_one ?_ hp hpos) hp
  refine ((h.det hp).sub (one hp)).reprice ?_
  intro a ha θ x hx
  simpa only [Matrix.det_one] using
    (h.price a ha θ x hx).det_sub_unit Price.one (d a ha θ x hx)

end Bulk

variable [PaletteTheory]

namespace Item

theorem bulk_co (h : F.Item 0 σ) (hp : F.Valid) :
    F.Bulk 0 (fun a _ => co (σ a)) := by
  refine Bulk.matrix fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [co, Collar.tilt, Collar.block_zero, Collar.block_succ,
      Collar.put_zero, Collar.put_succ, Pi.neg_apply]
  · exact (Bulk.one hp).add (Bulk.of_item h.d0 hp)
  · exact Bulk.zero
  · rename_i i
    have e := (Bulk.of_item h.Ω hp).cross (Fixture.spatial.bulk hp) hp
    rw [add_zero] at e
    exact (e.apply i).neg
  · rename_i i j; exact Bulk.const hp ((Price.one (A := KMat 3 3)) i j)

theorem bulk_inv_co (h : F.Item p σ) (hp : F.Valid) (hpos : 0 < p) :
    F.Bulk 0 (fun a _ x => (co (σ a) x)⁻¹) :=
  ((h.mono hpos.le).bulk_co hp).inv_near_one
    (fun a ha _ _ hx => Trim.co_price (h.price a ha) (Trim.space_tube hx)) hp hpos

theorem bulk_bg [KmanTheory] (h : F.Item 0 σ) (hp : F.Valid) : F.Bulk 0 (bg σ) :=
  let c := h.bulk_co hp
  (c.transp.lmul (Fixture.back.bulk hp) hp).rmul c hp

end Item

variable {u : X → LabTen}

theorem Bulk.pull (h : F.Bulk q u) (hp : F.Valid) (hs : F.Item 0 σ) :
    F.Bulk q (fun a => pullT (σ a) (u a)) :=
  let c := hs.bulk_co hp
  (c.transp.lmul h hp).rmul c hp

theorem Bulk.push (h : F.Bulk q u) (hp : F.Valid) (hs : F.Item p σ) (hpos : 0 < p) :
    F.Bulk q (fun a => pushT (σ a) (u a)) :=
  let c := hs.bulk_inv_co hp hpos
  (c.transp.lmul h hp).rmul c hp

section

variable [LinearTheory]

theorem Variation.pull (h : F.Variation 0 q u) (hp : F.Valid) (hs : F.Item p σ) (hpos : 0 < p) :
    F.Variation σ q (fun a => pullT (σ a) (u a)) where
  ready a ha := (h.ready a ha).pull (Trim.speed_pos ((hs.price a ha).high hpos))
  bulk := h.bulk.pull hp (hs.mono hpos.le)

theorem Variation.push (h : F.Variation σ q u) (hp : F.Valid) (hs : F.Item p σ) (hpos : 0 < p) :
    F.Variation 0 q (fun a => pushT (σ a) (u a)) where
  ready a ha := (h.ready a ha).push
  bulk := h.bulk.push hp hs hpos

end

/-! ## Wall factors -/

omit [PhasePaletteTheory] in
theorem Valid.face_n (hp : F.Valid) : F.Face 0 (fun _ _ x => x.2.1) :=
  hp.face_unit_scale ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    RegularZ.id'.snd.ksph_val (fun x => KSph.price_iff.mp (KSph.price_zero x.2))

theorem Valid.face_proj (hp : F.Valid) : F.Face 0 (fun _ _ x => Collar.proj x.2.1) :=
  (Face.one hp).sub (.matrix (fun i j => (hp.face_n.apply i).rmul (hp.face_n.apply j) hp))

theorem Valid.face_tang (hp : F.Valid) : F.Face 0 (fun _ _ x => Collar.tang 0 x.2.1) := by
  have hn : F.Face 0 (fun _ _ x => Collar.nn x.2.1) :=
    .matrix (fun i j => (hp.face_n.apply i).rmul (hp.face_n.apply j) hp)
  simpa [Collar.tang, Collar.co] using hn.neg.add hp.face_proj

theorem Item.face_wCo (h : F.Item 0 σ) (hp : F.Valid) :
    F.Face 0 (fun a _ x => wCo (σ a) x.2) := by
  have n := hp.face_n
  have d := (Face.of_item h.d0 hp).rsmul n hp
  have s := (Face.of_item h.Ω hp).cross n hp
  rw [add_zero] at s
  exact (Face.one hp).add (.matrix (fun i j => ((d.sub s).apply i).rmul (n.apply j) hp))

theorem Item.face_inv_wCo (h : F.Item p σ) (hp : F.Valid) (hpos : 0 < p) :
    F.Face 0 (fun a _ x => (wCo (σ a) x.2)⁻¹) := by
  have h' := (h.mono hpos.le).face_wCo hp
  refine h'.inv_of_det (Face.inv_one ?_ hp hpos) hp
  refine ((h'.det hp).sub (Face.one hp)).reprice ?_
  intro a ha θ x
  simpa only [Matrix.det_one] using
    (h'.price a ha θ x).det_sub_unit Price.one (Trim.wCo_price (h.price a ha) x.2)

theorem Face.inert {u : X → WallTen} (h : F.Face q u) (hp : F.Valid)
    (hs : F.Item p σ) (hpos : 0 < p) :
    F.Face q (fun a => Lab.inert (σ a) (u a)) :=
  let c := hs.face_inv_wCo hp hpos
  (c.transp.lmul h hp).rmul c hp

omit [PaletteTheory] in
/-- Wall inverse and root density. The hypothesis is just a price bound on
the deviation (e.g., for a wall metric in either coframe). -/
theorem Face.volume {γ : X → WallTen} (h : F.Face 0 γ) (hp : F.Valid)
    (hpos : 0 < p)
    (d : ∀ a ∈ F.dom, ∀ θ x, Price p (γ a θ x - Collar.tang 0 x.2.1)) :
    F.Face 0 (fun a θ x => (γ a θ x)⁻¹) ∧
    F.Face 0 (fun a θ x => Cal.rt (γ a θ x).det) := by
  have e := (h.det hp).neg
  have f : F.Face p (fun a θ x => -(γ a θ x).det - 1) := by
    refine (e.sub (one hp)).reprice ?_
    intro a ha θ x
    have hf := (h.price a ha θ x).det_sub_unit
      (Trim.tang_crate _).price (d a ha θ x)
    simpa only [Trim.tang_det, neg_neg, neg_add, sub_eq_add_neg] using hf.neg
  constructor
  · exact h.inv_of_det (by simpa only [inv_neg, neg_neg] using (f.inv_one hp hpos).neg) hp
  · refine (f.sqrt_one hp hpos).congr hp ?_
    intro a ha θ x
    have hs := ExactPrice.one.low.pos_via one_pos ((f.price a ha θ x).high hpos)
    change _ = K.sqrt |(γ a θ x).det|
    rw [abs_of_neg (neg_pos.mp hs)]

/-! ## Bulk volume -/

variable [KmanTheory]

/-- Square-root scale for background determinant. -/
def mass (x : KV 4) : K := KSph.factor (space x) ^ 3

omit [PhasePaletteTheory] [PaletteTheory] [KmanTheory] [Loom] in
theorem mass_pos (x) : 0 < mass x := pow_pos (KSph.factor_pos _) _

omit [PhasePaletteTheory] [PaletteTheory] [KmanTheory] [Loom] in
theorem mass_sq (x) : (kBg x).det = -mass x ^ 2 := by
  rw [Trim.kBg_det, mass, pow_right_comm]

theorem Valid.bulk_mass (hp : F.Valid) : F.Bulk 0 (fun _ _ => mass) := by
  unfold mass
  simpa only [kZ, sub_add_cancel] using
    ((Fixture.depth.bulk hp).add (Bulk.one hp)).pow_zero_price hp 3

omit [KmanTheory] in
theorem Valid.bulk_mass_inv (hp : F.Valid) : F.Bulk 0 (fun _ _ x => (mass x)⁻¹) := by
  have s := Fixture.spatial.bulk hp
  have d : F.Bulk 0 (fun _ _ x => space x ⬝ᵥ space x) :=
    Bulk.sum (fun _ _ => (s.apply _).rmul (s.apply _) hp)
  have h2 : Price 0 ((2:K)⁻¹) := by
    exact Price.one.of_le (by norm_num) (by norm_num)
  simp only [mass, KSph.factor, ← inv_pow, inv_div]
  simp only [div_eq_mul_inv]
  exact (((Bulk.one hp).add d).rmul (Bulk.const hp h2) hp).pow_zero_price hp 3

/-- Inverse and root density. Compare determinant with the negative square
of `mass`. -/
theorem Bulk.volume (h : F.Bulk 0 u) (hp : F.Valid) (hpos : 0 < p)
    (d : ∀ a ∈ F.dom, ∀ θ x, x ∈ kTube → Price p (u a θ x - kBg x)) :
    F.Bulk 0 (fun a θ x => (u a θ x)⁻¹) ∧
    F.Bulk 0 (fun a θ x => Cal.rt (u a θ x).det) := by
  have b := (hp.bulk_mass_inv.pow_zero_price hp 2).neg
  let c := fun a θ x => (u a θ x).det * -((mass x)⁻¹ ^ 2)
  have e (x) : (kBg x).det * -((mass x)⁻¹ ^ 2) = 1 := by
    rw [mass_sq, neg_mul_neg, ← mul_pow, mul_inv_cancel₀ (mass_pos x).ne', one_pow]
  have hc (a θ x) : (u a θ x).det = -(mass x ^ 2) * c a θ x := by
    rw [← mass_sq]
    dsimp [c]
    rw [mul_left_comm, e, mul_one]
  have f : F.Bulk p (fun a θ x => c a θ x - 1) := by
    refine (((h.det hp).rmul b hp).sub (one hp)).reprice ?_
    intro a ha θ x hx
    rw [← e x, ← sub_mul]
    exact ((h.price a ha θ x hx).det_sub_unit (Fixture.back.tube_price x hx)
      (d a ha θ x hx)).mul_at_unit (b.price a ha θ x hx)
  constructor
  · refine h.inv_of_det ?_ hp
    refine (b.rmul (f.inv_one hp hpos) hp).congr hp ?_
    intro a _ θ x _
    conv_rhs => rw [hc, mul_inv, inv_neg, ← inv_pow]
  · refine (hp.bulk_mass.rmul (f.sqrt_one hp hpos) hp).congr hp ?_
    intro a ha θ x hx
    have hs : 0 < c a θ x :=
      ExactPrice.one.low.pos_via one_pos ((f.price_thick hp a ha θ x hx).high hpos)
    change _ = K.sqrt |(u a θ x).det|
    rw [hc, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg _) hs.le),
      K.sqrt_mul (sq_nonneg _), K.sqrt_sq (mass_pos x).le]

namespace Metric

theorem whole (h : F.Metric σ q u) (hp : F.Valid) (hs : F.Item 0 σ) :
    F.Bulk (min q 0) u :=
  ((hs.bulk_bg hp).mono (min_le_right ..)).via (h.bulk.mono (min_le_left ..))

theorem unit (h : F.Metric σ q u) (hp : F.Valid) (hs : F.Item 0 σ) (hq : 0 ≤ q) :
    F.Bulk 0 u := (h.whole hp hs).mono (le_min hq le_rfl)

theorem perturb (h : F.Metric σ q u) (hp : F.Valid) (hs : F.Item q σ) (hq : 0 ≤ q) :
    F.Bulk q (fun a θ x => u a θ x - kBg x) := by
  refine ((h.unit hp (hs.mono hq) hq).sub (Fixture.back.bulk hp)).reprice ?_
  exact fun a ha θ x hx => (h.bulk.price a ha θ x hx).sub_trans
    (Trim.bg_price (hs.price a ha) hq θ (Trim.space_tube hx))

theorem volume (h : F.Metric σ q u) (hp : F.Valid) (hs : F.Item q σ) (hq : 0 < q) :
    F.Bulk 0 (fun a θ x => (u a θ x)⁻¹) ∧
    F.Bulk 0 (fun a θ x => Cal.rt (u a θ x).det) :=
  (h.unit hp (hs.mono hq.le) hq.le).volume hp hq (h.perturb hp hs hq.le).price

end Metric

end Family

end

open ZoomCalc Wave Wave.Lab
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## Refinement -/

section

variable [Loom] [PaletteTheory]
variable {P Q : Plan} {k w : ℝ} {σ : Speed} {g : LabTen}

namespace Plan

theorem Metric.refine (h : P.Metric k σ w g)
    (hp : P.Valid k) (hq : Q.Valid k) (hr : Q.Refines P) :
    Q.Metric k σ w g where
  ready := ⟨h.ready.toFitG, fun θ x hx hc =>
    h.ready.radialCollar θ x hx (hc.mono hq.strip hr.strip)⟩
  bulk := h.bulk.refine hp hq hr
  price := h.price

theorem Variation.refine (h : P.Variation k σ w g)
    (hp : P.Valid k) (hq : Q.Valid k) (hr : Q.Refines P) :
    Q.Variation k σ w g where
  ready := ⟨h.ready.toFitH, fun θ x hx hc =>
    h.ready.radialCollar θ x hx (hc.mono hq.strip hr.strip)⟩
  bulk := h.bulk.refine hp hq hr
  price := h.price

theorem Source.refine (h : P.Source k w g)
    (hp : P.Valid k) (hq : Q.Valid k) (hr : Q.Refines P) :
    Q.Source k w g :=
  ⟨h.ready, h.bulk.refine hp hq hr, h.price⟩

theorem Signal.refine {p} (h : P.Signal k w p)
    (hp : P.Valid k) (hq : Q.Valid k) (hr : Q.Refines P) :
    Q.Signal k w p :=
  ⟨h.signal, h.face.refine hp hq hr, h.price⟩

end Plan
end

/-! ## Uniform radial collar -/

/-- A fixed radius for working in the collar. -/
def lipRadius (k : ℝ) : K := 1 - mon (k + 2)

theorem lipRadius_range {k} (hk : 0 ≤ k) : lipRadius k ∈ Set.Ioo (0:K) 1 :=
  ⟨sub_pos.mpr ((mon_strictAnti (by linarith only [hk] : 0 < k + 2)).trans_eq mon_zero),
   sub_lt_self _ (mon_pos _)⟩

theorem lip_shell_tube {k} : shell (lipRadius k) 1 ⊆ kTube :=
  Trim.shell_full ▸
    (show shell (lipRadius k) 1 ⊆ shell 0 1 from fun _ hx => ⟨krad_nonneg _,hx.2⟩)

theorem Strip.OK.lip_collar {s : Strip} {k} (h : s.OK k) {x}
    (hx : x ∈ shell (lipRadius k) 1) : s.Collar x := by
  let r := krad (space x)
  have hv : Price 0 ((1+r) / (1+r^2)) := by
    apply (Price.ofNat 2).of_le
    · exact div_nonneg (add_nonneg zero_le_one (krad_nonneg _)) (by positivity)
    · rw [div_le_iff₀ (by positivity : 0 < 1+r^2)]
      linarith only [show r ≤ 1 from hx.2, sq_nonneg r]
  have hm : Price (k+2) (1-r) :=
    (Price.mon _).of_le (sub_nonneg.mpr hx.2) (sub_le_comm.mp hx.1)
  apply h.collar_of_high
  have he : kZ x = (1-r) * ((1+r) / (1+r^2)) := by
    rw [kZ, KSph.factor, ← krad_sq, ← mul_div_assoc]
    rw [div_sub_one (ne_of_gt (by positivity : 0 < 1+r^2))]
    congr 1
    dsimp [r]; ring
  rw [he]; exact (hm.mul hv).high (by linarith only)

variable [Loom] {s : Strip} {P : Plan} {k w : ℝ} {σ : Speed}

theorem ReadyG.lip_radial {g} (h : ReadyG s σ g) (hs : s.OK k) :
    Lab.radial g (lipRadius k) :=
  fun θ x hx => h.radialCollar θ x (lip_shell_tube hx) (hs.lip_collar hx)

theorem ReadyH.lip_radial {g} (h : ReadyH s σ g) (hs : s.OK k) :
    radialVar g (lipRadius k) :=
  fun θ x hx => h.radialCollar θ x (lip_shell_tube hx) (hs.lip_collar hx)

/-! ## Axial variation -/

section

variable [PhasePaletteTheory] [PaletteTheory] [KmanTheory]

namespace Family

variable {X R : Type} [Reps X R] {F : Family X} {g : X → LabTen}

omit [KmanTheory] in
/-- Axial derivative loss (a single spacetime derivative). -/
theorem Bulk.axial {p : ℝ} (h : F.Bulk 0 g) (hp : F.Valid)
    {b : X → KV 3} (hb : F.Item p b) :
    F.Bulk (p - 2*F.k) (fun a => Lab.axial (b a) (g a)) := by
  have v : F.Bulk p (fun a _ x => ktx 0 (cross3 (b a) (space x))) := by
    apply tx zero
    simpa only [add_zero] using (of_item hb hp).cross (Fixture.spatial.bulk hp) hp
  refine matrix fun i j => ?_
  simp only [Lab.axial, Ext.EE.Spot.lieCov, Ext.EE.lieCov, Matrix.of_apply]
  refine sum fun l _ => ?_
  exact (((v.apply l).mul ((h.entry i j).kDderiv hp l) hp).mono (by linarith only)).add
    (((v.apply l).kDderiv hp i).rmul (h.entry l j) hp) |>.add
      (((v.apply l).kDderiv hp j).rmul (h.entry i l) hp)

end Family

namespace Plan

variable {g : LabTen}

private theorem Metric.singleWhole (hg : P.Metric k σ w g) (hr : P.Run k σ) :
    (Family.singleton P k).Bulk (min w 0) (fun _ => g) :=
  hg.single.whole hr.single.valid (.const hr.high.price)

theorem Metric.whole (hg : P.Metric k σ w g) (hr : P.Run k σ) : P.Bulk k g :=
  (hg.singleWhole hr).bulk () (Set.mem_univ _)

theorem Metric.whole_price (hg : P.Metric k σ w g) (hr : P.Run k σ) :
    PriceT (min w 0) g :=
  (hg.singleWhole hr).price () (Set.mem_univ _)

/-- Infinitesimal rotation commuting with detuning: tangent to solutions. -/
theorem Metric.axial [DetuneTheory] (hg : P.Metric k σ w g) (hr : P.Run k σ)
    (hw : 0 ≤ w) (hv : Vac σ g) {p} {b : KV 3} (hb : Price p b) (hc : cross3 b σ.Ω = 0) :
    P.Variation k σ (p - toll k) (Lab.axial b g) ∧ Jacobi σ g (Lab.axial b g) ∧
    dmom σ g (Lab.axial b g) = wAxle b (mom σ g) := by
  have v0 : ∀ θ x, x ∈ shell 0 1 → res σ.ν g θ x = 0 :=
    fun θ x hx => hv.res θ x (Trim.shell_full ▸ hx)
  obtain ⟨fit,hc',e,m,rad⟩ := DetuneTheory.axial hg.ready.toFitG hv.clean v0 hc
  refine ⟨?_, ⟨hc',fun θ x hx => e θ x (Trim.shell_full.symm ▸ hx)⟩,m⟩
  have hf := ((hg.singleWhole hr).mono (le_min hw le_rfl)).axial hr.single.valid (.const hb)
  obtain ⟨h1,h2⟩ := Family.bulk_singleton.mp hf
  change PriceT (p - 2*k) (Lab.axial b g) at h2
  refine ⟨⟨fit, ?_⟩, h1, h2.mono ?_⟩
  · intro θ x hx hc
    have hrx : krad (ksp x) ∈ Set.Icc (0:K) 1 :=
      show x ∈ shell 0 1 from Trim.shell_full.symm ▸ hx
    rw [← ktx_ksp x]
    refine rad θ _ _ hrx (fun y hy => hg.ready.radialCollar _ _ ?_ ?_) _ rfl
    · rw [← Trim.shell_full]
      change krad (ksp _) ∈ Set.Icc (0:K) 1
      rwa [ksp_ktx,hy]
    · have hz : kZ (ktx (x 0) y) = kZ x := by
        change KSph.factor (ksp _) - 1 = KSph.factor (ksp x) - 1
        rw [ksp_ktx, KSph.factor, KSph.factor, ← krad_sq, ← krad_sq, hy]
      rw [Strip.Collar,hz]
      exact hc
  · unfold toll; linarith only [echo_cost hr.valid.lower]

end Plan
end

/-! ## Analytic variations -/

namespace Plan

/-- An analytic pencil at one plan, with the echo hypotheses. -/
structure Pencil (P : Plan) (k : ℝ) (σ : Speed) (w : ℝ) (g : K → LabTen) : Prop where
  metric {t} : t ∈ delta → P.Metric k σ w (g t)
  clean {t} : t ∈ delta → Clean σ.ν (g t)
  arc (θ x) (hx : x ∈ kTube) : Arc (fun t => g t θ x)

namespace Pencil

variable {g : K → LabTen}

theorem price [ArcTheory] (h : P.Pencil k σ w g) : PriceT w (tangent g) := by
  intro θ x hx
  let j := bgT σ θ x
  have a := h.arc θ x hx
  have b := (a.sub (.const j)).price_coeffZ
    (fun _ ht => (h.metric ht).price θ x hx) 1
  rw [coeffZ_one, ((a.hasDifZ zero_mem_delta 1).sub (.const j)).difZ, sub_zero] at b
  exact b

variable [PaletteTheory] [PhasePaletteTheory] [KmanTheory]

theorem lab (h : P.Pencil k σ w g) (hr : P.Run k σ) : Lab.Pencil σ 0 (lipRadius k) g where
  collar := lipRadius_range (echo_cost hr.valid.lower).le
  fit ht := (h.metric ht).ready.toFitG
  radial ht := (h.metric ht).ready.lip_radial hr.valid.strip
  clean := h.clean
  width := ⟨2*k, fun _ ht => Trim.shell_full.symm ▸ ((h.metric ht).whole hr).regularZ⟩
  price := ⟨min w 0, fun _ ht θ x hx => (h.metric ht).whole_price hr θ x
    (Trim.shell_full ▸ hx)⟩
  arc θ x hx := h.arc θ x (Trim.shell_full ▸ hx)

variable [DetuneTheory]

theorem track (h : P.Pencil k σ w g) (hr : P.Run k σ) :
    PencilLaws σ 0 (lipRadius k) g :=
  DetuneTheory.track (h.lab hr)

theorem jacobi (h : P.Pencil k σ w g) (hr : P.Run k σ)
    (hv : ∀ t ∈ delta, Vac σ (g t)) : Jacobi σ (g 0) (tangent g) where
  clean := (h.track hr).clean
  linRes θ x hx := by
    have H := (h.track hr).res θ x (Trim.shell_full.symm ▸ hx)
    exact (H.congr (g := fun _ => 0)
      (Filter.mem_of_superset (mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta))
        (fun t ht => (hv t ht).res θ x hx))).difZ.symm.trans (HasDifZ.const 0).difZ

theorem variation [ArcTheory] (h : P.Pencil k σ w g) (hr : P.Run k σ) :
    P.Variation k σ w (tangent g) where
  price := h.price
  bulk := by
    unfold tangent
    simpa only [coeffZ_one] using Bulk.coeffZ hr.valid
      (fun _ ht => (h.metric ht).whole hr) h.arc 1
  ready := by
    refine ⟨(h.track hr).fit, fun θ x hx hc => ?_⟩
    let v := algebraMap K K ∘ Collar.put 0 (Collar.tail x)
    let L : KMat 4 4 →ₗ[K] KV 4 :=
      { toFun := (· *ᵥ v), map_add' := fun _ _ => Matrix.add_mulVec ..,
        map_smul' := fun _ _ => Matrix.smul_mulVec .. }
    have H := (((h.arc θ x hx).hasDifZ zero_mem_delta 1).sub (.const (FG.base K x))).linear L
    rw [sub_zero] at H
    exact (H.congr (g := fun _ => 0)
      (Filter.mem_of_superset (mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta))
        (fun _ ht => (h.metric ht).ready.radialCollar θ x hx hc))).difZ.symm.trans
      (HasDifZ.const 0).difZ

end Pencil
end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
