module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HighLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Minted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Store

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.DLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Precious.PreciousCord

/-!
# Precious classes and the actual Store

The logarithmic representative (*shape*) of a precious class is
unique and compatible with pullbacks and products. Conversely the
shape determines the class. So we can interpret operations on
precious classes by literal operations on forms.
This gives both

* a Store, for the Eisenstein-symbol construction;
* transfer of minting from forms to classes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Sing Edge
open scoped Common.Analytic

structure Shape (X : QP ℚ) (n : ℕ) (x : X.B here ℚ) (α : (X.scene here).Form) : Prop where
  precious : Precious X n x
  holds : (X.scene here).Holds α
  high : X.HighLog here n holds.form
  period : (X.scene here).period α = bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x

namespace Shape

variable {X Y : QP ℚ} {n m : ℕ}
    {x y : X.B here ℚ} {α β : (X.scene here).Form}

lemma per (hx : Shape X n x α) :
    (X.scene here).per ((X.scene here).dR.cl hx.holds.form hx.high.cycle) =
      bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x :=
  ((X.scene here).period_cl hx.holds).symm.trans hx.period

lemma deg (hx : Shape X n x α) :
    (X.scene here).Deg n α :=
  (X.scene here).dR_deg.mp hx.high.deg

lemma left (hx : Shape X n x α) (hy : Shape X n y α) : x = y := by
  apply ExtQ.emb_injective ℂ
  apply inflate_injective _ ℂ
  rw [inflate_emb, inflate_emb, ← hx.period, ← hy.period]

lemma right (hx : Shape X n x α) (hy : Shape X n x β) : α = β :=
  congrArg Subtype.val (hx.high.unique hy.high (hx.per.trans hy.per.symm))

lemma zero (X : QP ℚ) (n : ℕ) : Shape X n 0 0 :=
  ⟨.zero .., Stage.holds_zero _, QP.HighLog.zero .., by simp⟩

lemma add (hx : Shape X n x α) (hy : Shape X n y β) :
    Shape X n (x+y) (α+β) :=
  ⟨hx.precious.add hy.precious, hx.holds.add hy.holds, hx.high.add hy.high,
    by rw [map_add, map_add, hx.period, hy.period]⟩

lemma smul (hx : Shape X n x α) (q : ℚ) :
    Shape X n (q • x) (q • α) := by
  rw [← Rat.cast_smul_eq_qsmul ℂ q α]
  refine ⟨hx.precious.smul q, hx.holds.smul _, hx.high.smul _, ?_⟩
  rw [map_smul, hx.period, Rat.cast_smul_eq_qsmul, map_rat_smul]

lemma sign (hx : Shape X n x α) (s : ℤˣ) : Shape X n (s • x) (s • α) := by
  change Shape _ _ ((s : ℤ) • x) ((s : ℤ) • α)
  simpa only [Int.cast_smul_eq_zsmul] using hx.smul ((s : ℤ) : ℚ)

lemma one (X : QP ℚ) : Shape X 0 (bOne _ ℚ) 1 :=
  ⟨.one _, Stage.holds_one _, QP.HighLog.one .., by rw [Stage.period_one, bCoeff_bOne]; rfl⟩

lemma cup (hx : Shape X m x α) (hy : Shape X n y β) :
    Shape X (m+n) (bCup _ ℚ x y) (α*β) :=
  ⟨hx.precious.cup hy.precious, hx.holds.mul hy.holds,
    by rw [Nat.cast_add]; exact hx.high.mul hy.high,
    by rw [Stage.period_mul _ hx.holds hy.holds, bCoeff_bCup, hx.period, hy.period]; rfl⟩

lemma pull (hx : Shape X n x α) (f : Y ⟶ X) :
    Shape Y n (f.B here ℚ x) (aPull f α) := by
  have hf := (f.hol_pt here).smooth
  refine ⟨hx.precious.pull f, hx.holds.pull hf, hx.high.pull f, ?_⟩
  rw [aPull, Stage.period_pull _ _ hx.holds hf, hx.period]
  exact bPull_bCoeff (f.pt here).hom.continuous _ x

lemma sum {ι : Type*} {s : Finset ι} {x : ι → X.B here ℚ} {α : ι → (X.scene here).Form}
    (h : ∀ i ∈ s, Shape X n (x i) (α i)) :
    Shape X n (∑ i ∈ s, x i) (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero X n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

lemma tilt {G : Type} [Group G] [Fintype G] (hx : Shape X n x α)
    (χ : G →* ℤˣ) (p : G → (X ⟶ X)) :
    Shape X n (tiltB χ p x) (tilt χ (fun g ↦ aPull (p g) α)) :=
  sum fun g _ ↦ (hx.pull (p g)).smul (tiltCoeff χ g)

lemma exists_shape (hx : Precious X n x) : ∃ α, Shape X n x α := by
  have hF : bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x ∈ (X.MH here).F n := by
    rw [← inflate_emb]
    exact (X.mem_realize_F _ _ _).mp hx.mem_F
  obtain ⟨a,hn,e⟩ := QP.HighLog.lift hF ((bCoeff _ _).deg₀ hx.deg)
  exact ⟨a.val,hx,Stage.holds_val _ hn.cycle,hn,(Stage.period_val _ hn.cycle).trans e⟩

lemma unit (X : QP ℚ) (u) :
    Shape X 1 (unitBetti X u) (dlog X u) := by
  let f := gmUnit X u
  have h := f.smoothUnit here
  let c : ℂ := 2*Real.pi*Complex.I
  change Shape X 1 _ (c⁻¹ • h.omega.val)
  have hh : X.HighLog here 1 h.omega := ⟨h.deg,h.cycle,f.omega_directF here⟩
  refine ⟨precious_unit _, (Stage.holds_val _ h.cycle).smul _, hh.smul _, ?_⟩
  rw [map_smul, Stage.period_val _ h.cycle]
  have hc : c ≠ 0 := by simp [c,Real.pi_ne_zero]
  change c⁻¹ • (X.scene here).per h.cl =
    bCoeff _ _ (bPull (f.hom.continuous_app here) _ _)
  rw [f.dLog_per, inv_smul_smul₀ hc, ← bPull_bCoeff, (QP.gmMark here).bCoeff_winding]

lemma unitCup (X : QP ℚ) {k : ℕ} (u : Fin k → (X.space ⟶ (Common.GS.Gm ℚ).space)) :
    Shape X k (unitCup X u) (List.ofFn (fun j ↦ dlog X (u j))).prod := by
  induction k with
  | zero =>
    rw [Edge.unitCup, List.ofFn_zero, List.prod_nil]
    exact one X
  | succ k ih =>
    rw [Edge.unitCup, List.ofFn_succ, List.prod_cons]
    simpa [add_comm 1 k] using (unit X (u 0)).cup (ih fun i ↦ u i.succ)

/-! ### The Store -/

def ok (X : QP ℚ) (n : ℕ) : Submodule ℚ (X.scene here).Form where
  carrier := {α | ∃ x, Shape X n x α}
  zero_mem' := ⟨0,zero ..⟩
  add_mem' := by rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩; exact ⟨x+y,hx.add hy⟩
  smul_mem' := by rintro q _ ⟨x,hx⟩; exact ⟨q • x,hx.smul q⟩

lemma ok_lift {i : Y ⟶ X} {G : Type} [Group G] [Fintype G] {χ : G →* ℤˣ}
    {p : G → (X ⟶ X)} {q : G → (Y ⟶ Y)} (h : BettiHinge i χ p q)
    {β} (hy : β ∈ ok Y n) :
    ∃ α ∈ ok X n, aPull i α = Edge.tilt χ (fun g ↦ aPull (q g) β) := by
  obtain ⟨y,hy⟩ := hy
  obtain ⟨x,hx,e⟩ := hy.precious.lift h
  obtain ⟨α,ha⟩ := exists_shape hx
  refine ⟨α,⟨x,ha⟩,(ha.pull i).right ?_⟩
  rw [e]
  exact hy.tilt χ q

def store : Store where
  ok := ok
  good := by rintro _ _ _ ⟨x,h⟩; exact h.holds.good
  analytic := by
    rintro _ _ _ ⟨x,h⟩ E _ _ _ f z hf
    exact ((h.high.holo (f z)).pull hf).analyticAt.differentiableAt
  mul := by rintro _ _ _ _ _ ⟨x,hx⟩ ⟨y,hy⟩; exact ⟨_,hx.cup hy⟩
  one X := ⟨_, one X⟩
  pull := by rintro _ _ f _ _ ⟨x,h⟩; exact ⟨_,h.pull f⟩
  unit X u := ⟨_, unit X u⟩
  lift := by intro _ _ _ _ _ _ _ _ _ h _ _ hy; exact ok_lift h hy

/-! ### Minting -/

variable {D t : ℕ} [NeZero D] {b : Book D t (X.scene here)}
    (fam : Family X b)

lemma coin (a : Token D t) :
    Shape fam.mint (t+1) (fam.mintCoin a) (fam.coin a) :=
  (unitCup _ (fam.unit a)).tilt _ _

lemma coin_span {γ} (h : γ ∈ Submodule.span ℚ (Set.range fam.coin)) :
    ∃ y ∈ Submodule.span ℚ (Set.range fam.mintCoin), Shape fam.mint (t+1) y γ := by
  induction h using Submodule.span_induction with
  | mem γ h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨_, Submodule.subset_span (Set.mem_range_self a), coin fam a⟩
  | zero => exact ⟨0, zero_mem _, zero ..⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,hα⟩ := hx
    obtain ⟨y,hy,hβ⟩ := hy
    exact ⟨x+y, add_mem hx hy, hα.add hβ⟩
  | smul q _ _ hx =>
    obtain ⟨x,hx,hα⟩ := hx
    exact ⟨q • x, Submodule.smul_mem _ q hx, hα.smul q⟩

theorem minted (hx : Shape X (t+1) x α) (h : α ∈ fam.minted) :
    fam.Minted x := by
  obtain ⟨hs,hm⟩ := (fam.mem_minted _).mp h
  constructor
  · intro g
    apply (hx.pull _).left
    rw [hs]
    exact hx.sign _
  · obtain ⟨y,hspan,hy⟩ := coin_span fam hm
    rwa [(hx.pull fam.enter).left hy]

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
