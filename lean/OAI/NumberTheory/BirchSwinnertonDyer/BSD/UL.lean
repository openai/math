module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.UL

/-!
## Shifted lattices pass to ultralimits

* Lattice structure for ultralimit of loose lattices.
* If mass converges, also shifted and loose.
* Normalization: vol = limit **relative to basepoint**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H2
open Set _root_.Filter Filter Topology



/-- Mass convergence (or equivalently, boundedness along ultrafilter). -/
class MassConv {ι : Type*} (l : Ultrafilter ι) (X : ι → Type*)
    [∀ i, Lattice (X i)] [∀ i, Shifted (X i)] : Prop where
  conv : ∃ m, Tendsto (fun i => mass (X i)) (l : Filter ι) (𝓝 m)

end BSD.H2

namespace BSD.CAT.UL
open Set _root_.Filter Filter Topology H2

variable {ι : Type*} {X : ι → Type*} [∀ i, Lattice (X i)] [∀ i, Shifted (X i)]
  [∀ i, MetricSpace (X i)] [∀ i, Loose (X i)] {l : Ultrafilter ι}
  {o x y z : ∀ i, X i} {a b c : UL l o}

omit [∀ i, Lattice (X i)] [∀ i, Shifted (X i)] [∀ i, Loose (X i)] in
lemma Rep.eq_of_ae (hx : a.Rep x) (hy : b.Rep y)
    (h : ∀ᶠ i in (l : Filter ι), x i = y i) : a = b :=
  (hx.congr h).unique hy

section Lattice

local instance : Max (UL l o) := ⟨fun a b => mk l o (fun i => a.repr i ⊔ b.repr i)⟩

lemma Bd.sup (hx : Bd l o x) (hy : Bd l o y) :
    Bd l o (fun i => x i ⊔ y i) :=
  bd_of_le (hx.tendsto.add hy.tendsto) (Eventually.of_forall fun i => by
    simpa using dist_sup_le (x i) (y i) (o i) (o i))

lemma Rep.sup₀ (hx : a.Rep x) (hy : b.Rep y) :
    (a ⊔ b).Rep (fun i => x i ⊔ y i) := by
  have h := (hx.dist_lim a.rep).add (hy.dist_lim b.rep)
  simp only [dist_self,add_zero] at h
  exact (a.rep.bd.sup b.rep.bd).rep.of_le h (Eventually.of_forall fun _ => dist_sup_le ..)

local instance : Min (UL l o) := ⟨fun a b => mk l o (fun i => a.repr i ⊓ b.repr i)⟩

lemma Bd.inf (hx : Bd l o x) (hy : Bd l o y) :
    Bd l o (fun i => x i ⊓ y i) :=
  bd_of_le (hx.tendsto.add hy.tendsto) (Eventually.of_forall fun i => by
    simpa using dist_inf_le (x i) (y i) (o i) (o i))

lemma Rep.inf₀ (hx : a.Rep x) (hy : b.Rep y) :
    (a ⊓ b).Rep (fun i => x i ⊓ y i) := by
  have h := (hx.dist_lim a.rep).add (hy.dist_lim b.rep)
  simp only [dist_self,add_zero] at h
  exact (a.rep.bd.inf b.rep.bd).rep.of_le h (Eventually.of_forall fun _ => dist_inf_le ..)

instance : Lattice (UL l o) :=
  .mk'
    (fun a b => (a.rep.sup₀ b.rep).eq_of_ae (b.rep.sup₀ a.rep)
      (Eventually.of_forall fun _ => sup_comm ..))
    (fun a b c => ((a.rep.sup₀ b.rep).sup₀ c.rep).eq_of_ae
      (a.rep.sup₀ (b.rep.sup₀ c.rep)) (Eventually.of_forall fun _ => sup_assoc ..))
    (fun a b => (a.rep.inf₀ b.rep).eq_of_ae (b.rep.inf₀ a.rep)
      (Eventually.of_forall fun _ => inf_comm ..))
    (fun a b c => ((a.rep.inf₀ b.rep).inf₀ c.rep).eq_of_ae
      (a.rep.inf₀ (b.rep.inf₀ c.rep)) (Eventually.of_forall fun _ => inf_assoc ..))
    (fun a b => (a.rep.sup₀ (a.rep.inf₀ b.rep)).eq_of_ae a.rep
      (Eventually.of_forall fun _ => by simp))
    (fun a b => (a.rep.inf₀ (a.rep.sup₀ b.rep)).eq_of_ae a.rep
      (Eventually.of_forall fun _ => by simp))

end Lattice

lemma Rep.sup (hx : a.Rep x) (hy : b.Rep y) :
    (a ⊔ b).Rep (fun i => x i ⊔ y i) := hx.sup₀ hy

lemma Rep.inf (hx : a.Rep x) (hy : b.Rep y) :
    (a ⊓ b).Rep (fun i => x i ⊓ y i) := hx.inf₀ hy

lemma Rep.le (hx : a.Rep x) (hy : b.Rep y)
    (h : ∀ᶠ i in (l : Filter ι), x i ≤ y i) : a ≤ b :=
  inf_eq_left.mp ((hx.inf hy).eq_of_ae hx (h.mono fun _ => inf_eq_left.mpr))

lemma Rep.exists_le (hy : b.Rep y) {a : UL l o} (h : a ≤ b) :
    ∃ x, a.Rep x ∧ ∀ i, x i ≤ y i :=
  ⟨_, inf_eq_left.mpr h ▸ a.rep.inf hy, fun _ => inf_le_right⟩

lemma Rep.exists_ge (hx : a.Rep x) {b : UL l o} (h : a ≤ b) :
    ∃ y, b.Rep y ∧ ∀ i, x i ≤ y i :=
  ⟨_, sup_eq_right.mpr h ▸ hx.sup b.rep, fun _ => le_sup_left⟩

variable [MassConv l X]

omit [∀ i, MetricSpace (X i)] [∀ i, Loose (X i)] in
lemma mass_lim₀ : Tendsto (fun i => mass (X i)) (l : Filter ι)
    (𝓝 (limUnder l fun i => mass (X i))) :=
  tendsto_nhds_limUnder MassConv.conv

lemma Bd.shift_lim (hx : Bd l o x) {r : ι → ℝ} {t : ℝ}
    (hr : Tendsto r (l : Filter ι) (𝓝 t)) :
    Bd l o (fun i => shift (r i) (x i)) :=
  hx.trans (bd_of_le (hr.abs.mul (mass_lim₀ (X := X)).sqrt)
    (Eventually.of_forall fun _ => (dist_shift_self ..).le))

lemma Bd.shift (hx : Bd l o x) (t : ℝ) : Bd l o (fun i => H2.Shifted.shift t (x i)) :=
  hx.shift_lim tendsto_const_nhds

def shift₀ (t : ℝ) (a : UL l o) := mk l o (fun i => shift t (a.repr i))

lemma Rep.shift_lim₀ (hx : a.Rep x) {r : ι → ℝ} {t : ℝ}
    (hr : Tendsto r (l : Filter ι) (𝓝 t)) :
    (shift₀ t a).Rep (fun i => shift (r i) (x i)) := by
  have h := (hx.dist_lim a.rep).add ((hr.sub_const t).abs.mul (mass_lim₀ (X := X)).sqrt)
  simp only [dist_self, sub_self, abs_zero, zero_mul, add_zero] at h
  exact (a.rep.bd.shift t).rep.of_le h (Eventually.of_forall fun _ => dist_shift_le ..)

lemma Rep.shift₀ (hx : a.Rep x) (t : ℝ) :
    (UL.shift₀ t a).Rep (fun i => shift t (x i)) :=
  hx.shift_lim₀ tendsto_const_nhds

def vol₀ (a : UL l o) :=
  (dist (shift₀ 1 a) 0 ^ 2 - dist a 0 ^ 2 - (limUnder l fun i => mass (X i)))/2

lemma Rep.vol_lim₀ (hx : a.Rep x) :
    Tendsto (fun i => vol (x i) - vol (o i)) (l : Filter ι) (𝓝 (vol₀ a)) := by
  refine Tendsto.congr' ?_ (((((hx.shift₀ 1).dist_lim rep_zero).pow 2).sub
    ((hx.dist_lim rep_zero).pow 2)).sub mass_lim₀ |>.div_const 2)
  filter_upwards with i
  rw [dist_sq_shift]
  ring

instance : Shifted (UL l o) where
  mass := limUnder l fun i => mass (X i)
  vol := vol₀
  shift := shift₀
  mass_nonneg := ge_of_tendsto' mass_lim₀ fun _ => mass_nonneg
  vol_mono a b h := by
    obtain ⟨_,hy,hxy⟩ := a.rep.exists_ge h
    exact le_of_tendsto_of_tendsto' a.rep.vol_lim₀ hy.vol_lim₀
      fun i => sub_le_sub_right (vol_mono (hxy i)) _
  vol_modular a b := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((a.rep.inf b.rep).vol_lim₀.add (a.rep.sup b.rep).vol_lim₀)
      (a.rep.vol_lim₀.add b.rep.vol_lim₀) ?_
    filter_upwards with i
    linarith only [vol_modular (a.repr i) (b.repr i)]
  shift_zero a := (a.rep.shift₀ 0).eq_of_ae a.rep
    (Eventually.of_forall fun _ => shift_zero ..)
  shift_shift s t a := ((a.rep.shift₀ t).shift₀ s).eq_of_ae (a.rep.shift₀ _)
    (Eventually.of_forall fun _ => shift_shift ..)
  vol_shift t a := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (a.rep.shift₀ t).vol_lim₀ (a.rep.vol_lim₀.add (mass_lim₀.const_mul t)) ?_
    filter_upwards with i
    simp only [vol_shift]
    ring
  shift_mono {s t a b} h k := by
    obtain ⟨_,hy,hxy⟩ := a.rep.exists_ge k
    exact (a.rep.shift₀ s).le (hy.shift₀ t)
      (Eventually.of_forall fun i => shift_mono h (hxy i))

lemma mass_lim (o : ∀ i, X i) :
    Tendsto (fun i => mass (X i)) (l : Filter ι) (𝓝 (mass (UL l o))) := mass_lim₀

lemma Rep.vol_lim (hx : a.Rep x) :
    Tendsto (fun i => vol (x i) - vol (o i)) (l : Filter ι) (𝓝 (vol a)) := hx.vol_lim₀

lemma Rep.vol_sub_lim (hx : a.Rep x) (hy : b.Rep y) :
    Tendsto (fun i => vol (x i) - vol (y i)) (l : Filter ι) (𝓝 (vol a - vol b)) := by
  simpa using hx.vol_lim.sub hy.vol_lim

lemma Rep.gap_lim (hx : a.Rep x) (hy : b.Rep y) :
    Tendsto (fun i => gap (x i) (y i)) (l : Filter ι) (𝓝 (gap a b)) :=
  (hx.sup hy).vol_sub_lim hy

lemma Rep.shift_lim (hx : a.Rep x) {r : ι → ℝ} {t : ℝ}
    (hr : Tendsto r (l : Filter ι) (𝓝 t)) :
    (shift t a).Rep (fun i => shift (r i) (x i)) := hx.shift_lim₀ hr

lemma Rep.shift (hx : a.Rep x) (t : ℝ) :
    (shift t a).Rep (fun i => shift t (x i)) := hx.shift₀ t

instance : Based (UL l o) where
  vol_zero := tendsto_nhds_unique_of_eventuallyEq rep_zero.vol_lim tendsto_const_nhds
    (Eventually.of_forall fun _ => sub_self _)

instance : Loose (UL l o) where
  dist_sq_sort a b c d := le_of_tendsto_of_tendsto'
    ((((a.rep.inf b.rep).dist_lim (c.rep.inf d.rep)).pow 2).add
      (((a.rep.sup b.rep).dist_lim (c.rep.sup d.rep)).pow 2))
    (((a.rep.dist_lim c.rep).pow 2).add ((b.rep.dist_lim d.rep).pow 2))
    (fun _ => dist_sq_sort ..)
  dist_sq_shift t a b := tendsto_nhds_unique_of_eventuallyEq
    (((a.rep.shift t).dist_lim b.rep).pow 2)
    ((((a.rep.dist_lim b.rep).pow 2).add ((a.rep.vol_sub_lim b.rep).const_mul _)).add
      ((mass_lim o).const_mul _))
    (Eventually.of_forall fun _ => dist_sq_shift ..)

lemma Rep.crop_lim (hx : a.Rep x) (hy : b.Rep y) {r : ι → ℝ} {t : ℝ}
    (hr : Tendsto r (l : Filter ι) (𝓝 t)) :
    (crop a t b).Rep (fun i => crop (x i) (r i) (y i)) :=
  (hy.sup (hx.shift_lim hr.neg)).inf (hx.shift_lim hr)

lemma Rep.crop (hx : a.Rep x) (hy : b.Rep y) (t : ℝ) :
    (crop a t b).Rep (fun i => crop (x i) t (y i)) :=
  hx.crop_lim hy tendsto_const_nhds

variable [∀ i, Zero (X i)] [∀ i, Based (X i)]

lemma Rep.vol_lim_based {p : UL l (0 : ∀ i, X i)} (hx : p.Rep x) :
    Tendsto (fun i => vol (x i)) (l : Filter ι) (𝓝 (vol p)) := by
  simpa using hx.vol_lim

end BSD.CAT.UL

end OAI.NumberTheory.BirchSwinnertonDyer
