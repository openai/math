module

public import OAI.NumberTheory.BSD.C02.Mosaic.Indicators
public import OAI.NumberTheory.HeckeWeil.G.Scaled
public import OAI.NumberTheory.BSD.C02.Launch.Measure
public import OAI.NumberTheory.HeckeWeil.G.Reset
import OAI.NumberTheory.BSD.C02.Win.Moves

/-!
# Specializations and heights on mosaic points

We package the hypotheses needed on a stage, then build our
two tile systems (generic and local) and specializations between
them. Heights on generic points are defined as measures.

This handles the overall positive rescaling parameter Λ by
using the rescaled local web (our generic system doesn't depend on Λ).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G
open HeckeWeil.AR Atom Shape

structure Kit {V : Type} (ν : V → ℝ) where
  S : Stage ν
  [win : Windowed S.toBare]
  trim : S.Trimmed
  rob : Robust S
  Λ : ℝ
  pos : 0 < Λ

attribute [instance] Kit.win

abbrev Kit.F {V : Type} {ν : V → ℝ} (K : Kit ν) := K.S.F

namespace Kit
variable {V : Type} {ν : V → ℝ} (K : Kit ν)
  {x y : Shape K.F} {a b : Atom K.F} {I J : Slots}
  {ι : Type} [Fintype ι] {r : ι → Shape K.F} {d : ∀ i, Inc (r i) x}

abbrev web (v : V) := (K.S.Y v).scaled K.Λ

instance (v : V) : Windows (K.web v) := Win.windows_scaled _ _

abbrev G := Indicators.tiles K.S.X
abbrev L (v : V) := Scores.tiles (K.web v)

abbrev Icon (I : Slots) (a : Atom K.F) := Obj (K.S.X (reg I a))

def plate : K.Icon I a ≃o K.G.Pt (array I a) := Indicators.plate K.S.X

@[simp]
theorem len_plate (p : K.Icon I a) :
    len (K.plate p) = (array I a).mass * len p := Indicators.len_plate ..

def unit (x : Shape K.F) := K.Λ * x.mass

theorem unit_pos (x : Shape K.F) : 0 < K.unit x := mul_pos K.pos x.mass_pos

/-! ## Height -/

def rowH (p : K.Icon I a) : WithTop ℝ :=
  ↑(K.unit (array I a)) * K.S.h (ind p)

theorem rowH_block (p : I → K.Icon J a) :
    K.rowH ((Indicators.box K.S.X a).block I J p) = ∑ i, K.rowH (p i) := by
  unfold rowH
  rw [Indicators.ind_block,Win.block,K.S.isHeight.h_act,K.S.isHeight.h_stack]
  rw [← WT.mul_sum, ← mul_assoc, ← WithTop.coe_mul]
  rw [unit,Tiles.OnWeb.mass_prod, mul_assoc, mul_assoc _ (Fintype.card I : ℝ),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'),mul_one]
  rfl

theorem rowH_perm (e : I ≃ J) (p : K.Icon I a) :
    K.rowH ((Indicators.box K.S.X a).perm I J e p) = K.rowH p := by
  rw [rowH,rowH,Indicators.ind_perm,K.S.isHeight.h_act]
  rw [unit,unit,mass_array,mass_array,Fintype.card_congr e]

theorem rowH_ctrl (u : I → Move a b) (p : K.Icon I a) :
    K.rowH (Indicators.iso K.S.X u p) = K.rowH p := by
  rw [rowH,rowH,Indicators.ind_iso,K.S.isHeight.h_act]
  rw [unit,unit,mass_array,mass_array,(u Classical.ofNonempty).wt]

theorem rowH_mix (g : I.GLQ) (p : K.Icon I a) :
    K.rowH ((Indicators.box K.S.X a).mix I g p) = K.rowH p := by
  rw [rowH,rowH,Indicators.ind_mix,K.S.isHeight.h_mix]


def measure : K.G.Measure (WithTop ℝ) where
  rowVal _ := {
    val := fun _ => K.rowH
    perm := K.rowH_perm
    block := K.rowH_block }
  ctrl := K.rowH_ctrl

local instance : IsAddTorsionFree (WithTop ℝ) where
  nsmul_right_injective {n} hn := by
    simp only [← WT.cast_nat_mul]
    exact (WT.mul_strict (by positivity)).injective

def h (p : K.G.Pt x) := K.measure.val p

theorem h_pack (hd : Cover d) (p : ∀ i, K.G.Pt (r i)) :
    K.h (K.G.pack hd p) = ∑ i, K.h (p i) := K.measure.pack hd p

theorem finite_pack (hd : Cover d) (p : ∀ i, K.G.Pt (r i)) :
    K.h (K.G.pack hd p) ≠ ⊤ ↔ ∀ i, K.h (p i) ≠ ⊤ := by
  simp only [K.h_pack,WithTop.sum_ne_top,Finset.mem_univ,true_implies]

theorem h_plate (p : K.Icon I a) :
    K.h (K.plate p) = ↑(K.unit (array I a)) * K.S.h (ind p) := K.measure.single _

theorem finite_plate (p : K.Icon I a) : K.h (K.plate p) ≠ ⊤ ↔ K.S.h (ind p) ≠ ⊤ := by
  rw [h_plate]
  let e := WT.scale _ (K.unit_pos (array I a))
  change e _ ≠ ⊤ ↔ _
  simp

theorem h_pair (p : K.G.Pt x) (q : K.G.Pt y) :
    K.h (K.G.pair p q) = K.h p + K.h q := K.measure.pair p q

theorem h_move {e : Inc x y} (he : e.Onto) (p : K.G.Pt x) :
    K.h (K.G.move he p) = K.h p := K.measure.move he p

theorem h_view (p : K.G.Pt x) :
    K.h p = ∑ i, K.rowH (a:= (Chart.base x).atom i) (I:= (Chart.base x).J i) (p.view i) := rfl

theorem nonneg (p : K.G.Pt x) : 0 ≤ K.h p := by
  rw [h_view]
  exact Finset.sum_nonneg fun _ _ => WT.mul_nonneg (K.unit_pos _).le (K.S.arith.nonneg _)

theorem h_bot (x : Shape K.F) : K.h (⊥ : K.G.Pt x) = 0 := by
  rw [h_view]
  refine Finset.sum_eq_zero fun i _ => ?_
  change K.rowH (⊥ : K.Icon _ _) = 0
  rw [rowH,ind_bot,K.S.h_zero,mul_zero]

theorem h_top (x : Shape K.F) : K.h (⊤ : K.G.Pt x) = 0 := by
  rw [h_view]
  refine Finset.sum_eq_zero fun i _ => ?_
  change K.rowH (⊤ : K.Icon _ _) = 0
  rw [rowH,ind_top,K.S.h_anchor,mul_zero]

theorem h_shear (f : Hom x y) (p : K.G.Pt (x.sum y)) :
    K.h (K.G.shear f p) = K.h p := K.measure.shear (fun _ _ => K.rowH_mix) f p

theorem h_graph (f : Hom x y) : K.h (K.G.graph f ⊤) = 0 := by
  rw [Tiles.graph,h_shear,h_pair,h_top,h_bot,zero_add]

section Stable

def Stable {X : Type*} [TopologicalSpace X] (f : X → WithTop ℝ) : Prop :=
  LowerSemicontinuous f ∧ Dense {x | f x ≠ ⊤}

theorem Stable.transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : Y → WithTop ℝ} (e : X ≃ₜ Y) (h : Stable (fun x => g (e x))) : Stable g := by
  constructor
  · simpa [Function.comp_def] using h.1.comp e.symm.continuous
  · exact (e.surjective.denseRange.dense_image e.continuous h.2).mono (by
      rintro _ ⟨x,hx,rfl⟩; exact hx)

theorem Stable.pi {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (f : ∀ i, X i → WithTop ℝ)
    (h : ∀ i, Stable (f i)) : Stable (fun x : ∀ i, X i => ∑ i, f i (x i)) := by
  constructor
  · exact lowerSemicontinuous_sum fun i _ => (h i).1.comp (continuous_apply i)
  · refine (dense_pi (s:=fun i => {x | f i x ≠ ⊤}) Set.univ (fun i _ => (h i).2)).mono ?_
    exact fun _ hx => WithTop.sum_ne_top.mpr fun i _ => hx i trivial

theorem stable_array (I : Slots) (a : Atom K.F) : Stable (K.h (x:=array I a)) := by
  apply Stable.transfer (Indicators.uniform K.S.X a I).toHomeomorph
  change Stable (fun p => K.h (K.plate p))
  constructor
  · simp only [h_plate]
    exact (K.S.arith.lsc.comp continuous_ind).wtMul (K.unit_pos _).le
  · simp only [finite_plate]
    exact K.S.dense_ind K.trim _

theorem stable (x : Shape K.F) : Stable (K.h (x:=x)) := by
  apply Stable.transfer (K.G.packUniform (Chart.base_maximal x)).toHomeomorph
  change Stable (fun p => K.h (K.G.pack (Chart.base x).cover p))
  simp only [h_pack]
  exact Stable.pi _ (fun i => K.stable_array ..)

end Stable

/-! ## Specialization -/

variable (v : V)

theorem factor : Rescale.factor K.Λ = K.Λ := Rescale.factor_eq K.pos

theorem isSpec0 {A : K.F} : IsSpec (specialize (K.S.R (A:=A) v)) :=
  (K.S.arith.ordered v).isSpec

def rowSpec (t : ℝ) (p : K.Icon I a) : (K.L v).row a I :=
  ⟨scalePt _ (specialize (K.S.R v) p (t/K.Λ)),Rescale.capped_iff.mpr ((K.isSpec0 v).capped ..)⟩

theorem specialize_act {A B : K.F} (g : A ⟶ᵍ B) (p : Obj (K.S.X A)) (t : ℝ) :
    specialize (K.S.R v) (objAct g p) t = g ▷ᵍ specialize (K.S.R v) p t := by
  rw [specialize,ind_objAct,← act_dil,K.S.R_act]; rfl

theorem specialize_block (p : I → K.Icon J a) (t : ℝ) :
    specialize (K.S.R v) ((Indicators.box K.S.X a).block I J p) t =
      Win.block I J (fun i => specialize (K.S.R v) (p i) t) := by
  rw [specialize,Indicators.ind_block,Win.block,← act_dil,← stack_dil,K.S.R_act,K.S.R_stack]; rfl

theorem specialize_mix (g : I.GLQ) (p : K.Icon I a) (t : ℝ) :
    specialize (K.S.R v) (objMix I g p) t = mix I g (specialize (K.S.R v) p t) := by
  rw [specialize,ind_objMix,← mix_dil,K.S.R_mix]; rfl

def specMap (t : ℝ) : K.G.Map (K.L v) where
  rowMap a := {
    app := fun _ => K.rowSpec v t
    perm := fun e p => Subtype.ext (Rescale.ext (K.specialize_act v (Wire.perm e _) p _))
    block := fun p => Subtype.ext (Rescale.ext (K.specialize_block v (a:=a) p _))
  }
  ctrl u p := Subtype.ext (Rescale.ext (K.specialize_act v (K.F.ctrl _ (fun i => (u i).g)) p _))

theorem specMap_mix (t : ℝ) (g : I.GLQ) (p : K.G.row a I) :
    ((K.specMap v t).rowMap a).app I (Tiles.Mixing.mix g p) =
      Tiles.Mixing.mix g (((K.specMap v t).rowMap a).app I p) :=
  Subtype.ext (Rescale.ext (K.specialize_mix v g p _))

def spec (p : K.G.Pt x) (t : ℝ) : (K.L v).Pt x := (K.specMap v t).app p

theorem spec_pack (hd : Cover d) (p : ∀ i, K.G.Pt (r i)) (t : ℝ) :
    K.spec v (K.G.pack hd p) t = (K.L v).pack hd (fun i => K.spec v (p i) t) :=
  (K.specMap v t).pack hd p

theorem spec_plate (p : K.Icon I a) (t : ℝ) :
    K.spec v (K.plate p) t = (K.L v).single (K.rowSpec v t p) :=
  (K.specMap v t).single _

theorem spec_pair (p : K.G.Pt x) (q : K.G.Pt y) (t : ℝ) :
    K.spec v (K.G.pair p q) t = (K.L v).pair (K.spec v p t) (K.spec v q t) :=
  (K.specMap v t).pair p q

theorem rate_local (u : (K.L v).row a I) :
    (K.L v).rateRow u = K.unit (array I a) * len u.val.val := by
  rw [Scores.rateRow,Scaled.len_eq,K.factor,unit,← mul_assoc,mul_comm K.Λ]

theorem rate_spec {t : ℝ} (p : K.Icon I a) (ht : 0 ≤ t) :
    (K.L v).rateRow (K.rowSpec v t p) = t * K.G.rateRow (a:=a) (I:=I) p := by
  rw [rate_local,Indicators.rateRow]
  change _ * len (specialize (K.S.R v) p (t/K.Λ)) = _
  rw [(K.isSpec0 v).len p (div_nonneg ht K.pos.le),unit]
  field_simp [K.pos.ne']

def piece (p : K.G.Pt x) (i : (Chart.base x).R) :
    K.Icon ((Chart.base x).J i) ((Chart.base x).atom i) := p.view i

theorem isSpec : IsSpec (K.spec (x:=x) v) where
  rate := (len_top.symm.trans (K.G.len_top (x:=x))).symm
  nonpos p _ ht := Tiles.Pt.ext (funext fun i => Subtype.ext (Rescale.ext
    ((K.isSpec0 v).nonpos (K.piece p i) (div_nonpos_of_nonpos_of_nonneg ht K.pos.le))))
  mono h _ i := (K.isSpec0 v).mono (h i) _
  bot _ := Tiles.Pt.ext (funext fun _ => Subtype.ext (Rescale.ext ((K.isSpec0 v).bot _)))
  top {t} ht := Tiles.Pt.ext (funext fun _ => Subtype.ext (Rescale.ext (by
    change specialize (K.S.R v) ⊤ _ = anchor (t / Rescale.factor K.Λ)
    rw [K.factor,(K.isSpec0 v).top (div_nonneg ht K.pos.le)])))
  len p _ ht := by
    rw [Tiles.len_view,Tiles.len_view,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => K.rate_spec v (K.piece p i) ht)
  inf_anchor p {s t} hs hst := Tiles.Pt.ext (funext fun i => Subtype.ext (Rescale.ext (by
    change specialize (K.S.R v) (K.piece p i) _ ⊓ anchor (s / Rescale.factor K.Λ) =
      specialize (K.S.R v) (K.piece p i) _
    rw [K.factor,(K.isSpec0 v).inf_anchor _ (div_nonneg hs K.pos.le)
      (div_le_div_of_nonneg_right hst K.pos.le)])))
  sup_anchor p {s t} hs hst := Tiles.Pt.ext (funext fun i => Subtype.ext (Rescale.ext (by
    change specialize (K.S.R v) (K.piece p i) (t/K.Λ) ⊔ anchor (s / Rescale.factor K.Λ) =
      shift (specialize (K.S.R v) (K.piece p i) ((t-s)/K.Λ)) (s / Rescale.factor K.Λ)
    rw [K.factor,sub_div,(K.isSpec0 v).sup_anchor _ (div_nonneg hs K.pos.le)
      (div_le_div_of_nonneg_right hst K.pos.le)])))

/-- The underlying capped score of an array local point, in the
original web (i.e., in pre-scaling coordinates). -/
def read (u : (K.L v).Pt (array I a)) : K.S.Y v (reg I a) :=
  (((K.L v).singleIso a I).symm u).val.val

variable (u w : (K.L v).Pt (array I a))

theorem read_le : K.read v u ≤ K.read v w ↔ u ≤ w :=
  ((K.L v).singleIso a I).symm.le_iff_le

theorem read_cap : Capped (K.read v u) :=
  Rescale.capped_iff.mp (((K.L v).singleIso a I).symm u).property

theorem read_inf : K.read v (u ⊓ w) = K.read v u ⊓ K.read v w := by
  rw [read,map_inf]; rfl

theorem read_single (p : (K.L v).row a I) :
    K.read v ((K.L v).single p) = p.val.val :=
  congrArg (fun q : (K.L v).row a I => q.val.val)
    (((K.L v).singleIso a I).symm_apply_apply p)

theorem read_zero : K.read v (0 : (K.L v).Pt (array I a)) = 0 := by
  rw [← Scores.single_zero,K.read_single]; rfl

theorem single_surj : Function.Surjective ((K.L v).single (a:=a) (I:=I)) :=
  ((K.L v).singleIso a I).surjective

theorem read_len : len u = K.unit (array I a) * len (K.read v u) := by
  obtain ⟨p,rfl⟩ := K.single_surj v u
  rw [Tiles.len_single,K.read_single,K.rate_local]

theorem read_shift (s : ℝ) :
    K.read v (shift u s) = shift (K.read v u) (s/K.Λ) := by
  obtain ⟨p,rfl⟩ := K.single_surj v u
  rw [← Scores.single_shift,K.read_single,K.read_single]
  exact (Scaled.val_shift p.val s).trans (by rw [K.factor])

theorem read_anchor (s : ℝ) :
    K.read v (anchor s : (K.L v).Pt (array I a)) = anchor (s/K.Λ) := by
  rw [anchor,read_shift,read_zero]; rfl

theorem read_spec (p : K.Icon I a) (t : ℝ) :
    K.read v (K.spec v (K.plate p) t) = specialize (K.S.R v) p (t/K.Λ) := by
  rw [spec_plate,read_single]; rfl

/-- Measurement as required for array postcards. -/
theorem len_spec_meet (p q : K.Icon I a) (t : ℝ) :
    len (K.spec v (K.plate p) (K.Λ*t) ⊓ K.spec v (K.plate q) (K.Λ*t)) =
      K.unit (array I a) * len (K.S.R v (dil t (ind p)) ⊓ K.S.R v (dil t (ind q))) := by
  rw [read_len,read_inf,read_spec,read_spec,mul_div_cancel_left₀ _ K.pos.ne']; rfl

theorem defect_plate (p q : K.Icon I a) (t : ℝ) :
    defect (K.spec v) (K.plate p) (K.plate q) t =
      K.unit (array I a) * defect (specialize (K.S.R v)) p q (t/K.Λ) := by
  rw [defect,read_len,read_inf,read_spec,read_spec,← map_inf,len_plate,defect,mul_sub,unit]
  congr 1
  field_simp [K.pos.ne']

theorem defect_pack (hd : Cover d) (p q : ∀ i, K.G.Pt (r i)) (t : ℝ) :
    defect (K.spec v) (K.G.pack hd p) (K.G.pack hd q) t =
      ∑ i, defect (K.spec v) (p i) (q i) t := by
  simp only [defect,spec_pack,← Tiles.pack_inf,Tiles.len_pack,Finset.sum_sub_distrib,Finset.mul_sum]

def Angle (x : Shape K.F) : Prop :=
  ∀ (p q : K.G.Pt x) (s : Finset V) (t : V → ℝ), (∀ v ∈ s, 0 ≤ t v) →
    K.h (p ⊓ q) + K.h (p ⊔ q) +
      ↑(∑ v ∈ s, ν v * defect (K.spec v) p q (t v)) ≤ K.h p + K.h q

theorem angle_array (I : Slots) (a : Atom K.F) : K.Angle (array I a) := by
  intro p q s t ht
  obtain ⟨p,rfl⟩ := K.plate.surjective p
  obtain ⟨q,rfl⟩ := K.plate.surjective q
  simp only [← map_inf,← map_sup,h_plate,defect_plate]
  simp_rw [mul_left_comm (ν _) (K.unit _)]
  rw [← Finset.mul_sum,WithTop.coe_mul,← WT.mul_add,← WT.mul_add,← WT.mul_add]
  exact WT.mul_le (K.unit_pos _).le (K.S.arith.angle p q s (fun v => t v / K.Λ)
    (fun v hv => div_nonneg (ht v hv) K.pos.le))

theorem angle (x : Shape K.F) : K.Angle x := by
  intro p q s t ht
  obtain ⟨p,rfl⟩ := K.G.pack_surjective (Chart.base_maximal x) p
  obtain ⟨q,rfl⟩ := K.G.pack_surjective (Chart.base_maximal x) q
  simp only [← Tiles.pack_inf, ← Tiles.pack_sup,h_pack,defect_pack,Finset.mul_sum]
  rw [Finset.sum_comm,WithTop.coe_sum]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => K.angle_array _ _ (p i) (q i) s t ht)

end Kit
end OAI.NumberTheory.BSD.C02.Mosaic
