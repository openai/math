module
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LitReady
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.PartCharge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay


open Sheet OAI.NumberTheory.HeckeWeil.AR Lift

/-- A chart in which blocks and their sums can be formed. -/
structure Chart (B : Bay) (W : Coh) [W.Zonal] where
  R : Receiver W B.cost
  tune : R.InTune B.δ

variable {B : Bay} {W : Coh} [W.Zonal]

lemma base_fin {b : B.L} (hb : B.cost b = 0) : B.cost b ≠ ⊤ :=
  hb ▸ ENNReal.zero_ne_top

namespace Chart

variable (C : Chart B W) {b c x y : B.L}

/-- Block at b, i.e. subbundle associated to the kernel of b. -/
def block (b : B.L) : W.C.Ob := W.pre C.R.obj (C.R.cut b)

lemma base_reg (hb : B.cost b = 0) : W.Reg C.R.obj (C.R.cut b) :=
  C.R.reg (base_fin hb)

lemma block_neutral (hb : B.cost b = 0) : W.Neutral (C.block b) := by
  have hr := C.base_reg hb
  refine (C.R.neutral.pre_iff hr).mpr <| C.R.neutral.clear_iff.mpr
    ⟨hr, le_antisymm (C.R.neutral.le hr) ?_⟩
  have h := C.R.cost (base_fin hb)
  rwa [hb, ENNReal.toReal_zero, neg_nonpos] at h

lemma block_r (hb : B.cost b = 0) :
    W.r (C.block b) = len (⊤ : B.L) - len b :=
  (C.base_reg hb).r_pre.trans (C.R.len_cut (base_fin hb))

lemma kernel_anti (hx : B.cost x ≠ ⊤) (hy : B.cost y ≠ ⊤) (l : x ≤ y) :
    C.R.cut y ≤ C.R.cut x := by
  rw [← inf_eq_right, ← C.R.cut_sup hx hy, sup_eq_right.mpr l]

lemma kernel_le (hb : B.cost b = 0) (hx : B.Over b x) :
    C.R.cut x ≤ C.R.cut b :=
  C.kernel_anti (base_fin hb) hx.fin hx.le

/-- Pull back a kernel to a block. -/
def cut (b x : B.L) : W.G.Cut :=
  ((W.η.ob C.R.obj).incl (C.R.cut b)).comap (C.R.cut x)

lemma cut_reg (hb : B.cost b = 0) (hx : B.Over b x) :
    W.Reg (C.block b) (C.cut b x) :=
  (C.base_reg hb).reg_incl_comap (C.R.reg hx.fin)

lemma cut_base (hb : B.cost b = 0) :
    C.cut b b = (W.η.ob (C.block b)).full := by
  have h := C.base_reg hb
  simpa only [cut, block, h.eta_pre, Ob.im_incl h.le, Ob.src_incl]
    using ((W.η.ob C.R.obj).incl (C.R.cut b)).comap_im

lemma cut_len (hb : B.cost b = 0) (hx : B.Over b x) :
    len (C.cut b x) = total B.L - len x := by
  rw [cut, Ob.len_comap_incl (C.base_reg hb).le, inf_eq_right.mpr (C.kernel_le hb hx),
    C.R.len_cut hx.fin]

lemma cut_codim (hb : B.cost b = 0) (hx : B.Over b x) :
    (W.η.ob (C.block b)).codim (C.cut b x) = len x - len b := by
  change W.r (C.block b) - len (C.cut b x) = _
  rw [C.block_r hb, C.cut_len hb hx]
  unfold total
  abel

lemma cut_cost (hb : B.cost b = 0) (hx : B.Over b x) :
    W.qdeg (C.block b) (C.cut b x) ≤ B.fee x := by
  rw [Coh.qdeg, (C.block_neutral hb).eq, zero_sub, cut, block,
    (C.base_reg hb).deg_incl_comap (C.R.reg hx.fin) (C.kernel_le hb hx)]
  exact C.R.cost hx.fin

lemma cut_sup (hx : B.Over b x) (hy : B.Over b y) :
    C.cut b (x ⊔ y) = C.cut b x ⊓ C.cut b y := by
  unfold cut
  rw [C.R.cut_sup hx.fin hy.fin, Arr.comap_inf]

lemma cut_inf (hb : B.cost b = 0) (hx : B.Over b x) (hy : B.Over b y) :
    C.cut b (x ⊓ y) = C.cut b x ⊔ C.cut b y := by
  unfold cut
  rw [C.R.cut_inf hx.fin hy.fin, Arr.comap_sup]
  rw [Ob.im_incl (C.base_reg hb).le]
  exact C.kernel_le hb hy

lemma cut_le (hx : B.Over b x) (hy : B.Over b y) (l : x ≤ y) :
    C.cut b y ≤ C.cut b x :=
  Arr.comap_mono _ (C.kernel_anti hx.fin hy.fin l)

section Arrows

def step (b c : B.L) : W.C.Arr :=
  W.preMap C.R.obj.id (C.R.cut b) (C.R.cut c)

lemma step_on (b c : B.L) : C.step b c :ₒ C.block b ⟶ C.block c := by
  unfold step block; wt

lemma step_id (b : B.L) : C.step b b = (C.block b).id :=
  W.preMap_id _ _

private lemma step_aux (hb : B.cost b = 0) (hc : B.cost c = 0) (l : c ≤ b) :
    (W.η.arr C.R.obj.id).map (C.R.cut b) ≤ C.R.cut c := by
  rw [W.η.arr_idT, Ob.map_id]
  exact inf_le_left.trans (C.kernel_anti (base_fin hc) (base_fin hb) l)

lemma step_comp {d : B.L} (hb : B.cost b = 0) (hc : B.cost c = 0) (hd : B.cost d = 0)
    (l : c ≤ b) (m : d ≤ c) :
    C.step b d = C.step c d ⊚ C.step b c := by
  unfold step
  rwₒ [← W.preMap_comp _ _ (C.base_reg hb) (C.base_reg hc) (C.base_reg hd)
    (C.step_aux hb hc l) (C.step_aux hc hd m), Arr.id_comp]

lemma step_mono (hb : B.cost b = 0) (hc : B.cost c = 0) (l : c ≤ b) :
    (W.η.arr (C.step b c)).Mono :=
  W.η.mono_arrT <| W.mono_preMap (by wt) (C.base_reg hb) (C.base_reg hc)
    (C.step_aux hb hc l) (by wt)

lemma step_map_le (hb : B.cost b = 0) (hc : B.cost c = 0)
    (hx : B.Over b x) (hy : B.Over c y) (l : c ≤ b) (m : y ≤ x) :
    (W.η.arr (C.step b c)).map (C.cut b x) ≤ C.cut c y := by
  unfold cut step
  rw [Arr.map_le_iff_inf_le_comap]
  refine inf_le_left.trans ?_
  rwₒ [← (C.base_reg hc).eta_inc, ← Arr.comap_comp, ← W.η.arr_compT,
    W.inc_preMap _ (C.base_reg hb) (C.base_reg hc) (C.step_aux hb hc l),
    Arr.id_comp, (C.base_reg hb).eta_inc]
  exact Arr.comap_mono _ (C.kernel_anti hy.fin hx.fin m)

end Arrows

section Local

variable {p : Nat.Primes} {F : NF} {z : ℝ}
local notation "v" => W.place (some p)

private lemma spec_kernel (hz : 0 < z) (hb : B.cost b = 0) (hx : B.Over b x) :
    (v).spec z C.R.obj (C.R.cut x) =
      ((v).redArr z (W.inc C.R.obj (C.R.cut b))).map
        ((v).spec z (C.block b) (C.cut b x)) := by
  have hr := C.base_reg hb
  rw [← ((C.cut_reg hb hx).dom v).spec_map_of_mono hz.le C.R.neutral.bundle
    (W.inc_on _ _) (hr.mono_red_inc v z),
    hr.eta_inc, cut, Arr.map_comap, Ob.im_incl hr.le,
    inf_eq_right.mpr (C.kernel_le hb hx)]

private lemma part_cost (s : Sector F (some p)) (hz : 0 < z)
    (hb : B.cost b = 0) (hx : B.Over b x) (hy : B.Over b y)
    {r : ℝ} (hδ : B.δ p _ s z x y = z * r) :
    W.charge (W.part s.zone ((v).red z (C.block b))
      ((v).spec z (C.block b) (C.cut b x) ⊔ (v).spec z (C.block b) (C.cut b y))) =
        s.weight * z * (total B.L - r) := by
  have hf : (v).redArr z (W.inc C.R.obj (C.R.cut b)) :ₒ
      (v).red z (C.block b) ⟶ (v).red z C.R.obj := by unfold block; wt
  rw [C.tune _ _ s hz hx.fin hy.fin,
    C.spec_kernel hz hb hx, C.spec_kernel hz hb hy, ← Arr.map_sup,
    W.part_map _ ((v).local_red hz.le _) ((v).local_red hz.le _) hf,
    W.charge.map_mono_arr ((C.base_reg hb).mono_red_inc v z)] at hδ
  · rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff s.weight_pos.ne'] at hδ
    rw [← hδ]
    ring
  · rw [hf.src]
    exact W.part_le_full _ _ _

omit [W.Zonal] in
private lemma by_cost {A : W.C.Ob} (ha : W.Tor A) {U V : W.C.Cut}
    (l : U ≤ V) (m : V ≤ A.full) (e : W.charge U = W.charge V) : V ≤ U :=
  (W.eq_of_charge_le l m ((ha.cut (l.trans m)).trans (ha.cut m).symm) e.ge).ge

lemma under (hb : B.cost b = 0) (hx : B.Over b x) (hy : B.Over b y)
    (s : Sector F (some p)) (hz : 0 < z)
    (hδ : B.δ p _ s z x y = z * len y) :
    W.part s.zone ((v).red z (C.block b)) ((v).spec z (C.block b) (C.cut b x)) ≤
      (v).spec z (C.block b) (C.cut b y) := by
  refine le_trans ?_ (W.part_le s.zone ((v).local_red hz.le (C.block b)) _)
  refine (W.part_mono _ _ le_sup_left).trans <|
    by_cost ((v).tor_red hz.le (C.block b)) (W.part_mono _ _ le_sup_right)
      (W.part_le_full _ _ _) ?_
  rw [C.part_cost s hz hb hx hy hδ,
    W.charge_part_spec _ hz.le (C.cut_reg hb hy).toHost, s.weight_zone, C.cut_len hb hy]

private lemma weight_bottom (s : Sector ⊥ (some p)) : s.weight = 1 := by
  have e : Module.finrank ℚ (⊥ : NF) = 1 := IntermediateField.finrank_bot (E := KB)
  refine le_antisymm s.weight_le_one ?_
  simpa [e] using s.weight_lb

lemma apart (hb : B.cost b = 0) (hx : B.Over b x) (hy : B.Over b y)
    (s : Sector ⊥ (some p)) (hz : 0 < z)
    (hδ : B.δ p _ s z x y = z * len b) :
    (v).spec z (C.block b) (C.cut b x) ⊔ (v).spec z (C.block b) (C.cut b y) =
      ((v).red z (C.block b)).full := by
  refine le_antisymm (sup_le (((C.cut_reg hb hx).dom v).spec_le hz.le)
    (((C.cut_reg hb hy).dom v).spec_le hz.le)) ?_
  refine le_trans ?_ (W.part_le s.zone ((v).local_red hz.le (C.block b)) _)
  apply by_cost ((v).tor_red hz.le (C.block b)) (W.part_le_full _ _ _) le_rfl
  rw [C.part_cost s hz hb hx hy hδ, weight_bottom s,
    W.charge_full, (v).d_red hz.le (C.block_neutral hb).bundle, W.place_weight,
    C.block_r hb]
  rfl

end Local
end Chart
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
