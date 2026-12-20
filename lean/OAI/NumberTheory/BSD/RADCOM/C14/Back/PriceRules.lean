module
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Spec
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Sum
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR BackLocalData

variable [BackAPI] {W : Coh}
  {v : W.Place} {h : ℝ} {A B : W.C.Ob} {X Y : W.G.Back.Cut} {U V : W.C.Back.Cut}

private theorem codim_orth (x : W.BHost A X) :
    (W.η.ob A).codim ((W.η.ob A).orth X) = len X := by
  rw [Ob.codim, x.len_orth, r, sub_sub_cancel]

private theorem bmass_eq (u : U ≤ A.back.full) :
    W.bmass U = W.charge.codim A (A.orth U) := bmass_orth u

private theorem orth_rect (u : U ≤ (v.bred h A).full) (vv : V ≤ (v.bred h B).full) :
    (v.red h A * v.red h B).orth (U ⊛ V) =
      (v.red h A).cross (v.red h B) ((v.red h A).orth U) ((v.red h B).orth V) :=
  orth_rmul u vv

variable [W.Strict]

/-! ### Products -/

private theorem mk_bmass_bar_rmul
    (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B)
    (hv : V ≤ (v.bred h B).full) :
    W.bmass (v.bar h A X ⊛ V) = len X * W.bmass V := by
  rw [bmass_eq (rmul_le_back (bar_le ..) hv), bmass_eq hv,
    orth_rect (bar_le ..) hv, e.orth_bar hh x,
    (e.dom x.host).codim_cross hh b (orth_le ..), codim_orth x]

private theorem mk_bmass_rmul_bar
    (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (hu : U ≤ (v.bred h A).full)
    (y : W.BHost B Y) :
    W.bmass (U ⊛ v.bar h B Y) = W.bmass U * len Y := by
  rw [bmass_eq (rmul_le_back hu (bar_le ..)), bmass_eq hu,
    orth_rect hu (bar_le ..), e.orth_bar hh y,
    (e.dom y.host).codim_cross' hh a (orth_le ..), codim_orth y]

private theorem mk_bar_rmul_sup {V' : W.C.Back.Cut}
    (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B)
    (hv : V ≤ (v.bred h B).full) (hv' : V' ≤ (v.bred h B).full) :
    v.bar h A X ⊛ (V ⊔ V') = v.bar h A X ⊛ V ⊔ v.bar h A X ⊛ V' := by
  have l := v.bar_le h A X
  apply (orth_inj (rmul_le_back l (sup_le hv hv'))
    (sup_le (rmul_le_back l hv) (rmul_le_back l hv'))).mp
  rw [orth_rect l (sup_le hv hv'), orth_sup, orth_sup, orth_rect l hv, orth_rect l hv',
    e.orth_bar hh x]
  exact (e.dom x.host).cross_inf hh b (orth_le ..) (orth_le ..)

private theorem mk_sup_rmul_bar
    (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (hu : U ≤ (v.bred h A).full)
    (hva : V ≤ (v.bred h A).full) (y : W.BHost B Y) :
    (U ⊔ V) ⊛ v.bar h B Y = U ⊛ v.bar h B Y ⊔ V ⊛ v.bar h B Y := by
  have l := v.bar_le h B Y
  apply (orth_inj (rmul_le_back (sup_le hu hva) l)
    (sup_le (rmul_le_back hu l) (rmul_le_back hva l))).mp
  rw [orth_rect (sup_le hu hva) l, orth_sup, orth_sup, orth_rect hu l, orth_rect hva l,
    e.orth_bar hh y]
  exact (e.dom y.host).cross_inf' hh a (orth_le ..) (orth_le ..)

private theorem mk_map_bar_rmul {D : W.C.Ob}
    {g : W.C.Back.Arr} (e : v.Extended) (hh : 0 ≤ h) (x : W.BHost A X) (b : W.Bundle B)
    (d : W.Bundle D) (rg : g :ₒ v.bred h B ⟶ v.bred h D) (hv : V ≤ (v.bred h B).full) :
    ((v.bred h A).id * g).map (v.bar h A X ⊛ V) = v.bar h A X ⊛ g.map V := by
  have mg : g.map V ≤ (v.bred h D).full := by wt
  have s : (v.bred h A).id * g :ₒ (v.red h A * v.red h B).back ⟶
      (v.red h A * v.red h D).back := by rw [Ob.back_mul, Ob.back_mul, ← bred, ← bred, ← bred]; wt
  apply (orth_inj (s.tgt ▸ map_le_full ..) (rmul_le_back (bar_le ..) mg)).mp
  rw [s.orth_map_front, orth_rect (bar_le ..) hv, orth_rect (bar_le ..) mg,
    rg.orth_map_front, Arr.front_mul, front_id, front_bred, e.orth_bar hh x]
  exact (e.dom x.host).comap_cross hh d b rg.front_eq (orth_le ..)

private theorem mk_map_rmul_bar {D : W.C.Ob}
    {f : W.C.Back.Arr} (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (d : W.Bundle D)
    (rfd : f :ₒ v.bred h A ⟶ v.bred h D) (hu : U ≤ (v.bred h A).full) (y : W.BHost B Y) :
    (f * (v.bred h B).id).map (U ⊛ v.bar h B Y) = f.map U ⊛ v.bar h B Y := by
  have mf : f.map U ≤ (v.bred h D).full := by wt
  have s : f * (v.bred h B).id :ₒ (v.red h A * v.red h B).back ⟶
      (v.red h D * v.red h B).back := by rw [Ob.back_mul, Ob.back_mul, ← bred, ← bred, ← bred]; wt
  apply (orth_inj (s.tgt ▸ map_le_full ..) (rmul_le_back mf (bar_le ..))).mp
  rw [s.orth_map_front, orth_rect hu (bar_le ..), orth_rect mf (bar_le ..),
    rfd.orth_map_front, Arr.front_mul, front_id, front_bred, e.orth_bar hh y]
  exact (e.dom y.host).comap_cross' hh d a rfd.front_eq (orth_le ..)

private theorem mk_bar_mul (e : v.Extended) (hh : 0 ≤ h)
    (x : W.BHost A X) (y : W.BHost B Y) :
    v.bar h (A * B) (X * Y) = v.bar h A X ⊛ v.bar h B Y := by
  have a := e.dom x.host
  have b := e.dom y.host
  rw [bar, W.η.ob_mulT, orth_mul_cross x.le y.le, ← cyl, a.spec_cross hh b, ← red_mul_red,
    perp_cross (a.spec_le hh) (b.spec_le hh)]
  rfl

private theorem mk_bar_cross (e : v.Extended)
    (hh : 0 ≤ h) (x : W.BHost A X) (y : W.BHost B Y) :
    v.bar h (A * B) ((W.H A).cross (W.H B) X Y) =
      v.bar h A X ⊛ (v.bred h B).full ⊔ (v.bred h A).full ⊛ v.bar h B Y := by
  have a := e.dom x.host
  have b := e.dom y.host
  rw [bar, W.η.ob_mulT, H, H, orth_cross_mul x.le y.le, a.spec_mul hh b, ← red_mul_red,
    ← a.exchange hh y.bundle (b.spec_le hh),
    perp_inf, perp_mul_full (a.spec_le hh), perp_full_mul _ (b.spec_le hh)]
  rfl

variable (W) in
public theorem productRules : ProductRules W where
  bmass_bar_rmul := mk_bmass_bar_rmul
  bmass_rmul_bar := mk_bmass_rmul_bar
  bar_rmul_sup := mk_bar_rmul_sup
  sup_rmul_bar := mk_sup_rmul_bar
  map_bar_rmul := mk_map_bar_rmul
  map_rmul_bar := mk_map_rmul_bar
  bar_mul := mk_bar_mul
  bar_cross := mk_bar_cross

/-! ### Modification -/

private theorem orth_bar (hh : 0 ≤ h) (x : W.Regular A X) :
    (v.red h A).orth (v.bar h A X) = v.spec h A ((W.η.ob A).orth X) :=
  orth_perp ((x.reg.dom v).spec_le hh)

omit [BackAPI] [W.Strict] in
private theorem toward_eq (v : W.Place) (h A U) :
    v.toward h A U = v.qmod h A ((v.red h A).orth U) := rfl

omit [BackAPI] [W.Strict] in
private theorem cost_eq (W : Coh) (A X) :
    W.cost A X = W.qdeg A ((W.η.ob A).orth X) := rfl

variable (W) in
public theorem towardRules [RedRules W] : TowardRules W where
  bundle_toward v hh a _ := v.bundle_qmod hh a _
  below_toward v hh a _ := v.below_qmod hh a _
  H_toward v hh a _ := congrArg Ob.back (v.eta_qmod hh a _)
  r_toward v hh a _ := (v.below_qmod hh a _).r.symm
  regular_toward v hh a _ _ := by
    rw [toward_eq]
    constructor
    · intro x
      have r := (v.reg_qmod hh a _).mp x.reg
      have l := x.le
      rw [H] at l
      rw [v.eta_qmod hh a] at l r
      exact ⟨⟨a,l⟩,r⟩
    · intro x
      refine ⟨⟨v.bundle_qmod hh a _, ?_⟩, (v.reg_qmod hh a _).mpr ?_⟩
      · rw [H, v.eta_qmod hh a]; exact x.le
      · rw [v.eta_qmod hh a]; exact x.reg
  cost_toward v hh x _ := by
    rw [toward_eq, cost_eq, cost_eq, v.eta_qmod hh x.bundle,
      v.qdeg_qmod hh x.reg (orth_le ..), bmass,
      ← W.charge.gap_orth _ (bar_le ..), orth_bar hh x]
  toward_full v hh a := by rw [toward_eq, bred, orth_full, v.qmod_bot hh a]
  toward_mul_right v hh a hu b := by
    rw [toward_eq, toward_eq, ← v.rmul_full_bred hh hu, red_mul, orth_rmul_full hu]
    exact v.qmod_mul_full hh a b (orth_le ..)
  toward_mul_left v hh a b hv := by
    rw [toward_eq, toward_eq, ← v.full_bred_rmul hh _ hv, mul_red, orth_full_rmul _ hv]
    exact v.qmod_full_mul hh a b (orth_le ..)
  exists_toward_arr {h A B U V f} v hh a _ b _ hf l := by
    have t : v.redArr h f.front :ₒ v.red h B ⟶ v.red h A := by
      unfold redArr red; wt
    have p : W.Integral (v.toward h B V) (v.toward h A U) (W.η.arr f.front) := by
      rw [toward_eq, toward_eq,
        v.integral_qmod_iff hh (W.integral_eta b a hf.front_eq) (orth_le ..),
        W.lift_eta b a hf.front_eq]
      exact (t.map_le_orth_iff ..).mpr l
    obtain ⟨g,hg,e⟩ := p.lift
    exact ⟨g.back, hg.back, by rw [Harr, Harr, Arr.front_back, e]⟩

/-! ### Loss / charge -/

private def Spend (U V : W.C.Back.Cut) (r : ℝ) : Prop :=
  W.bmass.gap U V ≤ r ∧ (r ≤ 0 → U = V)

variable [RedRules W]

omit [W.Strict] in
private theorem spend (v : W.Place) (hh : 0 ≤ h) (A : W.C.Ob)
    (u : U ≤ (v.bred h A).full) (w : V ≤ (v.bred h A).full)
    {r : ℝ} (l : (v.red h A).orth U ≤ (v.red h A).orth V ∧
      W.charge ((v.red h A).orth V) - W.charge ((v.red h A).orth U) ≤ r) :
    Spend U V r := by
  have t : V ≤ U := (orth_le_orth_iff w).mp l.1
  have p : W.bmass U - W.bmass V ≤ r := by
    rw [bmass_orth u, bmass_orth w, sub_sub_sub_cancel_left]
    exact l.2
  exact ⟨by rwa [W.bmass.gap_of_ge t], fun n =>
    ((v.strict_bred hh A).eq_of_le u t (sub_nonpos.mp (p.trans n))).symm⟩

/-- Local defect paid at either end. -/
private def Paid (v : W.Place) (h : ℝ) (A B : W.C.Ob)
    (X Y : W.G.Back.Cut) (f : W.C.Back.Arr) (r : ℝ) : Prop :=
  Spend (v.bar h A X ⊓ (v.bredArr h f).comap (v.bar h B Y))
    (v.bar h A (X ⊓ (W.Harr f).comap Y)) r ∧
  Spend (v.bar h B (Y ⊔ (W.Harr f).map X))
    (v.bar h B Y ⊔ (v.bredArr h f).map (v.bar h A X)) r

variable {f : W.C.Back.Arr}

private theorem paid (v : W.Place) (hh : 0 ≤ h) (x : W.Regular A X) (y : W.Regular B Y)
    (hf : f :ₒ A.back ⟶ B.back) {r}
    (bound : v.cutDefect h f.front ((W.η.ob B).orth Y) ((W.η.ob A).orth X) ≤ r) :
    Paid v h A B X Y f r := by
  have a := y.reg.dom v
  have b := x.reg.dom v
  have g : W.η.arr f.front :ₒ W.η.ob B ⟶ W.η.ob A := by wt
  have l : v.redArr h f.front :ₒ v.red h B ⟶ v.red h A := by
    unfold redArr red; wt
  constructor
  · apply spend v hh A (by wt) (by wt)
    rw [orth_bar hh (x.inf (y.comap x.bundle hf)), orth_inf,
      bredArr, l.orth_comap, orth_bar hh x, orth_bar hh y,
      Harr, orth_inf, g.orth_comap, sup_comm (v.spec ..), sup_comm ((W.η.ob A).orth X)]
    exact ⟨v.cutDefect_sup_le hh hf.front_eq a b,
      (v.cutDefect_eq_sup hh hf.front_eq a b).ge.trans bound⟩
  · apply spend v hh B (by wt) (by wt)
    rw [orth_bar hh (y.sup (x.map y.bundle hf)), orth_sup _ (v.bar ..),
      bredArr, l.orth_map, orth_bar hh x, orth_bar hh y,
      Harr, orth_sup, g.orth_map]
    exact ⟨v.cutDefect_inf_le hh hf.front_eq a b,
      (v.cutDefect_eq_inf hh hf.front_eq a b).ge.trans bound⟩

omit [W.Strict] [RedRules W] in
private theorem cost_cutLoss (hf : f :ₒ A.back ⟶ B.back) (X Y : W.G.Back.Cut) :
    W.cost A X - W.cost A (X ⊓ (W.Harr f).comap Y) +
        W.cost B Y - W.cost B (Y ⊔ (W.Harr f).map X) =
      W.cutLoss f.front ((W.η.ob B).orth Y) ((W.η.ob A).orth X) := by
  have g : W.η.arr f.front :ₒ W.η.ob B ⟶ W.η.ob A := by wt
  simp only [cost_eq]
  rw [Harr, orth_inf, orth_sup, g.orth_comap, g.orth_map,
    sup_comm ((W.η.ob A).orth X), cutLoss_qdeg hf.front_eq]
  ring

private theorem paid_cost (v : W.Place) (hh : 0 ≤ h) (x : W.Regular A X) (y : W.Regular B Y)
    (hf : f :ₒ A.back ⟶ B.back) :
    Paid v h A B X Y f
      (W.cost A X - W.cost A (X ⊓ (W.Harr f).comap Y) +
        W.cost B Y - W.cost B (Y ⊔ (W.Harr f).map X)) :=
  paid v hh x y hf (by
    rw [cost_cutLoss hf]
    exact v.cutDefect_le_loss hh hf.front_eq y.reg x.reg)

omit [W.Strict] in
private theorem of_paid (hh : 0 ≤ h) (hf : f :ₒ A.back ⟶ B.back) (hu : U ≤ v.bar h A X)
    {r} (p : Paid v h A B X Y f r) :
    W.bmass.gap U (v.bar h A (X ⊓ (W.Harr f).comap Y)) -
      W.bmass.gap ((v.bredArr h f).map U) (v.bar h B Y) ≤ r := by
  have u := hu.trans (bar_le ..)
  rwₒ [W.bmass.gap_map, sub_le_iff_le_add']
  refine ((v.strict_bred hh A).gap_triangle u (inf_le_left.trans (bar_le ..)) _).trans
    (add_le_add ?_ p.1.1)
  rw [Charge.gap, ← inf_assoc, inf_of_le_left hu]
  exact le_rfl

private theorem mk_charge_many {ι : Type} {A B X Y}
    (x : W.Regular A X) (y : W.Regular B Y) {f} (hf : f :ₒ A.back ⟶ B.back)
    (I : Finset ι) (v : ι → W.Place)
    (cop : Set.Pairwise ↑I (fun i j => (v i).Coprime (v j)))
    (r : ι → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i)
    (U : ι → W.C.Back.Cut) (hu : ∀ i ∈ I, U i ≤ (v i).bar (r i) A X) :
    (∑ i ∈ I,
      (W.bmass.gap (U i) ((v i).bar (r i) A (X ⊓ (W.Harr f).comap Y)) -
        W.bmass.gap (((v i).bredArr (r i) f).map (U i)) ((v i).bar (r i) B Y))) ≤
      W.cost A X - W.cost A (X ⊓ (W.Harr f).comap Y) +
        W.cost B Y - W.cost B (Y ⊔ (W.Harr f).map X) := by
  rw [cost_cutLoss hf]
  exact (Finset.sum_le_sum fun i hi => of_paid (hr i hi) hf (hu i hi)
    (paid _ (hr i hi) x y hf le_rfl)).trans (sum_cutDefect_le I v r cop hr hf.front_eq y.reg x.reg)

private theorem mk_charge {f : W.C.Back.Arr}
    (rx : W.Regular A X) (ry : W.Regular B Y) (hf : f :ₒ A.back ⟶ B.back) (v : W.Place)
    (hh : 0 ≤ h) (hub : U ≤ v.bar h A X) :
    W.bmass.gap U (v.bar h A (X ⊓ (W.Harr f).comap Y)) -
      W.bmass.gap ((v.bredArr h f).map U) (v.bar h B Y) ≤
    W.cost A X - W.cost A (X ⊓ (W.Harr f).comap Y) +
      W.cost B Y - W.cost B (Y ⊔ (W.Harr f).map X) := by
  exact of_paid hh hf hub (paid_cost v hh rx ry hf)

private theorem mk_charge_map {f : W.C.Back.Arr} (rx : W.Regular A X)
    (b : W.Bundle B) (hf : f :ₒ A.back ⟶ B.back) (v : W.Place) (hh : 0 ≤ h) :
    W.bmass.gap (v.bar h B ((W.Harr f).map X))
        ((v.bredArr h f).map (v.bar h A X)) ≤
      W.cost A X - W.cost A (X ⊓ (W.Harr f).ker) -
        W.cost B ((W.Harr f).map X) := by
  simpa only [bot_sup_eq, comap_bot, v.bar_bot hh b, cost_bot, add_zero] using
    (paid_cost v hh rx b.regular_bot hf).2.1

private theorem spent_pair (v : W.Place) (hh : 0 ≤ h) (x : W.Regular A X) (y : W.Regular A Y) :
    Spend (v.bar h A X ⊓ v.bar h A Y) (v.bar h A (X ⊓ Y))
      (W.cost A X - W.cost A (X ⊓ Y) + W.cost A Y - W.cost A (X ⊔ Y)) ∧
    Spend (v.bar h A (X ⊔ Y)) (v.bar h A X ⊔ v.bar h A Y)
      (W.cost A X - W.cost A (X ⊓ Y) + W.cost A Y - W.cost A (X ⊔ Y)) := by
  have p := paid_cost v hh x y (f := A.back.id) (by wt)
  rwa [Paid, Harr_id, bredArr_id, map_id, map_id, comap_id, comap_id,
    inf_of_le_left x.le, inf_of_le_left y.le, inf_of_le_left (bar_le ..),
    inf_of_le_left (bar_le ..), sup_comm Y, sup_comm (v.bar h A Y)] at p

private theorem paid_free (v : W.Place) (hh : 0 ≤ h) (x : W.Free A X) (y : W.Free B Y)
    (hf : f :ₒ A.back ⟶ B.back) :
    Paid v h A B X Y f 0 := by
  simpa only [x.cost, y.cost, (x.inf (y.comap x.neutral hf)).cost,
    (y.sup (x.map y.neutral hf)).cost, add_zero, sub_zero] using
    paid_cost v hh x.toRegular y.toRegular hf

variable (W) in
public theorem chargeRules : ChargeRules W where
  charge_many := mk_charge_many
  charge := mk_charge
  charge_map := mk_charge_map
  charge_inf x y v hh := (spent_pair v hh x y).1.1
  charge_sup x y v hh := (spent_pair v hh x y).2.1
  bar_inf x y v hh :=
    ((spent_pair v hh x.toRegular y.toRegular).1.2 (by
      simp [x.cost, y.cost, (x.inf y).cost, (x.sup y).cost])).symm
  bar_sup x y v hh :=
    (spent_pair v hh x.toRegular y.toRegular).2.2 (by
      simp [x.cost, y.cost, (x.inf y).cost, (x.sup y).cost])
  bar_map x b hf v hh := by
    simpa only [v.bar_bot hh b.bundle, bot_sup_eq] using
      (paid_free v hh x b.free_bot hf).2.2 le_rfl
  bar_comap y a hf v hh := by
    have p := ((paid_free v hh a.free_full y hf).1.2 le_rfl).symm
    rwₒ [v.bar_full hh a.bundle, inf_of_le_right, inf_of_le_right] at p
    exact p

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
