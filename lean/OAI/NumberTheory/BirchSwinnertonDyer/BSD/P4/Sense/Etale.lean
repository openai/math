module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.EtaFixed
public import OAI.NumberTheory.BirchSwinnertonDyer.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.LatticeMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Zoom

/-!
# Étale coherence and integral lift criterion

We evaluate on total spaces in fixed étale coordinates at each leg.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open Space Function LegTwist

variable (x y : Wrd I)
variable (r : Obj S.P ⥤ AddCommGrpCat)

private def ey (l k) (hk : (S.grid x l).Clears k) (a : x.ι) :
    test (S.X x) r →+ test S.mat r where
  toFun v := testMap ((S.fixed x l).out k hk a) r (Patch.zoom _ r (LegTwist.slice l) v)
  map_zero' := by simp
  map_add' := by intros; simp

private theorem detect (r : TestAb S.P) {u v : test (S.X x) (Obj.eval r)}
    (h : ∀ l, ∃ k hk, ∀ a, S.ey x (Obj.eval r) l k hk a u = S.ey x (Obj.eval r) l k hk a v) :
    u = v := by
  suffices ∀ l, Patch.zoom (S.X x) (Obj.eval r) (LegTwist.slice l) u =
      Patch.zoom _ _ _ v from test_ext fun t i =>
        congrArg (testRead _ _ t.twist i) (this t.leg)
  intro l
  obtain ⟨k,hk,ha⟩ := h l
  exact ((S.fixed x l).patch k hk r).injective (pi_ext ha)


private theorem ey_stitch {s : Type} [Fintype s] [DecidableEq s]
    {B : Grid I S.per s} (η : Splice (S.sky y) (S.sky x) B)
    (l) (e : s × y.ι ≃ x.ι)
    (z : Stitch (η.pull (LegTwist.slice l) S.unet) (S.fixed y l) (S.fixed x l) e)
    (k hk m hm a b v) :
    S.ey y r l m hm b (testMap (η.out k hk a) r v) =
      S.ey x r l (k + m) (z.clear hk hm) (e (a,b)) v := by
  have p := zoom_map r (LegTwist.slice l) (LegTwist.slice l)
    (η.out k hk a) ((η.pull (LegTwist.slice l) S.unet).out k hk a)
    (fun t => (S.unet.add_cost _ k t).symm) (fun _ => rfl) v
  dsimp only [ey, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  erw [p, ← Map.comp_apply, ← testMap_comp, z.out,
    testMap_relax_eq _ _ (by rw [Net.cost_add]; rfl)]

private theorem ey_eta (l k hk m hm a b v) :
    S.ey 1 r l m hm b (testMap ((S.eta x).out k hk a) r v) =
      S.ey x r l (k+m) ((S.stitch_eta_fixed x l).clear hk hm) a v :=
  S.ey_stitch x 1 r _ _ _ (S.stitch_eta_fixed x l) k hk m hm a b v

private theorem ey_congr (l k k' hk hk' a v) (e : k = k') :
    S.ey x r l k hk a v = S.ey x r l k' hk' a v := by
  subst k'; rfl

theorem stitch_eta_impl :
    Stitch (S.attach x y) (S.eta y) (S.eta (x*y)) (Equiv.refl _) := by
  refine ⟨rfl, fun k hk m hm hkm a b => testMap_ext fun q => Map.ext fun v => ?_⟩
  rw [testMap_relax_eq _ _ (by rw [Net.cost_add]; rfl), testMap_comp, Map.comp_apply]
  refine S.detect 1 q fun l => ?_
  obtain ⟨n,hn⟩ := (S.grid 1 l).clear
  refine ⟨n,hn,fun c => ?_⟩
  refine (S.ey_eta y _ l m hm n hn b c _).trans ?_
  refine Eq.trans ?_ (S.ey_eta (x*y) _ l _ hkm n hn (a,b) c v).symm
  refine (S.ey_stitch _ _ _ _ _ _ (S.stitch_attach_fixed x y l) k hk _ _ a b v).trans ?_
  exact S.ey_congr _ _ _ _ _ _ _ _ _ (add_assoc ..).symm

/-- At zero clearance the empty coefficient insertion is the identity. -/
private theorem eta_zero (h : (S.basis 1).Clears 0) (a) :
    (S.eta 1).out 0 h a = (Sat.id _).relax (S.net.cost 0).2 := by
  refine testMap_ext fun q => Map.ext fun v => ?_
  rw [testMap_relax_eq _ _ (by rw [Net.cost_zero]; rfl), testMap_id, Map.id_apply]
  refine S.detect 1 q fun l => ?_
  obtain ⟨n,hn⟩ := (S.grid 1 l).clear
  refine ⟨n,hn,fun b => ?_⟩
  rw [S.ey_eta]
  exact S.ey_congr _ _ _ _ _ _ _ _ _ (zero_add _)

theorem eta_one_impl (k hk a) :
    (S.eta 1).out k hk a = (Sat.id _).relax (S.net.cost k).2 := by
  erw [← Splice.relax_out _ (show 0 ≤ k from fun _ => Nat.zero_le _) Grid.Clears.one,
      S.eta_zero]
  rfl

variable {l : I → Leg}

private theorem test_promote {d e} (h : d ≤ e) (k hd he a v) :
    testMap ((S.fixed x e).out k he a) r (testNat (promote (S.X x) h) r v) =
      testMap ((S.fixed x d).out k hd a) r v := by
  erw [← Map.comp_apply, ← testMap_prepend, S.promote_fixed x h _ hd he]

/-- f has leg fee l, relax to L to step from d to e on legs;
then read its action in fixed étale coordinates via the tight slice. -/
private theorem ey_relax (f : Sat (S.X x) (S.X y) (legs l))
    {L} (h : l ≤ L) (d e : I → Leg) (he : d + L = e)
    (k hke a v) :
    S.ey y r e k hke a (testMap (f.relax (legs.monotone' h)) r v) =
      testMap ((S.fixed y (d+l)).out k
        (S.clears_grid y ((add_le_add_right h d).trans he.le) hke) a) r
        (testNat (f.slice (show d + l ≤ d + l from le_rfl)).nat r
          (Patch.zoom _ r (LegTwist.slice d) v)) := by
  subst e
  have hle : d + l ≤ d + L := add_le_add_right h _
  have p := zoom_map r (LegTwist.slice d) (LegTwist.slice (d+L))
    (f.relax (legs.monotone' h)) (f.slice hle)
    (fun _ => rfl) (fun _ => rfl) v
  refine (congrArg (testMap ((S.fixed y (d+L)).out k hke a) r) p).trans ?_
  refine Eq.trans ?_ (S.test_promote y r hle k _ hke a _)
  refine congrArg (testMap ((S.fixed y (d+L)).out k hke a) r) ?_
  rw [← f.slice_post le_rfl hle, testMap_append, Map.comp_apply, testNat_nat]
  rfl

private theorem ey_shift (L : I → Leg) (hL : 0 ≤ L)
    (d e) (he : d + L = e) (k hd hke a v) :
    S.ey x r e k hke a ((test (S.X x) r).shift ⟨legs L,map_nonneg _ hL⟩ v) =
      S.ey x r d k hd a v := by
  have h : d ≤ e := (le_add_of_nonneg_right hL).trans he.le
  subst e
  have p := zoom_map r (LegTwist.slice d) (LegTwist.slice (d+L))
    ((Sat.id (S.X x)).relax (map_nonneg legs hL))
    (Sat.ofNat (promote (S.X x) h))
    (fun _ => rfl) (fun t => by
      rw [Sat.ofNat_app]
      exact (promote_sheet_map (S.X x) h _)) v
  exact (congrArg (testMap ((S.fixed x (d+L)).out k hke a) r) p).trans
    (S.test_promote x r h k hd hke a _)


variable (F : Matrix y.ι x.ι ℤ) (l)

private def LatticeCondition : Prop :=
  ∀ i, (((S.grid y l i)⁻¹).val * F.castInt S.per.L * (S.basis x i).val).Descends
    S.per.incl

private theorem fixed_lift (h : S.LatticeCondition x y l F) (d) :
    ∃ f, (S.fixed x d).ByInt (S.fixed y (d+l)) F f := by
  apply Splice.exists_byInt
  intro i
  obtain ⟨W,hW⟩ := h i
  have e : F.castInt S.per.L * (S.basis x i).val =
      (S.grid y l i).val * W.map S.per.incl := by
    rw [hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  refine ⟨W, ?_⟩
  rw [S.grid_val, Matrix.mul_smul]
  change _ • (F.castInt _ * _) = _
  rw [e, ← Matrix.smul_mul, add_comm d, S.grid_add]
  rfl

private theorem test_lift [r.Additive] (d e)
    (f) (hf : (S.fixed x d).ByInt (S.fixed y e) F f)
    (k hd he b v) :
    testMap ((S.fixed y e).out k he b) r (testNat f r v) =
      ∑ a, F b a • testMap ((S.fixed x d).out k hd a) r v :=
  calc
    _ = testMap (∑ a, F b a • (S.fixed x d).out k hd a) r v := by
      rw [← Map.comp_apply, ← testMap_prepend, hf k he hd]
    _ = _ := by rw [← testMapAdd_apply, map_sum, Map.sum_apply]; simp only [map_zsmul, Map.zsmul_apply, testMapAdd_apply]


private def CarriesF (f : Sat (S.X x) (S.X y) (legs l)) : Prop :=
  ∀ d, (S.fixed x d).ByInt (S.fixed y (d+l)) F
    (f.slice (show d+l ≤ d+l from le_rfl)).nat

private theorem exists_fixed_lift (h : S.LatticeCondition x y l F) :
    ∃ f, S.CarriesF x y l F f := by
  choose f hf using S.fixed_lift x y l F h
  have nat {d e} (p : d ≤ e) :
      promote (S.X x) p ≫ f e =
        f d ≫ promote (S.X y) (add_le_add_left p _) := by
    obtain ⟨k,hx,hy⟩ : ∃ k, (S.grid x e).Clears k ∧ (S.grid y (e+l)).Clears k :=
      let ⟨i,hi⟩ := (S.grid x e).clear
      let ⟨j,hj⟩ := (S.grid y (e+l)).clear
      ⟨i+j,hi.mono le_self_add,hj.mono le_add_self⟩
    have hx' := S.clears_grid x p hx
    have hy' := S.clears_grid y (add_le_add_left p l) hy
    refine testNat_ext fun q => Map.ext fun z =>
      ((S.fixed y (e+l)).patch k hy q).injective (pi_ext fun b => ?_)
    rw [proj_testCol, proj_testCol, testNat_comp, testNat_comp, Map.comp_apply, Map.comp_apply]
    refine Eq.trans (S.test_lift _ _ _ _ _ _ _ (hf e) k hx hy b _) ?_
    refine Eq.trans ?_ (S.test_promote y _ (add_le_add_left p l) k hy' hy b _).symm
    refine Eq.trans ?_ (S.test_lift _ _ _ _ _ _ _ (hf d) k hx' hy' b z).symm
    exact Finset.sum_congr rfl fun a _ => congrArg (_ • ·) (S.test_promote x _ p k hx' hx a z)
  let g d := Sat.ofNat (f d)
  have ng {d e} (p : d ≤ e) :
      (g e).prepend (promote (S.X x) p) =
        (g d).append (promote (S.X y) (add_le_add_left p l)) := by
    refine testMap_ext fun q => ?_
    unfold g
    rw [testMap_prepend, testMap_append, testMap_ofNat, testMap_ofNat,
      ← testNat_comp, ← testNat_comp, nat]
  refine ⟨Sat.ofSheets _ (· + l) (fun _ => rfl) g ng, fun d => ?_⟩
  rw [Sat.slice_ofSheets]
  dsimp only [g]
  rw [Sat.nat_ofNat]
  exact hf d

private theorem ey_lift [r.Additive] (f) (hf : S.CarriesF x y l F f)
    (L : I → Leg) (hl : l ≤ L) (d e) (he : d + L = e) (k hx hy b v) :
    S.ey y r e k hy b (testMap (f.relax (legs.monotone' hl)) r v) =
      ∑ a, F b a • S.ey x r d k hx a v :=
  (S.ey_relax x y r f hl d e he k hy b v).trans
    (S.test_lift x y r F d _ _ (hf d) k hx _ b _)

private theorem loomStep [r.Additive] (f) (hf : S.CarriesF x y l F f)
    (L : I → Leg) (hL : 0 ≤ L) (hl : l ≤ L)
    (k) (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears k) (b v)
    (d e) (he : d + L = e) (m hm c) :
    S.ey 1 r e m hm c
      (testMap ((S.eta y).out k hy b) r (testMap (f.relax (legs.monotone' hl)) r v)) =
    S.ey 1 r e m hm c
      ((test (S.X 1) r).shift ⟨legs L,map_nonneg _ hL⟩
        (testMap (∑ a, F b a • (S.eta x).out k hx a) r v)) := by
  have hm' := S.clears_grid 1 ((le_add_of_nonneg_right hL).trans he.le) hm
  refine (S.ey_eta y r e k hy m hm b c _).trans ?_
  refine (S.ey_lift x y r l F f hf L hl d e he (k+m)
    ((S.stitch_eta_fixed x d).clear hx hm') _ b v).trans ?_
  refine Eq.trans ?_ (S.ey_shift 1 r L hL d e he m hm' hm c _).symm
  rw [← testMapAdd_apply, map_sum, Map.sum_apply, map_sum]
  simp only [map_zsmul, Map.zsmul_apply, testMapAdd_apply]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg (_ • ·) (S.ey_eta x r d k hx m hm' a c v).symm

theorem exists_global_impl
    (h : ∀ i, (((S.grid y l i)⁻¹).val * F.castInt S.per.L * (S.basis x i).val).Descends
      S.per.incl) :
    ∃ f : Sat (S.X x) (S.X y) (LegTwist.legs l),
      ∀ (L : I → Leg) (hL : 0 ≤ L) (hl : l ≤ L)
        (k) (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears k) (b),
      (f.relax (OrderHomClass.monotone LegTwist.legs hl)).comp ((S.eta y).out k hy b) =
        (∑ a, F b a • (S.eta x).out k hx a).relax
          (le_add_of_nonneg_left (map_nonneg LegTwist.legs hL)) := by
  obtain ⟨f,hf⟩ := S.exists_fixed_lift x y l F h
  refine ⟨f,fun L hL hl k hx hy b => testMap_ext fun q => Map.ext fun v => ?_⟩
  rw [testMap_comp, Map.comp_apply]
  have h0 : 0 ≤ (legs L : STw p I) := map_nonneg _ hL
  have h1 : (S.net.cost k).val ≤ legs L + (S.net.cost k).val :=
    le_add_of_nonneg_left h0
  rw [testMap_relax _ h1, Map.comp_apply,
    show Cut.ofLE h1 = ⟨legs L,h0⟩ from Subtype.ext (add_sub_cancel_right ..)]
  refine S.detect 1 q fun e => ?_
  obtain ⟨m,hm⟩ := (S.grid 1 e).clear
  exact ⟨m,hm, S.loomStep x y _ l F f hf L hL hl k hx hy b v (e-L) e
    (sub_add_cancel ..) m hm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
