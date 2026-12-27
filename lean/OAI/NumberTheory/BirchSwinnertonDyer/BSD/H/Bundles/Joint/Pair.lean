module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RealDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Cyl.Retains.Tensorize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Rectangle

/-!
# Array pairs and rectangle laws

* On homogeneous arrays, the cylinder and rectangle laws for lattice,
  size and degree (including a join formula) follow from the geometry
  and H2 maximal-height rectangle theorem.
* Extend these laws to the whole display by binary sum induction. This
  works because the relevant expressions themselves respect split direct
  sums on either side *separately* — it does not matter that there could
  be grade collisions or extra cuts on products.
* This gives a cylinder action with all cuts retained. Apply
  tensorization. Since it carries the same chart of seeds, it counts as
  another display; the same laws are now available on it.
  See `Display.exists_tensor`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.H.Bundles.Joint

open H2 SharedCat Opposite

section Homo

open _root_.Filter Filter Raw
variable {P : Places} {R : Rig} {S : HSystem P R}
  {A B : R} (z : Refs S A) (w : Refs S B)
  {x : Ind S A} {y : Ind S B} {r s : ℝ}
  (hx : S.h x.val = ↑r) (hy : S.h y.val = ↑s)
include hx hy

private lemma charge_rect :
    (z.ten w).charge (indRect x y).val =
      size y * z.charge x.val + size x * w.charge y.val := by
  classical
  obtain ⟨_,a,b,c⟩ := ((z.ten w).eventually_charge.and
    (z.eventually_charge.and w.eventually_charge)).exists
  rw [a,b,c,Jsum,Jsum,Jsum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Refs.ten_apply,S.J_indRect (by rw [hx]; simp) (by rw [hy]; simp)]
  ring

private lemma charge_cup :
    (z.ten w).charge (cup x y).val =
      (1-size y) * z.charge x.val + (1-size x) * w.charge y.val +
      size y * z.volume + size x * w.volume := by
  classical
  obtain ⟨_,a,⟨b,b'⟩,c,c'⟩ := ((z.ten w).eventually_charge.and
    ((z.eventually_charge.and z.eventually_volume).and
      (w.eventually_charge.and w.eventually_volume))).exists
  rw [a,b,c,b',c']
  simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Refs.ten_apply,cup_val,S.J_indUnion (by rw [hx]; simp) (by rw [hy]; simp)]
  ring

private lemma pay_cup :
    pay (z.ten w) (cup x y).val =
      ↑(wt (A ⊗ B) * ((1-size y)*(-r+z.charge x.val-z.volume) +
        (1-size x)*(-s+w.charge y.val-w.volume))) := by
  have px : 0 ≤ 1-size x := sub_nonneg.mpr (by simpa using size_mono (show x ≤ ⊤ from le_top))
  have py : 0 ≤ 1-size y := sub_nonneg.mpr (by simpa using size_mono (show y ≤ ⊤ from le_top))
  have h : S.h (cup x y).val = ↑((1-size y)*r + (1-size x)*s) := by
    rw [cup_val,S.h_indUnion (by rw [hx]; simp) (by rw [hy]; simp),
      hx,hy,Cost.nn_smul_coe px,Cost.nn_smul_coe py,WithTop.coe_add]
  rw [pay_real _ h,charge_cup z w hx hy,Refs.volume_ten]
  congr 1
  ring

private lemma pay_join :
    pay (z.ten w) (cup x y).val + pay (z.ten w) (indRect x y).val =
      pay (z.ten w) (indTenZero B x).val + pay (z.ten w) (indZeroTen A y).val := by
  have h : S.h (indRect x y).val = ↑(size y * r + size x * s) := by
    rw [S.h_indRect (by rw [hx]; simp) (by rw [hy]; simp),
      hx,hy,Cost.nn_smul_coe (size_nonneg x),Cost.nn_smul_coe (size_nonneg y),WithTop.coe_add]
  have h0 (C : R) : S.h (⊥ : Ind S C).val = ↑(0:ℝ) := by simp
  rw [pay_cup z w hx hy,pay_real _ h,charge_rect z w hx hy,Refs.volume_ten,
    ← cup_bot,← bot_cup,pay_cup z w hx (h0 B),pay_cup z w (h0 A) hy,
    ← WithBot.coe_add,← WithBot.coe_add]
  simp only [size_bot, Inds.val_bot,Refs.charge_zero]
  congr 1
  ring

end Homo

namespace Display

variable {P : Places} {R : Rig} {S : HSystem P R} {p : Seed S}
  (g : Display p) {X Y Z : p.C} {A B : Rᵒᵖ}

structure Cell (x : p.Mark X) (a b : Subobject (g.F.obj X)) (r : ℝ) : Prop where
  rect : g.deg x (a ⊓ b) = ↑r
  join : g.deg x (a ⊓ b) + g.deg x (a ⊔ b) = g.deg x a + g.deg x b

structure Pair (X Y : p.C) : Prop where
  bot : g.left (X := X) Y ⊥ = ⊥
  top : g.left (X := X) Y ⊤ = ⊤
  inf (a b) : g.left (X := X) Y (a ⊓ b) = g.left Y a ⊓ g.left Y b
  sup (a b) : g.left (X := X) Y (a ⊔ b) = g.left Y a ⊔ g.left Y b
  size (a b) : size (g.left Y a ⊓ g.right X b) = size a * size b
  cell {x : p.Mark X} {y : p.Mark Y} {a b} (ha : (g.deg x).Rat a) (hb : (g.deg y).Rat b) :
    g.Cell (p.mt.mul x y) (g.left Y a) (g.right X b)
      ((g.deg x).val a * SharedCat.size b + SharedCat.size a * (g.deg y).val b)

private lemma val_cut (z : M S A) (x : K S A) {r : ℝ}
    (h : S.h (core x).val = ↑r) :
    (g.deg (p.mark.app z)).val (g.cut x) =
      wt A.unop * (-r + Refs.charge z (core x).val - Refs.volume z) := by
  rw [Degree.val,deg_cut,pay_real _ h]
  rfl

private lemma pair_single (A B : Rᵒᵖ) : g.Pair (p.J.obj A) (p.J.obj B) where
  bot := by
    have h := g.cut_left B (⊥ : K S A)
    rw [L_bot,map_bot,map_bot] at h
    exact h.symm.unique (Pred.trans_bot g.F)
  top := by
    have h := g.cut_left B (⊤ : K S A)
    rw [L_top,map_top,map_top] at h
    exact h.symm.unique (Pred.trans_top g.F)
  inf a b := by
    obtain ⟨x,rfl⟩ := g.cut.surjective a
    obtain ⟨y,rfl⟩ := g.cut.surjective b
    have h := g.cut_left B (x ⊓ y)
    rw [L_inf,g.cut.map_inf,g.cut.map_inf] at h
    exact h.symm.unique ((g.cut_left ..).inf (g.cut_left ..)).symm
  sup a b := by
    obtain ⟨x,rfl⟩ := g.cut.surjective a
    obtain ⟨y,rfl⟩ := g.cut.surjective b
    have h := g.cut_left B (x ⊔ y)
    rw [L_sup,g.cut.map_sup,g.cut.map_sup] at h
    exact h.symm.unique ((g.cut_left ..).sup (g.cut_left ..)).symm
  size a b := by
    obtain ⟨x,rfl⟩ := g.cut.surjective a
    obtain ⟨y,rfl⟩ := g.cut.surjective b
    rw [← ((g.cut_left B x).inf (g.cut_right A y)).size_eq,
      ← g.cut.map_inf,size_cut,size_cut,size_cut,mass_rect]
  cell {z w a b} ha hb := by
    obtain ⟨z,rfl⟩ := p.mark.app.surjective z
    obtain ⟨w,rfl⟩ := p.mark.app.surjective w
    obtain ⟨x,rfl⟩ := g.cut.surjective a
    obtain ⟨y,rfl⟩ := g.cut.surjective b
    obtain ⟨r,hx⟩ := Cost.get ((g.rat_cut ..).mp ha)
    obtain ⟨s,hy⟩ := Cost.get ((g.rat_cut ..).mp hb)
    have m := p.mt_spec.mul z w
    have l := g.cut_left B x
    have k := g.cut_right A y
    constructor
    · rw [← g.deg_trans m (l.inf k), ← g.cut.map_inf,deg_cut,
        g.val_cut z x hx,g.val_cut w y hy,size_cut,size_cut,mass,mass,size_K,size_K,
        core_inf,core_L,core_R]
      erw [pay_cup z w hx hy,wt_tensor]
      congr 1
      ring
    · rw [← g.deg_trans m (l.inf k), ← g.deg_trans m (l.sup k),
        ← g.deg_trans m l, ← g.deg_trans m k, ← g.cut.map_inf, ← g.cut.map_sup,
        deg_cut,deg_cut,deg_cut,deg_cut,core_inf,core_sup,core_L,core_R]
      exact pay_join z w hx hy

lemma val_split {s : SumFrame X Y Z} {x y z a b c}
    (h : p.m.Split s x y z) (k : g.Pcut.Split s a b c) (r : (g.deg z).Rat c) :
    (g.deg z).val c = (g.deg x).val a + (g.deg y).val b := by
  obtain ⟨l,u⟩ := (g.rat_split h k).mp r
  rw [← WithBot.coe_eq_coe,r.coe,WithBot.coe_add,l.coe,u.coe,g.deg_split h k]

variable {g} {s : SumFrame X Y Z}

private lemma Cell.split {x y z a b c d e f r r'}
    (h : g.Cell x a d r) (k : g.Cell y b e r')
    (m : p.m.Split s x y z) (l : g.Pcut.Split s a b c) (u : g.Pcut.Split s d e f) :
    g.Cell z c f (r+r') where
  rect := by rw [g.deg_split m (l.inf u),h.rect,k.rect,WithBot.coe_add]
  join := by
    rw [g.deg_split m (l.inf u),g.deg_split m (l.sup u),g.deg_split m l,g.deg_split m u,
      add_add_add_comm,h.join,k.join,add_add_add_comm]

variable (g) {W : p.C}

lemma splitLeft (W : p.C) {a b c} (h : g.Pcut.Split s a b c) :
    g.Pcut.Split (s.right W) (g.left W a) (g.left W b) (g.left W c) :=
  g.tensor.right h ⊤

lemma splitRight (s : SumFrame X Y Z) (a : Subobject (g.F.obj W)) :
    g.Pcut.Split (s.left W) (g.left X a) (g.left Y a) (g.left Z a) :=
  g.tensor.left a (Pred.split_top g.F)

variable {g}

lemma right_split (W : p.C) {a b c} (h : g.Pcut.Split s a b c) :
    g.Pcut.Split (s.left W) (g.right W a) (g.right W b) (g.right W c) :=
  g.tensor.left ⊤ h

lemma right_dist (g : Display p) (s : SumFrame X Y Z) (a : Subobject (g.F.obj W)) :
    g.Pcut.Split (s.right W) (g.right X a) (g.right Y a) (g.right Z a) :=
  g.tensor.right (Pred.split_top g.F) a

private lemma combine_left (s : SumFrame X Y Z)
    (m : p.m.Clear s) (k : g.Pcut.Clear s) (u : g.Pair X W) (v : g.Pair Y W) :
    g.Pair Z W where
  bot := by
    have h := g.splitLeft W (s := s) (Pred.split_bot _)
    rw [u.bot,v.bot] at h
    exact h.unique (Pred.split_bot _)
  top := by
    have h := g.splitLeft W (s := s) (Pred.split_top _)
    rw [u.top,v.top] at h
    exact h.unique (Pred.split_top _)
  inf a b := by
    obtain ⟨_,_,x⟩ := k a
    obtain ⟨_,_,y⟩ := k b
    have h := g.splitLeft W (x.inf y)
    rw [u.inf,v.inf] at h
    exact h.unique ((g.splitLeft W x).inf (g.splitLeft W y))
  sup a b := by
    obtain ⟨_,_,x⟩ := k a
    obtain ⟨_,_,y⟩ := k b
    have h := g.splitLeft W (x.sup y)
    rw [u.sup,v.sup] at h
    exact h.unique ((g.splitLeft W x).sup (g.splitLeft W y))
  size a b := by
    obtain ⟨_,_,x⟩ := k a
    rw [((g.splitLeft W x).inf (g.right_dist s b)).size_eq,u.size,v.size,x.size_eq,add_mul]
  cell {z w a b} ha hb := by
    obtain ⟨_,_,d⟩ := m z
    obtain ⟨_,_,x⟩ := k a
    obtain ⟨h,i⟩ := (g.rat_split d x).mp ha
    rw [g.val_split d x ha,x.size_eq,add_mul,add_mul,add_add_add_comm]
    exact (u.cell h hb).split (v.cell i hb) (p.mt.right d w) (g.splitLeft W x)
      (g.right_dist s b)


private lemma combine_right (s : SumFrame X Y Z)
    (m : p.m.Clear s) (k : g.Pcut.Clear s) (u : g.Pair W X) (v : g.Pair W Y) :
    g.Pair W Z where
  bot := by
    have h := g.splitRight (W := W) s ⊥
    rw [u.bot,v.bot] at h
    exact h.unique (Pred.split_bot _)
  top := by
    have h := g.splitRight (W := W) s ⊤
    rw [u.top,v.top] at h
    exact h.unique (Pred.split_top _)
  inf a b := by
    have h := g.splitRight s (a ⊓ b)
    rw [u.inf,v.inf] at h
    exact h.unique ((g.splitRight s a).inf (g.splitRight s b))
  sup a b := by
    have h := g.splitRight s (a ⊔ b)
    rw [u.sup,v.sup] at h
    exact h.unique ((g.splitRight s a).sup (g.splitRight s b))
  size a b := by
    obtain ⟨_,_,x⟩ := k b
    rw [((g.splitRight s a).inf (right_split W x)).size_eq,u.size,v.size,x.size_eq,mul_add]
  cell {w z a b} ha hb := by
    obtain ⟨_,_,d⟩ := m z
    obtain ⟨_,_,x⟩ := k b
    obtain ⟨h,i⟩ := (g.rat_split d x).mp hb
    rw [g.val_split d x hb,x.size_eq,mul_add,mul_add,add_add_add_comm]
    exact (u.cell ha h).split (v.cell ha i) (p.mt.left w d) (g.splitRight s a)
      (right_split W x)

variable (g)

lemma pair (X Y : p.C) : g.Pair X Y := by
  revert X
  refine g.induct _ ?_ (fun s => combine_left s)
  intro A
  revert Y
  exact g.induct _ (g.pair_single A) (fun s => combine_right s)

/-! ## Realization of the tensor -/

def cyl : Cyl g.F where
  left := g.left
  left_bot X Y := (g.pair X Y).bot
  left_top X Y := (g.pair X Y).top
  left_inf _ := (g.pair _ _).inf
  left_sup _ := (g.pair _ _).sup
  left_maps _ _ _ h := g.tensor.carry h (Subobject.MapsTo.top ..)
  left_unit a := by
    have h := g.tensor.unit a
    rw [tensor_one] at h
    exact h.push_eq
  left_assoc {X} Y Z a := by
    have e : g.tensor.mul (A := Y) (B := Z) ⊤ ⊤ = ⊤ := (g.pair Y Z).top
    have h := g.tensor.assoc (A := X) (B := Y) (T := Z) a ⊤ ⊤
    rw [e] at h
    exact h.push_eq

lemma cyl_right (X : p.C) (b : Subobject (g.F.obj Y)) :
    g.cyl.right X b = g.right X b :=
  (g.tensor.braid b ⊤).push_eq

lemma len_single (A : Rᵒᵖ) : len (g.F.obj (p.J.obj A)) = wt A.unop := by
  simpa using g.size_cut (⊤ : K S A)

lemma len_unit : len (g.F.obj (𝟙_ _)) = 1 := by
  rw [len_iso (g.F.mapIso (Functor.Monoidal.εIso p.J)),len_single]
  exact wt_unit _

lemma retains : g.cyl.Retains (fun _ => Set.univ) where
  closed _ := isClosed_univ
  bot _ := trivial
  top _ := trivial
  sup _ _ := trivial
  inf _ _ := trivial
  pull _ _ _ := trivial
  left _ _ _ := trivial
  len_unit := g.len_unit
  size_rect _ _ := by
    rw [Cyl.rect,cyl_right]
    exact (g.pair ..).size ..

/-- The display also comes with actual tensor on G. -/
structure WithTensor where
  [mon : MonoidalCategory g.G]
  [sym : SymmetricCategory g.G]
  [tex : TensorExact g.G]
  [mult : Length.Multiplicative g.G]
  [braid : g.F.Braided]
  leftCut_eq {X : p.C} (Y : p.C) (a : Subobject (g.F.obj X)) : leftCut g.F Y a = g.left Y a
  rightCut_eq (X : p.C) {Y : p.C} (b : Subobject (g.F.obj Y)) : rightCut g.F X b = g.right X b

variable {g} (t : g.cyl.Tensorization) (h : t.cuts = fun _ => Set.univ)

def refreshIso (h : t.cuts = fun _ => Set.univ) :
    Subobject (t.E.obj X) ≃o Subobject (g.F.obj X) where
  toEquiv := Equiv.ofBijective t.cut ⟨t.cut_injective,fun a =>
    show a ∈ t.cuts X by rw [h]; trivial⟩
  map_rel_iff' := t.cut_le_cut

lemma refreshCut (a : Subobject (g.F.obj X)) : t.cut ((refreshIso t h).symm a) = a :=
  (refreshIso t h).apply_symm_apply a

def refresh (h : t.cuts = fun _ => Set.univ) : Display p where
  G := t.G
  F := t.E
  chart :=
    { sub := g.chart.sub.trans (refreshIso t h).symm
      carry_iff := by
        intros
        rw [g.chart.carry_iff,← t.cut_le_cut, t.cut_push]
        simp only [OrderIso.trans_apply,refreshCut] }
  sz x := by rw [← t.size_cut]; erw [refreshCut t h]; exact g.sz x
  generates := t.subquot

lemma refreshMul (a : Subobject (t.E.obj X)) (b : Subobject (t.E.obj Y)) :
    t.cut ((refresh t h).tensor.mul a b) = g.tensor.mul (t.cut a) (t.cut b) :=
  refreshCut t h (g.tensor.mul (t.cut a) (t.cut b))

def refreshTensor : WithTensor (refresh t h) where
  mon := t.monoidal
  sym := t.symmetric
  tex := t.tensorExact
  mult := t.multiplicative
  braid := t.braided
  leftCut_eq {X} Y a := by
    refine t.cut_injective ((t.cut_leftCut Y a).trans
      ((congrArg (g.tensor.mul (t.cut a)) (t.cut_top (X := Y))).symm.trans
        (refreshMul t h a ⊤).symm))
  rightCut_eq X {Y} b := by
    refine t.cut_injective ((t.cut_rightCut X b).trans ((g.cyl_right ..).trans
      ((congrArg (fun z => g.tensor.mul z (t.cut b)) (t.cut_top (X := X))).symm.trans
        (refreshMul t h ⊤ b).symm)))

theorem exists_tensor (p : Seed S) :
    ∃ g : Display p, Nonempty g.WithTensor := by
  obtain ⟨g⟩ := p.display
  obtain ⟨t,h⟩ := g.retains.tensorize
  exact ⟨_, ⟨refreshTensor t h⟩⟩

end Display
end BSD.H.Bundles.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
