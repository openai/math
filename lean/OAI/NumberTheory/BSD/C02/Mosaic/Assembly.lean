module

public import OAI.NumberTheory.BSD.C02.Mosaic.Products
public import OAI.NumberTheory.BSD.C02.Launch.RawLaunch
public import OAI.NumberTheory.BSD.C03.Realize.Laws

/-!
# Assembling the raw data

We take both our tile systems and realize the first (generic)
by a Replica, i.e. a full stage with tensor structure acting
on cuts as the generic rectangles. This file transports our
laws on tiles to this setting, obtaining raw data with laws.

We check the structural iso requirements by showing that these
are precisely the corresponding incidence isos on shapes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G
namespace Shape.Inc

variable {F : Frame} {x y z : Shape F}

theorem inv_ext {i j : (seed F).Iso x y} (h : i.inv = j.inv) : i = j :=
  congrArg ShaFiniteness.AddSeed.Iso.symm (show i.symm = j.symm from ShaFiniteness.AddSeed.Iso.ext h)

theorem pair_pr {f : Hom x y} {g : Hom x z} {e : Inc (y.sum z) x}
    (hl : f = ((inl y z).trans e).pr) (hr : g = ((inr y z).trans e).pr) :
    (seed F).pair f g = e.pr := by
  rw [hl,hr,pr_trans,pr_trans]; exact (seed F).pair_proj e.pr

theorem prodComm (x y : Shape F) :
    (seed F).prodComm x y = (sumSwap x y).iso (.sumSwap x y) :=
  inv_ext (pair_pr (by rw [inl_sumSwap]; rfl) (by rw [inr_sumSwap]; rfl))

theorem prodAssoc (x y z : Shape F) :
    (seed F).prodAssoc x y z = (sumAssoc x y z).iso (.sumAssoc x y z) := by
  apply inv_ext
  apply pair_pr (y:=x.sum y)
  · apply pair_pr
    · rw [inl_inl_sumAssoc]; rfl
    · rw [inr_inl_sumAssoc,pr_trans]; rfl
  · rw [inr_sumAssoc,pr_trans]; rfl

def revIso (e : Inc x y) (he : e.Onto) := (e.inv he).iso he.inv

theorem revHom (e : Inc x y) (he : e.Onto) : (e.revIso he).hom = e.pr := hom_inv he

theorem distL (x y z : Shape F) :
    (seed F).distL x y z = (boxSum x y z).revIso (.boxSum x y z) := by
  apply ShaFiniteness.AddSeed.Iso.ext
  rw [revHom]
  apply pair_pr (y:=x.box y) (z:=x.box z)
  · rw [inl_boxSum,pr_box,pr_id]; rfl
  · rw [inr_boxSum,pr_box,pr_id]; rfl

theorem distR (x y z : Shape F) :
    (seed F).distR x y z = (sumBox x y z).revIso (.sumBox x y z) := by
  apply ShaFiniteness.AddSeed.Iso.ext
  rw [revHom]
  apply pair_pr (y:=x.box z) (z:=y.box z)
  · rw [inl_sumBox,pr_box,pr_id]; rfl
  · rw [inr_sumBox,pr_box,pr_id]; rfl

abbrev scale (F : Frame) {r : ℝ} (hr : 0 < r) := one (F:=F) ⟨F.unit,r,hr⟩

variable (F) {r : ℝ}

def evalScale (hr : 0 < r) :
    Inc ((scale F hr).box (scale F (inv_pos.mpr hr))) (Shape.unit F) where
  idx := (Equiv.prodPUnit Unit).toEmbedding
  mv _ := ⟨F.unitor F.unit,mul_inv_cancel₀ hr.ne'⟩

theorem braid_scale (hr : 0 < r) :
    (seed F).braid (scale F hr) (scale F hr) = .refl _ := by
  apply ShaFiniteness.AddSeed.Iso.ext
  have h : braid (scale F hr) (scale F hr) = id _ := by
    refine via_gate (fun _ => rfl) (fun _ => ?_)
    change F.swap F.unit F.unit = F.id _
    exact F.faithful (fun w _ => (F.eval (F.unitor _) w).injective (Subsingleton.elim ..))
  exact (congrArg hom h).trans (hom_id _)

theorem divisible (x : Shape F) (n : ℕ) :
    ∃ f : Hom x x, (n+1) • f = identity x := by
  let q : ℚ := ((n+1 : ℕ) : ℚ)
  have h : q ≠ 0 := by unfold q; positivity
  refine ⟨q⁻¹ • identity x, ?_⟩
  simpa only [q,Nat.cast_smul_eq_nsmul] using smul_inv_smul₀ h (identity x)

end Shape.Inc

open HeckeWeil.AR Shape Realize

namespace Kit
variable {V : Type} {ν : V → ℝ} (K : Kit ν) (P : K.G.Replica)
  {x y : Shape K.F} {a b : Atom K.F} {I J : Slots}

theorem pullSpec {A B T : Type*} [RankLat A] [RankLat B] [ShiftLat T]
    (e : B ≃o A) (he : ∀ X, len (e X) = len X) (s : A → ℝ → T) (hs : IsSpec s) :
    IsSpec (fun X => s (e X)) where
  rate := by rw [hs.rate, ← len_top, ← len_top, ← map_top e,he]
  nonpos _ _ ht := hs.nonpos _ ht
  mono h := hs.mono (e.monotone h)
  bot t := by rw [map_bot,hs.bot]
  top ht := by rw [map_top,hs.top ht]
  len _ _ ht := by rw [hs.len _ ht,he]
  inf_anchor X := hs.inf_anchor (e X)
  sup_anchor X := hs.sup_anchor (e X)

theorem len_uncut (X : P.Cut x) : len (P.cut.symm X) = len X := by
  rw [← P.len_cut (P.cut.symm X),P.cut.apply_symm_apply]

def con (x : Shape K.F) : Console ν (P.Cut x) where
  pos := K.S.pos
  Lat v := (K.L v).Pt x
  capped := Scores.capped _
  spec v X := K.spec v (P.cut.symm X)
  isSpec v := pullSpec P.cut.symm (K.len_uncut P) _ (K.isSpec v)

@[implicit_reducible]
def shaped : Shaped ν K.F where
  G := P.G
  model := P.M
  con := K.con P
  h _ X := K.h (P.cut.symm X)
  latProd {_ _ v} := (K.L v).pair
  latTens {_ _ v} := (K.L v).box

@[implicit_reducible] def raw := (K.shaped P).raw

def decode : (K.raw P).Cut x ≃o K.G.Pt x := P.cut.symm

theorem len_decode (X : (K.raw P).Cut x) :
    len (K.decode P X) = len X := K.len_uncut P X

theorem h_raw (X : (K.raw P).Cut x) :
    (K.raw P).h x X = K.h (K.decode P X) := rfl

theorem spec_raw (v : V) (X : (K.raw P).Cut x) :
    ((K.raw P).con x).spec v X = K.spec v (K.decode P X) := rfl

theorem J_raw (v : V) (X : (K.raw P).Cut x) (u : (K.raw P).Lat x v) :
    (K.raw P).J x v X u = K.credit v (K.decode P X) u := by
  let c := (K.raw P).con x
  obtain ⟨t,ht,h,_⟩ := (c.capped u).common (c.capped u)
  have hb := (neg_nonpos.mpr ht.le).trans ht.le
  refine ((c.isSpec v).specCharge_eq X hb h).trans ?_
  refine Eq.trans ?_ ((K.isSpec v).specCharge_eq _ hb h).symm
  rw [K.len_decode]
  rfl

variable (X : (K.raw P).Cut x) (Y : (K.raw P).Cut y)

theorem decode_graph {a b : (K.raw P).P.Obj} (f : (K.raw P).P.Hom a b) :
    K.decode P ((K.raw P).graph f) = K.G.graph f ⊤ :=
  P.cut.symm_apply_eq.mpr (P.cut_graph f).symm

theorem decode_prod :
    K.decode P ((K.raw P).prodCut X Y) = K.G.pair (K.decode P X) (K.decode P Y) :=
  P.cut.symm_apply_eq.mpr (by
    rw [P.cut_pair,decode,decode,P.cut.apply_symm_apply,P.cut.apply_symm_apply]; rfl)

set_option backward.isDefEq.respectTransparency false in
theorem decode_box :
    K.decode P ((K.raw P).box X Y) = K.G.box (K.decode P X) (K.decode P Y) :=
  P.cut.symm_apply_eq.mpr (by
    erw [P.cut_box,decode,decode,P.cut.apply_symm_apply,P.cut.apply_symm_apply]; rfl)

theorem decode_left (y : Shape K.F) :
    K.decode P ((K.raw P).left x y X) = K.left (K.decode P X) y := by
  rw [Raw.left,decode_box,map_top]; rfl

theorem decode_right (x : Shape K.F) :
    K.decode P ((K.raw P).right x y Y) = K.right x (K.decode P Y) := by
  rw [Raw.right,decode_box,map_top]; rfl

theorem decode_cross :
    K.decode P ((K.raw P).cross X Y) = K.plus (K.decode P X) (K.decode P Y) := by
  rw [Raw.cross,map_sup,decode_left,decode_right]; rfl

theorem raw_stable (x : Shape K.F) : Stable ((K.raw P).h x) := by
  let e : K.G.Pt x ≃ᵢ (K.raw P).Cut x :=
    ⟨(K.decode P).symm.toEquiv,P.isometry x⟩
  apply Stable.transfer e.toHomeomorph
  change Stable (fun p => K.h (K.decode P ((K.decode P).symm p)))
  simpa only [OrderIso.apply_symm_apply] using K.stable x

theorem defect_raw (v : V) (X Y : (K.raw P).Cut x) (t : ℝ) :
    defect (((K.raw P).con x).spec v) X Y t =
      defect (K.spec v) (K.decode P X) (K.decode P Y) t := by
  rw [defect,defect,← map_inf,len_decode]; rfl

theorem legal : (K.raw P).Legal (K.raw P).h where
  nonneg _ U := K.nonneg (K.decode P U)
  bot _ := by rw [h_raw,map_bot,h_bot]
  top _ := by rw [h_raw,map_top,h_top]
  lsc x := (K.raw_stable P x).1
  angle x X Y s t ht := by
    simp only [K.defect_raw]
    rw [h_raw,h_raw,h_raw,h_raw,map_inf,map_sup]
    exact K.angle x _ _ s t ht
  prod X Y := by rw [h_raw,decode_prod,h_pair]; rfl

open Inc

theorem product_raw (hx : (K.raw P).h x X ≠ ⊤) (hy : (K.raw P).h y Y ≠ ⊤) :
    K.Product (K.decode P X) (K.decode P Y) := K.product hx hy

set_option backward.isDefEq.respectTransparency false in
theorem base : (K.raw P).Base where
  toLegal := K.legal P
  generates := P.generates
  unit_divisible := divisible _ _
  scaler r hr :=
    ⟨scale K.F hr, scale K.F (inv_pos.mpr hr),
      (P.mass _).trans (mass_one _),
      ⟨(evalScale K.F hr).iso (fun i => ⟨(i,()),rfl⟩)⟩,
      braid_scale K.F hr, braid_scale K.F (inv_pos.mpr hr)⟩
  dense x := (K.raw_stable P x).2
  h_box hx hy := by
    rw [h_raw,decode_box,(K.product_raw P _ _ hx hy).hBox,len_decode,len_decode]; rfl
  h_cross hx hy := by
    rw [h_raw,h_raw,h_raw,h_raw,decode_cross,decode_box,decode_left,decode_right]
    exact (K.product_raw P _ _ hx hy).hPlus
  latProd_zero _ _ v := Scores.pair_zero (K.web v)
  latTens_zero _ _ v := Scores.box_zero (K.web v)
  latTens_mono {_ _ v} _ _ _ h := Scores.box_mono (K.web v) le_rfl h
  shift_latTens {_ _ v} := Scores.box_shift (K.web v)
  J_prod X Y u w := by
    rw [J_raw,J_raw,J_raw,decode_prod]
    exact K.credit_pair _ _ _ u w
  J_box {_ _ v _ _} u w hx hy := by
    rw [J_raw,J_raw,J_raw,decode_box]
    exact ((K.product_raw P _ _ hx hy).cBox v u w).trans (by rw [len_decode,len_decode])
  J_cross {_ _ v _ _} u w hx hy := by
    rw [J_raw,J_raw,J_raw,J_raw,decode_cross,decode_box,decode_left,decode_right]
    exact (K.product_raw P _ _ hx hy).cPlus v u w
  J_diag u w := by
    rw [J_raw,decode_graph]
    exact K.credit_diag _ u w

theorem carries {e : Inc x y} (he : e.Onto) {v : V}
    (u : (K.L v).Pt x) (w : (K.L v).Pt y)
    (h : (K.L v).move he u = w) :
    (K.raw P).Carries (e.iso he) u w := by
  subst w
  refine ⟨((K.L v).len_move he u).symm,?_⟩
  rw [J_raw,decode_graph]
  exact (K.credit_move v he u u).trans (by rw [inf_idem]; rfl)

theorem carriesRev {e : Inc y x} (he : e.Onto) {v : V}
    (u : (K.L v).Pt x) (w : (K.L v).Pt y)
    (h : (K.L v).move he w = u) :
    (K.raw P).Carries (e.revIso he) u w :=
  K.carries P he.inv u w (by rw [← h,Tiles.move_inv])

set_option backward.isDefEq.respectTransparency false in
theorem laws : (K.raw P).Laws where
  toBase := K.base P
  h_graph f := by rw [h_raw,decode_graph]; exact K.h_graph f
  prodComm {x y v} a b := by
    erw [prodComm (F:=K.F) x y]
    exact K.carries P (.sumSwap x y) _ _ ((K.L v).move_sumSwap a b)
  prodAssoc {x y z v} a b c := by
    erw [prodAssoc (F:=K.F) x y z]
    exact K.carries P (.sumAssoc x y z) _ _ ((K.L v).move_sumAssoc a b c)
  associator {x y z v} a b c :=
    K.carries P (.assoc x y z) _ _ ((K.L v).move_assoc a b c)
  braid {x y v} a b :=
    K.carries P (.braid x y) _ _ ((K.L v).move_braid a b)
  unitLeft {x v} a :=
    K.carries P (.leftUnit x) ((K.L v).box 0 a) a (by
      rw [← Scores.unit_zero,Tiles.move_leftUnit])
  unitRight {x v} a :=
    K.carries P (.rightUnit x) ((K.L v).box a 0) a (by
      rw [← Scores.unit_zero,Tiles.move_rightUnit])
  distL {x y z v} a b c := by
    erw [distL (F:=K.F) x y z]
    exact K.carriesRev P (.boxSum x y z) _ _ ((K.L v).move_boxSum a b c)
  distR {x y z v} a b c := by
    erw [distR (F:=K.F) x y z]
    exact K.carriesRev P (.sumBox x y z) _ _ ((K.L v).move_sumBox a b c)

end Kit
end OAI.NumberTheory.BSD.C02.Mosaic
