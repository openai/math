module

public import OAI.NumberTheory.BSD.C03.Realize.Bill
public import OAI.NumberTheory.BSD.C03.Realize.Laws
public import OAI.NumberTheory.BSD.C03.Form.Prod
public import OAI.NumberTheory.BSD.C03.Realize.Crossing
public import OAI.NumberTheory.BSD.C03.Realize.Embedding
public import OAI.NumberTheory.BSD.C03.Place.Line
public import OAI.NumberTheory.BSD.C03.Tiles.Price
public import OAI.NumberTheory.BSD.Cat.Gen.TensorBasic
import OAI.NumberTheory.BSD.C03.Place.Unit
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.HeckeWeil.AR.AngleAPI
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs

@[expose] public section
noncomputable section
set_option autoImplicit false

open Classical OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.AddSeed OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.Realize.Raw

open AC

variable {V : Type} {ν : V → ℝ} (R : Raw ν) [hR : R.Laws]

structure Receipt (A : AC) [A.Tensor] where
  j : AddFun R.G A.G
  [exactJ : j.Exact]
  [volJ : j.Vol]
  [monoidalJ : j.Monoidal]
  form (x) (Z : R.Ref x) : A.Form ((R.F.post j).obj x)
  neutral (x) : (form x 0).bundle.Neutral
  deg (x Z X) : (form x Z).deg (j.cut X) = (R.deg x Z).extd X
  prod {x y} (Z W) :
    (form _ (R.refProd Z W)).transport ((R.F.post j).prodIso x y) =
      (form x Z).prod (form y W)
  tens {x y} (Z W) :
    (form _ (R.refTens Z W)).transport ((R.F.post j).tensIso x y) =
      (form x Z).tens (form y W)
  unit : (form R.P.unit 0).transport (R.F.post j).unitIso = A.unit.form

attribute [instance] Receipt.exactJ Receipt.volJ Receipt.monoidalJ

namespace Receipt

variable {R} {A : AC} [A.Tensor] (S : R.Receipt A) {x y : R.P.Obj}

private theorem range_graph {P : AddSeed} {D : Stage} (M : P.Model D)
    {x y : P.Obj} (f : x ⟶ₚ y) :
    (M.prodIso x y).hom.map (M.map (P.pair (P.id x) f)).range = (M.map f).graph := by
  rw [← Obj.Hom.range_comp]
  ext ⟨a,b⟩
  rw [Obj.Hom.mem_graph, Obj.Hom.mem_range]
  simp_rw [Obj.Hom.comp_apply, Obj.Iso.hom_apply, Model.prodIso_map_pair, Model.map_id]
  constructor
  · rintro ⟨a',ha'⟩; cases ha'; rfl
  · exact fun h => ⟨a,Prod.ext rfl h⟩

theorem graph (f : x ⟶ₚ y) :
    ((R.F.post S.j).prodIso x y).hom.map (S.j.cut (R.graph f)) =
      ((R.F.post S.j).map f).graph := by
  rw [Raw.graph, ← range_graph, Obj.Iso.symm_hom_map, S.j.cut_range]
  exact range_graph (R.F.post S.j) f

theorem mass (x Z) : (S.form x Z).mass = (R.deg x Z).d ⊤ := by
  have h := S.deg x Z ⊤
  rwa [AddFun.cut_top, Form.deg, Bundle.deg_top, Degree.extd_top, WithBot.coe_eq_coe] at h

private theorem integral_iff_graph {A : AC} {X Y : A.G.Obj}
    (L : A.Form X) (M : A.Form Y) (f : X ⟶ₒ Y) :
    L.Integral M f ↔ (L.prod M).deg f.graph = ↑L.mass := by
  rw [Form.integral_iff, Bundle.integral_iff_graph, Form.prod, Bundle.form_deg]
  rfl

theorem graph_deg (Z : R.Ref x) (W : R.Ref y) (f : x ⟶ₚ y) :
    ((S.form x Z).prod (S.form y W)).deg ((R.F.post S.j).map f).graph =
      (R.deg _ (R.refProd Z W)).extd (R.graph f) := by
  rw [← S.prod, ← S.graph, Form.deg_transport_map, S.deg]

theorem mono {Z W : R.Ref x} (h : ∀ v, Z v ≤ W v) : S.form x Z ≤ S.form x W := by
  rw [Form.le_def, integral_iff_graph, ← (R.F.post S.j).map_id, S.graph_deg,
    R.extd_diag_of_le (hR.h_graph _) h, S.mass, Degree.extd_top]

theorem integral (f : x ⟶ₚ y) :
    (S.form x 0).Integral (S.form y 0) ((R.F.post S.j).map f) := by
  rw [integral_iff_graph, S.graph_deg, refProd_zero, extd_zero, hR.h_graph,
    S.mass, d_top_zero, negTop_zero, WithBot.coe_zero]

theorem zero_deg (x X) : (S.form x 0).deg (S.j.cut X) = negTop (R.h x X) :=
  (S.deg x 0 X).trans (R.extd_zero x X)

theorem zero_mass (x) : (S.form x 0).mass = 0 :=
  (S.mass x 0).trans (R.d_top_zero x)

/-! ## Measurements at one place -/

/-- Single-place modification. -/
def atForm (x v) (u : R.Lat x v) : A.Form ((R.F.post S.j).obj x) :=
  S.form x (DFinsupp.single v u)

theorem at_zero (x v) : S.atForm x v 0 = S.form x 0 := by
  rw [atForm, DFinsupp.single_zero]

theorem at_mono (x v) : Monotone (S.atForm x v) := by
  intro u w h
  refine S.mono fun i => ?_
  by_cases hi : i = v
  · subst i
    rwa [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne hi, DFinsupp.single_eq_of_ne hi]

theorem at_mass (x v u) : (S.atForm x v u).mass = ν v * len u := by
  rw [atForm, S.mass, d_top, R.bonus_top _ DFinsupp.support_single_subset,
    Finset.sum_singleton, DFinsupp.single_eq_same]

theorem at_deg (x v u X) :
    (S.atForm x v u).deg (S.j.cut X) =
      (S.form x 0).deg (S.j.cut X) + ↑(ν v * R.J x v X u : ℝ) := by
  rw [atForm, S.zero_deg, S.deg, R.extd, bill, bonus, Console.bonus_single]

theorem at_tens {v} (u : R.Lat x v) (w : R.Lat y v) :
    (S.atForm _ v (R.latTens u w)).transport ((R.F.post S.j).tensIso x y) =
      (S.atForm x v u).tens (S.atForm y v w) := by
  unfold atForm
  rw [← S.tens]
  have h : R.refTens (x := x) (y := y) (DFinsupp.single v u) (DFinsupp.single v w) =
      DFinsupp.single v (R.latTens u w) := by
    refine DFinsupp.ext fun i => ?_
    rw [refTens_apply]
    by_cases hi : i = v
    · subst i; simp
    · simp only [DFinsupp.single_eq_of_ne hi, hR.latTens_zero]
  rw [h]

/-- A shift can be passed from the unit to any generator while
preserving the tensor product. -/
theorem at_tens_shift (x v u t) :
    (S.atForm R.P.unit v (anchor t)).tens (S.atForm x v u) =
      (S.form R.P.unit 0).tens (S.atForm x v (shift u t)) := by
  have h : R.latTens (anchor t : R.Lat R.P.unit v) u = R.latTens 0 (shift u t) := by
    calc _ = shift (R.latTens 0 u) t := by
            simpa [anchor] using hR.shift_latTens (0 : R.Lat R.P.unit v) u t 0
         _ = _ := by simpa using (hR.shift_latTens (0 : R.Lat R.P.unit v) u 0 t).symm
  rw [← S.at_zero _ v, ← S.at_tens, ← S.at_tens, h]

/-- Measurement used to test coprimality. -/
theorem at_cross {v w} (h : v ≠ w) {a : R.Lat x v} {b : R.Lat x w} (ha : a ≤ 0) (hb : b ≤ 0) :
    ((S.atForm x v a).prod (S.atForm x w b)).deg (((R.F.post S.j).obj x).id.graph) =
      ↑((S.atForm x v a).mass + (S.atForm x w b).mass : ℝ) := by
  rw [S.at_mass, S.at_mass, atForm, atForm, ← (R.F.post S.j).map_id, S.graph_deg,
    R.extd_diag (hR.h_graph _) _ _ (s := {v,w})]
  · rw [Finset.sum_pair h, DFinsupp.single_eq_same, DFinsupp.single_eq_same,
      DFinsupp.single_eq_of_ne h, DFinsupp.single_eq_of_ne h.symm,
      inf_eq_left.mpr ha, inf_eq_right.mpr hb]
  · exact Finset.union_subset
      (DFinsupp.support_single_subset.trans (by simp))
      (DFinsupp.support_single_subset.trans (by simp))

/-! ## Line shifts -/

def line (v : V) (t : ℝ) : A.Form A.G.unit :=
  (S.atForm R.P.unit v (anchor t)).transport (R.F.post S.j).unitIso

theorem line_zero (v) : S.line v 0 = A.unit.form := by
  rw [line, anchor_zero, S.at_zero, S.unit]

theorem line_mono (v) : Monotone (S.line v) :=
  fun _ _ h => (Form.transport_le_transport _).mpr (S.at_mono _ v (anchor_mono h))

theorem line_mass (v t) : (S.line v t).mass = ν v * t := by
  rw [line, Form.mass_transport, S.at_mass, len_anchor,
    ((R.con R.P.unit).isSpec v).rate]
  change ν v * ((R.F.obj R.P.unit).vol * t) = _
  rw [R.F.unitIso.vol_eq, TensorVol.vol_unit, one_mul]

theorem line_twist (x v u t) :
    (S.line v t).twist (S.atForm x v u) = S.atForm x v (shift u t) := by
  have h := congrArg (fun L => Form.transport L ((R.F.post S.j).unitIso.tens (.refl _)))
    (S.at_tens_shift x v u t)
  simp only [Form.transport_tens, S.unit, Form.transport_refl] at h
  rw [line, Form.twist_eq, h, Form.transport_unitLeft]

theorem line_add (v s t) :
    S.line v (s+t) = (S.line v s).twist (S.line v t) := by
  rw [line, show S.line v t = (S.atForm _ v (anchor t)).transport (R.F.post S.j).unitIso by rfl,
    ← Form.transport_twist, S.line_twist]
  rw [shift_anchor, add_comm t s]

def placeLine (v : V) : A.PlaceLine where
  n := ν v
  n_pos := (R.con R.P.unit).pos v
  line := S.line v
  zero := S.line_zero v
  add := S.line_add v
  mass := S.line_mass v
  mono := S.line_mono v

end Receipt

/-! ## Auxiliary: the unit of the target of a monoidal functor -/

theorem unit_injective {D : Stage} [D.Tensor] (M : R.P.Model D) [M.Monoidal]
    (n : ℕ) : Function.Injective (((n+1) • D.unit.id : _ ⟶ₒ _) : D.unit → D.unit) := by
  obtain ⟨f,hf⟩ := hR.unit_divisible n
  have key (x) : M.map f ((n+1) • x) = x := by
    have map (m : ℕ) : M.map (m • f) x = m • M.map f x := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [add_smul, add_smul, one_smul, one_smul, M.map_add, Obj.Hom.add_apply, ih]
    rw [map_nsmul, ← map, hf, M.map_id]
    rfl
  have mul (x : D.unit) (m : ℕ) :
      M.unitIso.symm.hom ((m • D.unit.id : _ ⟶ₒ _) x) = m • M.unitIso.symm.hom x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [add_smul, add_smul, one_smul, one_smul, Obj.Hom.add_apply, map_add, ih]
      rfl
  intro x y h
  apply M.unitIso.symm.injective
  change M.unitIso.symm.hom x = M.unitIso.symm.hom y
  rw [← key (M.unitIso.symm.hom x), ← key (M.unitIso.symm.hom y), ← mul, ← mul, h]

end OAI.NumberTheory.BSD.Realize.Raw

/-! ## Local matching -/

namespace OAI.NumberTheory.BSD.Realize.Raw.Receipt

open AC

variable {V : Type} {ν : V → ℝ} {R : Raw ν} [R.Laws] {A : AC} [A.Tensor]
variable (S : R.Receipt A)

abbrev base (x) := (S.form x 0).bundle

/-- Matching behavior on anchors suffices. -/
structure Postmark (v : V) where
  place : A.Place
  weight : place.n = ν v
  at_anchor (x t) : S.atForm x v (anchor t) = place.shift t (S.form x 0)

theorem form_base (x) : (S.base x).form = S.form x 0 := Form.bundle_form _

namespace Postmark
variable {S} {v w : V} (p : S.Postmark v)

theorem form_tw (x t) :
    (p.place.tw t (S.base x)).form = S.atForm x v (anchor t) := by
  rw [BarePlace.form_tw, S.form_base, p.at_anchor]

theorem crossing (q : S.Postmark w) (h : v ≠ w)
    (x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p.place.ideal s (S.base x).obj ⊔ q.place.ideal t (S.base x).obj = ⊤ := by
  have hm : (S.base x).mass = 0 := S.zero_mass x
  rw [← BarePlace.diag_pays_iff _ _ _ hs ht, hm, sub_zero,
    ← Bundle.form_mass, ← Bundle.form_mass (q.place.tw _ _),
    ← Bundle.form_deg, Bundle.prod_form, p.form_tw, q.form_tw]
  exact S.at_cross h (anchor_nonpos (neg_nonpos.mpr hs)) (anchor_nonpos (neg_nonpos.mpr ht))

theorem unit_crossing (q : S.Postmark w) (h : v ≠ w)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    p.place.ideal s A.C.unit ⊔ q.place.ideal t A.C.unit = ⊤ := by
  let e : (S.base R.P.unit).obj ≅ₒ A.C.unit :=
    ((S.base R.P.unit).transportFormIso A.unit (R.F.post S.j).unitIso (by
        rw [S.form_base]
        exact S.unit)).obj
  rw [← p.place.map_ideal s (f := e.hom) e.surjective,
    ← q.place.map_ideal t (f := e.hom) e.surjective, ← Obj.Hom.map_sup,
    p.crossing q h _ hs ht, Obj.Hom.map_top, Obj.Iso.range_hom]

def lat (x) (u : R.Lat x v) : p.place.Lat (S.base x) where
  form := S.atForm x v u
  near := by
    obtain ⟨a,b,lo,hi⟩ := (R.con x).capped u
    rw [S.form_base]
    refine ⟨a,b,?_,?_⟩ <;> rw [← p.at_anchor]
    · exact S.at_mono x v lo
    · exact S.at_mono x v hi

theorem lat_mono (x) : Monotone (p.lat x) :=
  fun _ _ h => S.at_mono x v h

theorem lat_anchor (x t) : p.lat x (anchor t) = anchor t := by
  apply BarePlace.Lat.ext
  rw [BarePlace.Lat.form_anchor, S.form_base, ← p.at_anchor]
  rfl

theorem lat_cap {x a b} {u : R.Lat x v} (hu : InCap a b u) :
    InCap a b (p.lat x u) :=
  ⟨(p.lat_anchor _ _).symm.le.trans (p.lat_mono x hu.1),
    (p.lat_mono x hu.2).trans (p.lat_anchor _ _).le⟩

theorem len_lat (x u) : len (p.lat x u) = len u := by
  apply mul_left_cancel₀ p.place.n_ne_zero
  have h := (p.lat x u).mass_eq
  have hm : (S.base x).mass = 0 := S.zero_mass x
  rw [hm, zero_add] at h
  rw [← h, p.weight]
  exact S.at_mass ..

variable (x : R.P.Obj)

/-- The local price identity identifies intersection measurements, even
at irregular cuts by continuity. -/
theorem J (X u) :
    p.place.J (S.base x) (S.j.cut X) (p.lat x u) = R.J x v X u := by
  have hc : Isometry (S.j.cut (X := R.F.obj x)) :=
    Isometry.of_dist_eq (by intros; simp only [dist_eq_d1, d1_eq, AddFun.gap_cut])
  refine closure_minimal ?_ (isClosed_eq
      (((p.place.isSpec (S.base x)).continuous_specCharge (p.lat x u).capped).comp hc.continuous)
      (((R.con x).isSpec v).continuous_specCharge ((R.con x).capped u)))
    (R.dense x 0 X)
  intro Y hY
  change p.place.J (S.base x) (S.j.cut Y) (p.lat x u) = R.J x v Y u
  have hy : (S.form x 0).deg (S.j.cut Y) ≠ ⊥ := by
    rw [S.deg, Degree.extd_ne_bot]; exact hY
  apply mul_left_cancel₀ p.place.n_ne_zero
  rw [← WithBot.coe_eq_coe, ← WithBot.add_left_inj hy]
  exact (p.place.deg_J _ _).symm.trans (by
    rw [p.weight]
    exact S.at_deg ..)

theorem intersects (X) {t u} (ht : 0 ≤ t) (hu : InCap 0 t u) :
    len (p.place.wall (S.base x) (S.j.cut X) t ⊓ p.lat x u) = len ((R.con x).spec v X t ⊓ u) := by
  rw [← (p.place.isSpec (S.base x)).specCharge_eq_zero_based _ ht (p.lat_cap hu),
      ← ((R.con x).isSpec v).specCharge_eq_zero_based _ ht hu]
  exact p.J x X u

/-- Testing against a raw specialization itself, the intersection has
full length. Thus its image is the specialization. -/
theorem wall_eq (X) {t} (ht : 0 ≤ t) :
    p.place.wall (S.base x) (S.j.cut X) t = p.lat x ((R.con x).spec v X t) := by
  have h := p.intersects x X ht (((R.con x).isSpec v).cap X ht)
  rw [inf_idem, ((R.con x).isSpec v).len _ ht] at h
  refine (eq_of_len_eq (inf_le_left (b := p.lat x _)) ?_).symm.trans
    (eq_of_len_eq inf_le_right ?_)
  · rw [h, (p.place.isSpec (S.base x)).len _ ht, AddFun.len_cut]
  · rw [h, p.len_lat, ((R.con x).isSpec v).len _ ht]

theorem len_inf_wall {t} (ht : 0 ≤ t) (X Y) :
    len (p.place.wall (S.base x) (S.j.cut X) t ⊓ p.place.wall (S.base x) (S.j.cut Y) t) =
      len ((R.con x).spec v X t ⊓ (R.con x).spec v Y t) := by
  rw [p.wall_eq x Y ht]
  exact p.intersects x X ht (((R.con x).isSpec v).cap Y ht)

theorem dlen_inf_spec {t} (ht : 0 ≤ t) (X Y) :
    A.dlen (p.place.spec t (S.base x) (S.j.cut X) ⊓
      p.place.spec t (S.base x) (S.j.cut Y)) =
      ν v * len ((R.con x).spec v X t ⊓ (R.con x).spec v Y t) := by
  rw [← p.weight, ← p.len_inf_wall x ht, Place.len_inf_wall]
  exact (mul_div_cancel₀ _ p.place.n_ne_zero).symm

theorem coprime (q : S.Postmark w) (h : v ≠ w) : p.place.coprime q.place :=
  p.place.coprime_of_unit _ (fun s t => p.place.shift_commute _ s t)
    (fun _ hs _ ht => p.unit_crossing q h hs.le ht.le)

end Postmark

def embedding (p : ∀ v, S.Postmark v) : R.Embedding A where
  j := S.j
  form x := S.form x 0
  neutral := S.neutral
  integral := S.integral
  tens x y := by
    have h := S.tens (x := x) (y := y) 0 0
    rw [refTens_zero] at h
    exact h
  unit := S.unit
  deg := S.zero_deg
  place v := (p v).place
  weight v := (p v).weight
  coprime := (p _).coprime (p _)
  dlen_inf_spec x v := (p v).dlen_inf_spec x

include S in
theorem realizes (lift : ∀ (z : A.BarePlace) [z.IsMonoidal], ∃ w : A.Place, w.toBarePlace = z) :
    Nonempty (R.Embedding A) := by
  have hp (v) : Nonempty (S.Postmark v) := by
    obtain ⟨w, hw⟩ := lift (S.placeLine v).place
    refine ⟨⟨w, by rw [hw]; rfl, fun x t => ?_⟩⟩
    rw [hw, PlaceLine.shift_place, ← S.at_zero _ v]
    exact (S.line_twist x v 0 t).symm
  exact ⟨S.embedding (fun v => (hp v).some)⟩

end OAI.NumberTheory.BSD.Realize.Raw.Receipt
