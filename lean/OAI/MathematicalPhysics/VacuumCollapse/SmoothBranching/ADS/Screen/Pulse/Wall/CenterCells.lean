module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall.CenterRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationWall

/-!
# Cells for flat normal incidence

A null-free orthogonal block decomposition. The two tangential dimensions
are represented redundantly, by a spatially tangential projector in four dimensions.
The cells are ordered tt,tz,zz,trace,tA,zA,shear.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal use in a single solver; keep a uniform environment through
-- calculations using the same set of APIs.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section

open ZoomCalc
variable [Zoom]

open scoped Matrix

open Matrix

abbrev V := KV 4
abbrev Tn := KMat 4 4
abbrev Cells := ((K × K) × (K × K)) × ((V × V) × Tn)
abbrev cells (tt tz zz trace : K) (a b : V) (W : Tn) : Cells :=
  (((tt,tz),(zz,trace)),((a,b),W))

def u : V := Pi.single 0 1
def e (n : KS2) : V := ktx 0 (-n.val)
abbrev η := keta 4

variable {n : KS2} {x y : V} {H : Tn}

def sq (x : V) := vecMulVec x x
def sy (x y : V) := vecMulVec x y + vecMulVec y x
def screen (n : KS2) := (1 : Tn) - sq u - sq (e n)
def tr (H : Tn) := (η * H).trace
def flat (n : KS2) (a b : K) (x : V) := a • u + b • e n + x
def side (n : KS2) (x : V) := screen n *ᵥ x

structure Trans (n : KS2) (x : V) : Prop where
  ut : x ⬝ᵥ u = 0
  ez : x ⬝ᵥ e n = 0

structure TT (n : KS2) (H : Tn) : Prop where
  symm : H.IsSymm
  time : H *ᵥ u = 0
  norm : H *ᵥ e n = 0
  trace : tr H = 0

structure Shape (n : KS2) (c : Cells) : Prop where
  fst : Trans n c.2.1.1
  snd : Trans n c.2.1.2
  tt : TT n c.2.2

lemma dot_u (x : V) : x ⬝ᵥ u = x 0 := by simp [u]
lemma dot_e (n : KS2) (x : V) : x ⬝ᵥ e n = -(n.val ⬝ᵥ ksp x) := by
  rw [dotProduct_comm]
  simp [dotProduct, Fin.sum_univ_succ, e]
  rfl

lemma uu : u ⬝ᵥ u = 1 := by simp [u]
lemma eu : e n ⬝ᵥ u = 0 := by simp [dot_u, e]
lemma ue : u ⬝ᵥ e n = 0 := by rw [dotProduct_comm, eu]
lemma ee : e n ⬝ᵥ e n = 1 := by rw [dot_e]; simp [e, n.property]
lemma e_neg : e (-n) = -e n := by simp [e, ← ktx_neg, show (-n).val = -n.val from rfl]

lemma vmv (a b c : V) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

lemma side_eq : side n x = x - (x ⬝ᵥ u) • u - (x ⬝ᵥ e n) • e n := by
  simp only [side, screen, sq, sub_mulVec, one_mulVec, vmv]
  rw [dotProduct_comm u, dotProduct_comm (e n)]

lemma eta_eq : η = 1 - (2 : K) • sq u := by
  ext i j
  simp [η, keta, sq, vecMulVec_apply, u, Pi.single_apply, one_apply, diagonal_apply]
  split_ifs <;> subst_vars <;> first | contradiction | norm_num

lemma eta_symm : η.IsSymm := by simp [η, keta]
lemma eta_u : η *ᵥ u = -u := by
  rw [eta_eq, sub_mulVec, one_mulVec, smul_mulVec, sq, vmv, uu]; module
lemma eta_e : η *ᵥ e n = e n := by
  simp [eta_eq, sub_mulVec, smul_mulVec, sq, vmv, ue]

lemma eta_fix (h : x ⬝ᵥ u = 0) : η *ᵥ x = x := by
  rw [eta_eq, sub_mulVec, one_mulVec, smul_mulVec, sq, vmv, dotProduct_comm, h]
  simp

lemma trans_side : Trans n (side n x) where
  ut := by simp [side_eq, uu, eu]
  ez := by simp [side_eq, ue, ee]

lemma Trans.side (h : Trans n x) : side n x = x := by simp [side_eq, h.ut, h.ez]

lemma flat_ut (a b) (h : Trans n x) : flat n a b x ⬝ᵥ u = a := by simp [flat, uu, eu, h.ut]
lemma flat_ez (a b) (h : Trans n x) : flat n a b x ⬝ᵥ e n = b := by simp [flat, ue, ee, h.ez]

lemma flat_side (a b) (h : Trans n x) : side n (flat n a b x) = x := by
  rw [side_eq, flat_ut _ _ h, flat_ez _ _ h, flat]
  abel

lemma trans_zero : Trans n 0 := ⟨by simp, by simp⟩
lemma tt_zero : TT n 0 := ⟨by simp, by simp, by simp, by simp [tr]⟩
lemma shape_mk {a b c d} (h : Trans n x) (g : Trans n y) (k : TT n H) :
    Shape n (cells a b c d x y H) := ⟨h,g,k⟩

lemma screen_u : screen n *ᵥ u = 0 := by rw [← side]; simp [side_eq, uu, ue]
lemma screen_e : screen n *ᵥ e n = 0 := by rw [← side]; simp [side_eq, eu, ee]

lemma vec_mul (h : H.IsSymm) : x ᵥ* H = H *ᵥ x := by rw [← mulVec_transpose, h.eq]

lemma eta_left (h : H.IsSymm) (g : H *ᵥ u = 0) : η * H = H := by
  simp [eta_eq, sq, sub_mul, vecMulVec_mul, vec_mul h, g]

lemma eta_both (h : H.IsSymm) (g : H *ᵥ u = 0) : η * H * η = H := by
  rw [eta_left h g, eta_eq]
  simp [sq, mul_sub, mul_vecMulVec, g]

lemma symm_screen : (screen n).IsSymm := by simp [Matrix.IsSymm, screen, sq, transpose_vecMulVec]

lemma tr_screen : tr (screen n) = 2 := by
  rw [tr, eta_left symm_screen screen_u]
  norm_num [screen, sq, trace_vecMulVec, uu, ee]

lemma TT.trace_eq (h : TT n H) : H.trace = 0 := by
  simpa [tr, eta_left h.symm h.time] using h.trace

def build (n : KS2) : Cells →ₗ[K] Tn where
  toFun c := c.1.1.1 • sq u + c.1.1.2 • sy u (e n) + c.1.2.1 • sq (e n) +
      ((c.1.2.2 + c.1.1.1 - c.1.2.1) / 2) • screen n +
      sy u c.2.1.1 + sy (e n) c.2.1.2 + c.2.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, sy, vecMulVec_add, add_vecMulVec]
    module
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, sy, vecMulVec_smul, smul_vecMulVec,
      RingHom.id_apply]
    module

variable {c : Cells}

lemma build_eq : build n c =
    c.1.1.1 • sq u + c.1.1.2 • sy u (e n) + c.1.2.1 • sq (e n) +
      ((c.1.2.2 + c.1.1.1 - c.1.2.1) / 2) • screen n +
      sy u c.2.1.1 + sy (e n) c.2.1.2 + c.2.2 := rfl

namespace Shape

lemma symm (h : Shape n c) : (build n c).IsSymm := by
  simp [Matrix.IsSymm, build_eq, sq, sy, transpose_vecMulVec, symm_screen.eq, h.tt.symm.eq,
    add_comm]

lemma col_u (h : Shape n c) :
    build n c *ᵥ u = flat n c.1.1.1 c.1.1.2 c.2.1.1 := by
  simp [build_eq, add_mulVec, smul_mulVec, sq, sy, vmv, uu, eu, screen_u, flat,
    h.fst.ut, h.snd.ut, h.tt.time]

lemma col_e (h : Shape n c) :
    build n c *ᵥ e n = flat n c.1.1.2 c.1.2.1 c.2.1.2 := by
  simp [build_eq, add_mulVec, smul_mulVec, sq, sy, vmv, ue, ee, screen_e, flat,
    h.fst.ez, h.snd.ez, h.tt.norm]

end Shape

lemma tr_add (A B : Tn) : tr (A+B) = tr A + tr B := by simp [tr, mul_add]
lemma tr_sub (A B : Tn) : tr (A-B) = tr A - tr B := by simp [tr, mul_sub]
lemma tr_smul (k : K) (A : Tn) : tr (k • A) = k * tr A := by simp [tr]
lemma tr_zero : tr 0 = 0 := by simp [tr]
lemma tr_sq : tr (sq x) = x ⬝ᵥ η *ᵥ x := by
  rw [tr, sq, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
lemma tr_sy : tr (sy x y) = (y ⬝ᵥ η *ᵥ x) * 2 := by
  simp only [tr, sy, mul_add, trace_add, mul_vecMulVec, trace_vecMulVec]
  rw [dotProduct_mulVec, vec_mul eta_symm, dotProduct_comm (η *ᵥ x), dotProduct_mulVec,
    vec_mul eta_symm]; ring

lemma Shape.trace (h : Shape n c) : tr (build n c) = c.1.2.2 := by
  simp only [build_eq, tr_add, tr_smul, tr_screen, tr_sq, tr_sy, eta_u, eta_e, dotProduct_neg,
    uu, eu, ee, h.fst.ut, h.snd.ez, h.tt.trace]
  ring

lemma build_shear : build n (cells 0 0 0 0 0 0 H) = H := by simp [build_eq, cells, sy]

lemma Shape.eta (h : Shape n c) : η * build n c * η =
    build n (cells c.1.1.1 (-c.1.1.2) c.1.2.1 c.1.2.2 (-c.2.1.1) c.2.1.2 c.2.2) := by
  simp [build_eq, cells, sq, sy, mul_add, add_mul, mul_vecMulVec, vecMulVec_mul, vec_mul eta_symm,
    eta_u, eta_e, eta_fix h.fst.ut, eta_fix h.snd.ut, eta_both symm_screen screen_u,
    eta_both h.tt.symm h.tt.time]

lemma eta_build (n : KS2) : η = build n (cells (-1) 0 1 4 0 0 0) := by
  simp [eta_eq, build_eq, cells, sy, screen]
  module

lemma sq_u_build (n : KS2) : sq u = build n (cells 1 0 0 (-1) 0 0 0) := by
  simp [build_eq, cells, sy]

lemma sq_e_build : sq (e n) = build n (cells 0 0 1 1 0 0 0) := by
  simp [build_eq, cells, sy]

lemma sy_ue_build : sy u (e n) = build n (cells 0 1 0 0 0 0 0) := by
  simp [build_eq, cells, sy]

lemma sy_u_build (a b : K) : sy u (flat n a b x) =
    build n (cells (2*a) b 0 (-(2*a)) x 0 0) := by
  simp [build_eq, cells, sy, flat, sq, vecMulVec_add, add_vecMulVec,
    vecMulVec_smul, smul_vecMulVec]
  module

lemma sy_e_build (a b : K) : sy (e n) (flat n a b x) =
    build n (cells 0 a (2*b) (2*b) 0 x 0) := by
  simp [build_eq, cells, sy, flat, sq, vecMulVec_add, add_vecMulVec,
    vecMulVec_smul, smul_vecMulVec]
  module

def crop (n : KS2) : Tn →ₗ[K] Cells where
  toFun H := cells ((H *ᵥ u) ⬝ᵥ u) ((H *ᵥ u) ⬝ᵥ e n) ((H *ᵥ e n) ⬝ᵥ e n) (tr H)
    (side n (H *ᵥ u)) (side n (H *ᵥ e n)) 0
  map_add' H J := by simp [cells, add_mulVec, tr_add, side, mulVec_add]
  map_smul' a H := by simp [cells, smul_mulVec, tr_smul, side, mulVec_smul]

lemma crop_eq : crop n H =
    cells ((H *ᵥ u) ⬝ᵥ u) ((H *ᵥ u) ⬝ᵥ e n) ((H *ᵥ e n) ⬝ᵥ e n) (tr H)
    (side n (H *ᵥ u)) (side n (H *ᵥ e n)) 0 := rfl

def shear (n : KS2) : Tn →ₗ[K] Tn :=
  .id - (build n).comp (crop n)

def spare : Tn →ₗ[K] Cells where
  toFun H := cells 0 0 0 0 0 0 H
  map_add' := by simp [cells]
  map_smul' := by simp [cells]

def split (n : KS2) : Tn →ₗ[K] Cells := crop n + spare.comp (shear n)

lemma split_eq : split n H = crop n H + spare (shear n H) := rfl
lemma spare_eq : spare H = cells 0 0 0 0 0 0 H := rfl
lemma shear_eq : shear n H = H - build n (crop n H) := rfl

lemma build_split : build n (split n H) = H := by
  rw [split_eq, map_add, spare_eq, build_shear, shear_eq]; abel

lemma shape_crop : Shape n (crop n H) := shape_mk trans_side trans_side tt_zero

lemma flat_eq (n : KS2) : flat n (x ⬝ᵥ u) (x ⬝ᵥ e n) (side n x) = x := by rw [flat, side_eq]; abel

lemma tt_shear (h : H.IsSymm) : TT n (shear n H) where
  symm := h.sub shape_crop.symm
  time := by rw [shear_eq, sub_mulVec, shape_crop.col_u, crop_eq, flat_eq, sub_self]
  norm := by
    have e1 : (H *ᵥ u) ⬝ᵥ e n = (H *ᵥ e n) ⬝ᵥ u := by
      rw [dotProduct_comm, dotProduct_mulVec, vec_mul h]
    rw [shear_eq, sub_mulVec, shape_crop.col_e, crop_eq, e1, flat_eq, sub_self]
  trace := by rw [shear_eq, tr_sub, shape_crop.trace, crop_eq]; exact sub_self _

lemma shape_split (h : H.IsSymm) : Shape n (split n H) where
  fst := by simpa [split_eq, spare_eq, cells] using (shape_crop (n:=n) (H:=H)).fst
  snd := by simpa [split_eq, spare_eq, cells] using (shape_crop (n:=n) (H:=H)).snd
  tt := by simpa [split_eq, spare_eq, crop_eq, cells] using tt_shear (n:=n) h

lemma Shape.crop_build (h : Shape n c) : crop n (build n c) = c - spare c.2.2 := by
  rw [crop_eq, h.col_u, h.col_e, h.trace, flat_ut _ _ h.fst, flat_ez _ _ h.fst,
    flat_ez _ _ h.snd, flat_side _ _ h.fst, flat_side _ _ h.snd, spare_eq]
  simp [cells, Prod.ext_iff]

lemma Shape.split_build (h : Shape n c) : split n (build n c) = c := by
  rw [split_eq, shear_eq, h.crop_build, map_sub (build n), sub_sub_cancel, spare_eq, build_shear,
    spare_eq, sub_add_cancel]

def evenPart : Tn →ₗ[K] Tn where
  toFun H := (1/2 : K) • (H + Hᵀ)
  map_add' A B := by rw [transpose_add]; module
  map_smul' a A := by rw [transpose_smul, RingHom.id_apply]; module

lemma even_eq : evenPart H = (1/2 : K) • (H + Hᵀ) := rfl
lemma even_symm : (evenPart H).IsSymm := by simp [even_eq, Matrix.IsSymm, add_comm]
lemma even_id (h : H.IsSymm) : evenPart H = H := by rw [even_eq, h.eq]; module

scoped instance : Pane K where proj _ := .id; flip := .id
scoped instance : Pane V where
  proj n := (screen n).mulVecLin
  flip := -LinearMap.id
scoped instance : Pane Tn where
  proj n := (shear n).comp evenPart
  flip := .id
scoped instance {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    [Pane A] [Pane B] : Pane (A × B) where
  proj n := (Pane.proj n).prodMap (Pane.proj n)
  flip := Pane.flip.prodMap Pane.flip

lemma proj_v : Pane.proj n x = x ↔ Trans n x :=
  ⟨fun h => h ▸ trans_side, fun h => h.side⟩

lemma proj_tn : Pane.proj n H = H ↔ TT n H := by
  change shear n (evenPart H) = H ↔ _
  refine ⟨fun h => h ▸ tt_shear even_symm, fun h => ?_⟩
  have q : crop n H = 0 := by simp [crop_eq, cells, h.time, h.norm, h.trace, side]
  rw [even_id h.symm, shear_eq, q, map_zero, sub_zero]

lemma proj_cells : Pane.proj n c = c ↔ Shape n c := by
  change (c.1, (Pane.proj n c.2.1.1, Pane.proj n c.2.1.2), Pane.proj n c.2.2) = c ↔ _
  simp [Prod.ext_iff, proj_v, proj_tn]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩, fun h => ⟨⟨h.fst,h.snd⟩,h.tt⟩⟩

lemma flip_eq : Pane.flip c = (c.1, (-c.2.1.1, -c.2.1.2), c.2.2) := rfl

lemma Trans.flip (h : Trans n x) : Trans (-n) (-x) := ⟨by simp [h.ut], by simp [e_neg, h.ez]⟩

lemma Shape.flip (h : Shape n c) : Shape (-n) (Pane.flip c) :=
  ⟨h.fst.flip, h.snd.flip, { h.tt with norm := by simp [flip_eq, e_neg, mulVec_neg, h.tt.norm] }⟩

lemma Shape.build_flip (h : Shape n c) :
    build (-n) (Pane.flip c) = η * build n c * η := by
  rw [h.eta]
  simp [build_eq, cells, flip_eq, screen, sq, sy, e_neg]

lemma split_neg (n : KS2) (h : H.IsSymm) :
    split (-n) (η * H * η) = Pane.flip (split n H) := by
  simpa only [(shape_split h).build_flip, build_split] using
    (shape_split (n:=n) h).flip.split_build

def plane : KV 3 →ₗ[K] V where
  toFun v := ktx 0 v
  map_add' a b := by rw [← ktx_add, add_zero]
  map_smul' a b := by rw [RingHom.id_apply, ← ktx_smul, mul_zero]

def outer : V →ₗ[K] V →ₗ[K] Tn :=
  LinearMap.mk₂ K vecMulVec (fun _ _ _ => add_vecMulVec _ _ _)
    (fun _ _ _ => smul_vecMulVec _ _ _)
    (fun _ _ _ => vecMulVec_add _ _ _)
    (fun _ _ _ => vecMulVec_smul _ _ _)

def symOuter : V →ₗ[K] V →ₗ[K] Tn := outer + outer.flip

def trL : Tn →ₗ[K] K where
  toFun := tr
  map_add' := tr_add
  map_smul' := tr_smul

variable [ArcTheory] {X : Type} {q : X → KS2} {s : Set X} {F : X → Cells} {M : X → Tn}

lemma hol_e [Arcs X] (h : Hol q s) : Hol (fun x => e (q x)) s :=
  have h' : Hol (fun x => (q x).val) s := fun _ g m => h g m
  h'.neg.linear plane

lemma lifts_e {Y} [Reps X Y] (h : LiftsOn q s) : LiftsOn (fun x => e (q x)) s :=
  h.ksph_val.neg.linear plane

section
variable [Arcs X]

lemma hol_screen (h : Hol q s) : Hol (fun x => screen (q x)) s :=
  .sub (.const _) ((hol_e h).bilinear (hol_e h) outer)

lemma hol_build (h : Hol q s) (g : Hol F s) :
    Hol (fun x => build (q x) (F x)) s := by
  have t := g.fst.fst.fst
  have z := g.fst.snd.fst
  have a := hol_e h
  have p := (((g.fst.snd.snd.add t).sub z).mul (.const (2⁻¹ : K)))
  simp only [build_eq, div_eq_mul_inv]
  exact .add (.add (.add (.add (.add
    (.add (t.smul (.const _))
      (g.fst.fst.snd.smul (.bilinear (.const u) a symOuter)))
    (z.smul (a.bilinear a outer))) (p.smul (hol_screen h)))
    (.bilinear (.const u) g.snd.fst.fst symOuter)) (a.bilinear g.snd.fst.snd symOuter)) g.snd.snd

lemma hol_split (h : Hol q s) (g : Hol M s) :
    Hol (fun x => split (q x) (M x)) s :=
  have a := hol_e h
  have p := hol_screen h
  have v := g.bilinear (.const u) (mulVecBilin K K)
  have w := g.bilinear a (mulVecBilin K K)
  have c : Hol (fun x => crop (q x) (M x)) s :=
    .pair (.pair (.pair (v.bilinear (.const u) (dotProductBilin K K))
      (v.bilinear a (dotProductBilin K K)))
      (.pair (w.bilinear a (dotProductBilin K K)) (g.linear trL)))
    (.pair (.pair (p.bilinear v (mulVecBilin K K)) (p.bilinear w (mulVecBilin K K))) (.const _))
  c.add ((g.sub (hol_build h c)).linear spare)

end

section
variable {Y} [Reps X Y]

lemma lifts_screen (h : LiftsOn q s) : LiftsOn (fun x => screen (q x)) s :=
  .sub (.const _) ((lifts_e h).bilinear (lifts_e h) outer)

lemma lifts_build (h : LiftsOn q s) (g : LiftsOn F s) :
    LiftsOn (fun x => build (q x) (F x)) s := by
  have t := g.fst.fst.fst
  have z := g.fst.snd.fst
  have a := lifts_e h
  have p := (((g.fst.snd.snd.add t).sub z).mul (.const (2⁻¹ : K)))
  simp only [build_eq, div_eq_mul_inv]
  exact .add (.add (.add (.add (.add
    (.add (t.smul (.const _))
      (g.fst.fst.snd.smul (.bilinear (.const u) a symOuter)))
    (z.smul (a.bilinear a outer))) (p.smul (lifts_screen h)))
    (.bilinear (.const u) g.snd.fst.fst symOuter)) (a.bilinear g.snd.fst.snd symOuter)) g.snd.snd

lemma lifts_split (h : LiftsOn q s) (g : LiftsOn M s) :
    LiftsOn (fun x => split (q x) (M x)) s :=
  have a := lifts_e h
  have p := lifts_screen h
  have v := g.bilinear (.const u) (mulVecBilin K K)
  have w := g.bilinear a (mulVecBilin K K)
  have c : LiftsOn (fun x => crop (q x) (M x)) s :=
    .pair (.pair (.pair (v.bilinear (.const u) (dotProductBilin K K))
      (v.bilinear a (dotProductBilin K K)))
      (.pair (w.bilinear a (dotProductBilin K K)) (g.linear trL)))
    (.pair (.pair (p.bilinear v (mulVecBilin K K)) (p.bilinear w (mulVecBilin K K))) (.const _))
  c.add ((g.sub (lifts_build h c)).linear spare)

end

variable {r : ℝ}

lemma price_u : Price 0 u := by
  rw [price_pi_iff]
  intro i; rw [u, Pi.single_apply]; split <;> [exact .one; exact .zero]

lemma price_e : Price 0 (e n) := Price.ktx .zero (KSph.price_iff.mp n.price_zero).neg

lemma price_outer {p : ℝ} (h : Price p x) (g : Price r y) :
    Price (p+r) (vecMulVec x y) :=
  price_matrix_iff.mpr fun i j => (h.apply i).mul (g.apply j)

lemma price_sy (h : Price 0 x) (g : Price r y) : Price r (sy x y) :=
  .add (by simpa using price_outer h g) (by simpa using price_outer g h)

lemma price_sq (h : Price 0 x) : Price 0 (sq x) := by simpa [sq] using price_outer h h

lemma price_screen : Price 0 (screen n) :=
  .sub (.sub .one (price_sq price_u)) (price_sq price_e)

lemma price_eta : Price 0 η := by
  rw [eta_eq, two_smul K]
  exact .sub .one (.add (price_sq price_u) (price_sq price_u))

lemma price_tr (h : Price r H) : Price r (tr H) :=
  Price.sum (s:=Finset.univ) fun i _ => by simpa using (price_eta.matMul h).entry i i

lemma price_side (h : Price r x) : Price r (side n x) := by
  simpa [side] using (price_screen (n:=n)).mulVec h

lemma exact_two : ExactPrice 0 (2 : K) := by
  refine ⟨.ofNat _, fun h => ?_⟩
  have e := h.abs_lt (ExactPrice.one (A := K)).low
  norm_num at e

lemma price_build (h : Price r c) : Price r (build n c) := by
  have a := price_e (n:=n)
  have t := h.fst.fst.fst
  have z := h.fst.snd.fst
  have p := ((h.fst.snd.snd.add t).sub z).div exact_two.low
  rw [build_eq]
  refine .add (.add (.add (.add (.add (.add ?_ ?_) ?_) ?_)
    (price_sy price_u h.snd.fst.fst)) (price_sy a h.snd.fst.snd)) h.snd.snd
  · simpa using t.smul (price_sq price_u)
  · simpa using h.fst.fst.snd.smul (price_sy price_u a)
  · simpa using z.smul (price_sq a)
  · simpa using p.smul (price_screen (n:=n))

lemma price_split (h : Price r H) : Price r (split n H) := by
  have a := price_e (n:=n)
  have v := h.mulVec price_u
  have w := h.mulVec a
  rw [add_zero] at v w
  have c : Price r (crop n H) := by
    rw [crop_eq]
    refine .pair (.pair (.pair ?_ ?_) (.pair ?_ (price_tr h)))
      (.pair (.pair (price_side v) (price_side w)) .zero)
    · simpa using v.kdot price_u
    · simpa using v.kdot a
    · simpa using w.kdot a
  rw [split_eq, spare_eq, shear_eq]
  exact c.add (.pair (.pair (.pair .zero .zero) (.pair .zero .zero))
    (.pair (.pair .zero .zero) (h.sub (price_build c))))

abbrev Surf := KMat 3 3

lemma shore_top (M : Surf) (j) : shore M 0 j = 0 := by simp [shore]
lemma shore_left (M : Surf) (i) : shore M i 0 = 0 := by cases i using Fin.cases <;> simp [shore]
lemma shore_down (M : Surf) (i j : Fin 3) : shore M i.succ j.succ = M i j := by simp [shore]

def shoreL : Surf →ₗ[K] Tn where
  toFun := shore
  map_add' A B := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [shore]
  map_smul' a A := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [shore]

def land : Tn →ₗ[K] Surf where
  toFun H := H.submatrix Fin.succ Fin.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma land_shore (M : Surf) : land (shore M) = M := Matrix.ext (shore_down M)

lemma shore_mul (M : Surf) (x : V) : shore M *ᵥ x = ktx 0 (M *ᵥ ksp x) := by
  ext i
  cases i using Fin.cases <;>
    simp [mulVec, dotProduct, shore_top, shore_left, shore_down, Fin.sum_univ_succ]
  rfl

lemma shore_u (M : Surf) : shore M *ᵥ u = 0 := by
  ext i
  simp [mulVec, u, shore_left]

lemma shore_trace (M : Surf) : (shore M).trace = M.trace := by
  simp [Matrix.trace, Fin.sum_univ_succ, shore_top, shore_down]

lemma shore_tt {M : Surf} (h : M.IsSymm) (g : M *ᵥ n.val = 0) (t : M.trace = 0) :
    TT n (shore M) := by
  have h' : (shore M).IsSymm := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [shore_top, shore_left, shore_down]
    exact h.apply _ _
  refine ⟨h', shore_u M, ?_, ?_⟩
  · simp [shore_mul, e, mulVec_neg, g]
  · rw [tr, eta_left h' (shore_u M), shore_trace, t]

lemma TT.shore_land (h : TT n H) : shore (land H) = H := by
  have hz (i) : H i 0 = 0 := by
    simpa [mulVec, dot_u] using congrFun h.time i
  ext i j
  cases i using Fin.cases
  · rw [shore_top, h.symm.apply, hz]
  · cases j using Fin.cases
    · rw [shore_left, hz]
    · rw [shore_down]; rfl

lemma TT.land_symm (h : TT n H) : (land H).IsSymm := h.symm.submatrix _

lemma TT.land_trace (h : TT n H) : (land H).trace = 0 := by
  rw [← shore_trace, h.shore_land, h.trace_eq]

lemma TT.land_norm (h : TT n H) : land H *ᵥ n.val = 0 := by
  have t := congrArg ksp (shore_mul (land H) (e n))
  rw [h.shore_land, h.norm] at t
  simpa [e, mulVec_neg] using t.symm

lemma price_shore {M : Surf} (h : Price r M) : Price r (shore M) := by
  rw [price_matrix_iff]
  intro i j
  cases i using Fin.cases
  · rw [shore_top]; exact .zero
  cases j using Fin.cases
  · rw [shore_left]; exact .zero
  · rw [shore_down]; exact h.entry _ _

lemma price_land (h : Price r H) : Price r (land H) :=
  price_matrix_iff.mpr fun i j => h.entry i.succ j.succ

end

namespace Ribbon

open ZoomCalc
open Matrix

variable [Zoom]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [ElemTheory]
variable {N : Net} {v w r : ℝ}

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [Pane A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {S : Type} [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] [Pane B]

variable (f : Ribbon N A) (g : Ribbon N B)

def pair : Ribbon N (A × B) where
  run t z n := (f t z n, g t z n)
  good := {
    lift := .pair f.good.lift g.good.lift
    depth := fun _ _ _ h => .pair (f.good.depth _ _ h) (g.good.depth _ _ h)
    angle := fun _ _ _ h => .pair (f.good.angle _ _ h) (g.good.angle _ _ h)
    band := fun n z h => by
      simpa using ((f.good.band n h).linear (.inl K A B)).add
        ((g.good.band n h).linear (.inr K A B))
    proj := fun _ _ _ _ => Prod.ext (f.proj ..) (g.proj ..)
    flip := fun _ _ _ _ => Prod.ext (f.flip ..) (g.flip ..)
    sweep := fun _ _ h _ q p _ k => Prod.ext (f.good.sweep _ h q p k) (g.good.sweep _ h q p k) }
  off _ _ _ h := Prod.ext (f.off _ _ h) (g.off _ _ h)

def post (L : A →ₗ[K] B) (proj : ∀ n x, Pane.proj n (L x) = L (Pane.proj n x))
    (flip : ∀ x, Pane.flip (L x) = L (Pane.flip x)) : Ribbon N B where
  run t z n := L (f t z n)
  good := {
    lift := f.good.lift.linear L
    depth := fun _ _ _ h => (f.good.depth _ _ h).linear L
    angle := fun _ _ _ h => (f.good.angle _ _ h).linear L
    band := fun _ _ h => (f.good.band _ h).linear L
    proj := fun _ _ _ _ => by rw [proj, f.proj]
    flip := fun _ _ _ _ => by rw [flip, f.flip]
    sweep := fun _ _ h _ q p _ k => by rw [f.good.sweep _ h q p k, map_zero] }
  off _ _ _ h := by rw [f.off _ _ h, map_zero]

lemma run_pair (t z n) : (pair f g) t z n = (f t z n, g t z n) := rfl

lemma exists_pair (h : Ribbon N (A × B)) : ∃ f g, h = pair f g :=
  ⟨post h (.fst K A B) (fun _ _ => rfl) (fun _ => rfl),
    post h (.snd K A B) (fun _ _ => rfl) (fun _ => rfl),
    ext (fun _ _ _ _ => rfl)⟩

lemma dt_pair : dt (pair f g) = pair (dt f) (dt g) :=
  ext fun t z n h => by
    rw [run_dt _ _ _ h, run_pair, run_dt _ _ _ h, run_dt _ _ _ h]
    exact (f.ht t n h).difZ_pair (g.ht t n h) _

lemma dz_pair : dz (pair f g) = pair (dz f) (dz g) :=
  ext fun t z n h => by
    rw [run_dz _ _ _ h, run_pair, run_dz _ _ _ h, run_dz _ _ _ h]
    exact (f.hz t n h).difZ_pair (g.hz t n h) _

lemma run_z4 (t z n) : z4 f t z n = z^4 • f t z n := by
  simp only [z4, run_Z]; module

variable {f g}

lemma Pays.pair (h : Pays r v f) (k : Pays r v g) : Pays r v (pair f g) :=
  fun _ _ _ l => .pair (h _ _ _ l) (k _ _ _ l)

lemma Source.unpack (h : Source v (pair f g)) : Source v f ∧ Source v g :=
  ⟨fun _ hr _ hp _ _ _ l => (h _ hr _ hp _ _ _ l).fst,
   fun _ hr _ hp _ _ _ l => (h _ hr _ hp _ _ _ l).snd⟩

lemma Match.pair {a b} (h : Match w a f) (k : Match w b g) : Match w (pair a b) (pair f g) := by
  obtain ⟨x,rfl,h⟩ := h
  obtain ⟨y,rfl,k⟩ := k
  refine ⟨Ribbon.pair x y, ext fun t z n _ => ?_, fun r hr => (h r hr).pair (k r hr)⟩
  rw [run_pair, run_z4, run_z4, run_z4]; rfl

lemma Van.pair {j} (h : Van j f) (k : Van j g) : Van j (pair f g) := by
  induction j generalizing f g with
  | zero => trivial
  | succ j ih =>
    exact ⟨fun _ _ => Prod.ext (h.1 ..) (k.1 ..), by rw [dz_pair]; exact ih h.2 k.2⟩

end

def body (H : Ribbon N Cells) (t z : K) (n : KS2) := build n (H t z n)

lemma shape (H : Ribbon N Cells) (t z n) : Shape n (H t z n) := proj_cells.mp (H.proj ..)
lemma trans (f : Ribbon N V) (t z n) : Trans n (f t z n) := proj_v.mp (f.proj ..)
lemma tt (f : Ribbon N Tn) (t z n) : TT n (f t z n) := proj_tn.mp (f.proj ..)

section

variable (a b c d : Ribbon N K) (x y : Ribbon N V) (s : Ribbon N Tn)

def kit : Ribbon N Cells :=
  pair (pair (pair a b) (pair c d)) (pair (pair x y) s)

lemma run_kit (t z n) : kit a b c d x y s t z n =
    cells (a t z n) (b t z n) (c t z n) (d t z n) (x t z n) (y t z n) (s t z n) := rfl

lemma dt_kit :
    dt (kit a b c d x y s) = kit (dt a) (dt b) (dt c) (dt d) (dt x) (dt y) (dt s) := by
  simp only [kit, dt_pair]

lemma dz_kit :
    dz (kit a b c d x y s) = kit (dz a) (dz b) (dz c) (dz d) (dz x) (dz y) (dz s) := by
  simp only [kit, dz_pair]

end

lemma exists_kit (F : Ribbon N Cells) : ∃ a b c d x y s, F = kit a b c d x y s := by
  obtain ⟨A,B,rfl⟩ := F.exists_pair
  obtain ⟨C,D,rfl⟩ := A.exists_pair
  obtain ⟨a,b,rfl⟩ := C.exists_pair
  obtain ⟨c,d,rfl⟩ := D.exists_pair
  obtain ⟨X,s,rfl⟩ := B.exists_pair
  obtain ⟨x,y,rfl⟩ := X.exists_pair
  exact ⟨_,_,_,_,_,_,_,rfl⟩

/-- Compact divergence in the two-variable plane. -/
def div (F : Ribbon N Cells) (t z : K) (n : KS2) :=
  z • (body (dt F) t z n *ᵥ u + body (dz F) t z n *ᵥ e n) +
    tr (body F t z n) • e n

def Small (w : ℝ) (F : Ribbon N Cells) : Prop :=
  ∀ t z n r, Layer r z → Price (w-r) (div F t z n)

lemma Small.parts {a b c d : Ribbon N K} {x y : Ribbon N V} {s : Ribbon N Tn}
    (h : Small w (kit a b c d x y s)) :
    Tiny w (Z (dt a + dz b)) ∧ Tiny w (Z (dt b + dz c) + d) ∧ Tiny w (Z (dt x + dz y)) := by
  let i := Z (dt a + dz b)
  let j := Z (dt b + dz c) + d
  let l := Z (dt x + dz y)
  have flat_price (t z n r) (m : Layer r z) :
      Price (w-r) (flat n (i t z n) (j t z n) (l t z n)) := by
    convert h t z n r m using 1
    simp only [div, body, (shape ..).col_u, (shape ..).col_e, (shape ..).trace]
    simp only [
      dt_kit, dz_kit, run_kit, cells, flat, i, j, l, run_Z, run_add, smul_eq_mul]
    module
  refine ⟨fun r _ t z n m => ?_, fun r _ t z n m => ?_, fun r _ t z n m => ?_⟩
  · exact (flat_ut (i t z n) (j t z n) (l.trans t z n)) ▸ ((flat_price t z n r m).kdot price_u).mono (by simp)
  · exact (flat_ez (i t z n) (j t z n) (l.trans t z n)) ▸ ((flat_price t z n r m).kdot price_e).mono (by simp)
  · exact (flat_side _ _ (l.trans t z n)) ▸ price_side (flat_price t z n r m)

/-- Block equation, related below to dS. -/
def Equation (h a : Ribbon N Cells) : Prop :=
  ∃ s t p l v x u,
    h = kit (s-t) p l (t+l) v x u ∧
    a = kit (aTT s l) (aTZ s l) (aZZ s t p l) (traceEq s t p l)
      (aTA v x) (aZA v x) (aShear u)

structure Reply (w q : ℝ) (f : Ribbon N Cells) (b j : Ribbon N Tn)
    (h : Ribbon N Cells) : Prop where
  van : Van 3 h
  trace (t n) : coeffZ (fun z => tr (body h t z n)) 3 = 0
  radial (t z n) (hz : High 0 z) : body h t z n *ᵥ e n = 0
  bulk (r : ℝ) (hr : r ≤ 0) : Pays r (q+r-70) h
  law : ∃ a, Equation h a ∧ Match w a f
  tail (t z n) (hz : Far N z) :
    Price (q-70) (body h t z n - z • (b (t+z) 0 n + b (t-z) 0 n + j (t-z) 0 n))

lemma Kept.pays {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {R} [Reps A R] [Pane A] {f : Ribbon N A}
    (h : Kept v f) (hr : r ≤ 0) {q : ℝ} (hq : q ≤ v) : Pays r (q+r-70) f :=
  fun _ _ _ l => (h r hr v (.inl rfl) _ _ _ l).mono (by linarith)

theorem reply {f : Ribbon N Cells} (hf : Source v f) (hd : Small w f) :
    ∃ j, Tone (v-63) j ∧ ∀ q, q ≤ v → ∀ b, Tone q b → ∃ h, Reply w q f b j h := by
  obtain ⟨a,c,d,g,i,k,F,rfl⟩ := exists_kit f
  obtain ⟨da,dc,di⟩ := hd.parts
  unfold kit at hf
  obtain ⟨fst,snd⟩ := hf.unpack
  obtain ⟨sd,sg⟩ := fst.unpack.2.unpack
  obtain ⟨s,t,p,l,vs,vt,vp,vl,ks,kt,kp,kl,ma,mc,md,mg⟩ :=
    scalar_response fst.unpack.1.unpack.2 sd sg da dc
  obtain ⟨V,x,vv,vx,kv,kx,mi,mk⟩ := vector_response snd.unpack.1.unpack.2 di
  obtain ⟨j,hj,hs⟩ := shear_response snd.unpack.2
  refine ⟨j,hj,?_⟩
  intro q hq b hb
  obtain ⟨u,vu,pu,mu,tail⟩ := hs _ hq _ hb
  have tr4 := vt.add (vl.van 4)
  refine ⟨kit (s-t) p l (t+l) V x u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .pair (.pair (.pair (vs.add vt.lower.neg) (vp.van 3))
      (.pair (vl.van 3) tr4.lower)) (.pair (.pair vv (vx.van 3)) vu)
  · intro t n
    simp only [body, (shape ..).trace]
    exact tr4.coeff t n _ (by decide)
  · intro t z n hz
    rw [body, (shape ..).col_e, run_kit]
    simp [flat, vp t z n hz, vl t z n hz, vx t z n hz, run_zero]
  · intro r hr
    exact .pair (.pair (.pair ((ks.pays hr hq).sub (kt.pays hr hq)) (kp.pays hr hq))
      (.pair (kl.pays hr hq) ((kt.pays hr hq).add (kl.pays hr hq))))
      (.pair (.pair (kv.pays hr hq) (kx.pays hr hq)) (pu r hr))
  · exact ⟨_, ⟨s,t,p,l,V,x,u,rfl,rfl⟩,
      .pair (.pair (ma.pair mc) (md.pair mg)) (.pair (mi.pair mk) (match_of mu))⟩
  · intro t z n hz
    rw [body, run_kit, run_sub, run_add, ks.ends _ _ _ hz, kt.ends _ _ _ hz, kp.ends _ _ _ hz,
      kl.ends _ _ _ hz, kv.ends _ _ _ hz, kx.ends _ _ _ hz, sub_zero, add_zero, build_shear]
    exact tail t z n hz

end Ribbon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wall
