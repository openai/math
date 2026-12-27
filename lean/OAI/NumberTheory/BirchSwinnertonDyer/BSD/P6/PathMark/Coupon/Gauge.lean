module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.EdgeTint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CrossChart

/-!
# Adapted gauge

A cut's associated scale uses fiber coordinates in which its section
is 1 wherever nonzero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open CategoryTheory Common Sch Plate Filter Topology

namespace Coupon
open LineMod
open scoped TensorProduct

variable {X : QP ℚ} (c : Cut X.space) {A B : X.space.AffChart}
variable {x : X.space.All}

def veil : Set X.space.All := {x | c.Zero x.pt}

/-- Cutting section. -/
def blade := mask (veil c)ᶜ

open Classical in
def key (x : X.space.All) : (c.L.fiber x.pt).Frame :=
  if h : c.Good x.pt then h.frame else Classical.ofNonempty

theorem key_of {c : Cut X.space} (hx : x ∉ veil c) :
    (key c x).val = c.s.app x.pt := by
  rw [key, _root_.dite_eq_left ((c.field _).mpr hx)]
  rfl

theorem key_coord (x : X.space.All) :
    (key c x).coord (c.s.app x.pt) = blade c x := by
  by_cases hx : x ∈ veil c
  · rw [blade, mask_out (Set.notMem_compl_iff.mpr hx)]
    rw [show c.s.app x.pt = 0 from hx, map_zero]
  · rw [← key_of hx, Frame.coord_val, blade, mask_in hx]

open Classical in
def face (e : c.Frame A) (x : X.space.All) : ℂ :=
  if h : x ∈ A.region then (key c x).coord (c.evalFrame e h).val else 1

theorem face_eq (e : c.Frame A) (hx : x ∈ A.region) :
    face c e x = (key c x).coord (c.evalFrame e hx).val := _root_.dite_eq_left hx

theorem face_res (e : c.Frame A) (h : B ≤ A) (hx : x ∈ B.region) :
    face c e x = face c (c.resFrame e h) x := by
  rw [face_eq _ _ (AffChart.region_mono h hx), face_eq _ _ hx]
  rw [←c.evalFrame_map e (AffChart.le_iff.mp h) _ _ _ (B.map_lift hx)]
  rfl

private theorem coord_comp {L : LineMod ℂ} (k e : L.Frame) (x : L) :
    k.coord x = k.coord e.val * e.coord x := by
  conv_lhs => rw [← e.coord_smul_val x, map_smul, smul_eq_mul]
  exact mul_comm ..

theorem blade_formula (e : c.Frame A) (hx : x ∈ A.region) :
    blade c x = face c e x * A.value (c.equation e) x := by
  rw [face_eq _ _ hx, AffChart.value, c.eval_coord e hx, ←key_coord]
  exact coord_comp ..

theorem face_ratio (e f : c.Frame A) (hx : x ∈ A.region) :
    face c f x = face c e x * A.value (e.coord f.val) x := by
  rw [face_eq _ _ hx, face_eq _ _ hx, A.value_eq hx, (c.L.map _ _ (A.map_lift hx)).coord]
  exact coord_comp ..

theorem face_ne (e : c.Frame A) (x) : face c e x ≠ 0 := by
  unfold face
  split
  · rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact Frame.generates _ |>.ne_zero
  · exact one_ne_zero

theorem face_alg (e : c.Frame A) (f : c.Frame B) (hx : x ∈ A.region) (kx : x ∈ B.region) :
    AlgAt ((face c e)⁻¹ * face c f) x := by
  obtain ⟨d,hd,i⟩ := exists_affChart_le (V := A.opens ⊓ B.opens)
    (p := x.support) ⟨(A.mem_region' _).mp hx, (B.mem_region' _).mp kx⟩
  obtain ⟨a : d ≤ A, b : d ≤ B⟩ := le_inf_iff.mp i
  have m := (d.mem_region' _).mpr hd
  refine ⟨d,(c.resFrame e a).coord (c.resFrame f b).val,m,?_⟩
  filter_upwards [d.region_mem m] with y hy
  rw [Pi.mul_apply, Pi.inv_apply, face_res c e a hy, face_res c f b hy,
    inv_mul_eq_iff_eq_mul₀ (face_ne c _ _)]
  exact face_ratio _ _ _ hy

theorem has_face (x : X.space.All) :
    ∃ A : X.space.AffChart, x ∈ A.region ∧ Nonempty (c.Frame A) := by
  obtain ⟨A,h,-,m⟩ := c.L.exists_frame_chart_le (V := ⊤) (p := x.support) trivial
  exact ⟨A,(A.mem_region' _).mpr h,m⟩

private theorem has_gauge :
    ∃ s : Scale X, ∀ {A} (e : c.Frame A) {x}, x ∈ A.region → s.Reg (face c e) x := by
  choose chart h e using has_face c
  let z (x) := face c (e x).some
  let a (x) : (X.space.All → ℂ)ˣ :=
    ⟨z x,(z x)⁻¹,funext fun _ => mul_inv_cancel₀ (face_ne c _ _),
      funext fun _ => inv_mul_cancel₀ (face_ne c _ _)⟩
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro x
    filter_upwards [(chart x).region_mem (h x)] with y hy
    exact face_alg c _ _ (h y) hy
  · intro B b x hx
    exact face_alg c _ _ (h x) hx

/-- Gauge of a cut in adapted coordinates. -/
@[no_expose] def gauge := (has_gauge c).choose

theorem reg_face (e : c.Frame A) (hx : x ∈ A.region) :
    (gauge c).Reg (face c e) x :=
  (has_gauge c).choose_spec e hx

theorem reg_blade (x : X.space.All) :
    (gauge c).Reg (blade c) x := by
  obtain ⟨A,hx,⟨e⟩⟩ := has_face c x
  refine (gauge c).fabric.cong ((gauge c).fabric.smul
    (A.algAt hx (c.equation e)) (reg_face c e hx)) ?_
  filter_upwards [A.region_mem hx] with y hy
  rw [blade_formula c e hy]; exact mul_comm (G := ℂ) _ _

theorem closed_veil : IsClosed (veil c) := by
  rw [←isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have : blade c x ≠ 0 := by rw [blade, mask_in hx]; exact one_ne_zero
  filter_upwards [(reg_blade c x).eventually_ne this] with y hy
  exact by_contra fun k => hy (mask_out k)

theorem reg_one (hx : x ∉ veil c) : (gauge c).Reg 1 x := by
  refine (gauge c).fabric.cong (reg_blade c x) ?_
  filter_upwards [(closed_veil c).isOpen_compl.mem_nhds hx] with y hy
  exact mask_in hy

/-! ### Gauge ratios -/

variable {c} {S T : Type} [CommRing S] [CommRing T] {M N : LineBundle X.space}
  (i : M.Iso N) {f : ℚ →+* S} {g : ℚ →+* T}
  {p : X.space.pt f} {q : X.space.pt g}

def rat (s : (M.fiber p).Frame) (t : (N.fiber p).Frame) :=
  t.coord (i.app p s.val)

theorem rat_ne [Nontrivial S] (s : (M.fiber p).Frame) (t : (N.fiber p).Frame) :
    rat i s t ≠ 0 := by
  rw [ne_eq, rat, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  exact s.generates.ne_zero

theorem rat_map (s : (M.fiber p).Frame) (t : (N.fiber p).Frame)
    (r : S →+* T) (h : r.comp f = g) (e : X.space.map r h p = q) :
    r (rat i s t) =
    rat i ((M.map r h e).frame s) ((N.map r h e).frame t) := by
  rw [rat, (N.map r h e).coord, i.naturality]
  rfl

theorem rat_ratio {r : ℚ →+* ℂ} {p : X.space.pt r}
    (s s' : (M.fiber p).Frame) (t t' : (N.fiber p).Frame) :
    s.coord s'.val * rat i s t = t.coord t'.val * rat i s' t' := by
  rw [rat, ←smul_eq_mul, ←map_smul, ←map_smul, Frame.coord_smul_val]
  exact coord_comp t t' _

variable (a b c d : Cut X.space) (u : (a.L * b.L).Iso (c.L * d.L))

@[instance_reducible] def duo (e : (a.L.fiber p).Frame) (g : (b.L.fiber p).Frame) :
    ((a.L * b.L).fiber p).Frame := e.mul g

/-- Iso weight in the key coordinates. -/
def glint (x : X.space.All) :=
  rat u (duo a b (key a x) (key b x)) (duo c d (key c x) (key d x))

theorem glint_ne (x : X.space.All) : glint a b c d u x ≠ 0 :=
  rat_ne u _ _

theorem duo_coord (e : (a.L.fiber p).Frame) (g : (b.L.fiber p).Frame)
    (e' : (a.L.fiber p).Frame) (g' : (b.L.fiber p).Frame) :
    (duo a b e g).coord (duo a b e' g').val =
      e.coord e'.val * g.coord g'.val :=
  Frame.coord_mul ..

theorem duo_map (e : a.Frame A) (g : b.Frame A) (hx : x ∈ A.region) :
    ((a.L * b.L).map _ _ (A.map_lift hx)).frame (duo a b e g) =
    duo a b (a.evalFrame e hx) (b.evalFrame g hx) :=
  Trans.frame_tensor ..

theorem glint_ratio (ea : a.Frame A) (eb : b.Frame A) (ec : c.Frame A) (ed : d.Frame A)
    (hx : x ∈ A.region) :
    face a ea x * face b eb x * glint a b c d u x =
    face c ec x * face d ed x *
      A.value (rat u (duo a b ea eb) (duo c d ec ed)) x := by
  rw [glint, face_eq _ _ hx, face_eq _ _ hx, face_eq _ _ hx, face_eq _ _ hx,
    A.value_eq hx, rat_map _ _ _ _ _ (A.map_lift hx),
    duo_map, duo_map, ← duo_coord a b, ← duo_coord c d]
  exact rat_ratio ..

private theorem simultaneous (x : X.space.All) :
    ∃ A : X.space.AffChart, x ∈ A.region ∧ Nonempty (a.Frame A) ∧ Nonempty (b.Frame A) ∧
      Nonempty (c.Frame A) ∧ Nonempty (d.Frame A) := by
  let cuts : Bool × Bool → Cut X.space
    | (false,false) => a
    | (false,true) => b
    | (true,false) => c
    | (true,true) => d
  obtain ⟨A,e,ha,-⟩ := CrossAt.frames cuts (p := x.support) (V := ⊤) trivial
  exact ⟨A,(A.mem_region' _).mpr ha, ⟨e (false,false)⟩, ⟨e (false,true)⟩,
    ⟨e (true,false)⟩, ⟨e (true,true)⟩⟩

theorem reg_glint (x : X.space.All) :
    Scale.Reg ((gauge c * gauge d)/(gauge a * gauge b)) (glint a b c d u) x := by
  obtain ⟨A,hx,⟨ea⟩,⟨eb⟩,⟨ec⟩,⟨ed⟩⟩ := simultaneous a b c d x
  have hab := ((reg_face a ea hx).mul (reg_face b eb hx)).inv
    (mul_ne_zero (face_ne _ _ _) (face_ne _ _ _))
  have hcd := (reg_face c ec hx).mul (reg_face d ed hx)
  let z := rat u (duo a b ea eb) (duo c d ec ed)
  have hz := (hcd.mul (Scale.Reg.one_iff.mpr (A.algAt hx z)))
  rw [mul_one] at hz
  rw [div_eq_mul_inv,mul_comm]
  refine Scale.fabric _ |>.cong (hab.mul hz) ?_
  filter_upwards [A.region_mem hx] with y hy
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (face_ne _ _ _) (face_ne _ _ _))]
  exact (glint_ratio _ _ _ _ _ _ _ _ _ hy).symm

theorem glint_read (ha : x ∉ veil a) (hb : x ∉ veil b) (hc : x ∉ veil c) (hd : x ∉ veil d)
    (r : ℂ) (h : u.app x.pt (tmul (a.s.app x.pt) (b.s.app x.pt)) =
      r • (tmul (c.s.app x.pt) (d.s.app x.pt))) :
    glint a b c d u x = r := by
  rw [←key_of ha, ←key_of hb, ←key_of hc, ←key_of hd] at h
  symm
  exact ((duo c d _ _).eq_coord_iff ..).mpr h.symm
end Coupon

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
