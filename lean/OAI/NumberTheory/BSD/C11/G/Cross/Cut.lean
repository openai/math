module
public import OAI.NumberTheory.BSD.C11.G.Cross.Grid
public import OAI.NumberTheory.BSD.C11.G.Cross.Dim
public import OAI.NumberTheory.BSD.AG.Rel.Forms

/-!
# The divisor of a grid
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

variable {p q : Vec} {m : ℕ}

lemma bar_col_self [Basic] (p : Vec) (t : surf.K) :
    (bar p).comp (Map.col t p) = Map.const (bar p t) :=
  Map.ext fun x => by rw [Map.comp_apply, bar_col, area_self, zero_smul, add_zero, Map.const_apply]

lemma bar_sub_comp [Basic] (p : Vec) (t : surf.K) :
    (bar p).comp (Map.id - Map.const t) =
      (Map.id - Map.const (bar p t)).comp (bar p) :=
  Map.ext fun x => by simp only [Map.comp_apply, Map.sub_apply, Map.id_apply, Map.const_apply, bar_sub]

lemma along_col_zero [Basic] {D : Line M.sp} (h : Rigid D) (p : Vec) (t : surf.K) :
    (D.pull (bar p).hom).pull (Map.col t p).hom = 0 := by
  rw [← Line.pull_comp, ← Map.comp_hom, bar_col_self, h.pull_const]

namespace Grid

/-- The divisor line pulled from the level base. -/
def base (G : Grid p m) : Line M.sp := ∑ i, θ (Map.id - Map.const (G.level i))

def cut (G : Grid p m) : Line surf.sp := G.base.pull (bar p).hom

lemma rigid_base (G : Grid p m) : Rigid G.base := .sum _ fun _ _ => rigid_θ _

lemma rigid_cut (G : Grid p m) : Rigid G.cut := (rigid_base G).pull _

lemma cut_path [Basic] (G : Grid p m) (i) : G.cut.pull (G.path i).hom = 0 :=
  along_col_zero G.rigid_base p _

lemma cut_sum (G : Grid p m) :
    G.cut = ∑ i, θ ((Map.id - Map.const (G.level i)).comp (bar p)) :=
  map_sum (Line.pullHom (bar p).hom) _ _

lemma cut_shift [Basic] (G : Grid p m) (r : surf.K) :
    (G.shift r).cut = G.cut.pull (Map.id + Map.const r).hom := by
  rw [cut_sum, cut_sum]
  change _ = Line.pullHom _ _
  rw [map_sum]
  apply Finset.sum_congr rfl; intro i _
  suffices ((Map.id - Map.const ((G.shift r).level i)).comp (bar p)) =
      ((Map.id - Map.const (G.level i)).comp (bar p)).comp (Map.id + Map.const r) from
    congrArg θ this
  apply Map.ext; intro s
  simp only [Map.comp_apply, Map.sub_apply, Map.id_apply, Map.const_apply, Map.add_apply,
    bar_add, level_shift]
  abel

open scoped Classical in
/-- Values at k-points of the grid divisor section. Strictly 1 away from the grid. -/
def z (G : Grid p m) (s : surf.K) : k := if G.On s then 0 else 1

lemma z_zero {G : Grid p m} {s} (h : G.On s) : G.z s = 0 := ite_eq_left h

lemma z_one {G : Grid p m} {s} (h : ¬ G.On s) : G.z s = 1 := ite_eq_right h

lemma z_path (G : Grid p m) (i x) : G.z (G.path i x) = 0 :=
  z_zero (G.on_path ..)

lemma z_shift (G : Grid p m) (r s : surf.K) :
    (G.shift r).z s = G.z (s + r) := by
  have h : (G.shift r).On s ↔ G.On (s + r) := by
    apply exists_congr; intro i
    rw [level_shift, bar_add, eq_sub_iff_add_eq]
  by_cases hs : (G.shift r).On s
  · rw [z_zero hs, z_zero (h.mp hs)]
  · rw [z_one hs, z_one (mt h.mpr hs)]

lemma z_prod [Curve.CoordAPI] (G : Grid p m) :
    G.z = ∏ i, (fun s => zeta (bar p s - G.level i)) := by
  funext s
  rw [Finset.prod_apply]
  by_cases h : G.On s
  · rw [z_zero h]
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hi, sub_self, zeta_zero])).symm
  · rw [z_one h]
    symm
    exact Finset.prod_eq_one fun i _ => zeta_one (sub_ne_zero.mpr (fun e => h ⟨i,e⟩))

lemma zeta_sub_mem [Curve.ThetaAPI] {X : Shape} (f : Map X M) (t : M.K) :
    (fun x => zeta (f x - t)) ∈ Γ' (θ ((Map.id - Map.const t).comp f)) := by
  have he : (fun x => zeta (f x - t)) =
      (fun x => zeta (((Map.id - Map.const t).comp f) x)) :=
    funext fun _ => by rw [Map.comp_apply, Map.sub_apply, Map.const_apply, Map.id_apply]
  exact he.symm ▸ zeta_mem' _

lemma z_mem [Curve.CoordAPI] [Curve.ThetaAPI] (G : Grid p m) : G.z ∈ Γ' G.cut := by
  rw [z_prod, cut_sum]
  exact ΓOn.prod _ fun i _ => zeta_sub_mem (bar p) (G.level i)

lemma Good.z_cross_ne [Basic] [MulFib] {G : Grid p m} (hg : G.Good)
    (ha : area p q ≠ 0) (t : surf.K) :
    (fun x => G.z (Map.col t q x)) ≠ 0 := by
  have : Infinite M.K := Infinite.of_injective _ (Shape.pt_injective M)
  obtain ⟨C,hc,-⟩ := hg.cuts ha t
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset C
  intro h
  have := congrFun h x
  exact one_ne_zero ((z_one (mt (hc x).mpr hx)).symm.trans this)

lemma Good.z_ne [Basic] {G : Grid p m} (hg : G.Good) : G.z ≠ 0 := by
  have : Infinite M.K := Infinite.of_injective _ (Shape.pt_injective M)
  obtain ⟨y,hy⟩ := (Set.finite_range G.level).exists_notMem
  obtain ⟨s,rfl⟩ := bar_surj hg.prim y
  have hs : ¬ G.On s := by
    rintro ⟨i,hi⟩
    exact hy ⟨i,hi.symm⟩
  intro h
  exact one_ne_zero ((z_one hs).symm.trans (congrFun h s))

end Grid
end OAI.NumberTheory.BSD.C11.G.Cross

/-!
# Array codes of sections on a grid
-/
namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

/-- Cancellation on k-point section arrays. -/
lemma cancel [Basic] {X : Shape} [Good X] {L D : Line X.sp} {f g z : X.K → k}
    (hf : f ∈ Γ' L) (hg : g ∈ Γ' L) (hz : z ∈ Γ' D) (hn : z ≠ 0)
    (he : f * z = g * z) : f = g :=
  sub_eq_zero.mp ((Γ'.domain (Submodule.sub_mem _ hf hg) hz
    (by rw [sub_mul, he, sub_self])).resolve_right hn)

abbrev Table (m : ℕ) := Fin m → M.K → k

variable {p : Vec} {m : ℕ}

namespace Grid

/-- Restrict arrays from the surface to the grid. -/
def along (G : Grid p m) : (surf.K → k) →ₗ[k] Table m where
  toFun f i x := f (G.path i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma along_apply (G : Grid p m) (f : surf.K → k) (i x) : G.along f i x = f (G.path i x) :=
  rfl

lemma along_mul (G : Grid p m) (f g : surf.K → k) :
    G.along (f * g) = G.along f * G.along g := rfl

lemma along_z (G : Grid p m) : G.along G.z = 0 :=
  funext fun i => funext fun x => z_path G i x

/-- All sections on the grid. -/
def pieces (G : Grid p m) (L : Line surf.sp) : Submodule k (Table m) :=
  rows (fun i => Γ' (L.pull (G.path i).hom))

/-- Those extending over the surface, **after twisting by the grid divisor**
(which pulls back strictly to zero on each curve). -/
def exts (G : Grid p m) (L : Line surf.sp) : Submodule k (Table m) :=
  (Γ' (L + G.cut)).map G.along

variable {G : Grid p m} {L D : Line surf.sp} {f : surf.K → k} {a b : Table m}

lemma mem_pieces : a ∈ G.pieces L ↔ ∀ i, a i ∈ Γ' (L.pull (G.path i).hom) :=
  Iff.rfl

lemma pieces_mul (ha : a ∈ G.pieces L) (hb : b ∈ G.pieces D) :
    a * b ∈ G.pieces (L + D) := by
  rw [mem_pieces]
  intro i
  rw [Line.add_pull]
  exact ΓOn.mul (ha i) (hb i)

lemma pieces_cancel [Basic] {c : Table m}
    (ha : a ∈ G.pieces L) (hb : b ∈ G.pieces L) (hc : c ∈ G.pieces D)
    (hn : ∀ i, c i ≠ 0) (he : a * c = b * c) : a = b :=
  funext fun i => Cross.cancel (ha i) (hb i) (hc i) (hn i) (congrFun he i)

lemma along_mem (G : Grid p m) (hf : f ∈ Γ' L) : G.along f ∈ G.pieces L :=
  fun i => Γ'.pull hf (G.path i)

lemma mem_exts : a ∈ G.exts L ↔ ∃ f ∈ Γ' (L + G.cut), G.along f = a :=
  Iff.rfl

lemma exts_mul (ha : a ∈ G.exts L) (hf : f ∈ Γ' D) :
    a * G.along f ∈ G.exts (L + D) := by
  obtain ⟨g, hg, rfl⟩ := mem_exts.mp ha
  exact mem_exts.mpr ⟨g*f, by rw [add_right_comm]; exact ΓOn.mul hg hf, rfl⟩

section
variable [Basic]

lemma pieces_cut (G : Grid p m) (L : Line surf.sp) :
    G.pieces (L + G.cut) = G.pieces L := by
  simp only [pieces, Line.add_pull, cut_path, add_zero]

lemma exts_le (G : Grid p m) (L : Line surf.sp) :
    G.exts L ≤ G.pieces L := by
  rw [← pieces_cut]
  rintro _ ⟨f, hf, rfl⟩
  exact along_mem _ hf

end
end Grid
end OAI.NumberTheory.BSD.C11.G.Cross

/-! ## Transport of presentations -/

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

variable {p : Vec} {m : ℕ} {L L' : Line surf.sp}

namespace Grid

lemma gauge_left (G : Grid p m) (e : L.Iso L') (a : Table m) :
    G.along (values id e.symm.val) * (G.along (values id e.val) * a) = a := by
  rw [← mul_assoc, ← along_mul, ← map_mul, Line.Iso.val_symm_mul, map_one]
  exact one_mul _

def gauge (G : Grid p m) (e : L.Iso L') : Table m ≃ Table m where
  toFun a := G.along (values id e.val) * a
  invFun a := G.along (values id e.symm.val) * a
  left_inv := gauge_left G e
  right_inv := gauge_left G e.symm

lemma gauge_symm (G : Grid p m) (e : L.Iso L') :
    (G.gauge e).symm = G.gauge e.symm := rfl

lemma gauge_apply (G : Grid p m) (e : L.Iso L') (a : Table m) (i x) :
    G.gauge e a i x = atK (G.path i x) e.val * a i x := rfl

variable {G : Grid p m} {a : Table m}

lemma gauge_pieces (e : L.Iso L') (h : a ∈ G.pieces L) :
    G.gauge e a ∈ G.pieces L' := by
  have := pieces_mul (along_mem G (ΓOn.mem e.isSection id)) h
  rw [sub_add_cancel] at this
  exact this

private lemma gauge_exts_one (e : L.Iso L') (h : a ∈ G.exts L) :
    G.gauge e a ∈ G.exts L' := by
  have := exts_mul h (ΓOn.mem e.isSection id)
  rw [add_comm L, sub_add_cancel, mul_comm] at this
  exact this

lemma gauge_exts (e : L.Iso L') :
    G.gauge e a ∈ G.exts L' ↔ a ∈ G.exts L := by
  refine ⟨fun h => ?_, gauge_exts_one e⟩
  have := gauge_exts_one e.symm h
  rwa [← gauge_symm, Equiv.symm_apply_apply] at this

section
variable [Basic]

lemma shift_path (G : Grid p m) (r : surf.K) (i : Fin m) :
    (Map.id + Map.const r).comp ((G.shift r).path i) = G.path i :=
  Map.ext fun x => by
    rw [Map.comp_apply, Map.add_apply, Map.id_apply, Map.const_apply, path_shift, sub_add_cancel]

lemma shift_pieces (G : Grid p m) (L : Line surf.sp) (r : surf.K) :
    (G.shift r).pieces (L.pull (Map.id + Map.const r).hom) = G.pieces L := by
  simp only [pieces, ← Line.pull_comp, ← Map.comp_hom, shift_path]

private lemma shift_exts_le (G : Grid p m) (L : Line surf.sp) (r : surf.K) :
    G.exts L ≤ (G.shift r).exts (L.pull (Map.id + Map.const r).hom) := by
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_exts, cut_shift, ← Line.add_pull]
  refine ⟨_, Γ'.pull hf _, ?_⟩
  funext i x
  rw [along_apply, along_apply, ← Map.comp_apply, shift_path]

lemma shift_exts (G : Grid p m) (L : Line surf.sp) (r : surf.K) :
    (G.shift r).exts (L.pull (Map.id + Map.const r).hom) = G.exts L := by
  refine le_antisymm ?_ (shift_exts_le ..)
  have h₂ : (G.shift r).shift (-r) = G := by simp [shift]
  have h₁ : (Map.id + Map.const r).comp (Map.id + Map.const (-r)) = Map.id :=
    Map.ext fun s => by simp
  refine le_trans (shift_exts_le _ _ (-r)) ?_
  rw [h₂, ← Line.pull_comp, ← Map.comp_hom, h₁, Map.id_hom, Line.pull_id]

end
end Grid
end OAI.NumberTheory.BSD.C11.G.Cross

/-!
## Input to the absolute computation

A small API to develop independently from the upstream relative geometry proofs.
-/

namespace OAI.NumberTheory.BSD.C11.G.Cross
open AG AuxGeom
open scoped AuxFast
local notation "k" => Kalg

class Absolute : Prop where
  step {p : Vec} {m} {L A} (h : Form' L A) (G : Grid p m) :
    Form' (L + G.cut) (A + toll p m)
  degree {L A} (h : Form' L A) (t : surf.K) (p : Vec) :
    Deg' (L.pull (Map.col t p).hom) (form A p)
  baseDeg {p : Vec} {m} (G : Grid p m) : Deg' G.base m
  surface_dim {L : Line surf.sp} {A} (h : Form' L A) (hpd : A.PosDef) :
    Dim k (Γ' L) A.det
  curve_dim {L d} (h : Deg' L d) (hd : 0 < d) : Dim k (Γ' L) d
  zeros {L d} (h : Deg' L d) {f} (hf : f ∈ Γ' L) (C : Finset M.K)
    (hc : d < C.card) (hz : ∀ x ∈ C, f x = 0) : f = 0
  interpolate {L d} (h : Deg' L d) (C : Finset M.K) (hc : (C.card : ℤ) < d)
      (v : C → k) : ∃ f ∈ Γ' L, (fun x : C => f x) = v
  peel {L d} (h : Deg' L (d + 1)) (hd : 0 ≤ d) {u} (hu : u ∈ Γ' L) (hne : u ≠ 0) :
    ∃ (y : M.K) (D : Line M.sp), L = D + θ (Map.id - Map.const y) ∧ Deg' D d ∧
      ∃ v ∈ Γ' D, u = v * (fun x => zeta (x - y))
  unit {L} (h : Deg' L 0) {u} (hu : u ∈ Γ' L) (hne : u ≠ 0) :
    ∃ v ∈ Γ' (-L), u * v = 1
  primitive {p : Vec} (hp : Primitive p) (t : surf.K)
      {L : Line surf.sp} {f}
      (hf : f ∈ Γ' (L + θ ((Map.id - Map.const (bar p t)).comp (bar p))))
      (hz : ∀ x, f (Map.col t p x) = 0) :
    ∃ g ∈ Γ' L, f = g * (fun s => zeta (bar p s - bar p t))

lemma curve_eq [Absolute] {L d} (h : Deg' L d) {f g} (hf : f ∈ Γ' L) (hg : g ∈ Γ' L)
    (C : Finset M.K) (hc : d < C.card) (he : ∀ x ∈ C, f x = g x) : f = g :=
  sub_eq_zero.mp (Absolute.zeros h ((Γ' L).sub_mem hf hg) C hc
    (fun x hx => sub_eq_zero.mpr (he x hx)))

namespace Grid
variable {p : Vec} {m : ℕ} {G : Grid p m}

private lemma Good.divide_aux [Absolute] [Curve.CoordAPI] (hg : G.Good)
    (L : Line surf.sp) (I : Finset (Fin m))
    {f} (hf : f ∈ Γ' (L + ∑ i ∈ I, θ ((Map.id - Map.const (G.level i)).comp (bar p))))
    (hz : ∀ i ∈ I, ∀ x, f (G.path i x) = 0) :
    ∃ g ∈ Γ' L, f = g * ∏ i ∈ I, (fun s => zeta (bar p s - G.level i)) := by
  induction I using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty, add_zero] at hf
    exact ⟨f, hf, by rw [Finset.prod_empty, mul_one]⟩
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc, add_right_comm] at hf
    obtain ⟨f', hf', he⟩ := Absolute.primitive hg.prim (G.t i) hf
      (hz i (Finset.mem_insert_self ..))
    change f = f' * (fun s => zeta (bar p s - G.level i)) at he
    have zh : ∀ j ∈ I, ∀ x, f' (G.path j x) = 0 := by
      intro j hj x
      have hne : G.level j - G.level i ≠ 0 := sub_ne_zero.mpr fun e =>
        hi ((hg.inj e) ▸ hj)
      have := hz j (Finset.mem_insert_of_mem hj) x
      rwa [he, Pi.mul_apply, bar_path, zeta_one hne, mul_one] at this
    obtain ⟨g, hg, he'⟩ := ih hf' zh
    exact ⟨g, hg, by rw [he, he', Finset.prod_insert hi, mul_right_comm, mul_assoc]⟩

/-- Division by the whole grid divisor. -/
lemma Good.divide [Absolute] [Curve.CoordAPI] (hg : G.Good) {L : Line surf.sp}
    {f} (hf : f ∈ Γ' (L + G.cut)) (hz : G.along f = 0) :
    ∃ g ∈ Γ' L, f = g * G.z := by
  rw [cut_sum] at hf
  rw [z_prod]
  exact hg.divide_aux L _ hf fun i _ x => congrFun (congrFun hz i) x

variable [Absolute] {L : Line surf.sp} {A : Mat}

lemma pieces_dim (G : Grid p m) (h : Form' L A) (hp : 0 < form A p) :
    Dim k (G.pieces L) (m * form A p) := by
  have hi (i : Fin m) : Dim k (Γ' (L.pull (G.path i).hom)) (form A p) :=
    Absolute.curve_dim (Absolute.degree h (G.t i) p) hp
  exact (Dim.rows hi).adjust (by rw [Fintype.card_fin])

/-- No sections if there's a negative direction. -/
lemma no_global (h : Form' L A) {q} (hq : form A q < 0)
    {f} (hf : f ∈ Γ' L) : f = 0 := by
  funext t
  have he := Absolute.zeros (Absolute.degree h t q) (Γ'.pull hf (Map.col t q)) ∅
    (by simpa) (by simp)
  have h0 : Map.col t q 0 = t := funext fun _ => by rw [Map.col_apply, smul_zero, add_zero]
  rw [← h0]
  exact congrFun he 0

lemma Good.pos_inj [Curve.CoordAPI] (hg : G.Good) (h : Form' L A) (hr : Rise A p m)
    (f) (hf : f ∈ Γ' (L + G.cut)) (hz : G.along f = 0) : f = 0 := by
  obtain ⟨q, hq⟩ := hr.neg
  obtain ⟨g, hmem, he⟩ := hg.divide hf hz
  rw [he, no_global h hq hmem, zero_mul]

lemma Good.pos_dim [Curve.CoordAPI] (hg : G.Good) (h : Form' L A) (hr : Rise A p m) :
    Dim k (G.exts L) (A.det + m * form A p) := by
  rw [← det_toll]
  exact (Absolute.surface_dim (Absolute.step h G) hr.pd).map G.along (hg.pos_inj h hr)

variable [Basic] [Curve.CoordAPI] [Curve.ThetaAPI]

/-- Full extension if residual matrix positive definite. -/
lemma Good.pd (hg : G.Good) (h : Form' L A) (hpd : A.PosDef) :
    G.exts L = G.pieces L := by
  have he : Γ' (L + G.cut) ⊓ LinearMap.ker G.along =
      (Γ' L).map (LinearMap.mulRight k G.z) := by
    apply le_antisymm
    · rintro f ⟨hf,hz⟩
      obtain ⟨g,hg',e⟩ := hg.divide hf hz
      exact ⟨g,hg',e.symm⟩
    · rintro _ ⟨g,hg',rfl⟩
      refine ⟨ΓOn.mul hg' G.z_mem, ?_⟩
      change G.along (g * G.z) = 0
      rw [along_mul, along_z, mul_zero]
  have hk := (Absolute.surface_dim h hpd).map (LinearMap.mulRight k G.z)
    (fun _ hf hz => (Γ'.domain hf G.z_mem hz).resolve_right hg.z_ne)
  rw [← he] at hk
  have hd := (Absolute.surface_dim (Absolute.step h G) (toll_PD hpd ..)).image_dim _ hk
  rw [det_toll, add_sub_cancel_left] at hd
  exact hd.sub_eq (G.pieces_dim h (form_PD hpd hg.prim)) (G.exts_le _)

end Grid
end OAI.NumberTheory.BSD.C11.G.Cross
