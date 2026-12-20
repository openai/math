module

public import OAI.NumberTheory.BSD.C10.DSL.Config
public import OAI.NumberTheory.BSD.C10.Indice
public import OAI.NumberTheory.BSD.C09.Vol.Numerics

@[expose] public noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.BSD.C10

open C09 Filter Function
open scoped Topology Quaternion

/-- Query data specifying the waves to a spread anchor. When `n` clones
are used for that anchor, each gets 1/√n times the degree (`actual`).
Windows are `(w+offset, 2w+offset)`. -/
@[ext]
structure QAtom where
  q : ℍ
  actual : Ind → ℍ
  offset : Ind → ℝ
  actual_bound : ∃ C, ∀ i, ‖actual i‖ ≤ C
  offset_bound : ∃ C, ∀ i, C ≤ offset i
  lim : Tendsto actual indFilter (𝓝 q)

namespace QAtom

def const (q : ℍ) : QAtom where
  q := q
  actual _ := q
  offset _ := 0
  actual_bound := ⟨_, fun _ => le_rfl⟩
  offset_bound := ⟨_, fun _ => le_rfl⟩
  lim := tendsto_const_nhds

instance : Zero QAtom := ⟨const 0⟩

@[simp] theorem const_q (q : ℍ) : (const q).q = q := rfl
@[simp] theorem const_actual (q : ℍ) (i : Ind) : (const q).actual i = q := rfl
@[simp] theorem const_offset (q : ℍ) (i : Ind) : (const q).offset i = 0 := rfl

@[simp] theorem const_zero : const 0 = 0 := rfl
@[simp] theorem q_zero : (0 : QAtom).q = 0 := rfl
@[simp] theorem actual_zero (i : Ind) : (0 : QAtom).actual i = 0 := rfl
@[simp] theorem offset_zero (i : Ind) : (0 : QAtom).offset i = 0 := rfl

end QAtom

/-- Group of individual vertices, with its own query support and background.
`a * diag` is effective width, excluding all costs. -/
structure OrdGroup where
  supp : Idx
  I : Idx
  query : supp → I → QAtom
  bg : WGraph I
  diag : I → ℝ
  pos : ∀ i, 0 < diag i

/-- A single auxiliary spread index. We allow a flexible positive
diagonal here; this just scales the object and the queries.
Support index type standardized to keep this a small type. -/
structure AuxGroup where
  n : ℕ
  q : Fin n → ℍ
  diag : ℝ
  pos : 0 < diag

abbrev AuxGroup.supp (g : AuxGroup) := Idx.of (Fin g.n)

abbrev palette : Palette :=
  ⟨AuxGroup, OrdGroup, AuxGroup.supp, OrdGroup.supp⟩

abbrev Cfg := Config palette

namespace Pack

/-- The individual vertices of a pack. -/
abbrev Vert (p : Pack palette) := Σ i : p.ord.ix, (p.ord.g i).I

/-- The group coordinates (individual and auxiliary). -/
abbrev Row (p : Pack palette) := p.Vert ⊕ p.aux.ix

/-- Diagonal values for individual vertices. -/
def ordDiag (p : Pack palette) (v : p.Vert) : ℝ := (p.ord.g v.1).diag v.2

/-- Diagonal values for auxiliary indices. -/
def auxDiag (p : Pack palette) (i : p.aux.ix) : ℝ := (p.aux.g i).diag

def diag (p : Pack palette) : p.Row → ℝ := Sum.elim p.ordDiag p.auxDiag

@[simp] theorem diag_inl (p : Pack palette) (v : p.Vert) :
    p.diag (.inl v) = p.ordDiag v := rfl

@[simp] theorem diag_inr (p : Pack palette) (i : p.aux.ix) :
    p.diag (.inr i) = p.auxDiag i := rfl

theorem ordDiag_pos (p : Pack palette) (v : p.Vert) : 0 < p.ordDiag v :=
  (p.ord.g v.1).pos v.2

theorem auxDiag_pos (p : Pack palette) (i : p.aux.ix) : 0 < p.auxDiag i :=
  (p.aux.g i).pos

theorem diag_pos (p : Pack palette) (i : p.Row) : 0 < p.diag i :=
  Sum.rec (motive := fun i => 0 < p.diag i) p.ordDiag_pos p.auxDiag_pos i

end Pack

/-- Spread indices: anchors and auxiliary. -/
abbrev Config.Spd (C : Cfg) := C.A ⊕ C.aux.ix

/-- All collapsed coordinates: individual, then spread. -/
abbrev Config.Axis (C : Cfg) := C.Vert ⊕ C.Spd

namespace Listd.Hom
variable {G : Type*} {S T U : Listd G}

/-- Equivalence on the vertex sets within each group. -/
def fiber (f : S.Hom T) (V : G → Type*) (i : S.ix) :
    V (S.g i) ≃ V (T.g (f.emb i)) := Equiv.cast (congrArg V (f.g i).symm)

@[simp] theorem id_fiber (S : Listd G) (V : G → Type*) (i : S.ix) :
    S.id.fiber V i = Equiv.refl _ := rfl

theorem fiber_heq (f : S.Hom T) (V : G → Type*) (i : S.ix) (x : V (S.g i)) :
    HEq (f.fiber V i x) x := cast_heq _ _

theorem fiber_naturality (f : S.Hom T) (V : G → Type*) {R : Sort*}
    (F : ∀ g, V g → R) (i : S.ix) (x : V (S.g i)) :
    F _ (f.fiber V i x) = F _ x := by
  suffices ∀ g h : G, h = g → ∀ x : V g, ∀ y : V h, HEq y x → F h y = F g x from
    this _ _ (f.g i) x _ (f.fiber_heq V i x)
  rintro _ _ rfl x y he
  cases he
  rfl

/-- Induced vertex embedding. -/
def sigmaEmb (f : S.Hom T) (V : G → Type*) :
    (Σ i : S.ix, V (S.g i)) ↪ (Σ j : T.ix, V (T.g j)) where
  toFun x := ⟨f.emb x.1, f.fiber V x.1 x.2⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : f.emb i = f.emb j := congrArg Sigma.fst h
    obtain rfl := f.emb.injective e
    have a : f.fiber V i x = f.fiber V i y := eq_of_heq (Sigma.mk.inj h).2
    rw [Equiv.injective _ a]

theorem trans_sigmaEmb (f : S.Hom T) (g : T.Hom U) (V : G → Type*) :
    (f.trans g).sigmaEmb V = (f.sigmaEmb V).trans (g.sigmaEmb V) := by
  apply DFunLike.ext
  rintro ⟨i,x⟩
  exact Sigma.ext rfl (((f.trans g).fiber_heq V i x).trans
    ((g.fiber_heq V _ _).trans (f.fiber_heq V i x)).symm)

@[simp] theorem id_sigmaEmb (S : Listd G) (V : G → Type*) :
    S.id.sigmaEmb V = Embedding.refl _ := by rfl

theorem range_sigmaEmb (f : S.Hom T) (V : G → Type*) (x : Σ j : T.ix, V (T.g j)) :
    x ∈ Set.range (f.sigmaEmb V) ↔ x.1 ∈ Set.range f.emb := by
  rcases x with ⟨j,y⟩
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x.1, congrArg Sigma.fst h⟩
  · change j ∈ Set.range _ → _
    rintro ⟨i,rfl⟩
    obtain ⟨x,rfl⟩ := (f.fiber V i).surjective y
    exact ⟨⟨i,x⟩, rfl⟩

end Listd.Hom

namespace Pack.Hom
variable {p q r : Pack palette}

/-- Embedding on individual vertices. -/
def vert (f : p.Hom q) : p.Vert ↪ q.Vert :=
  f.ord.sigmaEmb (fun g => g.I)

/-- Embedding on group coordinates. -/
def row (f : p.Hom q) : p.Row ↪ q.Row := f.vert.sumMap f.aux.emb

@[simp] theorem row_inl (f : p.Hom q) (v : p.Vert) :
    f.row (.inl v) = .inl (f.vert v) := rfl
@[simp] theorem row_inr (f : p.Hom q) (i : p.aux.ix) :
    f.row (.inr i) = .inr (f.aux.emb i) := rfl

@[simp] theorem vert_fst (f : p.Hom q) (v : p.Vert) :
    (f.vert v).1 = f.ord.emb v.1 := rfl

theorem range_vert (f : p.Hom q) (v : q.Vert) :
    v ∈ Set.range f.vert ↔ v.1 ∈ Set.range f.ord.emb :=
  f.ord.range_sigmaEmb _ _

@[simp] theorem id_vert (p : Pack palette) : p.id.vert = Embedding.refl _ := by rfl

@[simp] theorem trans_vert (f : p.Hom q) (g : q.Hom r) :
    (f.trans g).vert = f.vert.trans g.vert := f.ord.trans_sigmaEmb _ _

@[simp] theorem id_row (p : Pack palette) : p.id.row = Embedding.refl _ := by
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

@[simp] theorem trans_row (f : p.Hom q) (g : q.Hom r) :
    (f.trans g).row = f.row.trans g.row := by
  unfold row
  rw [trans_vert]
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

@[simp] theorem ordDiag_vert (f : p.Hom q) (v : p.Vert) :
    q.ordDiag (f.vert v) = p.ordDiag v :=
  f.ord.fiber_naturality _ OrdGroup.diag v.1 v.2

@[simp] theorem auxDiag_aux (f : p.Hom q) (i : p.aux.ix) :
    q.auxDiag (f.aux.emb i) = p.auxDiag i :=
  congrArg AuxGroup.diag (f.aux.g i)

@[simp] theorem diag_row (f : p.Hom q) (i : p.Row) :
    q.diag (f.row i) = p.diag i := by cases i <;> simp

end Pack.Hom

namespace Config.Hom
variable {C D E : Cfg}

/-- Embedding on spread indices. -/
def spd (f : C.Hom D) : C.Spd ↪ D.Spd := f.anc.sumMap f.aux.emb

/-- Embedding on all coordinates. -/
def axis (f : C.Hom D) : C.Axis ↪ D.Axis := f.vert.sumMap f.spd

@[simp] theorem spd_inl (f : C.Hom D) (i : C.A) :
    f.spd (.inl i) = .inl (f.anc i) := rfl
@[simp] theorem spd_inr (f : C.Hom D) (i : C.aux.ix) :
    f.spd (.inr i) = .inr (f.aux.emb i) := rfl

@[simp] theorem axis_inl (f : C.Hom D) (v : C.Vert) :
    f.axis (.inl v) = .inl (f.vert v) := rfl
@[simp] theorem axis_inr (f : C.Hom D) (i : C.Spd) :
    f.axis (.inr i) = .inr (f.spd i) := rfl

@[simp] theorem id_spd (C : Cfg) : C.id.spd = Embedding.refl _ := by
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

@[simp] theorem trans_spd (f : C.Hom D) (g : D.Hom E) :
    (f.trans g).spd = f.spd.trans g.spd := by
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

@[simp] theorem id_axis (C : Cfg) : C.id.axis = Embedding.refl _ := by
  unfold axis
  rw [id_spd]
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

@[simp] theorem trans_axis (f : C.Hom D) (g : D.Hom E) :
    (f.trans g).axis = f.axis.trans g.axis := by
  unfold axis
  rw [trans_pack, Pack.Hom.trans_vert, trans_spd]
  apply DFunLike.ext
  rintro (_ | _) <;> rfl

end Config.Hom

end OAI.NumberTheory.BSD.C10

namespace OAI.NumberTheory.BSD.C09.Edges

section
variable {ι : Type} {κ : ι → Type} {α : Type} [AddCommMonoid α] [StarAddMonoid α]
variable (P : ∀ i, Edges (κ i) α)

open Classical in
/-- Disjoint union, indexed by sigma. -/
def sigma : Edges (Σ i, κ i) α where
  edge x y := if h : x.1 = y.1 then P x.1 x.2 (h.symm ▸ y.2) else 0
  diag _ := by simp
  rev := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]

@[simp] theorem sigma_same (i : ι) (x y : κ i) :
    sigma P ⟨i,x⟩ ⟨i,y⟩ = P i x y := by simp [sigma]

theorem sigma_diff {x y : Σ i, κ i} (h : x.1 ≠ y.1) :
    sigma P x y = 0 := by simp [sigma, h]

@[simp] theorem mass_sigma [EdgeMass α] [Fintype ι] [∀ i, Fintype (κ i)]
    (x : Σ i, κ i) : (sigma P).mass x = (P x.1).mass x.2 := by
  rcases x with ⟨i,x⟩
  unfold mass
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp
  · intro j h
    exact Finset.sum_eq_zero fun y _ => by rw [sigma_diff P (x := ⟨j,y⟩) (y := ⟨i,x⟩) h,
      EdgeMass.zero]

end

end OAI.NumberTheory.BSD.C09.Edges

namespace OAI.NumberTheory.BSD.C10
open C09

namespace Pack
variable (p : Pack palette)

/-- All ordinary background edges (zero across groups). -/
def bg : WGraph p.Vert :=
  Edges.sigma (fun i => (p.ord.g i).bg)

@[simp] theorem bg_same (i : p.ord.ix) (x y : (p.ord.g i).I) :
    p.bg ⟨i,x⟩ ⟨i,y⟩ = (p.ord.g i).bg x y := Edges.sigma_same _ _ _ _

theorem bg_diff {x y : p.Vert} (h : x.1 ≠ y.1) : p.bg x y = 0 :=
  Edges.sigma_diff _ h

theorem mass_bg (x : p.Vert) :
    p.bg.mass x = (p.ord.g x.1).bg.mass x.2 :=
  Edges.mass_sigma _ _

namespace Hom
variable {p} {q : Pack palette}

private theorem bg_congr {g g' : OrdGroup}
    {x y : g.I} {x' y' : g'.I} (h : g' = g) (hx : HEq x' x) (hy : HEq y' y) :
    g'.bg x' y' = g.bg x y := by
  cases h
  cases hx
  cases hy
  rfl

@[simp] theorem bg_vert (f : p.Hom q) (v w : p.Vert) :
    q.bg (f.vert v) (f.vert w) = p.bg v w := by
  rcases v with ⟨i,x⟩
  rcases w with ⟨j,y⟩
  by_cases h : i = j
  · subst j
    refine (q.bg_same (f.ord.emb i) _ _).trans (Eq.trans ?_ (p.bg_same i x y).symm)
    exact bg_congr (f.ord.g i) (f.ord.fiber_heq (fun g => g.I) i x)
      (f.ord.fiber_heq (fun g => g.I) i y)
  · exact (q.bg_diff (f.ord.emb.injective.ne h)).trans (p.bg_diff h).symm

theorem bg_outside (f : p.Hom q) (v : p.Vert) {w : q.Vert}
    (hw : w ∉ Set.range f.vert) : q.bg (f.vert v) w = 0 :=
  q.bg_diff (fun e => hw ((f.range_vert _).2 ⟨v.1, e⟩))

@[simp] theorem mass_bg_vert (f : p.Hom q) (v : p.Vert) :
    q.bg.mass (f.vert v) = p.bg.mass v := by
  rw [mass_bg, mass_bg]
  exact f.ord.fiber_naturality (fun g => g.I) (fun g => g.bg.mass) v.1 v.2

end Hom
end Pack

end OAI.NumberTheory.BSD.C10
