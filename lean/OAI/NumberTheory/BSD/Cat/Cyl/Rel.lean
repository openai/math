module

public import OAI.NumberTheory.BSD.Cat.FunDefs

/-!
# Relations in a Stage

Relations `Corr X Y` are cuts on the product `X ×ₒ Y`. Composition
`r ;;ₒ s` is in diagrammatic (left-to-right) order. Reversal `r.rev`.
A map `f` gives a relation `f.corr`.

Every symmetric idempotent relation is split by a partial function onto a
new object (a subquotient).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {C : Stage} {W X Y Z : C.Obj}

/-- Relations in a Stage. -/
def Corr (X Y : C.Obj) := (X ×ₒ Y).Cut

namespace Corr

def cut (r : Corr X Y) : (X ×ₒ Y).Cut := r
def ofCut (A : (X ×ₒ Y).Cut) : Corr X Y := A

@[simp] theorem cut_ofCut (A : (X ×ₒ Y).Cut) : (ofCut A).cut = A := rfl
@[simp] theorem ofCut_cut (r : Corr X Y) : ofCut r.cut = r := rfl

instance : CoeFun (Corr X Y) (fun _ => X → Y → Prop) where
  coe r x y := (x, y) ∈ r.cut

@[simp] theorem mem_cut {r : Corr X Y} {xy : X ×ₒ Y} : xy ∈ r.cut ↔ r xy.1 xy.2 := .rfl

theorem ofCut_apply {A : (X ×ₒ Y).Cut} {x y} : ofCut A x y ↔ (x, y) ∈ A := .rfl

@[ext] theorem ext {r s : Corr X Y} (h : ∀ x y, r x y ↔ s x y) : r = s :=
  Cut.ext fun p => h p.1 p.2

instance : Lattice (Corr X Y) := inferInstanceAs (Lattice (X ×ₒ Y).Cut)
instance : BoundedOrder (Corr X Y) := inferInstanceAs (BoundedOrder (X ×ₒ Y).Cut)

theorem le_def {r s : Corr X Y} : r ≤ s ↔ ∀ ⦃x y⦄, r x y → s x y :=
  ⟨fun h _ _ hx => h hx, fun h _ hx => h hx⟩

@[simp] theorem top_apply (x : X) (y : Y) : (⊤ : Corr X Y) x y := trivial

@[simp] theorem bot_apply {x : X} {y : Y} :
    (⊥ : Corr X Y) x y ↔ x = 0 ∧ y = 0 := Prod.ext_iff

@[simp] theorem inf_apply {r s : Corr X Y} {x : X} {y : Y} :
    (r ⊓ s) x y ↔ r x y ∧ s x y := .rfl

@[simp] theorem zeros (r : Corr X Y) : r 0 0 := r.cut.zero_mem

theorem isCut (r : Corr X Y) : (X ×ₒ Y).IsCut (fun p => r p.1 p.2) := r.cut.isCut

def rev (r : Corr X Y) : Corr Y X :=
  ofCut (r.isCut.comp ((IsHom.snd Y X).prod (IsHom.fst Y X))).cut

@[simp] theorem rev_apply {r : Corr X Y} {x y} : r.rev y x ↔ r x y := .rfl

@[simp] theorem rev_rev (r : Corr X Y) : r.rev.rev = r := ext fun _ _ => .rfl

end Corr


def Hom.corr (f : X ⟶ₒ Y) : Corr X Y := Corr.ofCut f.graph

@[simp] theorem Hom.corr_apply {f : X ⟶ₒ Y} {x : X} {y : Y} : f.corr x y ↔ f x = y := .rfl

theorem Hom.corr_injective : Function.Injective (Hom.corr : (X ⟶ₒ Y) → Corr X Y) := by
  intro f g h
  ext x
  rw [← Hom.corr_apply, h, Hom.corr_apply]

namespace Corr

def diag (X : C.Obj) : Corr X X := X.id.corr

@[simp] theorem diag_apply {x y : X} : diag X x y ↔ x = y := .rfl

@[simp] theorem rev_diag (X : C.Obj) : (diag X).rev = diag X :=
  ext fun _ _ => eq_comm

/-- Composition of relations, in diagrammatic order. -/
def trans (r : Corr X Y) (s : Corr Y Z) : Corr X Z :=
  ofCut (show (X ×ₒ Z).IsCut (fun p => ∃ y, r p.1 y ∧ s y p.2) from
    let a := IsHom.fst (X ×ₒ Z) Y
    let b := IsHom.snd (X ×ₒ Z) Y
    IsCut.ex (without_expected_type
      (r.isCut.comp (((IsHom.fst X Z).comp a).prod b)).and
        (s.isCut.comp (b.prod ((IsHom.snd X Z).comp a))))).cut

scoped infixr:80 " ;;ₒ " => trans

theorem trans_apply {r : Corr X Y} {s : Corr Y Z} {x z} :
    (r ;;ₒ s) x z ↔ ∃ y, r x y ∧ s y z := .rfl


theorem trans_mono {r r' : Corr X Y} {s s' : Corr Y Z} (h : r ≤ r') (k : s ≤ s') :
    (r ;;ₒ s) ≤ (r' ;;ₒ s') := by
  rw [le_def] at *
  intro x z
  simp only [trans_apply]
  exact fun ⟨y, hy, hy'⟩ => ⟨y, h hy, k hy'⟩

@[simp] theorem diag_trans (r : Corr X Y) : diag X ;;ₒ r = r := by
  ext; simp [trans_apply]

@[simp] theorem trans_diag (r : Corr X Y) : r ;;ₒ diag Y = r := by
  ext; simp [trans_apply]

theorem assoc (r : Corr W X) (s : Corr X Y) (t : Corr Y Z) :
    (r ;;ₒ s) ;;ₒ t = r ;;ₒ s ;;ₒ t := by
  ext
  simp only [trans_apply]
  exact ⟨fun ⟨y, ⟨x, h₁, h₂⟩, h₃⟩ => ⟨x, h₁, y, h₂, h₃⟩,
    fun ⟨x, h₁, y, h₂, h₃⟩ => ⟨y, ⟨x, h₁, h₂⟩, h₃⟩⟩

@[simp] theorem rev_trans (r : Corr X Y) (s : Corr Y Z) :
    (r ;;ₒ s).rev = s.rev ;;ₒ r.rev := by
  ext; simp [trans_apply, and_comm]

theorem corr_comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (g.comp f).corr = f.corr ;;ₒ g.corr := by
  ext; simp [trans_apply]


theorem corr_zero (X Y : C.Obj) :
    (0 : X ⟶ₒ Y).corr = (⊤ : Corr X Y) ;;ₒ (⊥ : Corr Y Y) := by
  ext; simp [trans_apply, eq_comm]

theorem exists_corr_iff (r : Corr X Y) :
    (∃ f : X ⟶ₒ Y, f.corr = r) ↔
      diag X ≤ r ;;ₒ r.rev ∧ r.rev ;;ₒ r ≤ diag Y := by
  constructor
  · rintro ⟨f, rfl⟩
    simp only [le_def, diag_apply, trans_apply, rev_apply, Hom.corr_apply]
    constructor
    · rintro x _ rfl; exact ⟨_, rfl, rfl⟩
    · rintro y z ⟨_, rfl, rfl⟩; rfl
  · rintro ⟨h, k⟩
    have tot (x : X) : ∃ y, r x y := by
      obtain ⟨y, hy, _⟩ := trans_apply.mp ((le_def.mp h) (diag_apply.mpr (Eq.refl x)))
      exact ⟨y, hy⟩
    choose f hf using tot
    have eq (x y) : r x y ↔ f x = y := by
      constructor
      · intro h'
        exact diag_apply.mp ((le_def.mp k) (trans_apply.mpr ⟨_, rev_apply.mpr (hf x), h'⟩))
      · rintro rfl; exact hf x
    have ht : IsHom X Y f := r.isCut.congr fun _ => eq ..
    exact ⟨⟨f, ht⟩, ext fun _ _ => (eq ..).symm⟩


theorem injective_iff (f : X ⟶ₒ Y) :
    Function.Injective f ↔ f.corr ;;ₒ f.corr.rev = diag X := by
  have h (x z : X) : (f.corr ;;ₒ f.corr.rev) x z ↔ f x = f z := by
    simp [trans_apply, eq_comm]
  exact ⟨fun hf => ext fun x z => (h x z).trans hf.eq_iff,
    fun hf x z hx => diag_apply.mp (hf ▸ (h x z).mpr hx)⟩

theorem surjective_iff (f : X ⟶ₒ Y) :
    Function.Surjective f ↔ f.corr.rev ;;ₒ f.corr = diag Y := by
  have h (y z : Y) : (f.corr.rev ;;ₒ f.corr) y z ↔ ∃ x, f x = y ∧ f x = z := .rfl
  constructor
  · intro hf; ext y z
    rw [h, diag_apply]
    constructor
    · rintro ⟨x, rfl, rfl⟩; rfl
    · rintro rfl; obtain ⟨x, rfl⟩ := hf y; exact ⟨x, rfl, rfl⟩
  · intro hf y
    obtain ⟨x, hx, _⟩ := (h y y).mp (hf.symm ▸ diag_apply.mpr rfl)
    exact ⟨x, hx⟩


def band (U : Y.Cut) : Corr Y Y := ofCut ((Y.snd Y).comap U)

@[simp] theorem band_apply {U : Y.Cut} {y z : Y} :
    band U y z ↔ z ∈ U := .rfl

theorem band_injective : Function.Injective (band (Y := Y)) := by
  intro U V h; ext z
  change band U 0 z ↔ band V 0 z
  rw [h]

theorem band_range (f : X ⟶ₒ Y) :
    band f.range = ⊤ ;;ₒ f.corr := by
  ext; simp [trans_apply, Hom.mem_range]

theorem band_ker (g : Y ⟶ₒ Z) :
    band g.ker = ⊤ ;;ₒ (⊥ : Corr Z Z) ;;ₒ g.corr.rev := by
  ext; simp [trans_apply]

theorem band_map (f : X ⟶ₒ Y) (U : X.Cut) :
    band (f.map U) = ⊤ ;;ₒ band U ;;ₒ f.corr := by
  ext; simp [trans_apply, Hom.mem_map]

theorem range_eq_ker_iff (f : X ⟶ₒ Y) (g : Y ⟶ₒ Z) :
    f.range = g.ker ↔
    (⊤ : Corr Y X) ;;ₒ f.corr =
    (⊤ : Corr Y Z) ;;ₒ (⊥ : Corr Z Z) ;;ₒ g.corr.rev := by
  rw [← band_range, ← band_ker, band_injective.eq_iff]


/-- A partial function from a generator to a subquotient, hitting every value. -/
def Cover (p : Corr W X) : Prop := p.rev ;;ₒ p = diag X

theorem Cover.hit {p : Corr W X} (hp : p.Cover) (x : X) : ∃ w, p w x := by
  obtain ⟨w, _, h⟩ := trans_apply.mp (hp.symm ▸ (diag_apply.mpr (Eq.refl x)))
  exact ⟨w, h⟩

theorem Cover.unique {p : Corr W X} (hp : p.Cover) {w x x'} (h : p w x) (h' : p w x') :
    x = x' :=
  diag_apply.mp (hp ▸ trans_apply.mpr ⟨_, rev_apply.mpr h, h'⟩)

theorem Cover.zero_iff {p : Corr W X} (hp : p.Cover) {x} :
    p 0 x ↔ x = 0 :=
  ⟨fun h => hp.unique h p.zeros, fun e => e.symm ▸ p.zeros⟩

theorem Cover.top_pair {p : Corr W X} {q : Corr Y Z}
    (hp : p.Cover) (hq : q.Cover) :
    p.rev ;;ₒ ⊤ ;;ₒ q = ⊤ := by
  ext x z
  obtain ⟨w, hw⟩ := hp.hit x
  obtain ⟨y, hy⟩ := hq.hit z
  exact iff_of_true ⟨w, hw, y, trivial, hy⟩ trivial

theorem Cover.bot_pair {p : Corr W X} {q : Corr Y Z}
    (hp : p.Cover) (hq : q.Cover) :
    p.rev ;;ₒ ⊥ ;;ₒ q = ⊥ := by
  ext x z
  simp [trans_apply, hp.zero_iff, hq.zero_iff]


theorem Cover.trans {p : Corr W X} {q : Corr X Y}
    (hp : p.Cover) (hq : q.Cover) :
    (p ;;ₒ q).Cover := by
  unfold Cover at *
  rw [rev_trans, assoc, ← assoc p.rev, hp, diag_trans, hq]

theorem cover_of_surjective {f : W ⟶ₒ X} (h : Function.Surjective f) :
    f.corr.Cover := (surjective_iff f).mp h

theorem cover_rev_of_injective {f : W ⟶ₒ X} (h : Function.Injective f) :
    f.corr.rev.Cover := by
  rw [Cover, rev_rev]
  exact (injective_iff f).mp h

theorem cover_diag : (diag X).Cover := by simp [Cover]


def interval (D N : X.Cut) : Corr X (D.interval N) :=
  N.incl.corr.rev ;;ₒ (D.cls N).corr

theorem cover_interval (D N : X.Cut) : (interval D N).Cover :=
  (cover_rev_of_injective N.incl_injective).trans
    (cover_of_surjective (D.cls_surjective N))

theorem interval_equiv {D N : X.Cut} {x y : X} :
    (interval D N ;;ₒ (interval D N).rev) x y ↔
    x ∈ N ∧ y ∈ N ∧ x - y ∈ D := by
  have cls (x y : N.sub) :
      N.incl x - N.incl y ∈ D ↔ D.cls N x = D.cls N y := by
    rw [← map_sub, ← Cut.cls_eq_zero, map_sub, sub_eq_zero]
  simp only [interval, trans_apply, rev_apply, Hom.corr_apply]
  constructor
  · rintro ⟨_, ⟨x, rfl, rfl⟩, y, rfl, h⟩
    exact ⟨N.incl_mem _, N.incl_mem _, (cls x y).mpr h.symm⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨_, ⟨⟨x, hx⟩, rfl, rfl⟩, ⟨y, hy⟩, rfl, ((cls _ _).mp hxy).symm⟩

theorem add {r : Corr X Y} {x x' y y'} (h : r x y) (h' : r x' y') :
    r (x+x') (y+y') :=
  r.cut.add_mem (x := (x, y)) (y := (x', y')) h h'

theorem sub {r : Corr X Y} {x x' y y'} (h : r x y) (h' : r x' y') :
    r (x-x') (y-y') :=
  r.cut.sub_mem (x := (x, y)) (y := (x', y')) h h'


theorem split (r : Corr X X) (hr : r.rev = r) (hi : r ;;ₒ r = r) :
    ∃ (Y : C.Obj) (p : Corr X Y), p.Cover ∧ p ;;ₒ p.rev = r := by
  let N : X.Cut := (r.isCut.comp ((IsHom.id X).prod (IsHom.id X))).cut
  let D : X.Cut := (r.isCut.comp ((IsHom.id X).prod IsHom.zero)).cut
  refine ⟨_, _, cover_interval D N, ?_⟩
  ext x y
  rw [interval_equiv]
  change r x x ∧ r y y ∧ r (x-y) 0 ↔ _
  constructor
  · rintro ⟨_, h, k⟩
    simpa using add k h
  · intro h
    have h' : r y x := hr ▸ rev_apply.mpr h
    have hx : r x x := hi ▸ trans_apply.mpr ⟨y, h, h'⟩
    have hy : r y y := hi ▸ trans_apply.mpr ⟨x, h', h⟩
    exact ⟨hx, hy, by simpa using sub h hy⟩


theorem iso_of_orthogonal (r : Corr X Y)
    (h : r ;;ₒ r.rev = diag X) (k : r.rev ;;ₒ r = diag Y) :
    ∃ e : X ≅ₒ Y, e.hom.corr = r := by
  obtain ⟨f, rfl⟩ := (exists_corr_iff r).mpr ⟨h.ge, k.le⟩
  exact ⟨⟨f, (injective_iff f).mpr h, (surjective_iff f).mpr k⟩, rfl⟩

theorem iso_rev (e : X ≅ₒ Y) : e.symm.hom.corr = e.hom.corr.rev := by
  ext y x
  simp only [Hom.corr_apply, rev_apply, Iso.hom_apply]
  rw [← e.injective.eq_iff, e.apply_symm_apply]
  exact eq_comm


theorem band_iso (e : X ≅ₒ Y) (U : X.Cut) :
    band (e.hom.map U) = e.hom.corr.rev ;;ₒ band U ;;ₒ e.hom.corr := by
  ext x y
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [trans_apply, Iso.hom_apply, e.injective.eq_iff, Hom.mem_map]

end Corr
end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj Corr

/-- A mapping of all relations. -/
structure CorrFun (C D : Stage) where
  obj : C.Obj → D.Obj
  map {X Y} : Corr X Y → Corr (obj X) (obj Y)
  mono {X Y} : Monotone (@map X Y)
  top (X Y) : @map X Y ⊤ = ⊤
  bot (X Y) : @map X Y ⊥ = ⊥
  rev {X Y} (r : Corr X Y) : map r.rev = (map r).rev
  trans {X Y Z} (r : Corr X Y) (s : Corr Y Z) : map (r ;;ₒ s) = map r ;;ₒ map s
  diag (X) : map (Corr.diag X) = Corr.diag (obj X)

variable {C D : Stage} {X Y Z : C.Obj}

namespace CorrFun

variable (F : CorrFun C D)

theorem arrow_exists (f : X ⟶ₒ Y) :
    ∃ g : F.obj X ⟶ₒ F.obj Y, g.corr = F.map f.corr := by
  rcases (exists_corr_iff f.corr).mp ⟨f, rfl⟩ with ⟨h, k⟩
  rw [exists_corr_iff, ← F.rev, ← F.trans, ← F.trans, ← F.diag, ← F.diag]
  exact ⟨F.mono h, F.mono k⟩

def arrow (f : X ⟶ₒ Y) : F.obj X ⟶ₒ F.obj Y := (F.arrow_exists f).choose

theorem corr_arrow (f : X ⟶ₒ Y) :
    (F.arrow f).corr = F.map f.corr := (F.arrow_exists f).choose_spec

theorem id (X : C.Obj) : F.arrow X.id = (F.obj X).id := by
  apply Hom.corr_injective
  rw [corr_arrow]
  exact F.diag X


theorem comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    F.arrow (g.comp f) = (F.arrow g).comp (F.arrow f) := by
  apply Hom.corr_injective
  rw [corr_arrow, corr_comp, corr_comp, corr_arrow, corr_arrow, F.trans]

theorem zero : F.arrow (0 : X ⟶ₒ Y) = 0 := by
  apply Hom.corr_injective
  rw [corr_arrow, corr_zero, corr_zero, F.trans, F.top, F.bot]

theorem exact {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.Exact g) :
    (F.arrow f).Exact (F.arrow g) := by
  have e := congrArg F.map ((range_eq_ker_iff f g).mp h)
  simpa only [Hom.Exact, range_eq_ker_iff, corr_arrow, F.trans, F.rev, F.top, F.bot] using e

theorem injective {f : X ⟶ₒ Y} (h : Function.Injective f) :
    Function.Injective (F.arrow f) := by
  rw [injective_iff] at *
  rw [corr_arrow, ← F.rev, ← F.trans, h, F.diag]

theorem surjective {f : X ⟶ₒ Y} (h : Function.Surjective f) :
    Function.Surjective (F.arrow f) := by
  rw [surjective_iff] at *
  rw [corr_arrow, ← F.rev, ← F.trans, h, F.diag]


private theorem app (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (h : X ⟶ₒ Z)
    (e : g.comp f = h) (x : F.obj X) :
    F.arrow g (F.arrow f x) = F.arrow h x := by
  rw [← e, F.comp]; rfl

theorem add (f g : X ⟶ₒ Y) :
    F.arrow (f+g) = F.arrow f + F.arrow g := by
  let p := X.fst X
  let q := X.snd X
  let i := X.inl X
  let j := X.inr X
  let d := X.id.prod X.id
  let h := f.comp p + g.comp q
  have hi : h.comp i = f := by ext; simp [h, i, p, q]
  have hj : h.comp j = g := by ext; simp [h, j, p, q]
  have ex : i.Exact q := by
    unfold Hom.Exact
    ext xy
    rw [Hom.mem_range, Hom.mem_ker]
    exact ⟨by rintro ⟨x, rfl⟩;rfl, fun h => ⟨xy.1, Prod.ext rfl h.symm⟩⟩
  ext x
  have : F.arrow d x - F.arrow j x ∈ (F.arrow i).range := by
    rw [show _ = _ from F.exact ex]
    rw [Hom.mem_ker, map_sub, F.app q d X.id rfl, F.app q j X.id rfl, sub_self]
  obtain ⟨z, hz⟩ := Hom.mem_range.mp this
  have ez := congrArg (F.arrow p) hz
  rw [F.app p i X.id rfl, map_sub, F.app p d X.id rfl, F.app p j 0 rfl,
    F.id, F.zero, Hom.zero_apply, sub_zero, id_apply, id_apply] at ez
  subst z
  rw [← F.app h d (f+g) rfl, ← (eq_sub_iff_add_eq.mp hz),
    map_add, F.app h i f hi, F.app h j g hj]
  rfl

def functor : C.AddFun D where
  obj := F.obj
  map := F.arrow
  map_id := F.id
  map_comp := F.comp
  map_add := F.add

theorem functor_exact : F.functor.Exact where
  map_lexact h := ⟨F.injective h.1, F.exact h.2⟩
  map_rexact h := ⟨F.exact h.1, F.surjective h.2⟩

theorem band_cut (U : X.Cut) : band (F.functor.cut U) = F.map (band U) := by
  change band (F.arrow U.incl).range = _
  calc
    _ = F.map (band U.incl.range) := by
      rw [band_range, band_range, F.trans, F.top, corr_arrow]
    _ = _ := by rw [Cut.range_incl]

end CorrFun

/-- Transport on generator relations. -/
structure CorrModel {ι : Type*} (A : ι → C.Obj) (B : ι → D.Obj) where
  map {i j} : Corr (A i) (A j) → Corr (B i) (B j)
  mono {i j} : Monotone (@map i j)
  top (i j) : @map i j ⊤ = ⊤
  bot (i j) : @map i j ⊥ = ⊥
  rev {i j} (r : Corr (A i) (A j)) : map r.rev = (map r).rev
  trans {i j k} (r : Corr (A i) (A j)) (s : Corr (A j) (A k)) :
    map (r ;;ₒ s) = map r ;;ₒ map s
  diag (i) : map (Corr.diag (A i)) = Corr.diag (B i)

namespace CorrModel
variable {ι : Type*} {A : ι → C.Obj} {B : ι → D.Obj}

structure Chart (M : CorrModel A B) (X : C.Obj) (X' : D.Obj) where
  i : ι
  p : Corr (A i) X
  q : Corr (B i) X'
  hp : p.rev ;;ₒ p = Corr.diag X
  hq : q.rev ;;ₒ q = Corr.diag X'
  cmp : M.map (p ;;ₒ p.rev) = q ;;ₒ q.rev

def root (M : CorrModel A B) (i : ι) : M.Chart (A i) (B i) :=
  ⟨i, Corr.diag _, Corr.diag _, cover_diag, cover_diag, by simp [M.diag]⟩

namespace Chart
variable {M : CorrModel A B} {X' Y' Z' : D.Obj}


def lift (I : M.Chart X X') (J : M.Chart Y Y') (r : Corr X Y) : Corr X' Y' :=
  I.q.rev ;;ₒ M.map (I.p ;;ₒ r ;;ₒ J.p.rev) ;;ₒ J.q

theorem lift_root {i j} (r : Corr (A i) (A j)) :
    (M.root i).lift (M.root j) r = M.map r := by
  simp [lift, root]

variable (I : M.Chart X X') (J : M.Chart Y Y') (K : M.Chart Z Z')

theorem lift_mono : Monotone (I.lift J) := by
  intro _ _ h
  exact trans_mono le_rfl (trans_mono (M.mono (trans_mono le_rfl (trans_mono h le_rfl))) le_rfl)

theorem lift_diag : I.lift I (Corr.diag X) = Corr.diag X' := by
  rw [lift, diag_trans, I.cmp, assoc I.q, I.hq, trans_diag, I.hq]

theorem lift_rev (r : Corr X Y) :
    (I.lift J r).rev = J.lift I r.rev := by
  simp [lift, ← M.rev, assoc]


theorem lift_sandwich (r : Corr (A I.i) (A J.i)) :
    I.lift J (I.p.rev ;;ₒ r ;;ₒ J.p) = I.q.rev ;;ₒ M.map r ;;ₒ J.q := by
  rw [lift, assoc I.p.rev, assoc r, ← assoc I.p, M.trans, I.cmp, M.trans, J.cmp]
  simp only [assoc]
  rw [← assoc I.q.rev, I.hq, diag_trans, J.hq, trans_diag]

theorem lift_top : I.lift J ⊤ = ⊤ := by
  rw [← Cover.top_pair I.hp J.hp, I.lift_sandwich, M.top, Cover.top_pair I.hq J.hq]

theorem lift_bot : I.lift J ⊥ = ⊥ := by
  rw [← Cover.bot_pair I.hp J.hp, I.lift_sandwich, M.bot, Cover.bot_pair I.hq J.hq]


theorem lift_trans (r : Corr X Y) (s : Corr Y Z) :
    I.lift K (r ;;ₒ s) = I.lift J r ;;ₒ J.lift K s := by
  have e :
      (I.p ;;ₒ r ;;ₒ J.p.rev) ;;ₒ
      (J.p ;;ₒ J.p.rev) ;;ₒ
      (J.p ;;ₒ s ;;ₒ K.p.rev)
      =
      I.p ;;ₒ (r ;;ₒ s) ;;ₒ K.p.rev := by
    simp only [assoc]
    rw [← assoc J.p.rev, J.hp, diag_trans, ← assoc J.p.rev, J.hp, diag_trans]
  rw [lift, ← e, M.trans, M.trans (J.p ;;ₒ J.p.rev), J.cmp]
  simp [lift, assoc]


theorem exists_iso {V} (J : M.Chart X V) :
    ∃ e : X' ≅ₒ V, e.hom.corr = I.lift J (Corr.diag X) := by
  apply iso_of_orthogonal
  · rw [I.lift_rev, rev_diag, ← lift_trans, diag_trans, lift_diag]
  · rw [I.lift_rev, rev_diag, ← lift_trans, diag_trans, lift_diag]

end Chart

/-- Karoubi extension in relations. If the family `A` generates `C`, any
transport preserving composition, identity, reversal, order, top, and
bottom on `A` extends to an exact additive functor.

Effect on **all** generator arrows and cuts specified here. -/
theorem extend (M : CorrModel A B)
    (gen : ∀ X : C.Obj, ∃ (i : ι) (p : Corr (A i) X), p.Cover) :
    ∃ (F : AddFun C D) (L : ∀ i, F.Link (A i) (B i)),
      F.Exact ∧
      (∀ i j (f : A i ⟶ₒ A j), ((L i).map (L j) f).corr = M.map f.corr) ∧
      (∀ i (U : (A i).Cut), band ((L i).cut U) = M.map (band U)) := by
  have charts (X : C.Obj) : ∃ (V : D.Obj), Nonempty (M.Chart X V) := by
    obtain ⟨i, p, hp⟩ := gen X
    obtain ⟨V, q, hq, h⟩ := split (M.map (p ;;ₒ p.rev))
      (by simp [← M.rev])
      (by rw [← M.trans, assoc, ← assoc p.rev, hp, diag_trans])
    exact ⟨V, ⟨⟨i, p, q, hp, hq, h.symm⟩⟩⟩
  choose obj charts using charts

  let c X : M.Chart X (obj X) := Classical.choice (charts X)
  let T : CorrFun C D :=
    { obj := obj
      map := fun {X Y} => (c X).lift (c Y)
      mono := fun {X Y} {_ _} h => (c X).lift_mono (c Y) h
      top := fun _ _ => Chart.lift_top ..
      bot := fun _ _ => Chart.lift_bot ..
      rev := fun r => (Chart.lift_rev _ _ r).symm
      trans := fun {X Y Z} r s => Chart.lift_trans (c X) (c Y) (c Z) r s
      diag := fun _ => Chart.lift_diag .. }
  choose e he using fun i => (c (A i)).exists_iso (M.root i)
  have inter (i j) (r : Corr (A i) (A j)) :
      (e i).hom.corr.rev ;;ₒ T.map r ;;ₒ (e j).hom.corr = M.map r := by
    change _ ;;ₒ (c _).lift (c _) r ;;ₒ _ = _
    rw [he, he, Chart.lift_rev, rev_diag, ← Chart.lift_trans, ← Chart.lift_trans,
      trans_diag, diag_trans, Chart.lift_root]
  refine ⟨T.functor, fun i => ⟨e i⟩, T.functor_exact, ?_, ?_⟩
  · intro i j f
    change ((e j).hom.comp ((T.arrow f).comp (e i).symm.hom)).corr = _
    rw [corr_comp, corr_comp, iso_rev, T.corr_arrow, assoc, inter]
  · intro i U
    change band ((e i).hom.map (T.functor.cut U)) = _
    rw [← inter, ← T.band_cut]
    exact band_iso _ _

end CorrModel
end OAI.NumberTheory.ShaFiniteness.Stage
