module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleFrames.Canvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Collar.Collar

/-!
# Identifying the interior flagged line

Situation for positive elliptic twists. A rational quotient hits
one column and kills the other. The integral flag projector agrees
with the latter line, by a finite test. Thus we can take its image
carrying that column and get a *rational* exact sequence with that
quotient, matched at all places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P6.SampleFrames.Cut
open P4 Log Lambda Graph

/-!
## Uniform local column tests

Use one finite place to check rational identities. Record column actions
at all places for arithmetic paths in the polarization.
-/

section
variable (R : P2.Realization)

abbrev Side := Option Nat.Primes

@[instance_reducible] def seat : Side → Type
  | none => End R.W.arch
  | some p => R.F p

@[instance_reducible] instance : ∀ v, Ring (seat R v)
  | none => inferInstanceAs (Ring (End R.W.arch))
  | some p => inferInstanceAs (Ring (R.F p))

@[instance_reducible] def enter : (v : Side) → R.W.AQ →+* seat R v
  | none => R.W.archAQ
  | some p => R.af p

variable {R}

abbrev BC (v : Side) := Raw.baseChange (enter R v)

lemma check (p : Nat.Primes) {X Y : Raw R.W.AQ} {f g : X ⟶ Y}
    (h : (BC (some p)).map f = (BC (some p)).map g) : f = g :=
  (Raw.faithful_baseChange _ (R.af_injective p)).map_injective h

variable {X Y : Raw R.A} {ι κ : Type} [Fintype ι] [Fintype κ]

@[instance_reducible] def fixture (f : Frame X ι) : (v : Side) →
    Fixture ι ((BC v).obj (Raw.unit R.A).rational) ((BC v).obj X.rational)
  | none => f.arch
  | some p => f.fin p

structure Bridge (f : Frame X ι) (g : Frame Y κ) (e : ι ≃ κ) where
  iso : X.rational ≅ Y.rational
  col (v i) : (fixture f v).col i ≫ (BC v).map iso.hom = (fixture g v).col (e i)

namespace Bridge

variable {f : Frame X ι} {g : Frame Y κ} {e : ι ≃ κ}

@[reassoc]
lemma inv_col (b : Bridge f g e) (v i) :
    (fixture g v).col (e i) ≫ (BC v).map b.iso.inv = (fixture f v).col i := by
  rw [← b.col, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

lemma build (j : X.rational ⟶ Y.rational) (k : Y.rational ⟶ X.rational)
    (hj : ∀ v i, (fixture f v).col i ≫ (BC v).map j = (fixture g v).col (e i))
    (hk : ∀ p i, (fixture g (some p)).col (e i) ≫ (BC (some p)).map k =
      (fixture f (some p)).col i) : Nonempty (Bridge f g e) := by
  refine ⟨⟨⟨j, k, ?_, ?_⟩, hj⟩⟩
  · apply check default
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (fixture f _).col_ext (fun i => by rw [← Category.assoc, hj, hk, Category.comp_id])
  · apply check default
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    apply (fixture g _).col_ext
    rintro t
    obtain ⟨i,rfl⟩ := e.surjective t
    rw [← Category.assoc, hk, hj, Category.comp_id]

end Bridge
end

/-! ## Kernel line -/

section
variable {R : P2.Realization}
  {X T : Raw R.A} {ι κ : Type} [Fintype ι] [Fintype κ] [Unique κ]

structure Peep (f : Frame X ι) (u : Fin 2 ≃ ι) (t : Frame T κ) where
  π : X.rational ⟶ T.rational
  lift : T.rational ⟶ X.rational
  fac : lift ≫ π = 𝟙 _
  onto (v) : (fixture f v).col (u 0) ≫ (BC v).map π = (fixture t v).col default
  off (v) : (fixture f v).col (u 1) ≫ (BC v).map π = 0

structure Picks (f : Frame X ι) (u : Fin 2 ≃ ι) (e : X.rational ⟶ X.rational)
    (v : Side) : Prop where
  fixes : (fixture f v).col (u 1) ≫ (BC v).map e = (fixture f v).col (u 1)
  lands : (BC v).map e ≫ (fixture f v).row (u 0) = 0

namespace Peep

variable {f : Frame X ι} {u : Fin 2 ≃ ι} {t : Frame T κ} (b : Peep f u t)

@[reassoc]
lemma row (v) : (BC v).map b.π ≫ (fixture t v).row default = (fixture f v).row (u 0) := by
  apply (fixture f v).col_ext
  intro i
  rw [← Category.assoc]
  obtain ⟨i,rfl⟩ := u.surjective i
  rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl
  · rw [b.onto, Fixture.col_row_self, Fixture.col_row_self]
  · rw [b.off, zero_comp, Fixture.col_row_ne _ (u.injective.ne (by decide))]

variable {v : Side}

/-- Descend a column rule along such a quotient. Used for pairing with
the interior line. -/
lemma descend {Y : Raw R.W.AQ} (g : X.rational ⟶ Y)
    (kill : (fixture f v).col (u 1) ≫ (BC v).map g = 0) :
    (fixture t v).col default ≫ (BC v).map (b.lift ≫ g) =
    (fixture f v).col (u 0) ≫ (BC v).map g := by
  have r : (BC v).map g = (fixture f v).row (u 0) ≫
      (fixture f v).col (u 0) ≫ (BC v).map g := by
    apply (fixture f v).col_ext
    intro i
    obtain ⟨i,rfl⟩ := u.surjective i
    rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl
    · rw [Fixture.col_row_self_assoc]
    · rw [Fixture.col_row_ne_assoc _ (u.injective.ne (by decide)), zero_comp, kill]
  rw [Functor.map_comp]
  conv => lhs; rw [r, ← b.row, Category.assoc ((BC v).map b.π)]
  rw [← Category.assoc ((BC v).map b.lift), ← Functor.map_comp, b.fac,
    (BC v).map_id, Category.id_comp, Fixture.col_row_self_assoc]

variable {e : X.rational ⟶ X.rational}

lemma kernel {S : Raw (seat R v)} {a : S ⟶ (BC v).obj X.rational}
    (ha : a ≫ (BC v).map b.π = 0) :
    a = (a ≫ (fixture f v).row (u 1)) ≫ (fixture f v).col (u 1) := by
  apply (fixture f v).row_ext
  intro i
  obtain ⟨i,rfl⟩ := u.surjective i
  rw [Category.assoc (a ≫ _)]
  rcases show i = 0 ∨ i = 1 from by omega with rfl|rfl
  · rw [Fixture.col_row_ne _ (u.injective.ne (by decide)), comp_zero, ← b.row,
      ← Category.assoc, ha, zero_comp]
  · rw [Fixture.col_row_self, Category.comp_id]

variable {p : Nat.Primes} (h : Picks f u e (some p))
include b h

lemma zero : e ≫ b.π = 0 := by
  apply check p
  apply (fixture t _).row_ext
  intro i
  rw [Unique.eq_default i, Functor.map_comp, Category.assoc, b.row, h.lands, Functor.map_zero, zero_comp]

lemma fixes {S : Raw R.W.AQ} {a : S ⟶ X.rational} (ha : a ≫ b.π = 0) : a ≫ e = a := by
  have r := b.kernel (a := (BC (some p)).map a)
    (by rw [← Functor.map_comp, ha, Functor.map_zero])
  apply check p
  rw [Functor.map_comp, r, Category.assoc (_ ≫ _), h.fixes]

lemma total : e + b.π ≫ (b.lift - b.lift ≫ e) = 𝟙 _ := by
  have r := b.fixes h (a := 𝟙 _ - b.π ≫ b.lift) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, b.fac,
        Category.comp_id, sub_self])
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc] at r
  rw [Preadditive.comp_sub, add_sub_left_comm, r]
  abel

lemma picks : Picks f u e v := by
  constructor
  · conv => rhs; rw [← Category.comp_id ((fixture f v).col _),
        ← CategoryTheory.Functor.map_id, ← b.total h]
    rw [Functor.map_add, Preadditive.comp_add, Functor.map_comp,
        ← Category.assoc, b.off, zero_comp, add_zero]
  · rw [← b.row, ← Category.assoc, ← Functor.map_comp, b.zero h, Functor.map_zero, zero_comp]

end Peep

def Peep.carry {f : Frame X ι} {u : Fin 2 ≃ ι} {t : Frame T κ}
    {Y : Raw R.A} {σ : Type} [Fintype σ] {g : Frame Y σ} {d : σ ≃ ι}
    (b : Peep g (u.trans d.symm) t) (j : Bridge g f d) : Peep f u t where
  π := j.iso.inv ≫ b.π
  lift := b.lift ≫ j.iso.hom
  fac := by rw [Category.assoc, Iso.hom_inv_id_assoc, b.fac]
  onto v := by
    rw [Functor.map_comp, ← d.apply_symm_apply (u 0), j.inv_col_assoc]
    exact b.onto v
  off v := by
    rw [Functor.map_comp, ← d.apply_symm_apply (u 1), j.inv_col_assoc]
    exact b.off v

structure Lens (f : Frame X ι) (u : Fin 2 ≃ ι) (t : Frame T κ)
    extends Peep f u t where
  e : X ⟶ X
  ee : e ≫ e = e
  ok : Picks f u e.rational (some default)

namespace Lens

variable {f : Frame X ι} {u : Fin 2 ≃ ι} {t : Frame T κ} (L : Lens f u t)

@[instance_reducible] def obj : Raw R.A :=
  .mk X.shape L.e.matrix (congrArg (·.matrix) L.ee)

def i : L.obj ⟶ X := Raw.hom L.e.matrix L.obj.proj_idem L.e.left_matrix
def r : X ⟶ L.obj := Raw.hom L.e.matrix L.e.right_matrix L.obj.proj_idem

lemma ri : L.r.rational ≫ L.i.rational = L.e.rational := by
  unfold Proj.Hom.rational
  rw [← Functor.map_comp]
  exact congrArg _ (Proj.Hom.ext_matrix L.obj.proj_idem)

lemma ir : L.i.rational ≫ L.r.rational = 𝟙 _ := by
  unfold Proj.Hom.rational
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exact congrArg _ (Proj.Hom.ext_matrix L.obj.proj_idem)

lemma i_π : L.i.rational ≫ L.π = 0 := by
  rw [← Category.id_comp (L.i.rational ≫ _), ← L.ir, Category.assoc,
    ← Category.assoc L.r.rational, L.ri, L.zero L.ok, comp_zero]

def sectionπ := L.lift - L.lift ≫ L.e.rational

lemma section_π : L.sectionπ ≫ L.π = 𝟙 _ := by
  rw [sectionπ, Preadditive.sub_comp, L.fac, Category.assoc, L.zero L.ok, comp_zero, sub_zero]

lemma sum : L.r.rational ≫ L.i.rational + L.π ≫ L.sectionπ = 𝟙 _ := by
  rw [L.ri]
  exact L.total L.ok

variable (v : Side)

lemma round :
    ((fixture f v).col (u 1) ≫ (BC v).map L.r.rational) ≫ (BC v).map L.i.rational =
      (fixture f v).col (u 1) := by
  rw [Category.assoc, ← Functor.map_comp, L.ri]
  exact (L.picks L.ok).fixes

@[instance_reducible]
def localFrame : Fixture Unit ((BC v).obj (Raw.unit R.A).rational)
    ((BC v).obj L.obj.rational) where
  col _ := (fixture f v).col (u 1) ≫ (BC v).map L.r.rational
  row _ := (BC v).map L.i.rational ≫ (fixture f v).row (u 1)
  col_row_self _ := by rw [← Category.assoc, L.round, Fixture.col_row_self]
  col_row_ne h := (h rfl).elim
  total := by
    have H := L.kernel (a := (BC v).map L.i.rational)
      (by rw [← Functor.map_comp, L.i_π, Functor.map_zero])
    rw [Fintype.sum_unique, ← Category.assoc, ← H, ← Functor.map_comp, L.ir]
    exact (BC v).map_id _

@[instance_reducible]
def frame : Frame L.obj Unit := ⟨L.localFrame none, fun p => L.localFrame (some p)⟩

lemma col :
    (fixture L.frame v).col () = (fixture f v).col (u 1) ≫ (BC v).map L.r.rational := by
  cases v <;> rfl

lemma col_i : (fixture L.frame v).col () ≫ (BC v).map L.i.rational =
    (fixture f v).col (u 1) := by rw [L.col, L.round]

open P3.Vol

lemma mild (h : f.Mild) : L.frame.Mild where
  col _ y x := by
    change Tame (((f.arch.col (u 1)) ≫ L.r.real).matrix y x)
    rw [Proj.Hom.matrix_comp, Matrix.mul_apply]
    exact .sum (fun i _ => (R.W.tame_archAQ (L.r.rational.matrix y i)).mul (h.col _ i x))
  row _ y x := by
    change Tame ((L.i.real ≫ f.arch.row (u 1)).matrix y x)
    rw [Proj.Hom.matrix_comp, Matrix.mul_apply]
    exact .sum (fun i _ => (h.row _ y i).mul (R.W.tame_archAQ (L.i.rational.matrix i x)))

end Lens
end

/-!
## Column identities for tensors; support for the interior line
-/

section
open Collar

section
variable {R : P2.Realization} [R.World]
  {s t : Set ℝ} {X Y X' Y' : Raw R.A}
  {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  (f : Canvas X ι s) (g : Canvas Y κ t) (h : Disjoint s t)
  (f' : Canvas X' ι' s) (g' : Canvas Y' κ' t)
  (x : X ⟶ X') (y : Y ⟶ Y')
  (hx : x.over (R.palette.live s)) (hy : y.over (R.palette.live t))
  (v : Side) (i : ι) (j : κ) (i' : ι') (j' : κ')

lemma tensor_col (a b c) :
    ((fixture (f.tensor g h) v).col (i,j)).matrix (a,b) c =
      ((fixture f.frame v).col i).matrix a c * ((fixture g.frame v).col j).matrix b c := by
  cases v
  · apply Canvas.tensor_arch
  · apply Canvas.tensor_fin

lemma pad_tensor :
    pad ((fixture (f.tensor g h) v).col (i,j)).matrix =
      mkron ((fixture f.frame v).col i).matrix ((fixture g.frame v).col j).matrix := by
  ext ⟨a,b⟩ ⟨⟨⟩,⟨⟩⟩
  apply tensor_col

lemma tensor_post (a b c) :
    ((fixture (f.tensor g h) v).col (i,j) ≫
        (BC v).map (f.map g h f' g' x y hx hy).rational).matrix (a,b) c =
      ((fixture f.frame v).col i ≫ (BC v).map x.rational).matrix a c *
      ((fixture g.frame v).col j ≫ (BC v).map y.rational).matrix b c := by
  cases v
  · apply Canvas.post_arch
  · apply Canvas.post_fin

lemma post
    (hc : (fixture f.frame v).col i ≫ (BC v).map x.rational = (fixture f'.frame v).col i')
    (hd : (fixture g.frame v).col j ≫ (BC v).map y.rational = (fixture g'.frame v).col j') :
    (fixture (f.tensor g h) v).col (i,j) ≫
        (BC v).map (f.map g h f' g' x y hx hy).rational =
      (fixture (f'.tensor g' h) v).col (i',j') := by
  apply Proj.Hom.ext_matrix
  ext ⟨a,b⟩ c
  rw [tensor_post, hc, hd, tensor_col]

lemma post_zero
    (hc : (fixture f.frame v).col i ≫ (BC v).map x.rational = 0) :
    (fixture (f.tensor g h) v).col (i,j) ≫
        (BC v).map (f.map g h f' g' x y hx hy).rational = 0 := by
  apply Proj.Hom.ext_matrix
  ext ⟨a,b⟩ c
  rw [tensor_post, hc]
  simp

end

variable {R : P2.Realization} [R.World] {s : Set ℝ}
    {X T : Raw R.A} {ι κ : Type} [Fintype ι] [Fintype κ] [Unique κ]
    {f : Frame X ι} {u : Fin 2 ≃ ι} {t : Frame T κ}
    (L : Lens f u t)

lemma Lens.support (hf : f.Support s) (he : L.e.over (R.palette.live s)) :
    L.frame.Support s where
  obj := he
  acol _ := (hf.acol (u 1)).comp (g := L.r.real)
    (fun i j => Canvas.arch_mem _ _ _ (he i j))
  arow _ := Proj.Hom.over.comp (f := L.i.real)
    (fun i j => Canvas.arch_mem _ _ _ (he i j)) (hf.arow (u 1))
  fcol p _ := (hf.fcol p (u 1)).comp (g := L.r.finite p)
    (fun i j => Canvas.fin_mem _ _ _ _ (he i j))
  frow p _ := Proj.Hom.over.comp (f := L.i.finite p)
    (fun i j => Canvas.fin_mem _ _ _ _ (he i j)) (hf.frow p (u 1))
end

/-! ## Descent to paired lines -/

/-- Pairing and copairing with calibrated columns. -/
structure Splice {R : P2.Realization} {X T : Raw R.A} {ι : Type} [Fintype ι]
    (f : Frame X (ι × ι)) (u : Fin 2 ≃ ι) (t : Frame T Unit) where
  pair : X.rational ⟶ T.rational
  back : T.rational ⟶ X.rational
  good (v) : (fixture f v).col (u 0, u 1) ≫ (BC v).map pair = (fixture t v).col ()
  kill (v) : (fixture f v).col (u 1, u 1) ≫ (BC v).map pair = 0
  split (p) : (fixture t (some p)).col () ≫ (BC (some p)).map back =
    (fixture f (some p)).col (u 0, u 1) - (fixture f (some p)).col (u 1, u 0)

variable {R : P2.Realization} [R.World]
  {s t : Set ℝ} {X Y J : Raw R.A} {ι : Type} [Fintype ι]

/-- Split projection from the base elliptic frame to its face. -/
structure Dent (x : Canvas X ι s) (u : Fin 2 ≃ ι) (j : Canvas J Unit s) where
  proj : X ⟶ J
  inc : J ⟶ X
  hp : proj.over (R.palette.live s)
  hi : inc.over (R.palette.live s)
  fac : inc ≫ proj = 𝟙 _
  onto (v) : (fixture x.frame v).col (u 0) ≫ (BC v).map proj.rational =
    (fixture j.frame v).col ()
  off (v) : (fixture x.frame v).col (u 1) ≫ (BC v).map proj.rational = 0

variable {x : Canvas X ι s} {u : Fin 2 ≃ ι} {j : Canvas J Unit s}
    (D : Dent x u j) (h : Disjoint s t)

scoped instance : Unique (Unit × Unit) where
  default := ((),())
  uniq _ := rfl

/-- Project while tensoring with a line (twisting Tate frame, or interior line). -/
def Dent.peep (y : Canvas Y Unit t) :
    Peep (x.tensor y h) (u.trans (Equiv.prodPUnit _).symm) (j.tensor y h) where
  π := (x.map y h j y D.proj (𝟙 _) D.hp y.supp.obj.id).rational
  lift := (j.map y h x y D.inc (𝟙 _) D.hi y.supp.obj.id).rational
  fac := by
    unfold Proj.Hom.rational
    rw [← Functor.map_comp, Canvas.map_section (ex := D.fac) (ey := Category.id_comp _),
      CategoryTheory.Functor.map_id]
  onto v := by
    refine post _ _ _ _ _ _ _ _ _ v (u 0) () () () (D.onto v) ?_
    unfold Proj.Hom.rational
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  off v := post_zero _ _ _ _ _ _ _ _ _ v (u 1) () (D.off v)

variable {Z T : Raw R.A} {y : Canvas Y ι t} {z : Frame Z (Unit × Unit)}
    (L : Lens y.frame u z) (hL : L.e.over (R.palette.live t))

def Lens.canvas (y : Canvas Y ι t) (L : Lens y.frame u z)
    (hL : L.e.over (R.palette.live t)) : Canvas L.obj Unit t :=
  ⟨L.frame, L.support y.supp hL, L.mild y.mild⟩

include D in
lemma descend {g : Frame T Unit} (w : Splice (x.tensor y h) u g) :
    Nonempty (Bridge (j.tensor (L.canvas y hL) h) g (Equiv.prodPUnit _)) := by
  let f := L.canvas y hL
  let q := D.peep h f
  let i := (x.map f h x y (𝟙 _) L.i x.supp.obj.id hL).rational
  let r := (x.map y h j f D.proj L.r D.hp hL).rational
  have thru (v k) : (fixture (x.tensor f h) v).col (k,()) ≫ (BC v).map i =
      (fixture (x.tensor y h) v).col (k,u 1) := by
    refine post _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ (L.col_i v)
    unfold Proj.Hom.rational
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  refine Bridge.build (q.lift ≫ i ≫ w.pair) (w.back ≫ r) ?_ ?_
  · rintro v ⟨⟨⟩,⟨⟩⟩
    rw [q.descend]
    all_goals
      rw [Functor.map_comp, ← Category.assoc, thru]
    · exact w.good v
    · exact w.kill v
  · rintro p ⟨⟨⟩,⟨⟩⟩
    rw [Functor.map_comp, ← Category.assoc, w.split, Preadditive.sub_comp]
    unfold r
    rw [post_zero (hc := D.off (some p)), sub_zero]
    exact post _ _ _ _ _ _ _ _ _ _ _ _ _ _ (D.onto _) (L.col _).symm

end BSD.P6.SampleFrames.Cut

end OAI.NumberTheory.BirchSwinnertonDyer
