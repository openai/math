module

public import OAI.NumberTheory.BSD.C10.Sec.Engine
public import OAI.NumberTheory.BSD.C10.Sec.Composite
public import OAI.NumberTheory.BSD.C10.DSL.ConfigOps
public import OAI.NumberTheory.BSD.Cat.External.RightComm

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport External Function

namespace OAI.NumberTheory.BSD.C10.Engine

class Coherent (e : Engine) : Prop where
  /- Splitting and reindexing of sections. -/
  rename_refl (c : Cfg) :
    e.rename (.refl c) = .refl _
  rename_trans {c d z : Cfg} (f : c.Iso d) (g : d.Iso z) :
    e.rename (f.trans g) = (e.rename f).trans (e.rename g)

  split_flip {c d z : Cfg} (f : Block c d z) :
    e.split f.flip = (e.split f).trans (braid _ _)

  split_rename {c d z c' d' z' : Cfg}
      (f : Block c d z) (g : Block c' d' z')
      (i : c.Iso c') (j : d.Iso d') (k : z.Iso z')
      (h : f.toHom.trans j.toHom = i.toHom.trans g.toHom)
      (h' : f.rest.trans j.toHom = k.toHom.trans g.rest) :
    (e.rename j).trans (e.split g) =
      (e.split f).trans ((e.rename i).tens (e.rename k))

  split_nil_left {c d : Cfg}
      (f : Block (.blank palette .empty) d c)
      (i : c.Iso d) (h : f.rest = i.toHom) :
    (((e.rename i).trans (e.split f)).trans (e.nil.tens (.refl _))) =
      (unitLeft _).symm

  split_nil_right {c d : Cfg}
      (f : Block c d (.blank palette .empty))
      (i : c.Iso d) (h : f.toHom = i.toHom) :
    (((e.rename i).trans (e.split f)).trans ((Iso.refl _).tens e.nil)) =
      (unitRight _).symm

  split_assoc {a b c ab bc abc : Cfg}
      (f : Block a ab b) (g : Block ab abc c)
      (f' : Block b bc c) (g' : Block a abc bc)
      (ha : f.toHom.trans g.toHom = g'.toHom)
      (hb : f.rest.trans g.toHom = f'.toHom.trans g'.rest)
      (hc : g.rest = f'.rest.trans g'.rest) :
    ((e.split g).trans ((e.split f).tens (.refl _))).trans (assoc _ _ _) =
      (e.split g').trans ((Iso.refl _).tens (e.split f'))

  /- Projection. -/
  π_refl {p : Pack palette} (x : Exit p) : e.π (le_refl x) = (e.out x).id
  π_comp {p : Pack palette} {x y z : Exit p} (h : x ≤ y) (g : y ≤ z) :
    e.π h ∘ₓ e.π g = e.π (h.trans g)

  π_exit {c d : Cfg} {p : Pack palette}
      (f : Face c d p) {x y : Exit p} (h : x ≤ y) :
    (e.sec c).id ⊗ₕₓ e.π h ∘ₓ e.exit f y = e.exit f x

  π_fin_surj {p : Pack palette} {x y : Exit p} (h : x ≤ y) (i : Ind) :
    Surjective ((e.π h).fin i)
  π_lim_surj {p : Pack palette} {x y : Exit p} (h : x ≤ y) :
    Surjective (e.π h).lim

  /- Exit squares. -/
  exit_square {a b c d : Cfg} {p q : Pack palette}
      {f : Face a b p} {f' : Face c d p} {g : Face a c q} {g' : Face b d q}
      (s : f.Square f' g g') (x : Exit p) (y : Exit q) :
    e.exit f x ⊗ₕₓ (e.out y).id ∘ₓ e.exit g' y =
      (rightComm _ _ _).hom ∘ₓ e.exit g y ⊗ₕₓ (e.out x).id ∘ₓ e.exit f' x

  exit_blockSquare {a b c d z : Cfg} {p : Pack palette}
      {f : Face a b p} {f' : Face c d p} {g : Block a c z} {g' : Block b d z}
      (s : f.BlockSquare f' g g') (x : Exit p) :
    (e.split g).hom ⊗ₕₓ (e.out x).id ∘ₓ e.exit f' x =
      (rightComm _ _ _).hom ∘ₓ e.exit f x ⊗ₕₓ (e.sec z).id ∘ₓ (e.split g').hom

  exit_rename {a b c d : Cfg} {p : Pack palette}
      {f : Face a b p} {g : Face c d p}
      (i : a.Iso c) (j : b.Iso d) (s : f.Sq g i.toHom j.toHom) (x : Exit p) :
    e.exit g x ∘ₓ (e.rename j).hom =
      (e.rename i).hom ⊗ₕₓ (e.out x).id ∘ₓ e.exit f x

  /- Units, renaming and composition for exit packs. -/
  out_unit {p : Pack palette} [IsEmpty p.aux.ix] [IsEmpty p.ord.ix] (x : Exit p) :
    ∃ u : e.out x ≅ₓ e.P.unit,
    ∀ {c d : Cfg} (f : Face c d p) (i : c.Iso d), f.toHom = i.toHom →
      (unitRight _).hom ∘ₓ (e.sec c).id ⊗ₕₓ u.hom ∘ₓ e.exit f x =
        (e.rename i).symm.hom

  out_reindex {p q : Pack palette} {i : p.Hom q}
      (hi : i.Bij) {x : Exit p} {y : Exit q} (h : y.res i = x) :
    ∃ u : e.out x ≅ₓ e.out y,
    ∀ {c d : Cfg} {f : Face c d p} {g : Face c d q},
      f.toHom = g.toHom → f.rest = i.trans g.rest →
      (e.sec c).id ⊗ₕₓ u.hom ∘ₓ e.exit f x = e.exit g y

  out_split {p q r : Pack palette} {i : p.Hom r} {j : q.Hom r}
      (s : Pack.Partitioned i j) {x : Exit p} {y : Exit q} {z : Exit r}
      (hx : z.res i = x) (hy : z.res j = y) :
    ∃ u : e.out z ≅ₓ e.out x ⊗ₓ e.out y,
    ∀ {a b c : Cfg} {f : Face a b p} {g : Face b c q} {h : Face a c r},
      f.Composite g h i j →
      (e.sec a).id ⊗ₕₓ u.hom ∘ₓ e.exit h z =
        (assoc _ _ _).hom ∘ₓ e.exit f x ⊗ₕₓ (e.out y).id ∘ₓ e.exit g y

  /- Full exits, rank and smallness. -/
  full_fin_inj {c d : Cfg} {p : Pack palette} (f : Face c d p) (i : Ind) :
    Injective ((e.exit f (.full e.a p)).fin i)
  full_lim_inj {c d : Cfg} {p : Pack palette} (f : Face c d p) :
    Injective (e.exit f (.full e.a p)).lim

  out_fin_vol_le {p : Pack palette} (x : Exit p) (i : Ind) :
    ((e.out x).fin i).vol ≤ x.weight e.a
  out_lim_vol_le {p : Pack palette} (x : Exit p) :
    (e.out x).lim.vol ≤ x.weight e.a
  out_fin_vol {p : Pack palette} {x : Exit p} (h : x.Fits e.a) (i : Ind) :
    ((e.out x).fin i).vol = x.weight e.a
  out_lim_vol {p : Pack palette} {x : Exit p} (h : x.Fits e.a) :
    (e.out x).lim.vol = x.weight e.a

  out_small :
    ∃ (I : Type) (X : I → e.P.External),
      ∀ (p : Pack palette) (x : Exit p), ∃ i, Nonempty (e.out x ≅ₓ X i)

export Coherent (rename_refl rename_trans split_flip split_rename
  split_nil_left split_nil_right split_assoc π_refl π_comp π_exit π_fin_surj π_lim_surj
  exit_square exit_blockSquare exit_rename out_unit out_reindex out_split
  full_fin_inj full_lim_inj out_fin_vol_le out_lim_vol_le out_fin_vol out_lim_vol out_small)

/-! ### Weights

For each real number, a fixed amplifier (an exit object) of that
rank, or rank zero at negative arguments.
-/

namespace Weight

def group (t : ℝ) : OrdGroup where
  supp := .empty
  I := .unit
  query i := Empty.elim i
  bg := 0
  diag _ := max t 1
  pos _ := lt_of_lt_of_le zero_lt_one (le_max_right ..)

def x (t : ℝ) : Exit (.ofOrd palette (.sing (group t))) :=
  .ofOrd _ fun _ => .front t.toNNReal

theorem fits (t : ℝ) {a : ℕ} (ha : 0 < a) : (x t).Fits a := by
  intro v
  refine le_trans ?_ (Pack.le_fullLen _ _ _)
  change (t.toNNReal : ℝ) ≤ a * max t 1
  rw [Real.coe_toNNReal']
  refine (max_le_max le_rfl zero_le_one).trans ?_
  exact le_mul_of_one_le_left ((group t).pos v.2).le (by exact_mod_cast ha)

theorem weight (t : ℝ) (a : ℕ) : (x t).weight a = max t 0 := by
  rw [x, Exit.ofOrd_weight]
  let : Unique (Pack.ofOrd palette (.sing (group t))).Vert :=
    ⟨⟨⟨(), ()⟩⟩, fun _ => rfl⟩
  rw [Fintype.prod_unique]
  exact Real.coe_toNNReal' t

end Weight

def weight (e : Engine) (t : ℝ) : e.P.External := e.out (Weight.x t)

variable (e : Engine) [e.Coherent]

theorem weight_fin_vol (t : ℝ) (i : Ind) :
    ((e.weight t).fin i).vol = max t 0 :=
  (e.out_fin_vol (Weight.fits _ e.N.pos) _).trans (Weight.weight ..)

theorem weight_lim_vol (t : ℝ) :
    (e.weight t).lim.vol = max t 0 :=
  (e.out_lim_vol (Weight.fits _ e.N.pos)).trans (Weight.weight ..)

theorem weight_fin_vol_of_nonneg {t : ℝ} (ht : 0 ≤ t) (i : Ind) :
    ((e.weight t).fin i).vol = t :=
  (e.weight_fin_vol t i).trans (max_eq_left ht)

theorem weight_lim_vol_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    (e.weight t).lim.vol = t :=
  (e.weight_lim_vol t).trans (max_eq_left ht)

end OAI.NumberTheory.BSD.C10.Engine
