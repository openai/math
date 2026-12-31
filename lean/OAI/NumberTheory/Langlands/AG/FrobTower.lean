module

public import OAI.NumberTheory.Langlands.AG.FrobRoot
public import OAI.NumberTheory.Langlands.AG.WK.Tower
public import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Applying continuity to perfection
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X Y : Space k} {G : GD X} {H : GD Y}
    {s : Set X.Pt} {t : Set Y.Pt} {f : X ⟶ Y} {a : G.Map H f}

namespace GD

open Langlands

public lemma Map.Cart.scalarChange (h : a.Cart) (σ : k →+* k) : (a.scalarChange σ).Cart :=
  isPullback_of_app (a.scalarChange σ).square_src
    (fun _ _ _ => h.sq.app_ext)
    (fun _ => h.sq.exists_app)

lemma natural {f : X ⟶ Y} :
    f.baseChange (rootTwist p) ≫ Y.rootProjHom p = X.rootProjHom p ≫ f :=
  hom_ext fun _ x => (f.naturality _ x).symm

public lemma Map.Cart.root_proj (h : a.Cart) (h' : (H.rootProj p).Cart) :
    (G.rootProj p).Cart :=
  of_trans
    (((a.scalarChange (rootTwist p)).trans (H.rootProj p)).cart_congr ((G.rootProj p).trans a)
      (natural p) (natural p (f := a.arr)) |>.mp ((h.scalarChange _).trans h')) h

public lemma cart_root_proj_perfect (G : GD X) [IsPerfect p X] [IsPerfect p G.arr] :
    (G.rootProj p).Cart := by
  have : IsIso (G.rootProj p).arr := inferInstanceAs (IsIso (G.arr.rootProjHom p))
  exact (G.rootProj p).iso_cart

lemma lift_exists [IsPerfect p X] [IsPerfect p G.arr] (a : G.Map H f) :
    ∃ b : G.Map (H.scalarChange (rootTwist p)) (rootLift p f),
      b.arr ≫ (H.rootProj p).arr = a.arr := by
  obtain ⟨b,e⟩ := (cart_root_proj_perfect p G).factor G.refl _ (IsIso.inv_hom_id _)
  refine ⟨b.trans (a.scalarChange _), ?_⟩
  let g : G.arr ⟶ G.arr.baseChange (rootTwist p) := b.arr
  change (g ≫ a.arr.baseChange _) ≫ H.arr.rootProjHom p = _
  rw [Category.assoc, natural, ←Category.assoc]
  rw [show g ≫ G.arr.rootProjHom p = 𝟙 _ from e, Category.id_comp]

end GD

namespace RootTower

def stage (H : GD Y) : ∀ i, GD (Y.rootStage p i)
  | 0 => H
  | i+1 => (stage H i).scalarChange (rootTwist p)

def step (H : GD Y) (i) :
    (stage p H (i+1)).Map (stage p H i) (Y.rootStep p i) :=
  (stage p H i).rootProj p

lemma step_cart (hc : (H.rootProj p).Cart) (i) : (step p H i).Cart := by
  induction i with
  | zero => exact hc
  | succ i ih => exact ih.scalarChange (rootTwist p)

def rpath (H : GD Y) {i j : ℕ} (h : i ≤ j) :
    (stage p H j).arr ⟶ (stage p H i).arr :=
  Nat.leRec (𝟙 _) (fun {n} _ g => (step p H n).arr ≫ g) h

variable {i j l : ℕ}

lemma rpath_refl : rpath p H (le_refl i) = 𝟙 _ := Nat.leRec_self ..

lemma rpath_step (h : i ≤ j) :
    rpath p H (Nat.le.step h) = (step p H j).arr ≫ rpath p H h :=
  Nat.leRec_succ _ _ h

lemma path_exists (H : GD Y) (h : i ≤ j) :
    ∃ b : (stage p H j).Map (stage p H i) (Y.rootMap p h), b.arr = rpath p H h := by
  induction h with
  | refl =>
    rw [rootMap_refl, rpath_refl]
    exact ⟨GD.refl _,rfl⟩
  | @step j h ih =>
    rw [rootMap_step _ _ h, rpath_step _ h]
    obtain ⟨b,e⟩ := ih
    rw [← e]
    exact ⟨(step p H j).trans b,rfl⟩

def path (H : GD Y) (h : i ≤ j) := (path_exists p H h).choose

lemma path_arr (h : i ≤ j) : (path p H h).arr = rpath p H h :=
  (path_exists p H h).choose_spec

lemma path_refl : (path p H (le_refl i)).arr = 𝟙 _ := by rw [path_arr,rpath_refl]

lemma path_step (h : i ≤ j) :
    (path p H (Nat.le.step h)).arr = (step p H j).arr ≫ (path p H h).arr := by
  rw [path_arr,path_arr,rpath_step _ h]

lemma path_trans (h : i ≤ j) (h' : j ≤ l) :
    (path p H h').arr ≫ (path p H h).arr = (path p H (h.trans h')).arr := by
  induction h' with
  | refl => rw [path_refl,Category.id_comp]
  | step h' ih =>
    rw [path_step _ h',Category.assoc,ih,← path_step]

lemma path_cart (hc : (H.rootProj p).Cart) (h : i ≤ j) : (path p H h).Cart := by
  induction h with
  | refl =>
    exact ((path p H _).cart_congr (GD.refl _) (rootMap_refl ..) (path_refl p)).mpr
      (GD.cart_refl _)
  | step h ih =>
    exact ((path p H _).cart_congr ((step _ _ _).trans (path p H h))
      (rootMap_step ..) (path_step p h)).mpr ((step_cart p hc _).trans ih)

variable [IsPerfect p X] [IsPerfect p G.arr]

def proj (a : G.Map H f) : ∀ i, G.Map (stage p H i) (rootLiftStage p f i)
  | 0 => a
  | i+1 => (GD.lift_exists p (proj a i)).choose

lemma proj_step :
    (proj p a (i+1)).arr ≫ (step p H i).arr = (proj p a i).arr :=
  (GD.lift_exists p (proj p a i)).choose_spec

lemma proj_path (h : i ≤ j) :
    (proj p a j).arr ≫ (path p H h).arr = (proj p a i).arr := by
  induction h with
  | refl => rw [path_refl,Category.comp_id]
  | step h ih => rw [path_step _ h,← Category.assoc,proj_step,ih]

lemma proj_cart (hc : (H.rootProj p).Cart) (ha : a.Cart) (i) : (proj p a i).Cart := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    refine GD.Map.Cart.of_trans ?_ (step_cart p hc i)
    exact (((proj p a _).trans (step p H i)).cart_congr (proj p a i)
      (rootLift_proj ..) (proj_step p)).mpr ih

def tower (a : G.Map H f) :
    G.Tower (S := Y.rootSystem p) (rootLiftStage p f) where
  stage := stage p H
  proj := proj p a
  map := path p H
  comm := proj_path p
  trans := path_trans p

lemma limit (hf : IsIso (perfection.homLift p f)) :
    (Y.rootSystem p).IsLimit (rootLiftStage p f) := by
  let g := perfection.homLift p f
  have l := perfection.isLimit p Y
  change (Y.rootSystem p).IsLimit (fun i => g ≫ perfection.π p Y i)
  constructor
  · intro i j h; erw [Category.assoc, l.comm]
  · intro A x hx
    obtain ⟨y,e⟩ := l.lift x hx
    obtain ⟨y,rfl⟩ := ((isIso_iff_bijective g).mp hf A).2 y
    exact ⟨y,e⟩
  · exact fun x y h => app_injective g (l.uniq _ _ h)

lemma tower_good (ha : a.Cart) (hf : IsIso (perfection.homLift p f))
    (hc : (H.rootProj p).Cart) (hy : ∀ n, Affine (Y.rootStep p n)) :
    (tower p a).IsAffineLimit where
  limit := limit p hf
  transition {i j} h := by
    change Affine (Y.rootMap p h)
    induction h with
    | refl => rw [rootMap_refl]; exact .of_isIso _
    | step h ih => rw [rootMap_step _ _ h]; exact (hy _).comp ih
  proj := proj_cart p hc ha
  map := path_cart p hc

end RootTower

namespace WK

open RootTower

omit [PerfectRing k p] in
public lemma pullG_frobG_pow (a : G.Map H f) (h : ptMap f ⁻¹' t ⊆ s)
    (n : ℕ) (x : WK t H.steps) :
    pullG a h ((frobG p ^ n) x) = (frobG p ^ n) (pullG a h x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      pullG_frobG, ih]

def Fine (m : WK t H.steps →ₗ[ℚ] WK s G.steps) : Prop :=
  (∀ x, m x = 0 → ∃ n : ℕ, (frobG p ^ n) x = 0) ∧
  (∀ y, ∃ n : ℕ, ∃ x, m x = (frobG p ^ n) y)

lemma fine_root {u} (h : ptMap (X.rootProjHom p) ⁻¹' s = u) :
    Fine p (pullG (G.rootProj p) h.subset) := by
  obtain ⟨r,b,e,e'⟩ := root_square (G := G) p h
  constructor
  · intro x hx
    rw [← e, LinearMap.comp_apply] at hx
    exact ⟨1, by rw [pow_one]; exact b.1 (hx.trans (map_zero _).symm)⟩
  · intro y
    obtain ⟨x,rfl⟩ := b.2 y
    exact ⟨1,x,by rw [← e',LinearMap.comp_apply,pow_one]⟩

omit [PerfectRing k p] in
lemma fine_comp {Z : Space k} {I : GD Z} {u}
    {g : Y ⟶ Z} {b : H.Map I g}
    {i : ptMap f ⁻¹' t ⊆ s} {j : ptMap g ⁻¹' u ⊆ t}
    {m : WK u I.steps →ₗ[ℚ] WK s G.steps} (ha : Fine p (pullG a i))
    (hb : Fine p (pullG b j)) (e : ∀ x, pullG a i (pullG b j x) = m x) :
    Fine p m := by
  constructor
  · intro x hx
    rw [← e] at hx
    obtain ⟨n,h⟩ := ha.1 _ hx
    rw [← pullG_frobG_pow] at h
    obtain ⟨n',h'⟩ := hb.1 _ h
    exact ⟨n'+n, by rw [pow_add, Module.End.mul_apply, h']⟩
  · intro y
    obtain ⟨n,z,h⟩ := ha.2 y
    obtain ⟨n',x,h'⟩ := hb.2 z
    exact ⟨n'+n,x, by rw [← e,h',pullG_frobG_pow,h,pow_add,Module.End.mul_apply]⟩

lemma fine_path {i j} (h : i ≤ j) {v : Set (Y.rootStage p i).Pt} {u}
    (e : ptMap (Y.rootMap p h) ⁻¹' v = u) :
    Fine p (pullG (path p H h) e.subset) := by
  induction h with
  | refl =>
    have he : u = v := by rw [← e,rootMap_refl]; ext; simp
    cases he
    rw [pullG_ext_eq (a' := GD.refl _) (h' := over_id)
      (rootMap_refl ..) (path_refl p)]
    constructor
    · exact fun x hx => ⟨0,by rw [pullG_refl] at hx; simpa using hx⟩
    · exact fun y => ⟨0,y,by simp [pullG_refl]⟩
  | @step j h ih =>
    have e' : ptMap (Y.rootStep p j) ⁻¹' (ptMap (Y.rootMap p h) ⁻¹' v) = u := by
      rw [← e, rootMap_step _ _ h]; ext; simp [ptMap_comp]
    have hs : Fine p (pullG (step p H j) e'.subset) :=
      fine_root (G := stage p H j) p e'
    exact fine_comp p hs (ih rfl) (pullG_comp_eq
      (rootMap_step _ _ h).symm (path_step p h).symm)

public lemma of_perfection [TowerAPI k] [IsPerfect p X] [IsPerfect p G.arr]
    (ha : a.Cart) (hf : IsIso (perfection.homLift p f)) (hH : H.GoodNet)
    (hc : (H.rootProj p).Cart) (hy : ∀ n, Affine (Y.rootStep p n))
    (ht : IsClosed t) (hk : ∀ ⦃A⦄ (y : Y A), IsCompact (point y ⁻¹' tᶜ))
    (e : ptMap f ⁻¹' t = s) :
    (∀ x, pullG a e.subset x = 0 → ∃ n : ℕ, (frobG p ^ n) x = 0) ∧
    (∀ y, ∃ n : ℕ, ∃ x, pullG a e.subset x = (frobG p ^ n) y) := by
  have good := tower_good p ha hf hc hy
  have hh := TowerAPI.continuous good (i := 0) (s := t) hH ht hk
  constructor
  · intro x hx
    obtain ⟨j,h,hx'⟩ := hh.kernel e x hx
    exact (fine_path (H := H) p h (v := t) rfl).1 x hx'
  · intro y
    obtain ⟨j,h,z,hz,rfl⟩ := hh.lift e y
    obtain ⟨n,x,hx⟩ := (fine_path (H := H) p h (v := t) rfl).2 z
    refine ⟨n,x,?_⟩
    erw [← pullG_frobG_pow]
    exact (pullG_comp_eq (good.limit.comm h) ((tower p a).comm h) x).symm.trans
      (congrArg (pullG _ hz) hx)

end WK
end OAI.NumberTheory.Langlands.AG
