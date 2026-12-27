module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Cure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VI
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public noncomputable section

/-!
# Nondegenerate frame cubes
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Crown.Figure

open Paint Paint.Curing CategoryTheory

variable {F : Type} [Field F] {b r n : ℕ}

/-- Label cube transports in a fixed rank. Independent of the initial frame. -/
@[ext] structure Spin (F : Type) [Field F] (r n : ℕ) where
  mat : Wire n → Wire n → (E F r ⟶ E F r)
  id (x) : mat x x = 𝟙 _
  comp (x y z) : mat x y ≫ mat y z = mat x z

variable (p : Wire n ⥤ Frame F r b)

def spin : Spin F r n where
  mat x y := (p.map (hop x y)).mat
  id x := congrArg Frame.Hom.mat (p.map_id x)
  comp x y z := congrArg Frame.Hom.mat (p.map_comp (hop x y) (hop y z)).symm

theorem spin_ext (q : Wire n ⥤ Frame F r b)
    (h : p.obj 0 = q.obj 0) (k : spin p = spin q) : p = q := by
  have e {x y} (f : x ⟶ y) : (p.map f).mat = (q.map f).mat := by
    rw [Subsingleton.elim f (hop x y)]
    exact congrArg (fun s => Spin.mat s x y) k
  refine Frame.functor_ext (fun x => ?_) (fun f => e f)
  rw [← (p.map (hop 0 x)).comm, e, h, Frame.Hom.comm]

namespace Spin

variable (s : Spin F r n)

instance (x y) : IsIso (s.mat x y) :=
  ⟨s.mat y x, (s.comp ..).trans (s.id _), (s.comp ..).trans (s.id _)⟩

def start (z : Frame F r b) : Wire n ⥤ Frame F r b where
  obj x := z.post (s.mat 0 x)
  map {x y} _ := ⟨s.mat x y, by
    change (z.i ≫ s.mat 0 x) ≫ _ = z.i ≫ s.mat 0 y
    rw [Category.assoc, s.comp]⟩
  map_id _ := Frame.Hom.ext (s.id _)
  map_comp _ _ := Frame.Hom.ext (s.comp ..).symm

@[simp] theorem start_zero (z : Frame F r b) : (s.start z).obj 0 = z := by
  refine Frame.ext (show z.i ≫ s.mat 0 0 = _ from ?_)
  rw [s.id, Category.comp_id]

@[simp] theorem spin_start (z : Frame F r b) : spin (s.start z) = s := rfl

@[simp] theorem start_spin : (spin p).start (p.obj 0) = p :=
  spin_ext _ _ (start_zero ..) rfl

def cut (u : Fin n → Fin 2) : Spin F r n where
  mat x y := s.mat ((mask u).obj x) ((mask u).obj y)
  id _ := s.id _
  comp _ _ _ := s.comp ..

/-- Not constant along any axis. -/
def Packed : Prop := ∀ u, s.cut u = s → u = 0

end Spin

structure Badge (F : Type) [Field F] (r : ℕ) where
  n : ℕ
  spin : Spin F r n
  packed : spin.Packed

theorem spin_mask (u) : spin (mask u ⋙ p) = (spin p).cut u := by
  apply Spin.ext
  funext x y
  exact congrArg (fun f => (p.map f).mat) (Subsingleton.elim ..)

theorem mask_cut (u : Fin n → Fin 2) : mask u ⋙ mask u = mask u := by
  refine gridExt (fun x i => ?_)
  change (if u i = 0 then (if u i = 0 then x.c i else 0) else 0) =
    (if u i = 0 then x.c i else 0)
  split <;> rfl

theorem mask_deg {u} (h : u ≠ 0) : ¬ (spin (mask u ⋙ p)).Packed := by
  intro e
  apply h
  apply e
  rw [← spin_mask, ← CategoryTheory.Functor.assoc, mask_cut]

namespace Toggle

def rev (i : Fin n) (u : Fin n → Fin 2) (j) :=
  if j = i then (u i).rev else u j

theorem wt_rev (i : Fin n) (u) : wt (rev i u) = -wt u := by
  cases n
  · exact Fin.elim0 i
  unfold wt
  conv_lhs => rw [Fin.prod_univ_succAbove _ i]
  conv_rhs => rw [Fin.prod_univ_succAbove _ i]
  have e : (u i).rev = 0 ↔ ¬ u i = 0 := (show ∀ x : Fin 2, x.rev = 0 ↔ ¬ x = 0 by decide) _
  simp [rev, e]
  split <;> simp

end Toggle

open Toggle

theorem cure_deg (h : ¬ (spin p).Packed) : cure (dab p) = 0 := by
  unfold Spin.Packed at h
  push Not at h
  obtain ⟨u, hu, ne⟩ := h
  rw [Ne, funext_iff] at ne
  obtain ⟨i, hi⟩ := not_forall.mp ne
  change u i ≠ 0 at hi
  have e : mask u ⋙ p = p := by
    refine spin_ext _ _ (congrArg p.obj ?_) ((spin_mask ..).trans hu)
    refine Grid.ext (funext fun j => ?_)
    change (if u j = 0 then 0 else 0) = 0
    simp
  rw [cure_dab]
  refine Finset.sum_involution (fun v _ => rev i v) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro v _
    have hh : mask v ⋙ mask u = mask (rev i v) ⋙ mask u := by
      refine gridExt (fun x j => ?_)
      change (if u j = 0 then (if v j = 0 then x.c j else 0) else 0) =
        (if u j = 0 then (if rev i v j = 0 then x.c j else 0) else 0)
      by_cases g : j = i
      · simp [g, hi]
      · simp [rev, g]
    rw [wt_rev, ← e, ← CategoryTheory.Functor.assoc, hh]
    simp [CategoryTheory.Functor.assoc]
  · intro v _ _ eg
    have f : (v i).rev = v i := by simpa [rev] using congrFun eg i
    exact (show ∀ x : Fin 2, x.rev ≠ x by decide) _ f
  · intro v _
    funext j
    by_cases g : j = i <;> simp [rev, g]

instance : Subsingleton (Spin F 0 n) :=
  ⟨fun _ _ => Spin.ext (funext fun _ => funext fun _ => Subsingleton.elim ..)⟩

instance : Subsingleton (Spin F r 0) := by
  constructor
  intro s t
  apply Spin.ext
  funext x y
  have := Grid.ext (x := x) (y := y) (Subsingleton.elim ..)
  subst y
  rw [s.id, t.id]

theorem Spin.packed_vertex (s : Spin F r 0) : s.Packed :=
  fun _ _ => Subsingleton.elim ..

def Badge.vertex (F : Type) [Field F] (r : ℕ) : Badge F r :=
  ⟨0, Figure.spin ((Functor.const _).obj (Frame.nil F r)), Spin.packed_vertex _⟩

theorem Badge.eq_vertex (a : Badge F r) (h : a.n = 0) : a = Badge.vertex F r := by
  obtain ⟨n, s, hs⟩ := a
  cases h
  unfold vertex
  congr 1
  exact Subsingleton.elim ..

theorem Badge.zero_rank (a : Badge F 0) : a.n = 0 := by
  obtain ⟨n, s, hs⟩ := a
  cases n with
  | zero => rfl
  | succ n =>
    exact ((show (1 : Fin 2) ≠ 0 by decide) (congrFun (hs (fun _ => 1) (Subsingleton.elim ..)) 0)).elim

theorem cure_mass : aug (cure (dab p)) = if n = 0 then 1 else 0 := by
  split
  · subst n; rw [cure_zero_deg, aug_dab]
  · rename_i h
    let f := (Functor.const (Frame F r b)).obj (Frame.nil F 0)
    rw [← aug_push f, ← cure_push, push_dab, cure_deg, map_zero]
    exact fun g => h (Badge.zero_rank ⟨_, _, g⟩)

end BSD.P6.PathMark.Crown.Figure

/-!
# Express normalized rows as one representable per badge
-/

namespace BSD.P6.PathMark.Crown.Figure

open Plate Paint CategoryTheory

variable {F : Type} [Field F] {a b r n : ℕ}

abbrev Arrow (F : Type) [Field F] (a b : ℕ) := (⟨a⟩ : VI F) ⟶ ⟨b⟩

namespace Frame

def lin (m : Matrix (Fin b) (Fin a) F) : E F a ⟶ E F b :=
  ModuleCat.ofHom (Matrix.toLin' m)

theorem lin_mul (m : Matrix (Fin b) (Fin a) F) (k : Matrix (Fin r) (Fin b) F) :
    lin m ≫ lin k = lin (k * m) :=
  ModuleCat.hom_ext (Matrix.toLin'_mul ..).symm

theorem lin_one : lin 1 = 𝟙 (E F a) :=
  ModuleCat.hom_ext (Matrix.toLin'_one)

def frame (f : Arrow F b r) : Frame F r b :=
  ⟨lin f.mat, by
    obtain ⟨m, hm⟩ := f.split
    exact ⟨lin m, by rw [lin_mul, hm, lin_one]⟩⟩

def arrow (x : Frame F r b) : Arrow F b r :=
  ⟨LinearMap.toMatrix' x.i.hom, by
    obtain ⟨g, hg⟩ := x.split
    refine ⟨LinearMap.toMatrix' g.hom, ?_⟩
    rw [← LinearMap.toMatrix'_comp]
    change LinearMap.toMatrix' (x.i ≫ g).hom = _
    rw [hg]
    exact LinearMap.toMatrix'_id⟩

@[simp] theorem frame_arrow (x : Frame F r b) : frame x.arrow = x :=
  Frame.ext (ModuleCat.hom_ext (Matrix.toLin'_toMatrix' _))

@[simp] theorem arrow_frame (f : Arrow F b r) : (frame f).arrow = f :=
  VI.Hom.ext (LinearMap.toMatrix'_toLin' _)

@[simp] theorem arrow_pre (x : Frame F r b) (y : Frame F b a) :
    (x.pre y).arrow = y.arrow ≫ x.arrow :=
  VI.Hom.ext (LinearMap.toMatrix'_comp ..)

@[simp] theorem arrow_full : (full F b).arrow = 𝟙 _ := VI.Hom.ext LinearMap.toMatrix'_id

end Frame

open Frame

abbrev Cell (F : Type) [Field F] := Σ r : ℕ, Badge F r
abbrev Token (F : Type) [Field F] (b : ℕ) := Σ c : Cell F, Arrow F b c.1
abbrev Vault (F : Type) [Field F] (b : ℕ) := Free (Token F b)

abbrev Raw (F : Type) [Field F] (r b : ℕ) := Row (Frame F r b)

def ticket (p : Wire n ⥤ Frame F r b) (h : (spin p).Packed) : Token F b :=
  ⟨⟨r, n, spin p, h⟩, (p.obj 0).arrow⟩

def unpack (t : Token F b) : Wire t.1.2.n ⥤ Frame F t.1.1 b :=
  t.1.2.spin.start (frame t.2)

theorem unpack_packed (t : Token F b) : (spin (unpack t)).Packed := t.1.2.packed

@[simp] theorem ticket_unpack (t : Token F b) :
    ticket (unpack t) (unpack_packed _) = t := by
  simp [ticket, unpack]

open Classical in
def mint : Raw F r b →ₗ[ℚ] Vault F b :=
  Free.lift fun t => if h : (spin t.p).Packed then dot (ticket t.p h) else 0

open Classical in
theorem mint_dab (p : Wire n ⥤ Frame F r b) :
    mint (dab p) = if h : (spin p).Packed then dot (ticket p h) else 0 :=
  Free.lift_dot ..

@[simp] theorem mint_unpack (t : Token F b) : mint (dab (unpack t)) = dot t := by
  rw [mint_dab, _root_.dite_eq_left (unpack_packed t), ticket_unpack]

@[elab_as_elim] theorem Vault.ind {motive : Vault F b → Prop} (x)
    (atom : ∀ r (x : Raw F r b), motive (mint x)) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : ℚ) x, motive x → motive (c • x)) : motive x :=
  Free.ind x (fun t => by rw [← mint_unpack]; exact atom ..) zero add smul

open Curing in
@[simp] theorem mint_cure (x : Raw F r b) : mint (cure x) = mint x := by
  induction x using Row.ind with
  | tile n p =>
    rw [cure_dab, map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · have e : mask (n := n) 0 = 𝟭 _ := gridExt fun _ _ => rfl
      simp [wt, e, CategoryTheory.Functor.id_comp]
    · intro u _ h
      rw [map_smul, mint_dab, _root_.dite_eq_right (mask_deg _ h), smul_zero]
  | _ => simp_all

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def fest (f : ∀ r, Raw F r b →ₗ[ℚ] M) : Vault F b →ₗ[ℚ] M :=
  Free.lift fun t => f _ (cure (dab (unpack t)))

theorem fest_mint (f : ∀ r, Raw F r b →ₗ[ℚ] M) (x : Raw F r b) :
    fest f (mint x) = f r (cure x) := by
  induction x using Row.ind with
  | tile n p =>
    rw [mint_dab]
    split
    · rw [fest, Free.lift_dot]
      change f r (cure (dab ((spin p).start (frame (p.obj 0).arrow)))) = _
      simp
    · rename_i h; rw [cure_deg _ h, map_zero, map_zero]
  | _ => simp_all

theorem mint_inj {x y : Raw F r b} :
    mint x = mint y ↔ cure x = cure y := by
  constructor
  · intro h
    let f (s : ℕ) : Raw F s b →ₗ[ℚ] Raw F r b :=
      if e : s = r then by subst s; exact LinearMap.id else 0
    apply_fun fest f at h
    simpa [fest_mint, f] using h
  · intro h; simpa using congrArg mint h

def fest₂ (f : ∀ r s, Raw F r a →ₗ[ℚ] Raw F s b →ₗ[ℚ] M) :
    Vault F a →ₗ[ℚ] Vault F b →ₗ[ℚ] M :=
  fest fun r => (fest fun s => (f r s).flip).flip

theorem fest₂_mint (f : ∀ r s, Raw F r a →ₗ[ℚ] Raw F s b →ₗ[ℚ] M)
    {s : ℕ} (x : Raw F r a) (y : Raw F s b) :
    fest₂ f (mint x) (mint y) = f r s (cure x) (cure y) := by
  simp [fest₂, fest_mint]

def δv : Vault F b →ₗ[ℚ] Vault F b := fest fun _ => mint.comp bd

@[simp] theorem δv_mint (x : Raw F r b) : δv (mint x) = mint (bd x) := by
  simp [δv, fest_mint, ← cure_bd]

@[simp] theorem δv_δv (x : Vault F b) : δv (δv x) = 0 := by
  induction x using Vault.ind <;> simp_all

def mass : Vault F b →ₗ[ℚ] ℚ := fest fun _ => aug

theorem mass_mint (x : Raw F r b) : mass (mint x) = aug (cure x) :=
  fest_mint ..

@[simp] theorem mass_dot (t : Token F b) :
    mass (dot t) = if t.1.2.n = 0 then 1 else 0 := by
  rw [← mint_unpack, mass_mint, cure_mass]

@[simp] theorem mass_δv (x : Vault F b) : mass (δv x) = 0 := by
  induction x using Vault.ind <;> simp_all [mass_mint, cure_bd]

/-- Width restriction on tokens in representable coordinates. -/
def fetch (z : Frame F b a) : Vault F b →ₗ[ℚ] Vault F a :=
  Free.map fun t => ⟨t.1, z.arrow ≫ t.2⟩

@[simp] theorem fetch_mint (z : Frame F b a) (x : Raw F r b) :
    fetch z (mint x) = mint (push (Frame.pull z) x) := by
  induction x using Row.ind with
  | tile n p =>
    rw [push_dab, mint_dab, mint_dab]
    split
    · rename_i h
      rw [_root_.dite_eq_left (show (spin (p ⋙ Frame.pull z)).Packed from h), fetch, Free.map_dot]
      change dot (⟨⟨r, n, spin p, h⟩, z.arrow ≫ (p.obj 0).arrow⟩ : Token F a) =
        dot ⟨⟨r, n, spin p, h⟩, ((p.obj 0).pre z).arrow⟩
      rw [arrow_pre]
    · rename_i h
      rw [_root_.dite_eq_right (show ¬ (spin (p ⋙ Frame.pull z)).Packed from h), map_zero]
  | _ => simp_all

theorem δv_fetch (z : Frame F b a) (x : Vault F b) :
    δv (fetch z x) = fetch z (δv x) := by
  induction x using Vault.ind <;> simp_all [push_bd]

@[simp] theorem fetch_full (x : Vault F b) : fetch (full F b) x = x := by
  induction x using Vault.ind <;> simp_all [Frame.pull_full]

@[simp] theorem mass_fetch (z : Frame F b a) (x : Vault F b) : mass (fetch z x) = mass x := by
  induction x using Vault.ind <;> simp_all [mass_mint, cure_push]

def summit (F : Type) [Field F] (r : ℕ) : Cell F := ⟨r, Badge.vertex F r⟩

theorem mint_point (x : Frame F r b) :
    mint (point x) = dot ⟨summit F r, x.arrow⟩ := by
  let p := (Functor.const (Wire 0)).obj x
  let k : Badge F r := ⟨0, spin p, Spin.packed_vertex _⟩
  rw [point, mint_dab, _root_.dite_eq_left (Spin.packed_vertex _)]
  change dot (⟨⟨r, k⟩, x.arrow⟩ : Token F b) = _
  rw [k.eq_vertex rfl]
  rfl

def unit (F : Type) [Field F] (r : ℕ) : Vault F 0 :=
  mint (point (Frame.nil F r))

def pillar (F : Type) [Field F] (r : ℕ) : Vault F r :=
  mint (point (Frame.full F r))

end BSD.P6.PathMark.Crown.Figure

end OAI.NumberTheory.BirchSwinnertonDyer
