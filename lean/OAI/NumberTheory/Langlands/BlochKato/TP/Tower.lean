module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Loc

/-! Towers of modules, limits and localizations. Levels start at 0. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

structure Tower (R : Type) [Ring R] where
  X : ℕ → Ob R
  down : ∀ {m n}, m ≤ n → (X n →ₗ[R] X m)
  down_self : ∀ (n : ℕ) x, down (le_refl n) x = x
  down_down : ∀ {l m n} (h : l ≤ m) (h' : m ≤ n) x,
    down h (down h' x) = down (h.trans h') x

namespace Tower

attribute [simp] down_self down_down

variable {R : Type} [Ring R] {S T U : Tower R} {p : ℕ}

@[ext]
structure Hom (S T : Tower R) where
  f : ∀ n, S.X n →ₗ[R] T.X n
  down_f : ∀ {m n} (h : m ≤ n) x, T.down h (f n x) = f m (S.down h x)

attribute [simp] Hom.down_f

scoped infixr:25 " ⟶t " => Hom

lemma Hom.ext' {f g : S ⟶t T} (h : ∀ n x, f.f n x = g.f n x) : f = g :=
  Hom.ext (funext fun n => LinearMap.ext (h n))

def Hom.id (T : Tower R) : T ⟶t T where
  f _ := .id
  down_f _ _ := rfl

def Hom.comp (g : T ⟶t U) (f : S ⟶t T) : S ⟶t U where
  f n := (g.f n).comp (f.f n)
  down_f _ _ := by simp

namespace Hom

@[simp] lemma id_f (n) : (id T).f n = .id := rfl
@[simp] lemma comp_f (g : T ⟶t U) (f : S ⟶t T) (n) :
    (g.comp f).f n = (g.f n).comp (f.f n) := rfl

instance : Zero (S ⟶t T) := ⟨⟨fun _ => 0, by simp⟩⟩
instance : Add (S ⟶t T) := ⟨fun a b => ⟨fun n => a.f n + b.f n, by simp⟩⟩
instance : Neg (S ⟶t T) := ⟨fun a => ⟨fun n => -a.f n, by simp⟩⟩
instance : Sub (S ⟶t T) := ⟨fun a b => ⟨fun n => a.f n - b.f n, by simp⟩⟩
instance : SMul ℕ (S ⟶t T) := ⟨fun k a => ⟨fun n => k • a.f n, by simp⟩⟩
instance : SMul ℤ (S ⟶t T) := ⟨fun k a => ⟨fun n => k • a.f n, by simp⟩⟩

instance : AddCommGroup (S ⟶t T) := fast_instance%
  Injective.addCommGroup Hom.f (fun _ _ => Hom.ext) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable (a b : S ⟶t T)
@[simp] lemma zero_f (n) : (0 : S ⟶t T).f n = 0 := rfl
@[simp] lemma add_f (n) : (a+b).f n = a.f n + b.f n := rfl
@[simp] lemma neg_f (n) : (-a).f n = -a.f n := rfl
@[simp] lemma sub_f (n) : (a-b).f n = a.f n - b.f n := rfl
@[simp] lemma nsmul_f (k : ℕ) (n) : (k • a).f n = k • a.f n := rfl
@[simp] lemma zsmul_f (k : ℤ) (n) : (k • a).f n = k • a.f n := rfl

end Hom

section Limit

variable (T)

def threads : Submodule R (∀ n, T.X n) where
  carrier := { x | ∀ ⦃m n⦄ (h : m ≤ n), T.down h (x n) = x m }
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb _ _ h := (map_add ..).trans (congrArg₂ _ (ha h) (hb h))
  smul_mem' r _ ha _ _ h := (map_smul ..).trans (congrArg (r • ·) (ha h))

/-- The inverse limit, concrete submodule of the product.
Elements write as `⟨x, compat⟩`; coordinates via `T.π n`. -/
@[instance_reducible] def lim : Ob R := .of R T.threads

def π (n : ℕ) : T.lim →ₗ[R] T.X n :=
  (LinearMap.proj n).comp T.threads.subtype

@[simp] lemma down_π {m n} (h : m ≤ n) (x : T.lim) :
    T.down h (T.π n x) = T.π m x :=
  x.2 h

@[ext] lemma ext {x y : T.lim} (h : ∀ n, T.π n x = T.π n y) : x = y :=
  Subtype.ext (funext h)

def thread (x : ∀ n, T.X n) (hx : ∀ ⦃m n⦄ (h : m ≤ n), T.down h (x n) = x m) : T.lim :=
  ⟨x, hx⟩

@[simp] lemma π_thread (x : ∀ n, T.X n) (hx) (n) :
    T.π n (T.thread x hx) = x n := rfl

@[simp] lemma π_mk (x : ∀ n, T.X n) (hx : x ∈ T.threads) (n) :
    T.π n ⟨x, hx⟩ = x n := rfl

lemma ext_cofinal {x y : T.lim}
    (h : ∀ m, ∃ n, m ≤ n ∧ T.π n x = T.π n y) : x = y := by
  refine T.ext fun m => ?_
  obtain ⟨n, le, hn⟩ := h m
  simpa using congrArg (T.down le) hn

lemma compat_of_succ (x : ∀ n, T.X n)
    (h : ∀ n, T.down (Nat.le_succ n) (x (n+1)) = x n) {m n} (le : m ≤ n) :
    T.down le (x n) = x m := by
  induction n, le using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [← down_down _ hmn (Nat.le_succ n), h, ih]

lemma mem_threads_iff (x : ∀ n, T.X n) :
    x ∈ T.threads ↔ ∀ ⦃m n⦄ (h : m ≤ n), T.down h (x n) = x m := .rfl

variable {Z : Type} [AddCommGroup Z] [Module R Z]

def lift (f : ∀ n, Z →ₗ[R] T.X n)
    (hf : ∀ {m n} (h : m ≤ n) x, T.down h (f n x) = f m x) : Z →ₗ[R] T.lim :=
  (LinearMap.pi f).codRestrict T.threads fun x _ _ h => hf h x

@[simp] lemma π_lift (f : ∀ n, Z →ₗ[R] T.X n) (hf) (n) (x) :
    T.π n (T.lift f hf x) = f n x := rfl

lemma lim_ext {f g : Z →ₗ[R] T.lim}
    (w : ∀ x n, T.π n (f x) = T.π n (g x)) : f = g :=
  LinearMap.ext fun x => T.ext (w x)

end Limit

namespace Hom

def lim (f : S ⟶t T) : S.lim →ₗ[R] T.lim :=
  T.lift (fun n => (f.f n).comp (S.π n)) (by simp)

@[simp] lemma π_lim (f : S ⟶t T) (n) (x) :
    T.π n (f.lim x) = f.f n (S.π n x) := rfl

@[simp] lemma id_lim : (id T).lim = .id := rfl

@[simp] lemma comp_lim (g : T ⟶t U) (f : S ⟶t T) :
    (g.comp f).lim = g.lim.comp f.lim := rfl

variable (a b : S ⟶t T)
@[simp] lemma zero_lim : (0 : S ⟶t T).lim = 0 := rfl
@[simp] lemma add_lim : (a+b).lim = a.lim + b.lim := rfl
@[simp] lemma neg_lim : (-a).lim = -a.lim := rfl
@[simp] lemma sub_lim : (a-b).lim = a.lim - b.lim := rfl
@[simp] lemma nsmul_lim (k : ℕ) : (k • a).lim = k • a.lim := rfl
@[simp] lemma zsmul_lim (k : ℤ) : (k • a).lim = k • a.lim := rfl

lemma lim_injective (f : S ⟶t T) (h : ∀ n, Injective (f.f n)) : Injective f.lim :=
  fun _ _ e => S.ext fun n => h n (congrArg (T.π n) e)

lemma mem_range_lim (f : S ⟶t T) (h : ∀ n, Injective (f.f n)) (y : T.lim) :
    y ∈ LinearMap.range f.lim ↔ ∀ n, T.π n y ∈ LinearMap.range (f.f n) := by
  constructor
  · rintro ⟨x, rfl⟩ n
    exact ⟨_, rfl⟩
  · intro he
    choose x hx using fun n => LinearMap.mem_range.mp (he n)
    have hx' : x ∈ S.threads := by
      intro m n le
      apply h
      rw [hx, ← down_f, hx, down_π]
    exact ⟨⟨x, hx'⟩, T.ext hx⟩

lemma lim_bijective (f : S ⟶t T) (h : ∀ n, Bijective (f.f n)) : Bijective f.lim :=
  ⟨f.lim_injective (fun n => (h n).1), fun y =>
    (f.mem_range_lim (fun n => (h n).1) y).mpr (fun n => (h n).2 _)⟩

lemma lim_left_exact (f : S ⟶t T) (g : T ⟶t U)
    (hf : ∀ n, Injective (f.f n)) (he : ∀ n, Exact (f.f n) (g.f n)) :
    Exact f.lim g.lim := by
  intro y
  change _ ↔ y ∈ LinearMap.range f.lim
  rw [mem_range_lim f hf]
  constructor
  · intro e n
    apply (he n _).mp
    rw [← π_lim, e, map_zero]
  · intro h
    apply U.ext
    intro n
    rw [map_zero, π_lim]
    exact (he n _).mpr (h n)

end Hom

abbrev L (T : Tower R) (p : ℕ) : Ob R := T.lim.loc p

namespace Hom

def L (f : S ⟶t T) (p : ℕ) : S.L p →ₗ[R] T.L p :=
  Ob.Lmap p f.lim

variable (p)

@[simp] lemma L_inc (f : S ⟶t T) (x) :
    f.L p (S.lim.inc p x) = T.lim.inc p (f.lim x) :=
  Ob.Lmap_inc ..

@[simp] lemma L_frac (f : S ⟶t T) (n) (x) :
    f.L p (S.lim.frac p n x) = T.lim.frac p n (f.lim x) :=
  Ob.Lmap_frac ..

@[simp] lemma id_L : (id T).L p = .id := Ob.Lmap_id ..

@[simp] lemma comp_L (g : T ⟶t U) (f : S ⟶t T) :
    (g.comp f).L p = (g.L p).comp (f.L p) := Ob.Lmap_comp p g.lim f.lim

variable (a b : S ⟶t T)
@[simp] lemma zero_L : (0 : S ⟶t T).L p = 0 := Ob.Lmap_zero ..
@[simp] lemma add_L : (a+b).L p = a.L p + b.L p := Ob.Lmap_add p a.lim b.lim
@[simp] lemma neg_L : (-a).L p = -a.L p := Ob.Lext (by simp)
@[simp] lemma sub_L : (a-b).L p = a.L p - b.L p := Ob.Lmap_sub p a.lim b.lim
@[simp] lemma nsmul_L (k : ℕ) : (k • a).L p = k • a.L p := Ob.Lmap_nsmul p k a.lim
@[simp] lemma zsmul_L (k : ℤ) : (k • a).L p = k • a.L p := Ob.Lext (by simp)

lemma L_injective (f : S ⟶t T) (h : ∀ n, Injective (f.f n)) :
    Injective (f.L p) := Ob.Lmap_injective p (f.lim_injective h)

lemma L_bijective (f : S ⟶t T) (h : ∀ n, Bijective (f.f n)) :
    Bijective (f.L p) :=
  ⟨Ob.Lmap_injective p (f.lim_bijective h).1, Ob.Lmap_surjective p (f.lim_bijective h).2⟩

lemma L_left_exact (f : S ⟶t T) (g : T ⟶t U)
    (hf : ∀ n, Injective (f.f n)) (he : ∀ n, Exact (f.f n) (g.f n)) :
    Exact (f.L p) (g.L p) :=
  Ob.Lmap_exact p (f.lim_left_exact g hf he)

end Hom

section Product

@[instance_reducible] def prod (S T : Tower R) : Tower R where
  X n := (S.X n).prod (T.X n)
  down h := (S.down h).prodMap (T.down h)
  down_self _ _ := Prod.ext (S.down_self ..) (T.down_self ..)
  down_down _ _ _ := Prod.ext (S.down_down ..) (T.down_down ..)

def fst (S T : Tower R) : S.prod T ⟶t S where
  f _ := LinearMap.fst _ _ _
  down_f _ _ := rfl

def snd (S T : Tower R) : S.prod T ⟶t T where
  f _ := LinearMap.snd _ _ _
  down_f _ _ := rfl

def Hom.prod (f : U ⟶t S) (g : U ⟶t T) : U ⟶t S.prod T where
  f n := (f.f n).prod (g.f n)
  down_f _ _ := Prod.ext (f.down_f ..) (g.down_f ..)

@[simp] lemma fst_f_apply (n : ℕ) (x : (S.prod T).X n) :
    (S.fst T).f n x = x.1 := rfl

@[simp] lemma snd_f_apply (n : ℕ) (x : (S.prod T).X n) :
    (S.snd T).f n x = x.2 := rfl

@[simp] lemma prod_down (S T : Tower R) {m n} (h : m ≤ n) (x : (S.prod T).X n) :
    (S.prod T).down h x = (S.down h x.1, T.down h x.2) := rfl

@[simp] lemma Hom.prod_f_apply (f : U ⟶t S) (g : U ⟶t T) (n) (x) :
    (f.prod g).f n x = (f.f n x, g.f n x) := rfl

def prodLim (S T : Tower R) : (S.prod T).lim ≃ₗ[R] S.lim × T.lim :=
  LinearEquiv.ofBijective ((S.fst T).lim.prod (S.snd T).lim) <| by
    constructor
    · intro x y e
      change ((S.fst T).lim x, _) = ((S.fst T).lim y, _) at e
      injection e with e₁ e₂
      exact (S.prod T).ext fun n =>
        Prod.ext (congrArg (S.π n) e₁) (congrArg (T.π n) e₂)
    · rintro ⟨x,y⟩
      refine ⟨(S.prod T).thread (fun n => (S.π n x, T.π n y)) ?_, rfl⟩
      intro m n h
      exact Prod.ext (down_π ..) (down_π ..)

lemma prodLim_apply (x : (S.prod T).lim) :
    prodLim S T x = ((S.fst T).lim x, (S.snd T).lim x) := rfl

@[simp] lemma π_prodLim_symm (x : S.lim × T.lim) (n : ℕ) :
    (S.prod T).π n ((prodLim S T).symm x) = (S.π n x.1, T.π n x.2) := by
  obtain ⟨x, rfl⟩ := (prodLim S T).surjective x
  rw [LinearEquiv.symm_apply_apply]
  rfl

def prodL (S T : Tower R) (p : ℕ) : (S.prod T).L p ≃ₗ[R] S.L p × T.L p :=
  (Ob.Lequiv p (B := S.lim.prod T.lim) (prodLim S T)).trans (Ob.Lprod ..)

lemma prodL_apply (x : (S.prod T).L p) :
    prodL S T p x = ((S.fst T).L p x, (S.snd T).L p x) := by
  obtain ⟨n, x, rfl⟩ := (S.prod T).lim.exists_frac x
  unfold prodL
  rw [LinearEquiv.trans_apply, Ob.Lequiv_apply, Ob.Lmap_frac, Ob.Lprod_frac,
      Hom.L_frac, Hom.L_frac]
  rfl

end Product

section Pi

variable {ι : Type} (D : ι → Tower R)

@[instance_reducible]
def pi : Tower R where
  X n := .pi fun i => (D i).X n
  down h := LinearMap.piMap (fun i => (D i).down h)
  down_self _ _ := funext fun i => (D i).down_self ..
  down_down _ _ _ := funext fun i => (D i).down_down ..

def proj (i : ι) : pi D ⟶t D i where
  f _ := LinearMap.proj i
  down_f _ _ := rfl

variable {D}

def Hom.pi (f : ∀ i, T ⟶t D i) : T ⟶t Tower.pi D where
  f n := LinearMap.pi fun i => (f i).f n
  down_f _ _ := funext fun i => (f i).down_f ..

@[simp] lemma proj_f_apply (i : ι) (n) (x : (pi D).X n) :
    (proj D i).f n x = x i := rfl

@[simp] lemma Hom.pi_f_apply (f : ∀ i, T ⟶t D i) (n) (x) :
    (Hom.pi f).f n x = fun i => (f i).f n x := rfl

@[simp] lemma pi_down {m n} (h : m ≤ n) (x : (pi D).X n) :
    (pi D).down h x = fun i => (D i).down h (x i) := rfl

variable (D)

def piLim : (pi D).lim ≃ₗ[R] (∀ i, (D i).lim) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i => (proj D i).lim) <| by
    constructor
    · intro x y e
      exact (pi D).ext fun n =>
        funext fun i => congrArg ((D i).π n) (congrFun e i)
    · intro x
      refine ⟨(pi D).thread (fun n i => (D i).π n (x i)) ?_, rfl⟩
      intro m n h
      exact funext fun i => down_π ..

lemma piLim_apply (x : (pi D).lim) :
    piLim D x = fun i => (proj D i).lim x := rfl

@[simp] lemma π_piLim_symm (x : ∀ i, (D i).lim) (n : ℕ) :
    (pi D).π n ((piLim D).symm x) = fun i => (D i).π n (x i) := by
  obtain ⟨x, rfl⟩ := (piLim D).surjective x
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable [Finite ι]

def piL (p : ℕ) : (pi D).L p ≃ₗ[R] (∀ i, (D i).L p) :=
  (Ob.Lequiv p (B := .pi fun i => (D i).lim) (piLim D)).trans (Ob.Lpi ..)

lemma piL_apply (x : (pi D).L p) :
    piL D p x = fun i => (proj D i).L p x := by
  obtain ⟨n, x, rfl⟩ := (pi D).lim.exists_frac x
  unfold piL
  rw [LinearEquiv.trans_apply, Ob.Lequiv_apply, Ob.Lmap_frac, Ob.Lpi_frac]
  simp only [Hom.L_frac]
  rfl

end Pi

structure Sub (T : Tower R) where
  space : ∀ n, Submodule R (T.X n)
  down_mem : ∀ {m n} (h : m ≤ n) {x}, x ∈ space n → T.down h x ∈ space m

namespace Sub

variable (A : T.Sub)

@[instance_reducible]
def obj : Tower R where
  X n := .sub _ (A.space n)
  down h := (T.down h).restrict (fun _ h' => A.down_mem h h')
  down_self _ _ := Subtype.ext (T.down_self ..)
  down_down _ _ _ := Subtype.ext (T.down_down ..)

def incl : A.obj ⟶t T where
  f n := (A.space n).subtype
  down_f _ _ := rfl

def restrict (f : S ⟶t T) (hf : ∀ n x, f.f n x ∈ A.space n) : S ⟶t A.obj where
  f n := (f.f n).codRestrict (A.space n) (hf n)
  down_f _ _ := Subtype.ext (f.down_f ..)

@[simp] lemma coe_down {m n} (h : m ≤ n) (x : A.obj.X n) :
    (A.obj.down h x).1 = T.down h x.1 := rfl

@[simp] lemma incl_f_apply (n) (x : A.obj.X n) : A.incl.f n x = x.1 := rfl

@[simp] lemma restrict_f_apply (f : S ⟶t T) (hf) (n) (x) :
    (A.restrict f hf).f n x = ⟨f.f n x, hf n x⟩ := rfl

lemma incl_injective (n) : Injective (A.incl.f n) := Subtype.val_injective
lemma lim_injective : Injective A.incl.lim := A.incl.lim_injective A.incl_injective
lemma L_injective (p : ℕ) : Injective (A.incl.L p) := A.incl.L_injective p A.incl_injective

lemma mem_range_lim (x : T.lim) :
    x ∈ LinearMap.range A.incl.lim ↔ ∀ n, T.π n x ∈ A.space n := by
  rw [A.incl.mem_range_lim A.incl_injective]
  change (∀ n, _ ∈ LinearMap.range (A.space n).subtype) ↔ _
  simp

end Sub

def Hom.ker (f : S ⟶t T) : S.Sub where
  space n := LinearMap.ker (f.f n)
  down_mem h _ hx := by
    rw [LinearMap.mem_ker] at *
    rw [← down_f, hx, map_zero]

lemma Hom.ker_exact (f : S ⟶t T) (n) : Exact (f.ker.incl.f n) (f.f n) := by
  intro x
  exact ⟨fun e => ⟨⟨x, e⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩

lemma Hom.lim_ker_exact (f : S ⟶t T) : Exact f.ker.incl.lim f.lim :=
  Hom.lim_left_exact _ _ f.ker.incl_injective f.ker_exact

lemma Hom.L_ker_exact (f : S ⟶t T) (p : ℕ) : Exact (f.ker.incl.L p) (f.L p) :=
  Hom.L_left_exact p _ _ f.ker.incl_injective f.ker_exact

end Tower
end OAI.NumberTheory.Langlands.BlochKato.TP
