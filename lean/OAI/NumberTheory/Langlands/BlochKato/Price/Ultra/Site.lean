module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Germ
public import OAI.NumberTheory.Langlands.BlochKato.Price.PriceSite

/-!
# Site drafts of germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter

variable {J O : Type} [CommRing O] (F : Filter J) (D : J → Draft O)

local notation "R" => G O F (fun j => Draft.R (D j))

def times : R →ₗ[O] R →ₗ[O] R :=
  lift₂ F fun _ =>
    { toFun := LinearMap.mulLeft _
      map_add' := fun _ _ => LinearMap.ext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _ }

private theorem times_cls (x y) :
    times F D (cls O F x) (cls O F y) = cls O F (fun j => x j * y j) := by
  rw [times, lift₂_cls]; rfl

@[instance_reducible]
def ring : NonUnitalRing R where
  __ := (inferInstance : AddCommGroup R)
  mul x y := times F D x y
  left_distrib x _ _ := map_add (times F D x) _ _
  right_distrib x y z := DFunLike.congr_fun (map_add (times F D) x y) z
  zero_mul x := DFunLike.congr_fun (map_zero (times F D)) x
  mul_zero x := map_zero (times F D x)
  mul_assoc x y z := by
    obtain ⟨x, rfl⟩ := cls_surj O F x
    obtain ⟨y, rfl⟩ := cls_surj O F y
    obtain ⟨z, rfl⟩ := cls_surj O F z
    change times F D (times F D _ _) _ = times F D _ (times F D _ _)
    simp only [times_cls, mul_assoc]

attribute [local instance] ring

theorem times_mul (x y : ∀ j, (D j).R) :
    cls O F x * cls O F y = cls O F (fun j => x j * y j) :=
  times_cls F D x y

private theorem z_germ :
    (0 : R) = cls O F (fun _ => 0) := (map_zero _).symm

private theorem add_germ (x y : ∀ j, (D j).R) :
    cls O F x + cls O F y = cls O F (fun j => x j + y j) := (map_add _ x y).symm

def Obj (x : R) := ∀ᶠ j in F, (D j).Obj (repr x j)

theorem obj_cls (x) :
    Obj F D (cls O F x) ↔ ∀ᶠ j in F, (D j).Obj (x j) :=
  eventually_congr (((cls_eq O F).mp (repr_spec _)).mono fun _ h => by rw [h])

theorem all_cls {P : R → Prop} : (∀ x, P x) ↔ ∀ x, P (cls O F x) :=
  (cls_surj O F).forall

@[instance_reducible]
def draft : Draft O where
  «R» := R
  tower := ⟨fun c x y => DFunLike.congr_fun ((times F D).map_smul c x) y⟩
  comm := ⟨fun c x y => ((times F D x).map_smul c y).symm⟩
  Obj := Obj F D
  obj_zero := by
    rw [z_germ, obj_cls]
    exact Eventually.of_forall fun _ => Draft.obj_zero _
  idem := by
    simp only [all_cls, obj_cls, times_mul, cls_eq]
    exact fun _ h => h.mono fun _ => Draft.idem _
  obj_add := by
    simp only [all_cls, obj_cls, times_mul, add_germ, z_germ, cls_eq]
    intro _ _ hx hy h g
    filter_upwards [hx, hy, h, g] using fun _ => Draft.obj_add _
  units := by
    simp only [all_cls]
    intro x y
    choose e he using fun j => (D j).units (x j) (y j)
    refine ⟨cls O F e, ?_⟩
    simp only [obj_cls, times_mul, cls_eq, ← eventually_and]
    exact Eventually.of_forall he
  e := cls O F (fun j => (D j).e)
  t := lift₂ F (fun j => (D j).t)
  tt := by
    simp only [all_cls, lift₂_cls, times_mul, cls_eq]
    exact fun _ _ _ _ => Eventually.of_forall fun _ => Draft.tt ..
  obj_e := by
    rw [obj_cls]
    exact Eventually.of_forall fun _ => Draft.obj_e _
  obj_t := by
    simp only [all_cls, lift₂_cls, obj_cls]
    intro _ _ hx hy
    filter_upwards [hx, hy] using fun _ => Draft.obj_t _
  te := by
    rw [lift₂_cls, cls_eq]
    exact Eventually.of_forall fun _ => Draft.te _

def frame (f : ∀ j, Frame (D j)) : Frame (draft F D) where
  c n := cls O F (fun j => (f j).c n)
  r n := cls O F (fun j => (f j).r n)
  ce n := by
    dsimp only [draft]
    simp only [times_mul, cls_eq]
    exact Eventually.of_forall fun j => (f j).ce _
  er n := by
    dsimp only [draft]
    simp only [times_mul, cls_eq]
    exact Eventually.of_forall fun j => (f j).er _
  rc m n := by
    dsimp only [draft]
    simp only [times_mul]
    by_cases e : m = n <;> simp only [e, ite_true, ite_false, Frame.rc]
    exact (z_germ F D).symm
  cr n := by
    dsimp only [draft]
    simp only [times_mul, obj_cls]
    exact Eventually.of_forall fun j => (f j).cr _
  c0 := by simp only [draft, Frame.c0]
  r0 := by simp only [draft, Frame.r0]

end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price

/-!
# Site of germs
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra

open Filter
attribute [local instance] ring

variable {J : Type}

private structure Cover (T : J → Type) (V : Type) [∀ j, Mul (T j)] [Mul V] where
  p : (∀ j, T j) → V
  mul (x y) : p x * p y = p (fun j => x j * y j)
  surj : Function.Surjective p

variable {T : J → Type} {V : Type} [∀ j, Mul (T j)] [Mul V]

private def Cover.prod {S : J → Type} {W : Type} [∀ j, Mul (S j)] [Mul W]
    (x : Cover T V) (y : Cover S W) : Cover (fun j => T j × S j) (V × W) where
  p a := (x.p fun j => (a j).1, y.p fun j => (a j).2)
  mul _ _ := Prod.ext (x.mul _ _) (y.mul _ _)
  surj := by
    rintro ⟨a, b⟩
    obtain ⟨u, rfl⟩ := x.surj a
    obtain ⟨v, rfl⟩ := y.surj b
    exact ⟨fun j => (u j, v j), rfl⟩

private theorem transfer {S : J → Type} {W : Type} [∀ j, Mul (S j)] [Mul W]
    (s : Cover T V) (r : Cover S W)
    {a b f g : ∀ j, T j → S j} (h : ∀ j, Between (a j) (b j) (f j) (g j))
    {a' b' f' g' : V → W}
    (a_eq : ∀ x, a' (s.p x) = r.p (fun j => a j (x j)))
    (b_eq : ∀ x, b' (s.p x) = r.p (fun j => b j (x j)))
    (f_eq : ∀ x, f' (s.p x) = r.p (fun j => f j (x j)))
    (g_eq : ∀ x, g' (s.p x) = r.p (fun j => g j (x j))) :
    Between a' b' f' g' := by
  constructor <;> intro x y
  all_goals
    obtain ⟨x, rfl⟩ := s.surj x
    obtain ⟨y, rfl⟩ := s.surj y
    simp only [Cover.mul, a_eq, b_eq, f_eq, g_eq]
    apply congrArg r.p
    funext j
  · exact (h j).fr _ _
  · exact (h j).fl _ _
  · exact (h j).gr _ _
  · exact (h j).gl _ _
  · exact (h j).fg _ _
  · exact (h j).gf _ _

variable {O : Type} [CommRing O] (F : Filter J) (S : J → Site O)

private def cover : Cover (fun j => (S j).R) (G O F (fun j => (S j).R)) where
  p := cls O F
  mul := times_mul F (fun j => (S j).toDraft)
  surj := cls_surj O F

@[instance_reducible]
def site : Site O where
  toDraft := draft F (fun j => (S j).toDraft)
  L := lift₁ F (fun j => (S j).L)
  Rho := lift₁ F (fun j => (S j).Rho)
  Linv := lift₁ F (fun j => (S j).Linv)
  Rinv := lift₁ F (fun j => (S j).Rinv)
  B := lift₂ F (fun j => (S j).B)
  A := lift₃ F (fun j => (S j).A)
  Ainv := lift₃ F (fun j => (S j).Ainv)
  left := by
    apply transfer (cover F S) (cover F S) (fun j => (S j).left)
    all_goals intro x; simp only [cover, draft, lift₁_cls, lift₂_cls, id_eq]
  right := by
    apply transfer (cover F S) (cover F S) (fun j => (S j).right)
    all_goals intro x; simp only [cover, draft, lift₁_cls, lift₂_cls, id_eq]
  braid := by
    let c := cover F S
    apply transfer (c.prod c) c (fun j => (S j).braid)
    all_goals intro x; simp only [Cover.prod, c, cover, draft, lift₂_cls]
  assoc := by
    let c := cover F S
    apply transfer (c.prod (c.prod c)) c (fun j => (S j).assoc)
    all_goals intro x; simp only [Cover.prod, c, cover, draft, lift₂_cls, lift₃_cls]
  pentagon := by
    simp only [draft, all_cls, obj_cls, lift₂_cls, lift₃_cls, times_mul, cls_eq]
    intro _ _ _ _ x y z w
    filter_upwards [x, y, z, w] using fun j => (S j).pentagon
  hexagon := by
    simp only [draft, all_cls, obj_cls, lift₂_cls, lift₃_cls, times_mul, cls_eq]
    intro _ _ _ x y z
    filter_upwards [x, y, z] using fun j => (S j).hexagon
  triangle := by
    simp only [draft, all_cls, obj_cls, lift₁_cls, lift₂_cls, lift₃_cls, times_mul, cls_eq]
    intro _ _ x y
    filter_upwards [x, y] using fun j => (S j).triangle
  Le := by simp only [draft, lift₁_cls, Site.Le]
  Re := by simp only [draft, lift₁_cls, Site.Re]
  Be := by simp only [draft, lift₂_cls, Site.Be]
  Ae := by simp only [draft, lift₃_cls, Site.Ae]

end Ultra

end OAI.NumberTheory.Langlands.BlochKato.Price
