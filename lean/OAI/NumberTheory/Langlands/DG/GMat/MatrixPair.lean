module

public import OAI.NumberTheory.Langlands.DG.DGMatrix

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace GMat

variable {I J : Type}
variable {A A' : GMat I} {B B' : GMat J} {C C' : GMat (I × J)}

local infixr:70 " ⊙ " => prod

structure Pair (A : GMat I) (B : GMat J) (C : GMat (I × J)) where
  pair {i k j l} : A i k →ₗ[ℚ] B j l →ₗ[ℚ] C (i,j) (k,l)

namespace Pair

variable (p : Pair A B C) (q : Pair A' B' C')

theorem ext_map {V : Type*} [AddCommGroup V] [Module ℚ V] {i k}
    {u v : (A ⊙ A') i k →ₗ[ℚ] V}
    (h : ∀ r (x : A r k) (y : A' i r), u (join x y) = v (join x y)) : u = v := by
  ext z
  induction z using GMat.induction with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b]
  | join => apply h

def oneSide {i k r j l} (n : ℤ) (x : A r k) (x' : A' i r) :
    (B ⊙ B') j l →ₗ[ℚ] (C ⊙ C') (i,j) (k,l) :=
  fold (fun s => join.compl₁₂ (p.pair x ∘ₗ (B s l).signs n) (q.pair x'))

theorem oneSide_join {i k r j l s} (n : ℤ) (x : A r k) (x' : A' i r)
    (y : B s l) (y' : B' j s) :
    oneSide p q n x x' (join y y') =
      join (p.pair x ((B s l).signs n y)) (q.pair x' y') := by
  rw [oneSide,fold_join]
  rfl

def bil {i k r j l} (n : ℤ) :
    A' i r →ₗ[ℚ] A r k →ₗ[ℚ] (B ⊙ B') j l →ₗ[ℚ] (C ⊙ C') (i,j) (k,l) :=
  LinearMap.mk₂ ℚ (fun x' x => oneSide p q n x x')
    (by intro _ _ _; apply ext_map; simp [oneSide_join])
    (by intro _ _ _; apply ext_map; simp [oneSide_join])
    (by intro _ _ _; apply ext_map; simp [oneSide_join])
    (by intro _ _ _; apply ext_map; simp [oneSide_join])

def prod : Pair (A ⊙ A') (B ⊙ B') (C ⊙ C') where
  pair {i _ _ _} :=
    fold (fun r =>
      (Gr.lift (fun n => bil p q n ∘ₗ ((A' i r).piece n).subtype)).flip)

theorem prod_pair {i k r j l s n m}
    {x' : A' i r} {y : B s l} (hx : Deg n x') (hy : Deg m y)
    (x : A r k) (y' : B' j s) :
    (prod p q).pair (join x x') (join y y') =
      sign (n*m) • join (p.pair x y) (q.pair x' y') := by
  dsimp only [prod]
  rw [fold_join,LinearMap.flip_apply,Gr.lift_apply _ hx]
  change oneSide p q n x x' (join y y') = _
  rw [oneSide_join,Gr.signs_apply _ hy,map_smul,map_smul]
  rfl

variable {A₂ A₂' : GMat I} {B₂ B₂' : GMat J} {C₂ C₂' : GMat (I × J)}

def Pres (p₂ : Pair A₂ B₂ C₂) (f : Maps A A₂) (g : Maps B B₂) (h : Maps C C₂) : Prop :=
  ∀ {i k j l} (x : A i k) (y : B j l),
    h _ _ (p.pair x y) = p₂.pair (f i k x) (g j l y)

def Graded (f : Maps A A₂) : Prop :=
  ∀ {i k n} {x : A i k}, Deg n x → Deg n (f i k x)

theorem prod_pres {p q} {p₂ : Pair A₂ B₂ C₂} {q₂ : Pair A₂' B₂' C₂'}
    {f : Maps A A₂} {g : Maps B B₂} {h : Maps C C₂}
    {f' : Maps A' A₂'} {g' : Maps B' B₂'} {h' : Maps C' C₂'}
    (hp : Pres p p₂ f g h) (hq : Pres q q₂ f' g' h')
    (hf : Graded f') (hg : Graded g) :
    Pres (prod p q) (prod p₂ q₂) (map2 f f') (map2 g g') (map2 h h') := by
  intro i k j l x y
  induction x using GMat.induction with
  | zero => simp
  | add _ _ a b => rw [map_add,LinearMap.add_apply,map_add,a,b,map_add,map_add,LinearMap.add_apply]
  | join _ _ _ _ _ _ hx =>
    induction y using GMat.induction with
    | zero => simp
    | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
    | join _ _ _ hy =>
      rw [prod_pair _ _ hx hy,map_smul,map2_join,map2_join,map2_join,
        prod_pair _ _ (hf hx) (hg hy),hp,hq]

@[elab_as_elim] theorem triple_ind {i l} {motive : ((A ⊙ A') ⊙ A₂) i l → Prop} (x)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (join : ∀ j k a (x : A k l), Deg a x → ∀ b (y : A' j k), Deg b y →
      ∀ c (z : A₂ i j), Deg c z → motive (join (join x y) z)) : motive x := by
  induction x using GMat.induction with
  | zero => exact zero
  | add => exact add _ _ ‹_› ‹_›
  | join _ _ x hx _ _ hz =>
    clear hx
    induction x using GMat.induction with
    | zero => rw [map_zero]; exact zero
    | add _ _ a b => rw [map_add]; exact add _ _ a b
    | join _ _ _ hx _ _ hy => exact join _ _ _ _ hx _ _ hy _ _ hz

theorem assoc_pres (r : Pair A₂ B₂ C₂) :
    Pres (prod (prod p q) r) (prod p (prod q r)) (assoc _ _ _) (assoc _ _ _) (assoc _ _ _) := by
  intro i k j l x y
  induction x using triple_ind with
  | zero => simp
  | add _ _ a b => rw [map_add,LinearMap.add_apply,map_add,a,b,map_add,map_add,LinearMap.add_apply]
  | join _ _ _ _ _ b _ hb c _ hc =>
    induction y using triple_ind with
    | zero => simp
    | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
    | join _ _ d _ hd e _ he =>
      rw [prod_pair _ _ hc (deg_join hd he),prod_pair _ _ hb hd,
          assoc_join,assoc_join,prod_pair _ _ (deg_join hb hc) hd,prod_pair _ _ hc he]
      simp only [map_smul,LinearMap.smul_apply,assoc_join,smul_smul]
      rw [← sign_add,← sign_add]
      congr 2
      ring

theorem ident_pres : Pres p p (ident _) (ident _) (ident _) := fun _ _ => rfl
theorem ident_graded : Graded (ident A) := fun h => h

end Pair

def CoassocOn {A : GMat I} (δ : Maps A (A ⊙ A)) {i k} (x : A i k) : Prop :=
  assoc _ _ _ i k (map2 δ (ident _) i k (δ i k x)) =
    map2 (ident _) δ i k (δ i k x)

namespace Pair

theorem coassoc_on_pair (p : Pair A B C)
    {d : Maps A (A ⊙ A)} {e : Maps B (B ⊙ B)} {f : Maps C (C ⊙ C)}
    (h : p.Pres (p.prod p) d e f) (gd : Graded d) (ge : Graded e)
    {i k j l} {x : A i k} {y : B j l} (hx : CoassocOn d x) (hy : CoassocOn e y) :
    CoassocOn f (p.pair x y) := by
  rw [CoassocOn, h, prod_pres h p.ident_pres ident_graded ge,
    prod_pres p.ident_pres h gd ident_graded,
    assoc_pres p p p, hx, hy]

end Pair
end GMat
end OAI.NumberTheory.Langlands.DG
