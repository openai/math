module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tech
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Terminal
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Soprano

/-!# Through a cabin

Decoder abstraction. Follow an action given on decoded columns.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open ENV Function
open scoped Tower LiftChain
open Lab (node port port_square duct)

variable {R I : Type} [Ring R]

structure Ears (I : Type) (X U : LiftChain R) where
  read : I → X ⟶l U
  bij (m) : Bijective (LinearMap.pi fun i => ((read i).f m).cycles 0)

namespace Ears
variable {X Y Z U V W : LiftChain R} (r : Ears I X U) (s : Ears I Y V)
  (t : Ears I Z W)

def hears (m) (x) := fun i => ((r.read i).f m).f x

def Follows (f : X ⟶l Y) (a : U ⟶l U) (b : V ⟶l V) : Prop :=
  ∀ m x y, r.hears m y = across (a.f m) (r.hears m x) →
    s.hears m ((f.f m).f y) = across (b.f m) (s.hears m ((f.f m).f x))

lemma Follows.comp {f : X ⟶l Y} {a b} {g : Y ⟶l Z} {c}
    (k : s.Follows t g b c) (h : r.Follows s f a b) :
    r.Follows t (g.comp f) a c :=
  fun m x y e => k m _ _ (h m x y e)

lemma hears_inj (m) (x y : (X.X m).cycles 0) (h : r.hears m x = r.hears m y) :
    x = y :=
  (r.bij m).injective <| funext fun i => Subtype.ext (congrFun h i)

section
variable [Fintype I] (p : ℕ) 

def ear : node p X ≃ₗ[R] (I → node p U) :=
  readL p (fun i => (r.read i).cycles 0) r.bij

lemma ear_apply (x i) : r.ear p x i = port p (r.read i) x :=
  readL_apply ..


lemma follows_down {f a b} (h : r.Follows s f a b)
    {x y} (e : r.ear p y = Lab.across (port p a) (r.ear p x)) :
    s.ear p (port p f y) = Lab.across (port p b) (s.ear p (port p f x)) := by
  let d := fun i => (r.read i).cycles 0
  let c := ((Tower.Hom.pi d).inverse r.bij).comp
    (Tower.Hom.pi fun i => (a.cycles 0).comp (d i))
  have hc (m z) : r.hears m (c.f m z).val = across (a.f m) (r.hears m z.val) := by
    funext i
    exact congrArg Subtype.val <| congrFun ((LinearEquiv.ofBijective _ (r.bij m)).apply_symm_apply
      (fun j => ((a.f m).cycles 0) ((d j).f m z))) i

  have ey : y = c.L p x := by
    apply (r.ear p).injective
    rw [e]
    funext i
    change port p a (r.ear p x i) = _
    rw [ear_apply,ear_apply]
    unfold port
    have sq : (a.cycles 0).comp (d i) = (d i).comp c := by
      ext m z
      exact Subtype.ext <| (congrFun (hc m z) i).symm
    rw [← LinearMap.comp_apply, ← Tower.Hom.comp_L, sq, Tower.Hom.comp_L]
    rfl
  subst y
  funext i
  change _ = port p b (s.ear p _ i)
  rw [ear_apply,ear_apply,← LinearMap.comp_apply, ← Lab.port_comp,
    ← LinearMap.comp_apply (port p (s.read i)), ← Lab.port_comp]
  have sq : (((s.read i).comp f).cycles 0).comp c =
      (b.cycles 0).comp (((s.read i).comp f).cycles 0) := by
    ext m z
    exact Subtype.ext <| congrFun (h m _ _ (hc m z)) i
  unfold port
  rw [← LinearMap.comp_apply, ← Tower.Hom.comp_L, sq, Tower.Hom.comp_L]
  rfl

def Plays (f : X ⟶l Y) (M : Matrix I I (U ⟶l V)) : Prop :=
  ∀ m x, s.hears m ((f.f m).f x) = DC.matVec (M.map (·.f m)) (r.hears m x)

end

private def portAdd (p : ℕ) : (U ⟶l V) →+ (node p U →ₗ[R] node p V) where
  toFun := port p
  map_add' a b := by
    unfold Lab.port
    rw [← Tower.Hom.add_L]
    congr 1
  map_zero' := by
    unfold Lab.port
    rw [← Tower.Hom.zero_L]
    congr 1

private lemma lc_ext_sum {ι : Type} (d : Finset ι) (f : ι → U ⟶l V)
    {m} (x : U.X m) :
    ((∑ i ∈ d, f i).f m).f x = ∑ i ∈ d, ((f i).f m).f x :=
  map_sum ({ toFun := fun a : U ⟶l V => (a.f m).f x,
             map_add' := fun _ _ => rfl, map_zero' := rfl } : _ →+ V.X m) f d

variable [Fintype I] (p : ℕ)


lemma plays_down {f M} (h : r.Plays s f M) (x) :
    s.ear p (port p f x) = duct p M (r.ear p x) := by
  funext i
  have q : (s.read i).comp f = ∑ j, (M i j).comp (r.read j) := by
    ext m z
    rw [lc_ext_sum]
    exact congrFun (h m z) i
  rw [Lab.duct_apply,ear_apply,← LinearMap.comp_apply, ←Lab.port_comp]
  change portAdd p _ x = _
  rw [q,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [ear_apply, ← LinearMap.comp_apply, ← Lab.port_comp]
  rfl


section
variable {A : Type} [CommRing A] (w : Ears I Y U) (v : Ears I Z U)
  (φ : A →+* (U ⟶l U))

def Glide (f : X ⟶l Y) (M : Matrix I I A) : Prop :=
  r.Plays w f (M.map φ)

lemma glide_down {f M} (h : r.Glide w φ f M) (x) :
    w.ear p (port p f x) = Lab.via ((Lab.pole p U).comp φ) M (r.ear p x) :=
  plays_down r w p h x

lemma glide_iff {f M} :
    r.Glide w φ f M ↔ ∀ m x, w.hears m ((f.f m).f x) =
      glide ((U.fRing m).comp φ) M (r.hears m x) :=
  Iff.rfl

lemma glide_comp {f M g N} (k : w.Glide v φ g N) (h : r.Glide w φ f M) :
    r.Glide v φ (g.comp f) (N * M) := by
  rw [glide_iff] at *
  intro m x
  rw [glide_mul, ← h]
  exact k _ _

lemma glide_follows {f M} (h : r.Glide w φ f M) (a)
    (e : ∀ u, Commute (φ u) a) :
    r.Follows w f a a := by
  intro m x y eq
  rw [glide_iff] at h
  rw [h,h,eq]
  apply glide_across
  exact fun u => ((e u).map (U.fRing m)).eq


lemma hears_glide (m) (z : (Y.X m).cycles 0) (N : Matrix I I A) :
    ∃ x : (X.X m).cycles 0,
      r.hears m x = glide ((U.fRing m).comp φ) N (w.hears m z) := by
  obtain ⟨x,hx⟩ := (r.bij m).surjective
    (fun i => ∑ j : I, ((φ (N i j)).f m).cycles 0 (((w.read j).f m).cycles 0 z))
  refine ⟨x,funext fun i => ?_⟩
  have q := congrArg (Submodule.subtype _) (congrFun hx i)
  rw [map_sum] at q
  exact q

lemma glide_lift [DecidableEq I] {f M} (h : r.Glide w φ f M)
    {N q} (rev : M * N = q • 1)
    (m) (z z' : (Y.X m).cycles 0)
    (hz : w.hears m z' = across ((φ q).f m) (w.hears m z)) :
    z' ∈ LinearMap.range ((f.f m).cycles 0) := by
  obtain ⟨x,hx⟩ := hears_glide r w φ m z N
  refine ⟨x,w.hears_inj m _ _ ?_⟩
  rw [hz]
  change w.hears m ((f.f m).f x) = _
  rw [glide_iff] at h
  rw [h,hx,←glide_mul,rev,glide_smul,glide_one]
  rfl
end

end Ears


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
