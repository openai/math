module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Frames
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Net

/-! Transfer of periodic equations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Lab Function Tower
open scoped LiftChain

structure Line (R : Type) [Ring R] (p : ℕ) where
  X : Tower R
  V : Ob R
  e : X.L p ≃ₗ[R] V

namespace Line

variable {R : Type} [Ring R] {p : ℕ}

def raw (p) (X : Tower R) : Line R p :=
  ⟨X,X.L p,LinearEquiv.refl R _⟩

def cap (p) (X : LiftChain R) : Line R p :=
  raw p (X.cycles 0)

variable {A B C : Line R p}

def Reaches (A B : Line R p)
    (F : ∀ m, A.X.X m → B.X.X m)
    (f : A.V →ₗ[R] B.V) : Prop :=
  ∃ g : A.X ⟶t B.X, (∀ m x, F m x = g.f m x) ∧ Frames A.e B.e (g.L p) f

lemma hom (p) {X Y : Tower R} (g : X ⟶t Y) :
    (raw p X).Reaches (raw p Y) (fun m => g.f m) (g.L p) :=
  ⟨g,fun _ _ => rfl,fun _ => rfl⟩

lemma linear (p) {X Y : LiftChain R} (f : X ⟶l Y) :
    (cap p X).Reaches (cap p Y)
      (fun m => (f.f m).cycles 0) (port p f) :=
  hom p (f.cycles 0)

lemma zero : A.Reaches B (fun _ _ => 0) 0 := by
  refine ⟨0,fun _ _ => rfl,fun x => ?_⟩
  rw [Hom.zero_L,LinearMap.zero_apply,map_zero]
  rfl


lemma Reaches.comp {F G f g} (k : B.Reaches C G g) (h : A.Reaches B F f) :
    A.Reaches C (fun m x => G m (F m x)) (g ∘ₗ f) := by
  obtain ⟨i,e,v⟩ := h
  obtain ⟨j,d,w⟩ := k
  refine ⟨j.comp i,fun m x => ?_,?_⟩
  · simp only [e,d]
    rfl
  rw [Hom.comp_L]
  exact w.comp v

lemma Reaches.add {F G f g} (h : A.Reaches B F f) (k : A.Reaches B G g) :
    A.Reaches B (fun m x => F m x + G m x) (f + g) := by
  obtain ⟨i,e,v⟩ := h
  obtain ⟨j,d,w⟩ := k
  refine ⟨i+j,fun m x => ?_,fun x => ?_⟩
  · simp only [e,d]
    rfl
  rw [Hom.add_L, LinearMap.add_apply, map_add,v x,w x]
  rfl

lemma sum {ι : Type} (s : Finset ι) {F : ι → _} {f : ι → _}
    (h : ∀ i, A.Reaches B (F i) (f i)) :
    A.Reaches B (fun m x => ∑ i ∈ s, F i m x) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def grid (p : ℕ) (ι : Type) [Fintype ι] (X : LiftChain R) : Line R p :=
  ⟨Tower.pi fun _ => X.cycles 0,Ob.pi fun _ : ι => node p X,piL _ p⟩

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {X Y : LiftChain R}

lemma proj (p) (X : LiftChain R) (i : ι) :
    (grid p ι X).Reaches (cap p X) (fun _ x => x i) (LinearMap.proj i) :=
  ⟨Tower.proj _ i, fun _ _ => rfl,fun x => (congrFun (piL_apply (fun _ => X.cycles 0) x) i).symm⟩

lemma pi {F : ι → ∀ m, A.X.X m → (X.X m).cycles 0}
    {f : ι → (A.V →ₗ[R] node p X)} (h : ∀ i, A.Reaches (cap p X) (F i) (f i)) :
    A.Reaches (grid p ι X) (fun m x i => F i m x) (LinearMap.pi f) := by
  choose g e k using h
  refine ⟨Hom.pi g,fun m x => funext fun i => e i m x,fun x => funext fun i => ?_⟩
  change piL _ _ _ i = _
  erw [piL_apply]
  change ((Tower.proj _ i).L p) (((Hom.pi g).L p) x) = _
  rw [← LinearMap.comp_apply, ← Hom.comp_L]
  have q : (Tower.proj _ i).comp (Hom.pi g) = g i := by ext; rfl
  rw [q]
  exact k i x

lemma map (p) (ι : Type) [Fintype ι] (f : X ⟶l Y) :
    (grid p ι X).Reaches (grid p ι Y) (fun m x i => (f.f m).cycles 0 (x i))
      (across (port p f)) :=
  pi fun i => (linear p f).comp (proj p X i)


def stripAt (M : Matrix ι κ (X ⟶l Y)) (m)
    (x : κ → (X.X m).cycles 0) (i) :=
  ∑ j, ((M i j).f m).cycles 0 (x j)

omit [Fintype ι] in
lemma stripVal (M : Matrix ι κ (X ⟶l Y)) (m x i) :
    (stripAt M m x i).val =
      DC.matVec (M.map (·.f m)) (fun j => (x j).val) i := by
  change ((Y.X m).cycles 0).subtype (∑ j, ((M i j).f m).cycles 0 (x j)) = _
  rw [map_sum]
  rfl


lemma strip (p) (M : Matrix ι κ (X ⟶l Y)) :
    (grid p κ X).Reaches (grid p ι Y) (stripAt M) (duct p M) := by
  have hm : duct p M = LinearMap.pi fun i =>
      ∑ j, port p (M i j) ∘ₗ LinearMap.proj j := by
    ext x i
    rw [duct_apply, LinearMap.pi_apply, LinearMap.sum_apply]
    rfl
  rw [hm]
  exact pi fun i => sum _ fun j => (linear p (M i j)).comp (proj p X j)


end

section
variable {T X Y U V Z W P : Line R p}

def Show {T X Y U V Z W P : Type} [AddCommGroup Z] [AddCommGroup P]
    (nx : T → U) (ny : T → V) (px : X → U) (py : Y → V)
    (rx : X → Z) (ry : Y → Z)
    (paid : W → Z) (out : W → P) (ax : X → P) (ay : Y → P)
    (flash : T → P) : Prop :=
  ∀ t x y w, px x = nx t → py y = ny t →
    paid w = ry y - rx x → out w = ay y - ax x + flash t

theorem show_pass
    {nx₀ nx} (hnx : T.Reaches U nx₀ nx)
    {ny₀ ny} (hny : T.Reaches V ny₀ ny)
    {px₀ px} (hpx : X.Reaches U px₀ px)
    {py₀ py} (hpy : Y.Reaches V py₀ py)
    {rx₀ rx} (hrx : X.Reaches Z rx₀ rx)
    {ry₀ ry} (hry : Y.Reaches Z ry₀ ry)
    {paid₀ paid} (hpaid : W.Reaches Z paid₀ paid)
    {out₀ out} (hout : W.Reaches P out₀ out)
    {ax₀ ax} (hax : X.Reaches P ax₀ ax)
    {ay₀ ay} (hay : Y.Reaches P ay₀ ay)
    {flash₀ flash} (hflash : T.Reaches P flash₀ flash)
    (ok : ∀ m, Show (nx₀ m) (ny₀ m) (px₀ m) (py₀ m) (rx₀ m) (ry₀ m)
      (paid₀ m) (out₀ m) (ax₀ m) (ay₀ m) (flash₀ m)) :
    Show nx ny px py rx ry paid out ax ay flash := by
  obtain ⟨nx',nx₁,nx₂⟩ := hnx
  obtain ⟨ny',ny₁,ny₂⟩ := hny
  obtain ⟨px',px₁,px₂⟩ := hpx
  obtain ⟨py',py₁,py₂⟩ := hpy
  obtain ⟨rx',rx₁,rx₂⟩ := hrx
  obtain ⟨ry',ry₁,ry₂⟩ := hry
  obtain ⟨paid',paid₁,paid₂⟩ := hpaid
  obtain ⟨out',out₁,out₂⟩ := hout
  obtain ⟨ax',ax₁,ax₂⟩ := hax
  obtain ⟨ay',ay₁,ay₂⟩ := hay
  obtain ⟨flash',flash₁,flash₂⟩ := hflash
  have r := period_pass nx' ny' px' py' rx' ry' paid' out' ax' ay' flash' (by
    intro m t x y w
    rw [← px₁,← nx₁,← py₁,← ny₁,← paid₁,← ry₁,← rx₁,← out₁,← ay₁,← ax₁,← flash₁]
    exact ok m t x y w) p
  intro t x y w
  obtain ⟨t',rfl⟩ := T.e.surjective t
  obtain ⟨x',rfl⟩ := X.e.surjective x
  obtain ⟨y',rfl⟩ := Y.e.surjective y
  obtain ⟨w',rfl⟩ := W.e.surjective w

  rw [← px₂ x',← py₂ y',← nx₂ t',← ny₂ t',← paid₂ w',← out₂ w',
      ← ry₂ y',← rx₂ x',← ay₂ y',← ax₂ x',← flash₂ t',
      ←map_sub,←map_sub,←map_add,
      U.e.injective.eq_iff,V.e.injective.eq_iff,Z.e.injective.eq_iff,P.e.injective.eq_iff]
  exact r _ _ _ _

end
end Line

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
