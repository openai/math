module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.LiftShell
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Tangent
/-!
# Obtaining preliminary comparisons by universality

We construct the lifting problem of mapping UVE points into the target shell
in a way compatible modulo vectors with the given arrow.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

namespace Lifting

variable (X : Lifting p) {Y : Base p} (H : Shell Y)
  {s : X.R →+* T} {t : Y.R →+* T}
  {s' : X.R →+* S} {t' : Y.R →+* S}

def special (z : (p : T) = 0) (f : Arrow X.base Y s t) :
    X.U.E.atPt s →+ H.H t :=
  (H.sp z (Y.factors t z)).comp
    (X.U.mapOver Y.U (f.eval (.id T) z (a := s) rfl (Y.factors t z))).here

lemma special_eq (z : (p : T) = 0) (f : Arrow X.base Y s t)
    {b : Y.K →+* T} (d : t = b.comp Y.π) (x : X.U.E.atPt s) :
    X.special H z f x = H.sp z d
      ((X.U.mapOver Y.U (f.eval (.id T) z (a := s) rfl d)).here x) := by
  obtain rfl := Y.uniq (d.symm.trans (Y.factors t z))
  rfl

lemma special_i (z : (p : T) = 0) (f : Arrow X.base Y s t) :
    ∃ l : (Fin X.U.n → T) →ₗ[T] Y.M T, ∀ v,
      X.special H z f (X.U.i _ v) = H.vec (.of_char z) t (l v) := by
  obtain ⟨b,d⟩ := Y.lifts t z
  refine ⟨rightV.comp (X.U.onVecOver Y.U (f.eval (.id T) z (a := s) rfl d) (.id T)),
    fun v => ?_⟩
  rw [X.special_eq H z f d,UVE.mapOver_here_i,Shell.sp_i]
  rfl

lemma map_special (z : (p : T) = 0) (f : Arrow X.base Y s t)
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (x : X.U.E.atPt s) :
    H.map (.of_char z) (.of_char (zero_map z φ)) φ ht (X.special H z f x) =
      X.special H (zero_map z φ) (f.bc φ hs ht) (X.U.E.mapPt φ hs x) := by
  subst s' t'
  obtain ⟨b,d⟩ := Y.lifts t z
  have d' : φ.comp t = (φ.comp b).comp Y.π := by rw [RingHom.comp_assoc,d]
  rw [X.special_eq H z f d,X.special_eq H _ _ d',H.map_sp z d d' φ rfl rfl,
    Arrow.eval_bc_id,f.nat (.id T) z (a := s) rfl d φ _ (a' := φ.comp s) rfl d' φ rfl,
    UVE.mapOver_bc,HomOver.mapPt_here _ φ rfl rfl]

/-- Lie over a given point modulo vectors, tested after maps to
characteristic p. Use a lift to the source UVE for convenience. -/
def Ok (g : WTest p T) (f : Arrow X.base Y s t) (a : X.A.atPt s) (y : H.H t) : Prop :=
  ∃ x : X.U.E.atPt s, X.U.p.pt _ x = a ∧
  ∀ ⦃S : Type⦄ [CommRing S] ⦃s' : X.R →+* S⦄ ⦃t' : Y.R →+* S⦄
    (φ : T →+* S) (z : (p : S) = 0) (hs : φ.comp s = s') (ht : φ.comp t = t'),
    ∃ v, H.map g (.of_char z) φ ht y =
      X.special H z (f.bc φ hs ht) (X.U.E.mapPt φ hs x) + H.vec (.of_char z) t' v

lemma ok_sub {g : WTest p T} {f : Arrow X.base Y s t} {a b : X.A.atPt s}
    {y w : H.H t} (ha : X.Ok H g f a y) (hb : X.Ok H g f b w) :
    X.Ok H g f (a-b) (y-w) := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨x',rfl,hx'⟩ := hb
  refine ⟨x-x',map_sub ..,?_⟩
  intro S _ s' t' φ z hs ht
  obtain ⟨v,hv⟩ := hx φ z hs ht
  obtain ⟨v',hv'⟩ := hx' φ z hs ht
  exact ⟨v-v',by rw [map_sub,hv,hv',map_sub,map_sub,map_sub]; abel⟩

lemma ok_dom (g : WTest p T) (f : Arrow X.base Y s t) (a : X.A.atPt s) :
    ∃ y, X.Ok H g f a y := by
  obtain ⟨x,rfl⟩ := X.U.surj _ a
  obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
  obtain ⟨y,hy⟩ := H.red_surj g r (s := t) rfl
    (X.special H r.kill (f.bc ρ rfl rfl) (X.U.E.mapPt ρ rfl x))
  refine ⟨y,x,rfl,?_⟩
  intro D _ s' t' φ z hs ht
  obtain ⟨ψ,rfl⟩ : ∃ ψ, RingHom.comp ψ ρ = φ := ⟨_,r.lift_comp φ z⟩
  have hs' : ψ.comp (ρ.comp s) = s' := hs
  have ht' : ψ.comp (ρ.comp t) = t' := ht
  have e := congrArg (H.map r.test (.of_char z) ψ ht') hy
  rw [Shell.map_map,X.map_special H r.kill _ ψ hs' ht',Arrow.bc_bc,mapPt_mapPt] at e
  exact ⟨0,by rw [map_zero,add_zero,e]⟩

lemma ok_ker (g : WTest p T) (f : Arrow X.base Y s t) (y : H.H t) :
    X.Ok H g f 0 y ↔ ∃ v, H.vec g t v = y := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨u,rfl⟩ := (X.U.exact _ x).mp hx
    obtain ⟨S,_,ρ,r⟩ := exists_reduction p T
    obtain ⟨v,hv⟩ := h ρ r.kill rfl rfl
    obtain ⟨l,hl⟩ := X.special_i H r.kill (f.bc ρ rfl rfl)
    rw [UVBase.mapPt_i,hl,← map_add] at hv
    obtain ⟨w,rfl⟩ := H.red_vec g r _ hv
    exact ⟨w,rfl⟩
  · rintro ⟨v,rfl⟩
    refine ⟨0,map_zero _,?_⟩
    intro S _ s' t' φ z hs ht
    exact ⟨φ ∘ v,by rw [Shell.map_vec,map_zero,map_zero,zero_add]⟩

lemma ok_special (z : (p : T) = 0) (f : Arrow X.base Y s t) (x : X.U.E.atPt s) :
    X.Ok H (.of_char z) f (X.U.p.pt _ x) (X.special H z f x) := by
  refine ⟨x,rfl,?_⟩
  intro S _ s' t' φ z' hs ht
  exact ⟨0,by rw [map_zero,add_zero,X.map_special H z f φ hs ht]⟩

lemma map_ok (g : WTest p T) (h : WTest p S) (f : Arrow X.base Y s t)
    (φ : T →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t')
    {a : X.A.atPt s} {y : H.H t} (ha : X.Ok H g f a y) :
    X.Ok H h (f.bc φ hs ht) (X.A.mapPt φ hs a) (H.map g h φ ht y) := by
  obtain ⟨x,rfl,hx⟩ := ha
  refine ⟨X.U.E.mapPt φ hs x,Hom.pt_mapPt ..,?_⟩
  intro D _ s'' t'' ψ z ks kt
  rw [Shell.map_map,Arrow.bc_bc,mapPt_mapPt]
  exact hx (ψ.comp φ) z _ _

open UVBase

def problem (f : Arrow X.base Y s t) : Problem X.A (WTest p) s Y.Idx where
  Y _ i := H.H (i.comp t)
  ok g i := X.Ok H g (f.bc i rfl rfl)
  sub := X.ok_sub H
  dom g _ := X.ok_dom H g _
  vec g i := H.vec g (i.comp t)
  inj g _ := H.vec_inj g _
  ker g i := X.ok_ker H g (f.bc i rfl rfl)
  map g h φ e := H.map g h φ (over t e)
  map_vec g h φ e := H.map_vec g h φ (over t e)
  map_ok := by
    intro _ _ _ _ i j g h φ e
    subst j
    exact X.map_ok H g h (f.bc i rfl rfl) φ rfl rfl
  map_map g h k φ e ψ d := H.map_map g h k φ (over t e) ψ (over t d)

end Lifting
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
