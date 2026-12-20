module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.HLog
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Weight
import OAI.NumberTheory.Transcendence.MixedTate.AV.JetCode

/-!
# The gauge order

`Model.HasOrder` computes a gauge order at an integral point using
a basis for the tangent module and a fixed Lie basis over the function field.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open Module

variable {B : Base} {A : AGp (Sp B.K)} {X : SFT B.X}
variable {v : B.V} {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
variable {s : B.X.pt R} {t : B.X.pt T}

namespace Model

def lieBasis (A : AGp (Sp B.K)) (u : Horiz s) :
    Basis (Fin A.dim) R (A.Lie u.center) :=
  AGp.extendBasis _ (Module.finBasis B.K A.ratLie)

lemma lieMap_lieBasis (A : AGp (Sp B.K)) (u : Horiz s)
    (φ : R →+* T) (h : s.map φ = t) (u' : Horiz t) :
    A.lieMap _ (u.center_map φ h u') ∘ lieBasis A u = lieBasis A u' := by
  funext i
  exact AGp.lieMap_coBasis φ (u.center_map φ h u') i

def gauge (m : Model A X) (x : X.pt s)
    {b : Basis (Fin A.dim) R (Tan x)} (hb : Frame b) : HU s where
  val φ h u := (lieBasis A u).det (m.hlog x φ h u ∘ b)
  unit φ h u := by
    obtain ⟨c,e⟩ := hb φ (mv_val φ h x).symm
    rw [show _ ∘ b = ⇑(c.map (m.logIso u _)) from ?_]
    · exact Basis.isUnit_det ..
    ext1
    rw [Function.comp_apply, Basis.map_apply, ← e]
    rfl
  natural := by
    intro _ _ _ _ φ h u _ _ _ _ ψ k u'
    rw [show m.hlog x (ψ.comp φ) _ u' ∘ b =
      A.lieMap _ (u.center_map ψ k u') ∘ (m.hlog x φ h u ∘ b) from
        funext (fun i => (m.lieMap_hlog x φ h u _ ψ k u').symm),
      det_semi (lieBasis A u), lieMap_lieBasis A u ψ k u', Basis.det_self, one_mul]

/-- Gauge order at x. -/
def HasOrder (m : Model A X) (hs : Over v s) (x : X.pt s) (k : ℤ) : Prop :=
  ∃ (b : Basis (Fin A.dim) R (Tan x)) (hb : Frame b), HU.Weight hs (m.gauge x hb) k

lemma exists_order [IsDomain R] [UniqueFactorizationMonoid R]
    (m : Model A X) (hs : Over v s) (p : Prime hs.par)
    (x : X.pt s) (sm : X.π.SmoothAt (loc x)) :
    ∃ k, m.HasOrder hs x k := by
  obtain ⟨n,b,hb⟩ := exists_frame (x := x.val) sm
  have : n = A.dim := by
    have u := (hs.dense (mem_nonZeroDivisors_of_ne_zero p.ne_zero)).frac
    obtain ⟨c,-⟩ := hb _ (mv_val (fr R) rfl x).symm
    have b' := c.map (m.logIso u _)
    simpa using ((Module.finrank_eq_card_basis b').symm.trans
      (Module.finrank_eq_card_basis (lieBasis A u)))
  subst n
  obtain ⟨k,w⟩ := HU.exists_weight hs p (m.gauge x hb)
  exact ⟨k,b,hb,w⟩

namespace HasOrder

variable {m : Model A X} {hs : Over v s} {x y : X.pt s} {k l : ℤ}

lemma map (hx : m.HasOrder hs x k) (φ : R →+* T) (h : s.map φ = t) {z : X.pt t}
    (e : mv φ h x = z) (ht : Over v t) : m.HasOrder ht z k := by
  subst z
  obtain ⟨b,hb,w⟩ := hx
  obtain ⟨c,hc,g⟩ := hb.map φ (mv_val φ h x).symm
  refine ⟨c,hc,w.map φ h ht ?_⟩
  intro _ _ _ _ ψ p u
  dsimp only [gauge]
  apply congrArg
  ext1 i
  simpa only [Function.comp_apply, ← g] using
    (m.hlog_map x _ φ h rfl ψ p u (b i)).symm

variable [IsDomain R]

lemma compare (d : HDense s) (hx : m.HasOrder hs x k) (hy : m.HasOrder hs y l)
    (L : Tan x →ₗ[R] Tan y)
    (e : ∀ {T : Type} [CommRing T] [IsLocalRing T] {t : B.X.pt T}
      (φ : R →+* T) (h : s.map φ = t) (u : Horiz t) (w : Tan x),
      m.hlog x φ h u w = m.hlog y φ h u (L w)) :
    l ≤ k ∧ (k ≤ l → Function.Bijective L) := by
  obtain ⟨b,hb,r⟩ := hx
  obtain ⟨c,hc,q⟩ := hy
  obtain ⟨a,j⟩ := HU.Weight.compare d r q (c.det (L ∘ b)) (by
    intro _ _ _ _ φ h u
    dsimp only [gauge]
    rw [← det_semi]
    exact congrArg _ (funext fun _ => e φ h u _))
  refine ⟨a,fun h => ?_⟩
  have u : IsUnit (LinearMap.toMatrix b c L).det := by
    convert j h using 2
    rw [Basis.det_apply]
    congr 1
    ext
    rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
    rfl
  exact (LinearEquiv.ofIsUnitDet u).bijective

lemma unique (d : HDense s) (hx : m.HasOrder hs x k) (hy : m.HasOrder hs x l) :
    k = l :=
  le_antisymm (compare d hy hx LinearMap.id (fun _ _ _ _ => rfl)).1
    (compare d hx hy LinearMap.id (fun _ _ _ _ => rfl)).1

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron.Model.HasOrder
