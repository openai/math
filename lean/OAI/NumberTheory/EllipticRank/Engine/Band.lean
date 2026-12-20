module
public import OAI.NumberTheory.EllipticRank.Engine.Detection

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

/-- A zone. -/
structure Band (H : Motor b K) (A : K.Wire) where
  pts : ∀ o, AddSubgroup (H.Point o A)
  dim : G.R
  ex : ∃ E : H.Ticket A, pts = H.pts E ∧ dim = H.dim E

def band (H : Motor b K) {A : K.Wire} (E : H.Ticket A) : H.Band A :=
  ⟨H.pts E,H.dim E,E,rfl,rfl⟩

@[simp] theorem band_pts (E : H.Ticket A) : (H.band E).pts = H.pts E := rfl
@[simp] theorem band_dim (E : H.Ticket A) : (H.band E).dim = H.dim E := rfl

namespace Band

theorem rep (U : H.Band A) : ∃ E : H.Ticket A, U = H.band E := by
  obtain ⟨_,_,E,rfl,rfl⟩ := U; exact ⟨E,rfl⟩

variable (U V : H.Band A)

theorem detect (o : Obs G) (h : U.pts ⊤ ≤ V.pts ⊤) :
    U.dim ≤ V.dim ∧ U.pts o ≤ V.pts o ∧
      (V.pts o ≤ U.pts o ↔ o.Vanish (V.dim - U.dim)) := by
  obtain ⟨E,rfl⟩ := U.rep; obtain ⟨F,rfl⟩ := V.rep
  exact H.detect E F o h

/-- Determined by points at top precision. -/
theorem ext (h : U.pts ⊤ = V.pts ⊤) : U = V := by
  have e : U.pts = V.pts :=
    funext fun o => le_antisymm (U.detect V o h.le).2.1 (V.detect U o h.ge).2.1
  have d : U.dim = V.dim := le_antisymm (U.detect V ⊤ h.le).1 (V.detect U ⊤ h.ge).1
  cases U; cases V; congr

instance : Law (H.Band A) Card.space.witness :=
  Law.present (fun E U => U = H.band E)

@[legal] theorem legal_band : Legal (@band _ _ _ _ H) := by
  legal_intro I A hA E h
  exact (plot_present (fun i E U => U = H.band E) _).mpr ⟨E,h,fun _ => rfl⟩

instance : AllLegal (H.Band A) where
  legal_all U := by obtain ⟨E,rfl⟩ := U.rep; legal

theorem present {I : NSA.Obj} [Testable I] {W : I → K.Wire} {U : ∀ i, H.Band (W i)}
    (h : Legal U) :
    ∃ E : ∀ i, H.Ticket (W i), Legal E ∧ U = fun i => H.band (E i) := by
  obtain ⟨E,h,k⟩ := (legal_family_present_iff (fun _ E U => U = H.band E) _).mp h
  exact ⟨E,h,funext k⟩

@[legal] theorem legal_dim : Legal (@dim _ _ _ _ H) := by
  legal_intro I A hA U hU
  obtain ⟨E,h,rfl⟩ := present hU.asLegal
  simp only [band_dim]
  legal

def bottom (H : Motor b K) (A : K.Wire) : H.Band A :=
  H.band ⟨⊥,0,b.ok_bot,b.good_zero⟩

@[legal] theorem legal_bottom : Legal (bottom H) := by unfold bottom; legal

theorem pts_bottom (H : Motor b K) (A : K.Wire) (o) : (bottom H A).pts o = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨x,_,_,rfl⟩
  change H.snap o (x ⋆ₑ 0) ∈ (⊥ : AddSubgroup (H.Point o A))
  simp

open Classical in
/-- Name the zone by its finest-precision elements. -/
def byTop (P : H.Point ⊤ A → Prop) : H.Band A :=
  if h : ∃ U : H.Band A, ∀ a, a ∈ U.pts ⊤ ↔ P a then h.choose else bottom H A

theorem byTop_eq {P : H.Point ⊤ A → Prop} {U : H.Band A}
    (h : ∀ a, a ∈ U.pts ⊤ ↔ P a) : byTop P = U := by
  have k : ∃ U : H.Band A, ∀ a, a ∈ U.pts ⊤ ↔ P a := ⟨U,h⟩
  rw [byTop,dite_eq_left k]
  apply ext; ext; rw [k.choose_spec,h]

end Band
