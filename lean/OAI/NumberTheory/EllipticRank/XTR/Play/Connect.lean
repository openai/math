module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Accent

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
variable {Ω' : NSA.Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω']
variable {W : B.Obj} {pos' : 0 < W.dim}

@[internal] def active : Patch Bank Pairing :=
  ★[l := live](⟨fun i => (l,i),fun _ _ h => (Prod.mk.inj h).2⟩)

def engage (p : HPerm Bank) : HPerm Pairing := raise active p

theorem engage_live (p i) : engage p (ipair live i) = ipair live (p i) := by
  have k (j) : ipair live j = active j := by standardize; rfl
  rw [k,k,engage,raise_hit]

theorem engage_spare (p i) : engage p (ipair spare i) = ipair spare i :=
  raise_miss p (by standardize; simp)

namespace Deck
variable {d : Deck (room Ω pos)} {e : Deck (room Ω' pos')}

/-- Preserve matches along sample permutation between base waves. -/
def Shadow (d : Deck (room Ω pos)) (e : Deck (room Ω' pos'))
    (a : HPerm Ω) (b : HPerm Ω') :=
  ∀ r r' s, (d.base r s).pull a ≈ᵣ[peak G] d.base r' s →
    (e.base r s).pull b ≈ᵣ[peak H] e.base r' s

theorem Mirror.shadow {a b} (h : d.Mirror e a b) : d.Shadow e a b :=
  fun _ _ _ => h _ _

theorem Shadow.spot {a b} (h : d.Shadow e a b) {u v}
    (x : d.Spot a u v) : e.Spot b u v :=
  fun s => h _ _ _ (x s)

theorem Even.send (ev : d.Even) (sh : ∀ a, ∃ b, d.Shadow e a b) : e.Even := by
  intro p
  obtain ⟨a,x⟩ := ev p
  obtain ⟨b,h⟩ := sh a
  exact ⟨b,fun u => h.spot (x u)⟩

/-- Only require preservation when spare singletons match (both signs):
enough to retain active exchangeability. -/
theorem Even.release (ev : d.Even) (sh : ∀ a, d.Rest a → ∃ b, d.Shadow e a b) :
    e.Free := by
  intro p
  obtain ⟨a,x⟩ := ev (engage p)
  have r : d.Rest a := by intro i; simpa [engage_spare] using x (ipair spare i)
  obtain ⟨b,h⟩ := sh a r
  refine ⟨b,fun i => h.spot ?_⟩
  simpa [engage_live] using x (ipair live i)

theorem Accent.send {I : NSA.Obj.{0}} [HFinite I] {m : Menu I} {k} {a b}
    (ac : d.Accent k m a)
    (sh : ∀ p, d.Rest (a p) → d.Shadow e (a p) (b p)) :
    e.Accent k m b where
  rotate p i := (sh _ (ac.rotate_rest p)).spot (ac.rotate p i)
  plus p h s k := sh _ (ac.menu_rest p h) _ _ _ (ac.plus p h s k)
  minus p h s k := sh _ (ac.menu_rest p h) _ _ _ (ac.minus p h s k)
  rotate_rest p i := (sh _ (ac.rotate_rest p)).spot (ac.rotate_rest p i)
  menu_rest p h i := (sh _ (ac.menu_rest p h)).spot (ac.menu_rest p h i)

/-- Spare second-moment proxy preserved as well (so can slice). -/
theorem Rest.raw {a} (r : d.Rest a) (p : d.Plays) :
    (d.raw plus).pull a ≈ᵣ[peak G] d.raw plus :=
  p.hold _ _ _ le_rfl (fun i _ => r i)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
