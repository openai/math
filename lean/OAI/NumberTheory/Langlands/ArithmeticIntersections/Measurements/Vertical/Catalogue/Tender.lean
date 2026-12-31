module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue.Install
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Counter

/-!
# Cash shops from literal page classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue

open Oscillator Literal OC Exposure

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Page

variable (P : Page s p N L) (x : Book N) {X : Type} [Finite X] (v : L → X)

def inscribe := {P with recs := (.symbol x v) :: P.recs}

theorem Good.inscribe (h : P.Good) : (P.inscribe x v).Good :=
  ⟨h.valid.mono (fun k r hr => k r (List.mem_cons_of_mem _ hr)), h.legit⟩

/-- In particular Counter.after on literal pages is again a literal price. -/
theorem kit_inscribe (f : Frame s) :
    (P.inscribe x v).kit f = (P.kit f).add (slate x v) := by
  simp [inscribe, kit, Kit.add, allStock_cons, Icon.stock, Set.union_right_comm]

end Page

variable {c : LocalScene p N} {X : Type}

/-- A counter class is closed under literal extension if each counter
has some literal presentation at which any fresh page can be appended
without leaving the class. -/
def OpenShelf (R : Counter c X → Prop) : Prop :=
  ∀ s, s.Legal → R s →
    ∃ P : Page c.s p N s.L, P.Good ∧ P.kit c.frame = s.H ∧
      ∀ Q : Page c.s p N s.L,
        Q.Good → P.Fresh Q → R {s with H := (P.append Q).kit c.frame}

theorem OpenShelf.shop [Process] [Helpers] [Finite X]
    {R : Counter c X → Prop} (h : OpenShelf R) : Shop c (outlet R) := by
  apply outlet_shop
  intro s K e hs hr hk hp hf
  obtain ⟨P, _, eP, ha⟩ := h s hs hr
  obtain ⟨Q, hQ, rfl⟩ := printed_page hp hk
  let Q' := (Q.rename e).pull s.key
  have eQ : Q'.kit c.frame = s.pile (Q.kit c.frame) e := by
    rw [Page.kit_pull, Page.kit_rename]
  have f : P.Fresh Q' := by
    change Disjoint (P.kit c.frame).osc.dom (Q'.kit c.frame).osc.dom
    rwa [eP, eQ]
  specialize ha Q' ((hQ.rename e).pull _) f
  rw [Page.kit_append, eQ, eP] at ha
  exact ha

/-- Example: sleeve contexts with no extra passive probe. -/
theorem openShelf_sleeve : OpenShelf (fun s : Counter c X =>
    s.bg = 1 ∧ ∃ P : Page c.s p N s.L, P.Good ∧ P.kit c.frame = s.H ∧ Sleeve P.osc s.T) := by
  rintro s _ ⟨b,P,hP,eP,hT⟩
  refine ⟨P,hP,eP,fun Q hQ hf => ?_⟩
  have g := hf.good hP hQ
  exact ⟨b,_,g,rfl,hT.extend Osc.sub_union_left hP.valid.toValid g.valid.toValid⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Catalogue
