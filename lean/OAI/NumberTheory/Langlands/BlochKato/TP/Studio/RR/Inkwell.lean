module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Bathpen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Leaf

/-!
# Fully faithful restriction from Signed to bare arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable [Fine K] [HaveEdgeGeometry] {R : Rates K}
  {E : Point} {P : Packets K} {S T : Signed P E}
  (fp : P.Feasible R) (h : S.OK (coin R)) (k : T.OK (coin R)) {f : S.A → T.A}

private abbrev row (S : Signed P E) (s : Thread K) := fun B => S.W (B,s)

include fp h k

private theorem row_uncap (s u) (m : Plain P s) (n : Plain P u) (le : s ≤ u) :
    Uncap (row S s) (row S u) (row T s) (row T u) := by
  let := h.clear
  let := k.clear
  obtain ⟨w,p⟩ := print_exists h
  obtain ⟨w',q⟩ := print_exists k
  have u := (p.paper h).uncap (q.paper k) fp s u m n le
  -- rewrite only indices
  unfold inks at u
  simp only [p _ m,p _ n,q _ m,q _ n] at u
  exact u

theorem extend (hf : Draws S.bare.W T.bare.W f) :
    ∃ g, Draws S.stage T.stage g ∧ Same S.bare.W g f := by
  obtain ⟨g,hg,e⟩ := uncap_full
    (fun j k => by obtain ⟨x,n,_,l,r⟩ := upper_thread P j k; exact ⟨x,n,l,r⟩)
    (row_uncap fp h k) Plain.zero hf
  exact ⟨g, fun ⟨⟨B,s⟩,m⟩ => hg s m B, e⟩

theorem faithful (hf : Draws S.stage T.stage f) {g} (hg : Draws S.stage T.stage g)
    (eq : Same S.bare.W f g) : Same S.stage f g := by
  rintro ⟨⟨B,s⟩,m⟩
  exact uncap_faithful
    (fun j k => by obtain ⟨x,n,_,l,r⟩ := upper_thread P j k; exact ⟨x,n,l,r⟩)
    (row_uncap fp h k) Plain.zero
    (fun s m B => hf ⟨(B,s),m⟩) (fun s m B => hg ⟨(B,s),m⟩) eq s m B

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
