module

public import OAI.NumberTheory.BSD.C10.Spot.Restricts
public import OAI.NumberTheory.BSD.C12.Diag.RestrictsOps
public import OAI.NumberTheory.BSD.C12.Diag.Twist
import OAI.NumberTheory.BSD.C06.Decor.StrictOps
import OAI.NumberTheory.BSD.C03.Place.Line
import OAI.NumberTheory.BSD.C03.Form.LatProd

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Restriction certificates on forms -/

namespace OAI.NumberTheory.BSD.AC.Form
open ShaFiniteness Stage Obj

variable {A : AC} {X Y X' Y' : A.G.Obj}
variable {L : A.Form X} {M : A.Form Y} {q : X.Subquot Y}
variable {L' : A.Form X'} {M' : A.Form Y'} {q' : X'.Subquot Y'}

theorem Restricts.of_span {Z : A.G.Obj} {K : A.Form Z}
    {i : Z ⟶ₒ X} {p : Z ⟶ₒ Y}
    (sp : q.Span i p) (hi : K.Embeds L i) (hp : K.Projects M p) :
    L.Restricts M q := by
  obtain ⟨e, ei, ep⟩ := q.canonical.exists_iso sp
  let β := e.symm
  have h : β.symm = e := Iso.symm_symm _
  refine ⟨K.transport β, ?_, ?_⟩
  · rw [← ei, ← h]
    exact hi.comp (K.embeds_transport_symm β)
  · rw [← ep, ← h]
    exact hp.comp (K.projects_transport_symm β)

theorem Restricts.pi {ι : Type} [Finite ι] {X Y : ι → A.G.Obj}
    {L : ∀ i, A.Form (X i)} {M : ∀ i, A.Form (Y i)}
    {q : ∀ i, (X i).Subquot (Y i)} (h : ∀ i, (L i).Restricts (M i) (q i)) :
    (Form.pi L).Restricts (Form.pi M) (.pi q) := by
  choose K hi hp using h
  exact .of_span (K := Form.pi K)
    (.pi fun i => (q i).canonical)
    (.piMap hi) (.piMap hp)

theorem Restricts.tens [A.Tensor] (h : L.Restricts M q) (h' : L'.Restricts M' q') :
    (L.tens L').Restricts (M.tens M') (q.tens q') := by
  obtain ⟨K, hi, hp⟩ := h
  obtain ⟨K', hi', hp'⟩ := h'
  exact .of_span (K := K.tens K')
    (q.canonical.tens q'.canonical)
    (.tens hi hi') (.tens hp hp')

/-- Certification after a shift. -/
def CertF (v : A.BarePlace) (q : X.Subquot Y)
    (L : A.Form X) (M : A.Form Y) (b : ℝ) : Prop :=
  ∃ M₀, L.Restricts M₀ q ∧ v.shift b M₀ = M

variable {v : A.BarePlace} {b b' : ℝ}

theorem CertF.crops (h : CertF v q L M b) (hv : v.n = 1) :
    L.D.Crops q.pull M.D b := by
  obtain ⟨_, hre, rfl⟩ := h
  simpa only [hv, one_mul] using hre.crops_shift v.toShiftDatum b

theorem CertF.copies (h : CertF v q L M b) (ι : Type) [Finite ι] :
    CertF v (.pi fun _ : ι => q) (.pi fun _ => L) (.pi fun _ => M) b := by
  obtain ⟨_, hre, rfl⟩ := h
  exact ⟨_, .pi (fun _ => hre), v.shift_pi ..⟩

theorem CertF.tens [A.Tensor] [v.IsMonoidal]
    (h : CertF v q L M b) (h' : CertF v q' L' M' b') :
    CertF v (q.tens q') (L.tens L') (M.tens M') (b + b') := by
  obtain ⟨_, hre, rfl⟩ := h
  obtain ⟨_, hre', rfl⟩ := h'
  exact ⟨_, hre.tens hre', by rw [v.shift_add, v.shift_tens' b', v.shift_tens]⟩

end OAI.NumberTheory.BSD.AC.Form

/-! ## Rep certificate -/

namespace OAI.NumberTheory.BSD.Deck.Screen.Rep
open ShaFiniteness Stage Obj

variable {G : PhaseGroup} {D : Deck G} {K : Type}
variable {a : Facet} {s : D.Screen K}
variable {X Y X' Y' : s.B.G.Obj} {r : s.Rep a X} {u : s.Rep a Y} {q : X.Subquot Y}
variable {r' : s.Rep a X'} {u' : s.Rep a Y'} {q' : X'.Subquot Y'} {b c : ℝ}

/-- Certificate on a rep, with all rotations and adjusted shift. -/
def CertR (q : X.Subquot Y) (r : s.Rep a X) (u : s.Rep a Y) (b : ℝ) : Prop :=
  ∃ t, r.Restricts t q ∧ t.Twist u b

lemma Restricts.form (h : r.Restricts u q) (z) :
    (r.form z).Restricts (u.form z) q := by
  obtain ⟨_, i, p⟩ := h
  exact ⟨_, i.form z, p.form z⟩

variable [DiagramAPI]

lemma exists_cert (q : X.Subquot Y) (hv : ∃ e, r.Valid e)
    (hb : r.Witness (q.pull ⊥)) (ht : r.Witness (q.pull ⊤)) (b : ℝ) :
    ∃ u, (∃ e, u.Valid e) ∧ CertR q r u b := by
  obtain ⟨e, he⟩ := hv
  obtain ⟨t, hre, hv⟩ := r.exists_restricts q hb ht
  obtain ⟨u, hu⟩ := t.exists_twist b
  exact ⟨u, ⟨_, hu.valid (hv he)⟩, t, hre, hu⟩

lemma CertR.witness (h : CertR q r u b) {W : Y.Cut} (hw : r.Witness (q.pull W)) :
    u.Witness W := by
  obtain ⟨_, hre, hu⟩ := h
  exact hu.witness ((hre.witness_iff _).mp hw)

omit [DiagramAPI] in
lemma CertR.form (h : CertR q r u b) (z : a.Zs K G) :
    AC.Form.CertF s.v q (r.form z) (u.form z) (b * (z.lim s.u).freq) := by
  obtain ⟨_, hre, hu⟩ := h
  exact ⟨_, hre.form z, (hu.form z).symm⟩

lemma CertR.copies (h : CertR q r u b) (ι : Type) [Finite ι] :
    CertR (.pi fun _ : ι => q) (.pi fun _ => r) (.pi fun _ => u) b := by
  obtain ⟨_, hre, hu⟩ := h
  exact ⟨_, .pi (fun _ => hre), .pi (fun _ => hu)⟩

lemma CertR.tens (h : CertR q r u b) (h' : CertR q' r' u' c) :
    CertR (q.tens q') (r.tens r') (u.tens u') (b+c) := by
  obtain ⟨_, hre, hu⟩ := h
  obtain ⟨_, hre', hu'⟩ := h'
  exact ⟨_, hre.tens hre', hu.tens hu'⟩

end OAI.NumberTheory.BSD.Deck.Screen.Rep
