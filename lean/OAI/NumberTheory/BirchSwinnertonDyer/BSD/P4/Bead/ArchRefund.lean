module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rim

/-!
# Paying solely at infinity

Nominal action is integral if the motion pays solely
at infinity. Here in the setting of tidy families, for which we get
integral plot.
Indeed the width increases for these payments are isomorphisms
on bands integrally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Log SharedCat P2 P3 Scroll
variable {C : Context} {P : Width}

/-- Total width entirely at infinity. -/
def High (P : Width) : Prop := ∃ x, P = Finsupp.single infinity x

theorem eaves_high (C s w) : High (eaves C s w) := by
  unfold eaves nominal
  generalize (Exists.choose _) = n
  refine ⟨C.R.b ⊔ n, ?_⟩
  classical
  ext x
  rw [Finsupp.sup_apply]
  simp only [Finsupp.single_apply]
  split
  · rfl
  · rw [sup_idem]

theorem High.add_single (h : High P) (x) : High (P + Finsupp.single infinity x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨_, (Finsupp.single_add ..).symm⟩

theorem High.total (h : High P) (C : Context) :
    (totalPole (P - nominal C)).ArchOnly := by
  obtain ⟨y,rfl⟩ := h
  rw [nominal, ← Finsupp.single_sub, totalPole, Pole.uniform_single]
  intro x e
  exact mul_eq_zero_of_right _ e

theorem elevate_isIso (C s w) (hp : nominal C ≤ P) (h : High P) (τ) :
    IsIso (elevate C s w hp τ) := by
  let S := master C
  have he : (LegTwist.pinCut () (S.interval hp) : Cut S.W.T).val =
      S.twist P - S.datum := by
    rewrite [show S.datum = _ from S.twist_nominal.symm]
    exact S.twist_sub ..
  have hun :=
    S.W.unpinned_arch (.clear _) (S.W.beadFibre S.light s τ) (S.interval hp)
      (fun _ => h.total C) (S.priced _ _)
  have := slotGo_iso (tray C s w τ).slot
    (LegTwist.pinCut () (S.interval hp))
    (hun.pin (hub_loose C _) (S.valid w) ()) (S.datum_le hp) he
  rw [← (rel_elevate C s w hp τ).send]
  infer_instance

theorem rise_isIso (B : Bead C) (w) (hp : nominal C ≤ P) (h : High P) (τ) :
    IsIso (B.rise w hp τ) :=
  have := elevate_isIso C B.toSpec w hp h τ
  (VP.eval B.x).map_isIso (elevate ..)

theorem Book.refund {s w} (A : Book C s w) (hp : eaves C s w ≤ P) (h : High P) (τ) :
    ∃ r : A.vp P ⟶ ground C s w τ, (hubQ C).map r = A.restrict P τ := by
  have hp' := (eaves_nominal C s w).trans hp
  have := elevate_isIso C s w hp' h τ
  refine ⟨A.take hp τ ≫ inv (elevate C s w hp' τ), ?_⟩
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_inv,
    Book.restrict, dite_eq_left hp]

namespace Spec

variable {I : Type}

variable (s : Spec) (x : I → C.model.axes) (w : Wrd Unit) {τ : ℕ}

/-- A tidy family paying only at infinity, with fixed height. -/
theorem shows_act_integral (ht : Small τ) {m : ∀ i, (s.on C (x i)).Move}
    (t : TidyMotion C.R.plot (.basic 0) m)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, (m i).Admits (d • Pole.H)) :
    ∃ f : ∀ i, (s.on C (x i)).word w τ ⟶ (s.on C (x i)).word w τ,
      showsW x f ∧ ∀ i, (f i).rational = (s.on C (x i)).enactW w (m i) τ := by
  let R := eaves C s w
  let Q := R + Finsupp.single infinity d
  have ge : R ≤ Q := le_add_of_nonneg_right (Finsupp.single_nonneg.mpr hd)
  have pay (i) : (s.on C (x i)).Pays (m i) R Q := by
    apply (h i).mono
    rw [fee, totalPole, ← Pole.uniform_sub, show Q - R = _ from add_sub_cancel_left _ _,
      Pole.uniform_single]
    exact le_rfl
  obtain ⟨r,hr⟩ := (songBook C s w).refund ge ((eaves_high C s w).add_single d) τ
  have sp := ((songBook C s w).shows_split R τ).reindex x
  have see := (r.shows ((songBook C s w).concrete Q)
    ((family C s).word_concrete ..)).reindex x
  have b (i) : (s.on C (x i)).Bell w (m i) R Q := ⟨pay i,le_rfl,ge⟩
  refine ⟨_, sp.comp ((shows_toll b (.inr t)).comp see), fun i => ?_⟩
  let B := s.on C (x i)
  let a : B.verse w Q ⟶ B.word w τ := r.raw (x i)
  have er : a.rational = B.fileW w Q τ :=
    congrArg (fun f => f.raw (x i)) hr
  change (B.place (B.score w) R τ ≫ (b i).toll ≫ a).rational = B.enactW w (m i) τ
  rw [Proj.Hom.rational_comp, Proj.Hom.rational_comp, er]
  rw [(b i).enactW_eq ht, (b i).strike_formula ht]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Spec
