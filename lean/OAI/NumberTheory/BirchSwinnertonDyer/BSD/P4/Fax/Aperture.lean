module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Sunlight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Halo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Projecting at a lit pin
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Fax
open P2 SharedCat

variable {C : Context} {W : WX C}

namespace Sheet
variable (p : Sheet W) (i : W.I) (t : W.T) (c : ℝ) {X Y Z : Primary}

private abbrev convey (f : X.obj ⟶ Y.obj) :=
  W.station.eval0 p.ps (fun _ => WOp.mapPlus X Y f i c)

private lemma plus_ap (f : X.obj ⟶ Y.obj) :
    (p.rig t (plus X i c)).ap (p.rig t (plus Y i c))
      ((Γmap (p.convey i c f)).app t) =
      p.mapPlus i t c f :=
  ((p.scan _).ap_eq_iff (p.scan _) _ _).mpr fun v =>
    ((p.has_plus i c f).rel v).comm t t (add_zero _).le

variable [Subsingleton W.α]
  {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}

private lemma convey_ses (h : Coeff.Designated f g) :
    IsSES (p.convey i c f) (p.convey i c g) :=
  (p.has_plus_bare i c f).ses_qslot (p.has_plus_bare i c g)
    (W.ses_plus _ _ _ h i (.const ..) W.b.light_finite)
    (p.solid _) (p.solid _) (p.solid _)

open Filter

public lemma lsm_high (h : Coeff.Designated f g) :
    ∀ᶠ t in W.dial.rays.high,
      (p.rig t (plus X i c)).LSM (p.rig t (plus Y i c)) (p.mapPlus i t c f) := by
  have pm := (p.scan (plus X i c)).pm
  filter_upwards [pm.conc_high,pm.repr_high] with t a rep
  rw [← plus_ap]
  have := ((p.convey_ses i c h).ses_Γ a).mono
  have := (p.scan (plus Y i c)).pm.splitMono rep ((Γmap (p.convey i c f)).app t)
  exact Rig.lsm_ap ..

end Sheet

namespace Msg

public lemma centered (m : Msg) (i : W.I) (c : ℝ) : Centered i (m.word i c) :=
  ⟨WW.atom (.plus m.A) ((),c),rfl⟩

variable {m : Msg} (a : m.ToUnit) {i j : W.I} (s : Cut ℝ) (c : ℝ)

public lemma ToUnit.π_split [Subsingleton W.α] [Nonempty W.α] (P : Pair i j) {t : W.T} {d}
    (b : Border t j d) (hd : 0 ≤ d) (high : HighSeed a.proj m.p) :
    ((m.line i s).rig t (m.word i c)).LSE ((m.line i s).rig t (lamp i c))
      (a.π (m.line i s) i t c) := by
  let p := m.line i s
  have lit (Y) : p.Lit t (plus Y i c) :=
    m.sunny P b hd ⟨WW.atom (.plus Y) ((),c),rfl⟩ s
  obtain ⟨Y,f,des,_⟩ := high
  have h := (p.convey_ses i c des).ses_Γ (lit Y).conc
  rw [ToUnit.π, ← Sheet.plus_ap]
  have := (lit _).split _ h.epi
  exact Rig.lse_ap ..

end Msg
end BSD.P4.Fax

end OAI.NumberTheory.BirchSwinnertonDyer
