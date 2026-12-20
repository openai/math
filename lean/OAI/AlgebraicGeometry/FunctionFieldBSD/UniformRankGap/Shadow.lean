module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapData
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.StableThick
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafTwist
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Polar

/-! # Restrictions to a thickening -/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} {n m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]

structure Shadow (P : Panel k d) (E : P.X.Mod) (V : (P.D n).TB ι) : Prop where
  neutral : V.Neutral
  pb : ∃ u : ModSh.Map (P.ι n).map𝒪 E V.sheaf, u.IsBC

namespace Shadow

variable {E : P.X.Mod} {V : (P.D n).TB ι}

open Function ModSh Scheme

lemma thin (h : P.Shadow E V) (le : m ≤ n) : P.Shadow E (P.thin le V) := by
  obtain ⟨u,hu⟩ := h.pb
  let i := P.X.thickIncl P.F.x le
  have sq : i ≫ P.ι n = P.ι m := P.X.cutIncl_ι _
  refine ⟨h.neutral.pull i, ?_⟩
  rw [← sq]
  exact ⟨_,(h.neutral.isBC_pull i).schemeComp hu⟩

lemma more (h : P.Shadow E V) (t : ℕ) :
    P.Shadow (E.twist (P.F.H ^ t)) (P.more t V) := by
  obtain ⟨u,hu⟩ := h.pb
  unfold Panel.more
  rw [show P.HD n ^ t = (P.ι n).lineMap (P.F.H ^ t) from (map_pow _ _ _).symm]
  have bc : (u.twist (P.F.H ^ t)).IsBC := hu
  let e := (h.neutral.twistSheaf ((P.ι n).lineMap (P.F.H ^ t))).symm
  exact ⟨h.neutral.twist _, _, bc.postcomp e.toHom (fun x => (e x).bijective)⟩

lemma rank (h : P.Shadow E V) (hn : 0 < n) {r : ℕ} (hr : E.VBOfRank r) :
    Fintype.card ι = r := by
  obtain ⟨u,hu⟩ := h.pb
  obtain ⟨x⟩ := P.nonempty_D hn
  have : Nontrivial ((P.D n).𝒪 x) := inferInstanceAs (Nontrivial ((P.D n).Os x))
  exact (h.neutral.rank.finrank x).symm.trans ((hu.vbOfRank hr).finrank x)

variable {b : ℤ}

lemma h_eq (h : P.Shadow E V) (he : E.HasBound P.F.H b)
    {j : ℤ} (stable : Stable P.F.H b (P.ι n) j) :
    V.sheaf.h (P.baseD n) j = E.h P.π j := by
  obtain ⟨u,hu⟩ := h.pb
  let := E.scalar P.π.spSections
  let := V.sheaf.scalar (P.baseD n).spSections
  have w : (P.ι n).map𝒪.LiesOver (RingHom.id k)
      P.π.spSections (P.baseD n).spSections := ((P.ι n).comp_spSections _).symm
  exact (LinearEquiv.ofBijective (u.HLinear w j) (stable he hu)).finrank_eq.symm

lemma secThin (h : P.Shadow E V) (he : E.HasBound P.F.H b) (le : m ≤ n)
    (sn : Stable P.F.H b (P.ι n) 0) (sm : Stable P.F.H b (P.ι m) 0) :
    Bijective (P.secThin le V) := by
  obtain ⟨u,hu⟩ := h.pb
  let i := P.X.thickIncl P.F.x le
  have sq : i ≫ P.ι n = P.ι m := P.X.cutIncl_ι _
  rw [← sq] at sm
  have g := (h.neutral.sec (P.baseD n)).bijective.comp (sn.sections he hu)
  have g' := ((h.thin le).neutral.sec (P.baseD m)).bijective.comp
    (sm.sections he ((h.neutral.isBC_pull i).schemeComp hu))
  apply (g.of_comp_iff _).mp
  refine (congrArg Bijective (funext (fun s => Subtype.ext ?_))).mp g'
  exact h.neutral.vec_pull i (u.sections s)

end Shadow
end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
