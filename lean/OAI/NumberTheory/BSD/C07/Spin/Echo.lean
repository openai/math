module

public import OAI.NumberTheory.BSD.C07.Spin.Mix
public import OAI.NumberTheory.BSD.C07.Spin.Limits
public import OAI.NumberTheory.BSD.C12.Test.Limit
public import OAI.NumberTheory.BSD.C06.PLim.XP
public import OAI.NumberTheory.BSD.C06.PLim.Change

/-!
# Continuity of mixed measurement

When a valid Duet is obtained by linking a family of Duets, we
can compute its mixed coefficient as a limit. The finite terms can
either be valid too, or can be Duets of linear LexMods, good at
some common width eventually.
-/

public section
noncomputable section

open Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {ι : Type} {C : ι → Stage} {D : Stage} {E : Geo} {p r : Set ℚ}

private theorem grid (pn : p.Nonempty) (rn : r.Nonempty)
    (pu : IsUpperSet p) (ru : IsUpperSet r) :
    IsGrid {x,z} {W | ∃ d ∈ p, ∃ e ∈ r, W = x.w d + z.w e} where
  nonempty := ⟨_, _, pn.choose_spec, _, rn.choose_spec,rfl⟩
  valid := by
    rintro _ ⟨_,_,_,_,rfl⟩
    exact ((GoodWidthIn.sq x_mem rfl).qsmul uni_xz.2 _).add
      ((GoodWidthIn.sq z_mem rfl).qsmul uni_xz.2 _)
  step := by
    rintro _ i ⟨d,hd,e,he,rfl⟩ hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · refine ⟨d+2,pu (le_add_of_nonneg_right zero_le_two) hd,e,he,?_⟩
      rw [add_right_comm]
      simp only [Axis.w, add_smul, two_smul]
    · refine ⟨d,hd,e+2,ru (le_add_of_nonneg_right zero_le_two) he,?_⟩
      rw [add_assoc]
      simp only [Axis.w, add_smul, two_smul]

variable {P : Transport C D} {M : ∀ i, LexMod (widthChart E {x,z}) (C i)}

private theorem ties_of_llink {m} (k : P.LLink M m) :
    Ties₂ E x z p r (fun i => (M i).duet x z) (m.duet x z) (fun _ _ _ _ => k.eval _) where
  fst _ := ⟨fun _ _ _ => k.rel_act ..⟩
  snd _ := ⟨fun _ _ _ => k.rel_act ..⟩

variable [∀ i, (C i).Tensor] [∀ i, (C i).TensorFlat] [∀ i, (C i).TensorVol]
  [D.Tensor] [D.TensorFlat] [D.TensorVol] [D.Strict]

structure Echo (P : Transport C D) (u : Ultrafilter ι)
    (K : ∀ i, (C i).KLin Kalg) (L : D.KLin Kalg)
    (Q : ∀ i, Probes E (C i)) (R : Probes E D) : Prop where
  finite (i) : (Q i).Good (K i)
  good : R.Good L
  lim : P.Limit u
  lin : P.Linear (fun i => (K i).toScalars) L.toScalars
  links (t) : Nonempty (P.LLink (fun i => (Q i).one t) (R.one t))

variable [P.Exact] [P.Monoidal] {u : Ultrafilter ι}
  {K : ∀ i, (C i).KLin Kalg} {L : D.KLin Kalg}
  {Q : ∀ i, Probes E (C i)} {R : Probes E D}
  {Y : ℚ → ℚ → D.Obj} {w : Duet Y}

namespace Echo

variable [Probes.LimitAPI] [Probes.API] [AG.stage.GradeAPI] [AG.stage.SetupAPI] [VoiceBuildAPI]
  (h : Echo P u K L Q R)
include h

theorem test (hw : w.Valid E L.toScalars x z p r)
    (lin : ∀ i, (M i).IsLinear (K i).toScalars)
    {W} (good : ∀ᶠ i in (u : Filter ι), (M i).Good W)
    {l} (t : Ties₂ (P:=P) E x z p r (fun i => (M i).duet x z) w l) :
    Tendsto (fun i => ((Q i).H (M i) 0).entry x z) u (𝓝 (mix R L p r w)) := by
  have adm : P.LAdm M := by
    refine .of_grid (grid hw.pne hw.qne hw.pup hw.qup) ?_
    rintro _ ⟨d,hd,e,he,rfl⟩
    exact (l d hd e he).adm
  obtain ⟨m,⟨k⟩⟩ := P.has_llink adm
  rw [mix_of_hear h.good hw (M:=m) ((ties_of_llink k).compare t)]
  have th := k.tendsto_H (fun s => (h.links s).some) h.lim h.finite h.good
    lin (k.isLinear h.lin lin) good
  exact QPair.tendsto_iff_entry.mp (tendsto_pi_nhds.mp th 0) x z

theorem tendsto (hw : w.Valid E L.toScalars x z p r)
    {X : ∀ i, ℚ → ℚ → (C i).Obj} {v : ∀ i, Duet (X i)}
    (hv : ∀ i, (v i).Valid E (K i).toScalars x z p r)
    {l} (t : Ties₂ (P:=P) E x z p r v w l) :
    Tendsto (fun i => mix (Q i) (K i) p r (v i)) u (𝓝 (mix R L p r w)) :=
  h.test hw (fun i => (hv i).build_linear ne_xz)
    (Eventually.of_forall fun i =>
      (hv i).build_good ne_xz hw.pne.choose_spec hw.qne.choose_spec)
    (t.pre (fun i => ((hv i).score ne_xz).inter)
      (fun i _ hd _ he => ((hv i).score ne_xz).bij hd he))

end Echo
end OAI.NumberTheory.BSD.Spin
