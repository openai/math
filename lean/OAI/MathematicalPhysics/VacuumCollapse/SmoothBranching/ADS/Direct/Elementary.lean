module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Terminal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct.Lower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI

/-!
# Persistence properties

Here we collect elementary compatibility results used in following
the direct construction through many pieces:

* lower the order in the trial hypotheses;
* persistence of entry hypersurface under joining;
* terminal marker under joining and transfer;
* transfer of wall stress readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false

noncomputable section

open Set Filter Ultra
open scoped ContDiff Matrix.Norms.Elementwise

/-! ## Trial hypotheses -/

private theorem fold_of_le {b : Box} {k l : ℕ∞ω} {d : Data} {sec}
    (h : b.Fold k d sec) (hl : l ≤ k) : b.Fold l d sec :=
  { h with
    leg := { h.leg with vacuum := fun hp => (h.leg.vacuum hp).mono fun _ hq => hq.of_le hl }
    shape := { h.shape with
      optical := fun hp ha => (h.shape.optical hp ha).mono fun _ hq => ⟨hq.1.of_le hl, hq.2⟩ }
    sec_cd := h.sec_cd.of_le hl }

public theorem makeInletAPI : InletAPI where
  valid_mono h hl := { h with fold := fun hf => fold_of_le (h.fold hf) (by exact_mod_cast hl) }
  ac_mono {_ _ _ T q q' _ _} h hl := by
    have hq : (q' : ℕ∞ω) ≤ q := by exact_mod_cast hl
    have ho : T.mode.order q' ≤ T.mode.order q := by
      unfold Mode.order
      split
      · exact le_rfl
      · exact hq
    refine ⟨fun x hx => ?_, fun hf x hx => (h.sec hf x hx).of_le hq, h.agree⟩
    exact ⟨(h.data x hx).tends.of_le ho,
      (h.data x hx).regular.mono fun _ hz => ⟨hz.1.of_le ho, hz.2⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Direct.makeInletAPI

/-! ## Terminal marker -/

private theorem terminal_copy [SurfaceAPI]
    {M N : Mfd 4} {W : Wall M} {K : Set M} {d : IData} {X : Wall N} {L : Set N} {f}
    (h : Terminal W K d) (c : W.Copy X ∞ K f) (hm : MapsTo f K L) :
    Terminal X L d := by
  obtain ⟨σ, s, hs, hσ, rfl⟩ := h
  have c' := c.mono hs.image_subset
  exact ⟨_, s.copy c', hm.comp hs,
    fun p => (congrFun (s.toFace.copy_rim c') p).trans (hσ p), s.toSection.copy_data c'⟩

private theorem paste_right_maps
    {P Q R : Piece} {k D f g a b} (h : P.Paste Q R k D f g a b) :
    MapsTo b Q.K (R.K \ R.E) := by
  rw [h.core, h.entry]
  rintro y hy
  have hy' := mem_image_of_mem b hy
  refine ⟨Or.inr hy', ?_⟩
  rintro ⟨x, hx, e⟩
  have hax := h.ok_left.entry hx
  rw [← e] at hy'
  have hb : a x ∈ b '' Q.E := by
    rw [← h.inter]
    exact ⟨mem_image_of_mem a hax, hy'⟩
  rw [← h.bottom.entry, ← image_comp] at hb
  obtain ⟨z, hz, he⟩ := hb
  have hf := h.top.maps hz
  have e' := h.left.injOn hf.1 hax ((h.germ z hz).eq_of_nhds.trans he)
  exact hf.2 (e'.symm ▸ hx)

public theorem makeTerminalAPI [SurfaceAPI] : TerminalAPI where
  copy := terminal_copy
  paste h hb t := terminal_copy t (h.right.reverse.remark hb) (paste_right_maps h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Direct.makeTerminalAPI

/-! ## Wall stress -/

public theorem makeCopyStressAPI [Wall.FGAPI] : CopyStressAPI where
  stress_germ {M N W X k K f U V} hf hw hx sub maps hk {q} hq := by
    obtain ⟨A, ha, hs, i⟩ := hf.restrict hx.isOpen maps
    have o := hw.isOpen.inter ha.isOpen
    have g := hw.mono (o.mono inter_subset_left hw.isOpen.subset)
    have j : W.Imm X k (U ∩ A) V f := i.toImm.restrict inter_subset_right Subset.rfl
    have i₀ : W.Imm W k (U ∩ A) U id := hw.emb_id.toImm.restrict inter_subset_left Subset.rfl
    filter_upwards [g.dom_open.mem_nhds (Wall.dom_mono (subset_inter sub hs) hq)] with p hp
    exact (i₀.stress_eq g hw hk hp).symm.trans (j.stress_eq g hx hk hp)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Direct.makeCopyStressAPI

/-! ## Entry -/

private theorem copy_data_apply [SurfaceAPI]
    {M N : Mfd 4} {W : Wall M} {X : Wall N} {k B σ f x}
    (s : W.Section k B σ) (c : W.Copy X k (σ '' B) f)
    (hx : x ∈ B) (hn : W.Ω (σ x) ≠ 0) :
    X.g.data (f ∘ σ) x = W.g.data σ x := by
  obtain ⟨U, _, h, h', hs, i⟩ := c
  have hu := hs (mem_image_of_mem σ hx)
  have ha := h.interior_iff.mpr ⟨hu, lt_of_le_of_ne (h.nonneg hu) (Ne.symm hn)⟩
  unfold Lor.data
  exact congrArg₂ Prod.mk
    (i.phys.first_comp (s.cdAt_one hx) ha)
    ((i.phys.of_le h.one_le).dataK_comp (h'.phys.of_le h.one_le)
      ((s.cd.cdAt hx).of_le s.around.low) ha (s.phys hx))

private theorem transport_ok [SurfaceAPI] [Piece.PasteAPI] [Request] [Design] [Moment]
    {e : Entry} {k d Q R D f g a b}
    (h : e.Ok k d) (p : e.p.Paste Q R k D f g a b) :
    (e.transport R a).Ok k d := by
  have hs : e.e '' e.B ⊆ e.p.K := h.foot.entry.symm ▸ h.ok.entry
  refine ⟨p.ok, p.liftFoot h.foot, h.subset, ?_, h.rim, ?_, ?_⟩
  · intro x hx
    change R.W.Ω (a (e.e x)) = 0 ↔ _
    obtain ⟨_, hp, he, -⟩ := p.left.conformalAt (hs (mem_image_of_mem e.e hx))
    rw [he, mul_eq_zero, or_iff_right hp.ne', h.face x hx]
  · intro θ
    have hr : 0 < wr := div_pos (by positivity) m_pos
    have hw : rad (wr • θ.1) = wr := by rw [rad_smul, abs_of_pos hr, rad_eq_one.mpr θ.2, mul_one]
    exact (p.left.mark ⟨hs (mem_image_of_mem e.e (h.rim θ)), (h.face _ (h.rim θ)).mpr hw⟩).trans
      (h.mark θ)
  · intro x hx hr
    exact (copy_data_apply h.foot.toSection (p.left.mono hs) hx
      (fun he => hr.ne ((h.face x hx).mp he))).trans (h.data x hx hr)

public theorem makeEntryAPI [SurfaceAPI] [Piece.BasicAPI] [Piece.PasteAPI] : EntryAPI where
  mono h hl he := { h with
    ok := { h.ok with
      ok := h.ok.ok.of_le he hl
      foot := h.ok.foot.of_le he (le_trans (by norm_num) hl) } }
  paste h p := ⟨transport_ok h.ok p, h.full, h.miss, h.cover⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Direct.makeEntryAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
