module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Film
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Average
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactWarp
import OAI.NumberTheory.Langlands.Profile.TranslateCont
import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-!
# Zooming and uniform coalescence of sector readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L)

open _root_.Filter _root_.Topology _root_.MeasureTheory Set

/-- Shrinking sectors at χ. -/
structure Zoom (e : ℕ → Sector m.μ) : Prop where
  on (n) : (e n).area ⊆ MulAction.orbit L.Z m.χ
  lift (x : ℕ → L.CompactPt) (h : ∀ n, x n ∈ (e n).area) :
    ∃ z : ℕ → L.Z, Tendsto z atTop (𝓝 1) ∧ ∀ n, x n = z n • m.χ

lemma exists_zoom : ∃ e, Zoom m e := by
  obtain ⟨U,u,v⟩ := (nhds_basis_opens (1 : L.Z)).exists_antitone_subbasis
  let A n := (fun z => z • m.χ) '' U n
  have mem n : m.χ ∈ A n := ⟨1,(u n).1,one_smul ..⟩
  have op n : IsOpen (A n) := m.χ.isOpenMap_orbit _ (u n).2
  have supp : m.χ ∈ m.μ.support := by rw [μ,L.support_compactLaw]; exact rfl
  rw [Measure.mem_support_iff_forall] at supp
  have pos n : 0 < m.μ.real (A n) := ENNReal.toReal_pos
    (supp _ ((op n).mem_nhds (mem n))).ne'
    (measure_ne_top _ _)
  refine ⟨fun n => ⟨0,A n,(op n).measurableSet,pos n⟩,fun _ => image_subset_range .., ?_⟩
  intro x h
  change ∀ n, ∃ z ∈ U n, z • m.χ = x n at h
  choose z a b using h
  exact ⟨z,v.tendsto a,fun n => (b n).symm⟩

omit [Projector] [T.Valid] in
lemma sector_nonempty (e : Sector m.μ) : e.area.Nonempty := by
  have h := e.pos
  by_contra! z; simp [z] at h

namespace Zoom

variable {m} {e : ℕ → Sector m.μ} (h : m.Zoom e)
include h

omit [Projector] [T.Valid] in
lemma shrinks (x : ℕ → L.CompactPt) (hx : ∀ n, x n ∈ (e n).area) :
    Tendsto x atTop (𝓝 m.χ) := by
  obtain ⟨z,a,b⟩ := h.lift x hx
  have t := a.smul (tendsto_const_nhds (x := m.χ))
  rw [one_smul] at t
  exact t.congr fun n => (b n).symm

omit h in
lemma quiet {z : ℕ → L.Z} (hz : Tendsto z atTop (𝓝 1)) :
    Reel.Quiet m.reel (fun n => (z n).scale) (fun n => L.D.action.act (z n)) where
  scale := by
    have t := (TimeGroup.continuous_scale.tendsto 1).comp hz
    rw [TimeGroup.scale_one] at t
    exact t
  clear n := (m.turn _).clear
  film {c} _ A := by
    let w := c.width.toNNReal
    have k : Continuous (fun a => (m.label c.tag).kernel w (A.pr.right a)) :=
      ((m.hl c.tag).rankedPackets.continuous _ w.property).comp
        (Profile.continuous_right continuous_const continuous_id)
    have t := (k.tendsto 1).comp hz
    rw [Profile.right_one] at t
    have u := (tendsto_const_nhds (x := (m.label c.tag).kernel w A.pr)).dist t
    rw [dist_self] at u
    have v := u.div_const (L.unary.mass ((m.hl c.tag).wire w))
    rw [zero_div] at v
    refine v.congr fun n => ?_
    apply congrArg (· / _)
    change _ = rdist ((m.hl c.tag).kernel w A.pr) (L.D.action.act (z n) ((m.hl c.tag).kernel w A.pr))
    rw [m.kernel_right, ← dist_eq_rdist,← L.D.sub.incl.dist_app,
      (m.hl c.tag).onWires.incl_kernel,(m.hl c.tag).onWires.incl_kernel]
    rfl

lemma soft :
    Reel.Soft m.reel m.χ.read (fun n => CompactPt.read '' (e n).area) e where
  lines := L.compactCalendar.lines _
  nonempty n := (sector_nonempty m (e n)).image _
  blend n := m.runs.blend (e n) (.of_forall fun _ => mem_image_of_mem _)
  quiet q hq := by
    choose x hx hx' using hq
    obtain ⟨z,a,b⟩ := h.lift x hx
    refine ⟨_,_,quiet a,fun n => ?_⟩
    rw [← hx' n,b n]
    exact m.χ.warp _

omit [Projector] [T.Valid] in
lemma subseq {φ : ℕ → ℕ} (hf : StrictMono φ) : m.Zoom (e ∘ φ) where
  on n := h.on _
  lift x hx := by
    classical
    let y n := if h : n ∈ range φ then x h.choose else (m.sector_nonempty (e n)).choose
    obtain ⟨z,a,b⟩ := h.lift y (fun n => by
      unfold y
      split
      · rename_i g
        have a := hx g.choose
        rw [Function.comp_apply, g.choose_spec] at a
        exact a
      · exact (m.sector_nonempty _).choose_spec)
    refine ⟨z ∘ φ, a.comp hf.tendsto_atTop,fun n => ?_⟩
    rw [Function.comp_apply, ← b]
    have g : φ n ∈ range φ := mem_range_self _
    unfold y
    rw [dite_eq_left g,hf.injective g.choose_spec]

end Zoom

lemma exposed {I C : Type} [Finite I] [Finite C] (l : Line m.reel.σ I C) :
    (m.reel.raw l).Exposed l.w l.v := by
  refine Reel.exposed (N := CompactPt.read '' MulAction.orbit L.Z m.χ) ?_ m.valid ?_ l
  · exact fun e => m.runs.blend e
      (m.χ.ae_compactLaw_orbit.mono fun x hx _ => mem_image_of_mem _ hx)
  rintro _ ⟨x,hx,rfl⟩ d hd
  exact m.showing ((m.χ.label_eq x).mpr hx).symm hd

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
