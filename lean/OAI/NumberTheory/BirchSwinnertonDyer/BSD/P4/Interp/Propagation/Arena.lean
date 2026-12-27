module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Venue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Caps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation.Hall.Sleeve

/-!
Building a venue at any embedding.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp
open BSD.Common CategoryTheory Set Filter Topology BSD.P2

open scoped BSD.Common.Analytic
open BasisRatio Metric
namespace Propagation
variable {T : Tower} {S U : DivTable T} {τ : Emb}
namespace Hall
variable (H : Hall T τ)

structure Frame (S : DivTable T) extends H.Apron S where
  acts : Set H.Move
  fa : acts.Finite
  sup : turns ⊆ acts

variable {H}

namespace Frame
variable (F : H.Frame S)

def scene : Scene T where
  τ := τ
  D := H.D
  π := H.p
  cont := H.cov.continuous
  local_plot x := by
    obtain ⟨f,rfl,he,hp,-⟩ := H.disk x univ_mem
    exact ⟨f,rfl,he,_,hp,mem_ball_self two_pos⟩
  core := F.bench
  compact := F.compact
  moves := Move.val '' F.acts
  moves_finite := F.fa.image _
  continuous_move := by rintro _ ⟨g,-,rfl⟩; exact g.cont
  π_move := by rintro _ ⟨g,-,rfl⟩; exact g.fix
  cusps := Sleeve.κ '' F.sleeves
  cusps_finite := F.fin.image _
  cusps_plot := by rintro _ ⟨l,-,rfl⟩; exact l.plot
  cusps_extend := by rintro _ ⟨l,-,rfl⟩; exact ⟨_,l.an,l.eqn⟩

def mark (m : H.Stamp U) (h : m.set ⊆ F.bench) : F.scene.Mark U where
  r := m.r
  pos := m.pos
  d := m.d
  plot := m.plot
  pt a := j_open.injective ((m.pt a).trans (U.here_eq τ a))
  core a := fun z hz => h (m.placed a z hz)

def move (g) (h : g ∈ F.acts) : F.scene.moves := ⟨g.val,g,h,rfl⟩

lemma bottom : ∀ κ ∈ F.scene.cusps, ∀ z : ℂ, z.re = 0 →
    ∃ l : F.scene.Word, l.length ≤ ‖z‖ + 1 ∧ ∃ x ∈ F.bench, F.scene.act l x = κ z := by
  rintro _ ⟨l,hl,rfl⟩ z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  induction n generalizing z with
  | zero => simp at hn; exact (not_lt_of_ge (norm_nonneg _) hn).elim
  | succ n ih =>
    rcases F.step l hl z hz with h | ⟨g,hg,w,hw,hd,e⟩
    · exact ⟨[],by simp; positivity,_,h,rfl⟩
    rw [Nat.cast_succ] at hn
    obtain ⟨u,hu,x,hx,he⟩ := ih w hw (by linarith)
    exact ⟨F.move g (F.sup hg) :: u, by rw [List.length_cons,Nat.cast_succ]; linarith,
      x,hx,(congrArg g.val he).trans e⟩

end Frame

def Regular (S : DivTable T) (p : PlateDisk H.D) (ε : ℝ) : Prop :=
  (∃ s, closedBall 0 p.r ⊆ s ∧ IsPlot H.p p.val s) ∧
    (∀ z, ‖z‖ ≤ p.r → On S.low (H.foot (p.val z))) ∧
    Cap p ε (ratio S.low T.refLow ∘ H.foot ∘ p.val)

def Start (m : H.Stamp S) (p : PlateDisk H.D) (g : H.Move) (ε : ℝ) : Prop :=
  p.r ≤ m.r/2 ∧ ∃ a, p.val = g.val ∘ m.d a ∧ Cap p ε (fun z => z ^ S.mult a)

lemma plate (m : H.Stamp S) (x : H.D) :
    ∃ p g ε, 0 < ε ∧ p.val 0 = x ∧ (Start m p g ε ∨ Regular S p ε) := by
  by_cases h : On S.low (H.foot x)
  · have := T.hausC τ
    obtain ⟨f,rfl,hf,hp,hm⟩ := H.disk x (inter_mem ((on_open S.low τ).mem_nhds h)
      (((finite_ratio S τ (ratio S.low T.refLow (H.foot x))).sdiff
        (t:={H.foot x})).isClosed.isOpen_compl.mem_nhds (by simp)))
    have hs := closedBall_subset_ball (x:=(0:ℂ)) one_lt_two
    have on z hz := (hm z (hs hz)).1.1
    obtain ⟨p,hv,hr,ε,he,hc⟩ := plate_of_cap one_pos (hp.cont.mono hs) hf
      (t:=ratio S.low T.refLow ∘ H.foot ∘ f)
      (fun z hz => ratio_analytic _ ((hp.an z (hs hz)).app T.j) (on z hz)) (by
        intro z hz h
        obtain ⟨⟨ho,hn⟩,hd⟩ := hm z (hs (mem_closedBall_zero_iff.mpr hz.le))
        exact hn ⟨⟨ho,h⟩,fun e => (norm_pos_iff.mp (one_pos.trans_eq hz.symm)) (hd e)⟩)
    subst f
    exact ⟨p,H.stay,ε,he,rfl,Or.inr
      ⟨⟨_,hr.symm ▸ hs,hp⟩,fun z hz => on z (by simpa [hr] using hz), hc⟩⟩
  obtain ⟨a,ha⟩ : ∃ a, H.foot x = S.here τ a := by
    by_contra! h'
    exact h (S.on_low h')
  obtain ⟨g,hg⟩ := H.thru ((m.pt a).trans ha.symm)
  have hr := half_lt_self m.pos
  obtain ⟨p,hv,e,ε,he,hc⟩ := plate_of_cap (half_pos m.pos)
    (g.cont.comp_continuousOn ((m.plot a).cont.mono (closedBall_subset_ball hr)))
    (by rw [← map_map,m.spread]; exact g.map_nhds _)
    (fun _ _ => analyticAt_id.pow (S.mult a)) (by
      intro z hz
      simpa [zero_pow (S.pos a).ne'] using pow_ne_zero (S.mult a)
        (norm_pos_iff.mp ((half_pos m.pos).trans_eq hz.symm)))
  exact ⟨p,g,ε,he,(congrFun hv 0).trans hg,Or.inl ⟨e.le,a,hv,hc⟩⟩

variable {m : H.Stamp S} {p : PlateDisk H.D} {g : H.Move}

lemma edge {ε : ℝ} (h : Start m p g ε ∨ Regular S p ε) {z} (hz : ‖z‖ = p.r) :
    On S.low (H.foot (p.val z)) := by
  rcases h with ⟨hr,a,e,_⟩|h
  · rw [e,Function.comp_apply,g.foot]
    obtain ⟨h,he⟩ := m.radial a z (mem_ball_zero_iff.mpr (hz.trans_lt (hr.trans_lt (half_lt_self m.pos))))
    apply (ratio_ne _ h).mp
    rw [he]
    exact pow_ne_zero _ (norm_pos_iff.mp (p.pos.trans_eq hz.symm))
  · exact h.2.1 z hz.le

lemma stadium (A : H.Apron S) (m : H.Stamp S) (hm : m.set ⊆ A.bench) :
    ∃ F : H.Frame S, ∃ _ : A.bench ⊆ F.bench,
      ∃ h, Nonempty (Stadium (F.mark m h)) := by
  choose p g c hc he hp using plate m
  obtain ⟨t,_,ht⟩ := A.compact.elim_nhds_subcover
    (fun x => (p x).val '' (p x).heart) (fun x _ => by simpa only [he] using (p x).covers)
  obtain ⟨ε,hε,low⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and (eventually_all.mpr fun x : t =>
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (hc x)))).exists
  let K := ⋃ x ∈ (t : Set H.D), (p x).val '' closedBall 0 (p x).r
  have hk : IsCompact K := t.finite_toSet.isCompact_biUnion fun x _ =>
    (isCompact_closedBall ..).image_of_continuousOn (p x).cont
  obtain ⟨G,hG,X,hX,hcover⟩ := A.cover hk
  obtain ⟨B,hB,hf,rev⟩ := H.reversible ((A.finite.union hG).union (t.finite_toSet.image g))
  let F : H.Frame S := {
    toApron := A
    acts := B
    fa := hf
    sup := fun _ h => hB (Or.inl (Or.inl h))
  }
  have memK x (hx : x ∈ t) z (hz : ‖z‖ ≤ (p x).r) : (p x).val z ∈ K :=
    mem_iUnion₂.mpr ⟨x,hx,z,mem_closedBall_zero_iff.mpr hz,rfl⟩
  refine ⟨F,Subset.rfl,hm,⟨{
    reversible := by
      rintro ⟨_,k,hk,rfl⟩
      obtain ⟨b,hb,e⟩ := rev k hk
      exact ⟨F.move b hb,e⟩
    short := m.short
    rack := p '' t
    rack_finite := t.finite_toSet.image _
    opens := by
      intro x hx
      obtain ⟨y,hy,z,hz,h⟩ := mem_iUnion₂.mp (ht hx)
      exact ⟨_,⟨y,hy,rfl⟩,z,hz,h⟩
    ε := ε
    pos := hε
    X := X
    ge := hX
    cover := ?_
    bottom := F.bottom
    safe := (⋃ l ∈ A.sleeves, l.safe) ∪ H.foot ''
      (⋃ x ∈ (t : Set H.D), (p x).val '' sphere 0 (p x).r)
    compact := (A.fin.isCompact_biUnion fun l _ => l.safe_compact).union
      ((t.finite_toSet.isCompact_biUnion fun x _ => (isCompact_sphere ..).image_of_continuousOn
        ((p x).cont.mono sphere_subset_closedBall)).image H.local_foot.continuous)
    good := ?_
    radial := m.radial
    boundary := ?_
    disks := ?_
    cusp_safe := ?_
  }⟩⟩
  · rintro _ ⟨x,hx,rfl⟩ z hz
    obtain ⟨u,hu,y,e,hy⟩ := hcover _ (memK x hx z hz)
    exact ⟨F.move u (hB (Or.inl (Or.inr hu))),y,e,
      hy.imp id fun ⟨l,hl,h⟩ => ⟨_,⟨l,hl,rfl⟩,h⟩⟩
  · rintro y (hy|⟨w,hw,rfl⟩)
    · obtain ⟨l,_,hl⟩ := mem_iUnion₂.mp hy
      exact l.safe_clear y hl
    obtain ⟨x,_,z,hz,rfl⟩ := mem_iUnion₂.mp hw
    exact edge (hp x) (mem_sphere_zero_iff_norm.mp hz)
  · rintro _ ⟨x,hx,rfl⟩ z hz
    exact Or.inr ⟨_,mem_iUnion₂.mpr ⟨x,hx,z,mem_sphere_zero_iff_norm.mpr hz,rfl⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hp x).imp
      (fun ⟨hr,a,e,h⟩ => ⟨hr,a,[F.move (g x) (hB (Or.inr ⟨x,hx,rfl⟩))],le_rfl,e,
        h.shrink (low ⟨x,hx⟩)⟩)
      (fun ⟨ha,ho,h⟩ => ⟨ha,ho,h.shrink (low ⟨x,hx⟩)⟩)
  · rintro _ ⟨l,hl,rfl⟩ z hz
    exact Or.inl (mem_iUnion₂.mpr ⟨l,hl,l.safe_mem z hz⟩)

end Hall

public theorem venue (S : DivTable T) {ι : Type} [Finite ι] (V : ι → DivTable T)
    (K : ∀ τ : Emb, Set (T.O.pt τ)) (hK : ∀ τ, IsCompact (K τ)) (τ : Emb) :
    ∃ W : Venue S V, W.scene.τ = τ ∧
      K W.scene.τ ⊆ W.scene.π '' interior W.scene.core := by
  obtain ⟨H⟩ := Hall.exists_hall (T.O.map τ rfl (S.pt Classical.ofNonempty))
  obtain ⟨B,hB,h⟩ := H.shield ((hK τ).image (T.j.continuous_app τ))
    (image_subset_range _ _)
  obtain ⟨m⟩ := H.stamp S
  let n i := (H.stamp (V i)).some
  obtain ⟨A,hA⟩ := H.apron S
    ((m.compact.union (isCompact_iUnion fun i => (n i).compact)).union hB)
  obtain ⟨F,hF,hm,⟨D⟩⟩ := Hall.stadium A m (fun _ h => hA (Or.inl (Or.inl h)))
  have hn (i) : (n i).set ⊆ F.bench :=
    fun _ h => hF (hA (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,h⟩))))
  refine ⟨{
    scene := F.scene
    source := F.mark m hm
    dest := fun i => F.mark (n i) (hn i)
    cov := H.cov
    stadium := D
    goal := fun i => (n i).radial
  },rfl,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := h (mem_image_of_mem _ hx)
  have hB' : B ⊆ F.bench := subset_union_right.trans (hA.trans hF)
  exact ⟨y, interior_mono hB' hy, Hall.j_open.injective e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Propagation
