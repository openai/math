module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Reel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ferries
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Refill

/-!
# Splicing reels and transferring stamps

Manipulating the certificates of `Reel.lean`:

* `Alike` and `Sync` (exact agreement), times and sites.
* Transferring across such agreement or restricting to a shorter
  interval. In particular `Reel.Sync.phase` to transfer a `Phase`
  certificate between reels. The resulting equations are still
  witnessed by local readers.
* `Switch.phase`: reel certified on two overlapping stages is good
  on the whole interval, multiplying trajectory costs. Crucial for
  splicing solutions in terminal units, coming from very different
  solvers (e.g. long and short flight; A14–17 of Paper II).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale] {I J : Set 𝓡}

/-! ## Times, sites and exact agreement -/

section

theorem nodes_mono (sub : I ⊆ J) : nodes I ⊆ nodes J :=
  fun _ h => sub h

theorem sites_mono (sub : I ⊆ J) : sites I ⊆ sites J :=
  fun _ h => ⟨sub h.1, h.2⟩

theorem base_mono [Params] (sub : I ⊆ J) : base I ⊆ base J :=
  fun _ h => ⟨sub h.1, h.2⟩

theorem nodes_open (hi : IsOpen I) : IsOpen (nodes I) :=
  hi.preimage continuous_fst.fst

theorem sites_open (hi : IsOpen I) : IsOpen (sites I) :=
  (hi.preimage continuous_fst.fst.fst.fst).inter ((yBand.isOpen_dom.preimage
    continuous_fst.snd).inter (qBand.isOpen_dom.preimage continuous_snd))

variable {n : Node}

theorem inner_mem (hn : n ∈ nodes I) :
    ((n, 0), Strip.lf.start) ∈ sites I :=
  ⟨hn, zero_mem_yBand, Strip.lf.start_mem⟩

theorem outer_mem (hn : n ∈ nodes I) :
    ((n, 0), Strip.rf.stop) ∈ sites I :=
  ⟨hn, zero_mem_yBand, Strip.rf.stop_mem⟩

theorem sites_dx {s} (hs : s ∈ sites I) (x : 𝓡) :
    s + ((((0, x), 0), 0), 0) ∈ sites I := by
  simpa only [sites, mem_ofPred, Site.t, Node.t, Site.node, Site.y, Site.q,
    Prod.fst_add, Prod.snd_add, add_zero] using hs

theorem sites_da {s} (hs : s ∈ sites I) (a : 𝓡) :
    s + (((0, a), 0), 0) ∈ sites I := by
  simpa only [sites, mem_ofPred, Site.t, Node.t, Site.node, Site.y, Site.q,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, add_zero] using hs

variable {P Q R : Pic}

namespace Pic.Alike

theorem refl : P.Alike I P := fun _ _ _ _ => rfl

theorem symm (h : P.Alike I Q) : Q.Alike I P :=
  fun b i => (h b i).symm

theorem trans (h : P.Alike I Q) (k : Q.Alike I R) : P.Alike I R :=
  fun b i => (h b i).trans (k b i)

theorem mono (h : P.Alike I Q) (sub : J ⊆ I) : P.Alike J Q :=
  fun b i => (h b i).mono (sites_mono sub)

theorem of_singletons (h : ∀ t ∈ I, P.Alike {t} Q) : P.Alike I Q :=
  fun b i _ hs => h _ hs.1 b i ⟨rfl, hs.2⟩

theorem rim (h : P.Alike I Q) (hn : n ∈ nodes I) :
    ∀ s, P.rim s n = Q.rim s n
  | .inner => h .inner .lf (inner_mem hn)
  | .outer => h .outer .rf (outer_mem hn)

end Pic.Alike

variable [EmissionCurve]

namespace Pic.Sync

theorem refl : P.Sync I P :=
  ⟨.refl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem symm (h : P.Sync I Q) : Q.Sync I P :=
  ⟨h.alike.symm, fun ht => (h.inc ht).symm, fun s _ ht => (h.branch s ht).symm,
    fun ht => (h.vac ht).symm⟩

theorem trans (h : P.Sync I Q) (k : Q.Sync I R) : P.Sync I R :=
  ⟨h.alike.trans k.alike, fun ht => (h.inc ht).trans (k.inc ht),
    fun s _ ht => (h.branch s ht).trans (k.branch s ht),
    fun ht => (h.vac ht).trans (k.vac ht)⟩

theorem mono (h : P.Sync I Q) (sub : J ⊆ I) : P.Sync J Q :=
  ⟨h.alike.mono sub, fun ht => h.inc (sub ht), fun s _ ht => h.branch s (sub ht),
    fun ht => h.vac (sub ht)⟩

theorem of_singletons (h : ∀ t ∈ I, P.Sync {t} Q) : P.Sync I Q :=
  ⟨.of_singletons (fun t ht => (h t ht).alike), fun ht => (h _ ht).inc rfl,
    fun s _ ht => (h _ ht).branch s rfl, fun ht => (h _ ht).vac rfl⟩

theorem select (f : 𝓡 → Pic) (t : 𝓡) : (Pic.select f).Sync {t} (f t) := by
  constructor
  · intro b i s hs
    obtain rfl : s.t = t := hs.1
    rfl
  · rintro _ rfl
    rfl
  · rintro _ _ rfl _ _
    rfl
  · rintro _ rfl _ _
    rfl

end Pic.Sync

omit [EmissionCurve] in
theorem Pic.Within.tube (h : P.Within I) (hn : n ∈ nodes I) :
    ∀ s, n.atHeight (P.rim s n).h ∈ ChamberSolution.tube
  | .inner => h .inner .lf _ (inner_mem hn)
  | .outer => h .outer .rf _ (outer_mem hn)

theorem Pic.Sync.total (h : P.Sync I Q) (w : P.Within I) (hn : n ∈ nodes I)
    (F : Frame) (s) :
    P.total F s n = Q.total F s n := by
  rw [Pic.total, Pic.total, h.branch s hn (w.tube hn s), h.inc hn,
    Pic.bank, Pic.bank, h.alike.rim hn]

namespace Reel.Sync

variable [Params]
variable {f g j : Reel}

theorem refl : f.Sync I f := fun _ _ => .refl

theorem symm (h : f.Sync I g) : g.Sync I f :=
  fun σ hσ => (h σ hσ).symm

theorem trans (h : f.Sync I g) (k : g.Sync I j) : f.Sync I j :=
  fun σ hσ => (h σ hσ).trans (k σ hσ)

theorem mono (h : f.Sync I g) (sub : J ⊆ I) : f.Sync J g :=
  fun σ hσ => (h σ hσ).mono sub

theorem of_singletons (h : ∀ t ∈ I, f.Sync {t} g) : f.Sync I g :=
  fun σ hσ => .of_singletons (fun t ht => h t ht σ hσ)

end Reel.Sync

end

/-! ## Restrictions and transfer -/

section
variable {P Q : Pic}
variable {F : Frame}

theorem Pic.Auth.transfer {a}
    (auth : P.Auth F I a) (sub : J ⊆ I) (eq : P.Alike J Q)
    (vac : ∀ s, EqOn (P.total F s) (Q.total F s) (nodes J)) :
    Q.Auth F J a := by
  cases auth with
  | of_tells h =>
    exact .of_tells { h with
      valid := {
        mem := h.valid.mem.mono_left (nodes_mono sub)
        dh k f _ hn := h.valid.dh k f (nodes_mono sub hn)
        dhL b i k f _ hs := h.valid.dhL b i k f (sites_mono sub hs)
        dq b i f _ hs := h.valid.dq b i f (sites_mono sub hs)
      }
      maps := h.maps.mono_left (nodes_mono sub)
      wall hn := h.wall (nodes_mono sub hn)
      weight b i _ hs := h.weight b i (sites_mono sub hs)
      cell b i _ hs := by rw [h.cell _ _ (sites_mono sub hs), eq b i hs]
      traceφ s _ hn := by rw [h.traceφ s (nodes_mono sub hn), vac s hn]
      traceV s _ hn := by rw [h.traceV s (nodes_mono sub hn), vac s hn]
    }

variable {C D : ℝ}

theorem Pic.Dense.transfer (h : P.Dense I C) (eq : P.Alike J Q)
    (sub : J ⊆ I) (le : C ≤ D) : Q.Dense J D where
  positive b i _ hs := eq b i hs ▸ h.positive b i (sites_mono sub hs)
  lower b i _ hs := eq b i hs ▸ (h.lower b i (sites_mono sub hs)).trans le
  sign b i _ hs := eq b i hs ▸ h.sign b i (sites_mono sub hs)

theorem Pic.Dense.mono (h : P.Dense I C) (sub : J ⊆ I) (le : C ≤ D) :
    P.Dense J D := h.transfer .refl sub le

theorem regular_patch_drift : Regular Patch.drift := by
  have r := (RegularOn.id (S := (univ : Set (Patch 𝓡)))).fst.fst.fst
  exact RegularOn.vec3 r.fst r.snd.fst r.snd.snd

theorem reg_drift {b i} (h : RegularOn (P.cell b i) (sites I)) {y} (hy : y ∈ yBand.dom) :
    RegularOn (Function.uncurry (P.drift b i y)) (I ×ˢ qBand.space) :=
  regular_patch_drift.comp (h.comp (reg_ofVec y _) (fun _ hx => ⟨hx.1, hy, hx.2⟩))
    (mapsTo_univ _ _)

variable [Params] [Skyline] {R : 𝓡 → ℝ}
variable {k : 𝓡}

theorem Pic.Stamp.mono (h : P.Stamp F R I k C)
    (sub : J ⊆ I) (le : C ≤ D) : P.Stamp F R J k D where
  auth t ht := h.auth t (sub ht)
  reg b i := (h.reg b i).mono (sites_mono sub)
  heavy b i _ hs := h.heavy b i (sites_mono sub hs)
  light b i _ hs := h.light b i (sites_mono sub hs)
  meridian b i _ hs := h.meridian b i (sites_mono sub hs)
  angle b i _ hs := h.angle b i (sites_mono sub hs)
  quiet b i _ hs := h.quiet b i (sites_mono sub hs)
  marker b i _ hs := h.marker b i (sites_mono sub hs)
  ferries b i _ hy := (h.ferries b i hy).mono sub le

theorem Pic.Stamp.transfer (h : P.Stamp F R I k C) (hi : Run I)
    (eq : P.Alike I Q)
    (vac : ∀ s, EqOn (P.total F s) (Q.total F s) (nodes I)) :
    Q.Stamp F R I k C where
  auth t ht := by
    obtain ⟨J, hj, tj, ha⟩ := h.auth _ ht
    exact ⟨J ∩ I, hj.inter hi.isOpen, ⟨tj, ht⟩, ha.transfer inter_subset_left
      (eq.mono inter_subset_right) (fun s => (vac s).mono (nodes_mono inter_subset_right))⟩
  reg b i := (h.reg b i).congr (eq.symm b i)
  heavy b i _ hs := (h.heavy b i hs).congr
    ((eq.symm b i).eventuallyEq_of_mem ((sites_open hi.isOpen).mem_nhds hs))
  light b i _ hs := (h.light b i hs).congr
    (((eq.symm b i).eventuallyEq_of_mem ((sites_open hi.isOpen).mem_nhds hs)).fun_comp _)
  meridian b i _ hs := by rw [← eq _ _ hs, ← eq _ _ (sites_dx hs _), h.meridian _ _ hs]
  angle b i _ hs := by rw [← eq _ _ hs, ← eq _ _ (sites_da hs _), h.angle _ _ hs]
  quiet b i _ hs := eq b i hs ▸ h.quiet b i hs
  marker b i _ hs := eq b i hs ▸ h.marker b i hs
  ferries b i _ hy := (h.ferries b i hy).congr hi.ord fun _ hx =>
    congrArg Patch.drift (eq b i ⟨hx.1, hy, hx.2⟩)

end

variable {f g : Reel} {C D E : ℝ}

section
variable [Params] [EmissionCurve] [EmissionCurve.Props]

private theorem valid (o : OpenRep I) : (EmissionCurve.collar (base I)).Valid :=
  EmissionCurve.Track.valid (o.prod open_disk)

theorem Reel.Sync.clear [FarApart] (e : f.Sync I g)
    (h : g.Clear (EmissionCurve.collar (base J)) g.vac) (sub : I ⊆ J) (o : OpenRep I) :
    f.Clear (EmissionCurve.collar (base I)) f.vac := by
  have inc {p} (hp : p ∈ base I) (x) : f.inc (p, x) = g.inc (p, x) :=
    congrFun ((e _ (disk_loose hp.2)).inc hp.1) _
  have vac : EqOn f.vac g.vac (base I ×ˢ outside) := fun _ hx =>
    (e _ (disk_loose hx.1.2)).vac hx.1.1 hx.2
  have v := valid o
  have b := base_mono sub
  have reg := (h.reg.mono (prod_mono_left b)).congr (fun _ hx => inc hx.1 _)
  refine ⟨reg, ⟨reg.mono ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨ha.1, trivial⟩
  · rintro _ _ ⟨⟨p, x⟩, hx, eq⟩
    cases eq
    simp_rw [inc (p := p) hx.1]
    exact h.harmonic.harm ⟨(p, x), ⟨b hx.1, hx.2⟩, rfl⟩
  · refine Gap.Collar.Good.congr v (Gap.Collar.Good.restrict h.good b) vac ?_
    intro s x hx
    refine (e _ (disk_loose hx.1.2)).branch s hx.1.1 ?_
    change |x.2 2| < _
    simpa only [sub_zero] using (show |x.2 2 - 0| < EmissionCurve.width from hx.2)
  · intro p hp
    have m := v.eventually_beyond v.center v.center hp
    rw [Gap.Collar.beyond_same] at m
    exact (h.decay _ (b hp)).congr' (m.mono fun _ hx => congrArg Prod.snd (vac hx).symm)

/-- Transfer a phase across exact agreement. -/
theorem Reel.Sync.phase [FarApart] [Skyline] (e : f.Sync I g)
    (h : g.Phase J C) (sub : I ⊆ J) (o : OpenRep I) (ord : I.OrdConnected) :
    f.Phase I C where
  stamp σ hσ :=
    have w : (g σ).Within I := fun b i s hs => h.within σ hσ b i s (sites_mono sub hs)
    ((h.stamp σ hσ).mono sub le_rfl).transfer ⟨o.isOpen, ord⟩ (e.symm σ hσ).alike
      (fun _ _ hn => (e.symm σ hσ).total w hn ..)
  rig b i _ hs := (h.rig b i (sites_mono sub hs)).congr fun _ hσ => (e.symm _ hσ).alike b i hs
  crisp σ hσ b i s hs := (h.crisp σ hσ b i s (sites_mono sub hs)).congr
    (((e σ hσ).alike b i).eventuallyEq_of_mem
      ((sites_open o.isOpen).mem_nhds hs) |>.fun_comp _)
  narrow σ hσ b i s hs := (e.symm _ hσ).alike b i hs ▸ h.narrow σ hσ b i s (sites_mono sub hs)
  clear := e.clear h.clear sub o

end

/-! ## Joining stages -/

variable {K : Set 𝓡} {c : 𝓡}

/-- Two windows of a run. They cover and are open so there is
actual overlap around the switch (if both sides are used). -/
structure Switch (I : Set 𝓡) (c : 𝓡) (J K : Set 𝓡) : Prop where
  left : OpenRep I
  right : OpenRep J
  left_ord : I.OrdConnected
  right_ord : J.OrdConnected
  out_ord : K.OrdConnected
  left_sub : I ⊆ K
  right_sub : J ⊆ K
  before : K ∩ Iic c ⊆ I
  after : K ∩ Ici c ⊆ J

namespace Switch

variable (sw : Switch I c J K)
include sw

theorem union : K = I ∪ J :=
  Subset.antisymm (fun t ht => (le_total t c).imp
    (fun h => sw.before ⟨ht, h⟩) (fun h => sw.after ⟨ht, h⟩))
    (union_subset sw.left_sub sw.right_sub)

theorem cover {t} (ht : t ∈ K) : t ∈ I ∨ t ∈ J := sw.union.subset ht

theorem sites_cover {s} (hs : s ∈ sites K) : s ∈ sites I ∨ s ∈ sites J :=
  (sw.cover hs.1).imp (fun h => ⟨h, hs.2⟩) (fun h => ⟨h, hs.2⟩)

theorem out : OpenRep K := sw.union.symm ▸ sw.left.union sw.right

variable [Params]

/-- Most certificates on cells are germ properties; we also need
to glue regularity and check the multiplicative ferry cost. -/
theorem stamps [Skyline] {F R} {P : Pic} {k}
    (hf : P.Stamp F R I k C) (hg : P.Stamp F R J k D)
    (hc : 1 ≤ C) (hd : 1 ≤ D) (le : C * D ≤ E) : P.Stamp F R K k E := by
  have hr b i : RegularOn (P.cell b i) (sites K) :=
    regularOn_of_pull_cover₂ (sites_open sw.out.isOpen).uniqueDiffOn
      NearlyInternalOn.id.fst.fst.fst.fst continuous_fst.fst.fst.fst.continuousOn
      sw.left sw.right (fun _ h => sw.cover h.1)
      ((hf.reg b i).mono fun _ h => ⟨h.2, h.1.2⟩)
      ((hg.reg b i).mono fun _ h => ⟨h.2, h.1.2⟩)
  refine {
    auth t ht := (sw.cover ht).elim (hf.auth t) (hg.auth t)
    reg := hr
    heavy b i _ hs := (sw.sites_cover hs).elim (hf.heavy b i) (hg.heavy b i)
    light b i _ hs := (sw.sites_cover hs).elim (hf.light b i) (hg.light b i)
    meridian b i _ hs := (sw.sites_cover hs).elim (hf.meridian b i) (hg.meridian b i)
    angle b i _ hs := (sw.sites_cover hs).elim (hf.angle b i) (hg.angle b i)
    quiet b i _ hs := (sw.sites_cover hs).elim (hf.quiet b i) (hg.quiet b i)
    marker b i _ hs := (sw.sites_cover hs).elim (hf.marker b i) (hg.marker b i)
    ferries := ?_
  }
  intro b i y hy
  exact (((hf.ferries b i hy).mono sw.before le_rfl).glue
    ((hg.ferries b i hy).mono sw.after le_rfl)
    sw.out_ord sw.out.isOpen (reg_drift (hr b i) hy) hc hd).mono .rfl le

variable [EmissionCurve] [EmissionCurve.Props]

theorem clear (h : f.Clear (EmissionCurve.collar (base I)) f.vac)
    (k : f.Clear (EmissionCurve.collar (base J)) f.vac) :
    f.Clear (EmissionCurve.collar (base K)) f.vac := by
  have eq : base K = base I ∪ base J := by rw [sw.union]; exact union_prod
  have l := sw.left.prod open_disk
  have r := sw.right.prod open_disk
  have reg : RegularOn f.inc (base K ×ˢ univ) := by
    rw [eq, union_prod]
    exact h.reg.union k.reg (l.prod .univ) (r.prod .univ)
  refine ⟨reg, ⟨reg.mono ?_, ?_⟩, Gap.Collar.Good.glue (valid sw.out) l r eq h.good k.good, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨ha.1, trivial⟩
  · rintro _ _ ⟨a, ha, e⟩
    rcases eq ▸ ha.1 with hp | hp
    · exact h.harmonic.harm ⟨a, ⟨hp, ha.2⟩, e⟩
    · exact k.harmonic.harm ⟨a, ⟨hp, ha.2⟩, e⟩
  · exact fun _ hp => Or.elim (eq.subset hp) (h.decay _) (k.decay _)

/-- If a reel matches two inputs on respective windows and the
windows meet, the whole reel is good. We allow the certificate
for the first window to be given on a larger interval. -/
theorem phase [Skyline] [FarApart] {I'} {j : Reel}
    (hf : f.Phase I' C) (hg : g.Phase J D) (sub : I ⊆ I')
    (ef : j.Sync I f) (eg : j.Sync J g)
    (hc : 1 ≤ C) (hd : 1 ≤ D) (le : C * D ≤ E) :
    j.Phase K E :=
  have l := ef.phase hf sub sw.left sw.left_ord
  have r := eg.phase hg .rfl sw.right sw.right_ord
  { stamp := fun σ hσ => sw.stamps (l.stamp σ hσ) (r.stamp σ hσ) hc hd le
    rig := fun b i _ hs => (sw.sites_cover hs).elim (l.rig b i) (r.rig b i)
    crisp := fun σ hσ b i s hs =>
      (sw.sites_cover hs).elim (l.crisp σ hσ b i s) (r.crisp σ hσ b i s)
    narrow := fun σ hσ b i s hs =>
      (sw.sites_cover hs).elim (l.narrow σ hσ b i s) (r.narrow σ hσ b i s)
    clear := sw.clear l.clear r.clear }

end Switch

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
