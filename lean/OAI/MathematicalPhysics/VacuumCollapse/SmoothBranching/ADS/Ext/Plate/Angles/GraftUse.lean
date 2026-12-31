module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles.GraftView
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Simple
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Transfer of patches

Change coordinates for a graft, or a path. Use exact canonicity
of the cotangent lift to transport the integral second argument,
or the energy transport equation up to errors. For the error
estimate on the Cartesian band we need it only on annular band:
apply conicity, using the price of the momentum pullback matrix
(its inverse need not have price zero).

Provides `GraftTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles

set_option autoImplicit false

public section
noncomputable section
open scoped RealArith

section
open ZoomCalc Ultra T.Glide Filter

attribute [local irreducible] High Hol

variable [Zoom] [ArcTheory] {b : Spine K} {w u : ℝ} {z : Pt K} {f g : Fn K}
  (h : b.Regular w)
include h

/-! ## Integral transport -/

theorem drift_chart {z} (hz : z.1 ∈ b.band)
    (hf : HolAt f (qchart b z)) (hg : HolAt g (qchart b z)) :
    drift f g (qchart b z) = drift (f ∘ qchart b) (g ∘ qchart b) z := by
  obtain ⟨u, rfl⟩ : ∃ u, drop u = z := ⟨_, drop_hang z 0⟩
  have hq := qchart_at h hz
  rw [← drop_cot] at hf hg ⊢
  have hgd : HolAt (g ∘ drop) (cot b u) := hg.comp holAt_drop
  rw [← drift_drop hf hg, ← (cot_canonical h (u := u) hz).br_comp (holAt_over hf) hgd]
  rw [drop_cot] at hf hg
  refine Eq.trans ?_ (drift_drop (hf.comp hq) (hg.comp hq))
  rfl

omit h in
lemma eventually_band (hz : z.1 ∈ b.band) : ∀ᶠ y in nhdsZ z, y.1 ∈ b.band :=
  HolAt.id.fst.contAtZ.tendsto (Spine.Regular.band_nhds hz)

theorem mount_germ (hz : z.1 ∈ b.band) (hs : z ∈ slit) (hf : Decks f) :
    (mount b f) ∘ qchart b =ᶠ[nhdsZ z] f := by
  filter_upwards [eventually_band hz, eventually_slit hs] with y hy hy'
  exact mount_chart h hf hy hy'

theorem mount_zero (hz : z.1 ∉ b.tube) (hs : z ∈ slit) (hp : Packed b f) :
    mount b f =ᶠ[nhdsZ z] (fun _ => 0) := by
  filter_upwards [eventually_slit hs, disc_mem_nhdsZ w] with y hy hyz
  by_contra hn
  apply hz
  have e := mount_support h hp hy hn
  rw [disc_prod] at hyz
  apply h.room_tube (h.near_half e)
  rw [disc_eq hyz.1]
  exact mem_disc_self

/-! ## Mounting paths -/

variable {L G : Family K} {m : ℝ} {s : K}

omit h [ArcTheory] in
lemma packed (p : Portable b L) (s : K) (hs : Price 0 s) : Packed b (L s) :=
  ⟨p.decks s hs, p.support s hs⟩

variable [TransferTheory] [FilterTheory]

theorem stream (l : Stream w m L) (p : Portable b L) :
    Stream (1000*w) m (mountPath b L) where
  conic _ hs := degree_one.mp (mount_degree h (packed p _ hs) (Conic.degree (l.conic _ hs)))
  hol := mount_hol h (packed p) (fun s e => (Conic.degree (l.conic s e))) l.hol
  lifts := mount_lift h (packed p) l.lifts_slit
  paid _ hs := mount_paid h (packed p _ hs) (Conic.degree (l.conic _ hs)) (l.paid _ hs)

theorem regular (hf : Regular w f) (p : Packed b f) : Regular (1000*w) (mount b f) :=
  (stream h hf.stream ⟨fun _ _ => p.1, fun _ _ => p.2⟩).regular
    (by rarith [h.width]) (by rarith [h.width]) (s := 0) Price.zero

theorem regular0 (hf : Regular0 w f) (p : Packed b f) : Regular0 (1000*w) (mount b f) where
  nonneg := by rarith [h.width]
  conic := degree_zero.mp (mount_degree h p (Conic0.degree hf.conic))
  paid _ e := (mount_paid h p (Conic0.degree hf.conic) hf.paid _ e).mono (by rarith [h.width])
  hol z hz := by
    have hi := mount_hol h (F := fun _ => f) (fun _ _ => p) (fun _ _ => (Conic0.degree hf.conic))
      (fun x e => (hf.hol _ e.2).comp Hol.id.snd
        (by rw [disc_prod]; exact fun _ d => d.2))
    exact (hi (0, z) ⟨Price.zero, hz⟩).comp ((Hol.const 0).pair Hol.id)
      (by intro x d; rw [disc_prod]; exact ⟨mem_disc_self, d⟩)
  lifts := by
    have hi := mount_lift h (F := fun _ => f) (fun _ _ => p)
      (hf.lifts_slit.comp LiftsOn.id.snd (fun _ e => e.2))
    exact hi.comp ((LiftsOn.const 0).pair LiftsOn.id) (fun _ e => ⟨Price.zero, e⟩)

variable [ElemTheory]

omit h [TransferTheory] [FilterTheory] in
theorem ds_add (l : Stream w m L) (hs : Price 0 s) (hz : z ∈ slit) (f : Fn K) :
    ds (fun t => f + L t) s z = ds L s z := by
  exact ((HolAt.const (f z)).difZ_add (l.holAt_s hs hz) 1).trans
    (by rw [difZ_const, zero_add]; rfl)

theorem error_chart (l : Stream w m L) (k : Stream w m G)
    (p : Portable b L) (q : Portable b G) (hf : Regular u f)
    (hs : Price 0 s) (hz : z ∈ slit) (hb : z.1 ∈ b.band)
    (alt : g =ᶠ[nhdsZ z] f ∘ qchart b ∨ G s =ᶠ[nhdsZ z] fun _ => 0) :
    error (fun t => f + mountPath b L t) (mountPath b G) s (qchart b z) =
      error (fun t => g + L t) G s z := by
  have l' := stream h l p
  have k' := stream h k q
  have hs' := (qchart_slit h hb).mpr hz
  have lift : HolAt (f + mountPath b L s) (qchart b z) :=
    (hf.holAt_slit hs').add (l'.holAt_z hs hs')
  rw [error, error, ds_add l' hs hs', ds_add l hs hz, drift_chart h hb lift (k'.holAt_z hs hs')]
  apply congrArg₂ (· - ·)
  · exact difZ_congr ⟨0, fun t e => mount_chart h
      (p.decks _ (by simpa using hs.add (mem_disc.mp e).price)) hb hz⟩ 1
  · have de := mount_germ h hb hz (q.decks _ hs)
    refine (Simple.drift_congr .rfl de).trans ?_
    rcases alt with eq | zero
    · exact Simple.drift_congr (eq.symm.add (mount_germ h hb hz (p.decks _ hs))) .rfl
    · rw [drift, drift, difZ_congr zero, difZ_congr zero, difZ_const, difZ_const]

theorem paths : MountPaths b w where
  stream := stream h
  error_paid {m L G u _ f g} l k p q hf alt paid s hs z hz := by
    have hzs := band_subset_slit hz
    by_cases hb : z.1 ∈ b.tube
    · obtain ⟨x, hx, rfl⟩ := qchart_onto h hb
      have lift : Stream (max u (1000*w)) (min (-u) m) (fun t => f + mountPath b L t) :=
        (hf.stream.mono (le_max_left _ _) (min_le_left _ _)).add
          ((stream h l p).mono (le_max_right _ _) (min_le_right _ _))
      apply price_from_chart h (Conic.degree (lift.conic_error (stream h k q) hs)) hx hz
      intro y hy hyb
      rw [error_chart h l k p q hf hs (band_subset_slit hyb) hy (alt _ hs _ hyb hy)]
      exact paid _ hs _ hyb
    · have e : (fun t => (f + mountPath b L t) z) = fun _ => f z := by
        ext t; rw [Pi.add_apply, mountPath, mount_empty h hb, add_zero]
      have zero : mountPath b G s =ᶠ[nhdsZ z] (fun _ => 0) :=
        mount_zero h hb hzs (packed q _ hs)
      rw [error, drift, ds, e, difZ_congr zero, difZ_const, difZ_const, sub_zero]
      exact Price.zero

end

section
open ZoomCalc Ultra T.Glide Filter

/-! ## Mounting a graft -/

variable [Zoom] {a : Hall K} {w : ℝ} {p : Frame K} {g : Graft K} {z : Pt K}

local notation "S" => a.ann.toSpine

theorem holAt_phi : HolAt pPhi z :=
  have hi : HolAt (fun z => z) z := HolAt.id
  ((hi.fst.apply 1).mul (hi.snd.apply 1)).sub
    ((hi.fst.apply 2).mul (hi.snd.apply 0))

structure Ready (a : Hall K) (w : ℝ) (p : Frame K) (g : Graft K) : Prop where
  ann : a.ann.Regular w
  graft : g.AnnFit w p a.ann
  q : 1 ≤ p.q
  lo : 0 ≤ p.lo
  hi : p.hi ≤ a.ann.a*a.ann.quiet/2
  inReef : ∀ x, a.ann.Quiet (a.ann.pitch x) → Reef a x

namespace Ready

variable (h : Ready a w p g)
include h

lemma reg : (S).Regular w := h.ann.toRegular

lemma quiet {x : K} (hx : p.Inside (a.ann.x x)) : (S).Quiet x := by
  have iq := inv_nonneg.mpr (zero_le_one.trans h.q)
  have lower : 0 ≤ x - a.ann.pdag := by
    apply (mul_nonneg_iff_of_pos_left h.ann.a.pos).mp
    exact (add_nonneg h.lo iq).trans hx.1
  have upper : x - a.ann.pdag ≤ a.ann.quiet / 2 := by
    apply (mul_le_mul_iff_right₀ h.ann.a.pos).mp
    rw [← mul_div_assoc]
    exact hx.2.trans ((sub_le_self _ iq).trans h.hi)
  rw [Spine.Quiet, abs_lt]
  constructor <;> linarith only [lower, upper, (abs_le.mp h.ann.pdag).1,
    (abs_le.mp h.ann.pdag).2, h.ann.quiet.pos]

lemma near (hz : z ∈ slit) (e : ¬ g.ZeroAt z) : (S).Near (z.1 2) :=
  lt_trans (h.quiet (h.graft.support _ hz e))
    (by linarith only [h.ann.quiet_small, h.ann.quiet.pos])

lemma C : Packed S g.cover :=
  ⟨⟨fun t _ z hz => h.graft.axial z hz t, h.graft.loop_cover⟩,
    fun _ hz e => h.near hz (fun v => e v.1)⟩

lemma H : Packed S g.H :=
  ⟨⟨h.graft.longitude_H, h.graft.loop_H⟩, fun _ hz e => h.near hz (fun v => e v.2.1)⟩

lemma Y : Packed S g.Y :=
  ⟨⟨h.graft.longitude_Y, h.graft.loop_Y⟩, fun _ hz e => h.near hz (fun v => e v.2.2)⟩

variable [ArcTheory]

lemma support (hz : z ∈ slit) (e : ¬ (g.mountIn S).ZeroAt z) :
    p.Inside (a.level z.1) ∧ Reef a z.1 := by
  have ez : z.1 ∈ (S).tube := by
    by_contra hb
    exact e ⟨mount_empty h.reg hb _, mount_empty h.reg hb _, mount_empty h.reg hb _⟩
  obtain ⟨u, hu, rfl⟩ := qchart_onto h.reg ez
  have hs := (qchart_slit h.reg hu).mp hz
  simp only [Graft.ZeroAt, Graft.mountIn, mount_chart h.reg h.C.1 hu hs,
    mount_chart h.reg h.H.1 hu hs, mount_chart h.reg h.Y.1 hu hs] at e
  have hi : p.Inside (a.level (qchart S u).1) := by
    simp only [Hall.level, Ann.level, qchart, h.reg.pitch_chart hu]
    exact h.graft.support _ hs e
  exact ⟨hi, h.inReef _ (h.quiet hi)⟩

lemma full (hz : z ∈ slit) : mount S g.cover z ≠ 1 → mount S g.Y z = 0 := by
  by_cases ez : z.1 ∈ (S).tube
  · obtain ⟨u, hu, rfl⟩ := qchart_onto h.reg ez
    have hs := (qchart_slit h.reg hu).mp hz
    rw [mount_chart h.reg h.C.1 hu hs, mount_chart h.reg h.Y.1 hu hs]
    exact h.graft.full _ hs
  · exact fun _ => mount_empty h.reg ez _

lemma small [ElemTheory] (hz : z ∈ slit) : |mount S g.Y z| ≤ 1 / 10000000 * |pPhi z| := by
  by_cases ez : z.1 ∈ (S).tube
  · obtain ⟨u, hu, rfl⟩ := qchart_onto h.reg ez
    have hs := (qchart_slit h.reg hu).mp hz
    rw [mount_chart h.reg h.Y.1 hu hs, qchart_phi h.reg hu]
    exact h.graft.small _ hs
  · rw [mount_empty h.reg ez, abs_zero]; positivity

lemma low [ElemTheory] {c : K} (hc : c ≤ 1/2) (hz : z ∈ slit) :
    c * |pPhi z| ≤ |pPhi z + mount S g.Y z| := by
  have key := abs_sub (pPhi z + mount S g.Y z) (mount S g.Y z)
  rw [add_sub_cancel_right] at key
  linarith only [key, h.small hz, abs_nonneg (pPhi z),
    mul_le_mul_of_nonneg_right hc (abs_nonneg (pPhi z))]

variable [TransferTheory] [FilterTheory]

lemma inscribe {r : Hy Stamp} {b : Hy (Ann ℝ)} (hl : a.ann.Link b) (i : Inscribed r w g) :
    Inscribed (mountStamp b.toSpine r) (1000*w) (g.mountIn S) := by
  intro d hd t s he hs
  have hd' : w < d := by rarith [h.ann.width, hd]
  have hf : Film S b.toSpine := ⟨hl.pitch, hl.chart, hl.wide, hl.p₀⟩
  have hp := h.ann.width.trans_lt hd'
  obtain ⟨ic, ih, iy⟩ := i d hd' t s he hs
  exact ⟨view h.reg hf hs he hp hd'.le h.C ic,
    view h.reg hf hs he hp hd'.le h.H ih, view h.reg hf hs he hp hd'.le h.Y iy⟩

lemma good : (g.mountIn S).Good (1000*w) p where
  regular_cover := regular0 h.reg h.graft.regular_cover h.C
  regular_H := regular h.reg h.graft.regular_H h.H
  regular_Y := regular h.reg h.graft.regular_Y h.Y
  time_cover := mount_time h.reg h.C.1 h.graft.time_cover
  time_H := mount_time h.reg h.H.1 h.graft.time_H
  time_Y := mount_time h.reg h.Y.1 h.graft.time_Y
  full _ := h.full

variable [ElemTheory]

lemma integral (hz : z ∈ slit) :
    drift (mount S g.H) (pPhi + mount S g.Y) z = 0 := by
  by_cases ez : z.1 ∈ (S).tube
  · obtain ⟨u, hu, rfl⟩ := qchart_onto h.reg ez
    have hs := (qchart_slit h.reg hu).mp hz
    have phi : pPhi ∘ qchart S =ᶠ[nhdsZ u] Graft.pen :=
      (eventually_band hu).mono fun _ => qchart_phi h.reg
    refine (drift_chart h.reg hu (h.good.regular_H.holAt_slit hz)
      (holAt_phi.add (h.good.regular_Y.holAt_slit hz))).trans ?_
    exact (Simple.drift_congr (mount_germ h.reg hu hs h.H.1)
      (phi.add (mount_germ h.reg hu hs h.Y.1))).trans (h.graft.integral _ hs)
  · have ey : pPhi + mount S g.Y =ᶠ[nhdsZ z] pPhi :=
      (mount_zero h.reg ez hz h.Y).mono fun _ e => by rw [Pi.add_apply, e, add_zero]
    exact (Simple.drift_congr (mount_zero h.reg ez hz h.H) ey).trans (Simple.drift_blank z)

theorem ok (μ c : K) (hc : c ≤ 1/2) : (g.mountIn S).OK (1000*w) p a μ c where
  toGood := h.good
  axial _ hz t := mount_rot h.reg h.C.1 t (fun z e => h.graft.axial z e t) hz
  spin_H := (coordinates h.reg).mount_spin h.H.1 h.graft.spin_H
  spin_Y := (coordinates h.reg).mount_spin h.Y.1 h.graft.spin_Y
  support _ := h.support
  integral _ hz := h.integral hz.1
  low _ hz := h.low hc hz.1

end Ready

omit [Zoom] in
theorem theory [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] : GraftTheory where
  coordinates h := coordinates h
  mount_paths h := paths h
  mount_graft ha hl q lo hi reef g i :=
    let h := Ready.mk ha g q lo hi reef
    ⟨h.ok, h.inscribe hl i⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Plate.Angles.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Angles
