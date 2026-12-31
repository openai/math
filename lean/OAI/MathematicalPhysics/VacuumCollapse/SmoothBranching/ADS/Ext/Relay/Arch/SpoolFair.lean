module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolColumns

/-!
# Fringe width and rendering

We prove the microanalytic estimates to implement the focus
tuning and chirp formula in the arch launches. Local along a
single trajectory, joint with a spectator; and also global
fields.

The last section implements the renderer that supplies all
fields, using a real witness for the band, metric, pendant,
scale data. As a consequence we get the global joint liftability
as well. The formulas in `Loom.Raw` use the real derivative
reconstruction procedure at a supplied fine scale; we verify
modeling for all representatives under our hypotheses (`Stamp`).

The estimates work also where labels need not be active, using
the reserve. We also establish locality of these formulas under
the clock-longitude and hemisphere deck action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Probe ZoomCalc.ZDiff KArith Ultra.Auction

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

open Geod.Round Tally Lookout Turnover

variable [Request] [Design] [Block] [Zoom]

attribute [local price_def] Forge.fee Forge.Room Geod.fee Rack.toll

namespace Loom
variable (r : Loom)

abbrev reserve (l : Launch K) := r.w.reserve (l 2)
abbrev setting (g) := r.w.setting r.pendant g
abbrev lengthSq (g) := r.w.lengthSq r.pendant g

def throw (g) (l) := r.reserve l * r.lever g l 1
def length (g) (l) := r.lengthSq g l (r.lever g l)
def pair (g) (l) := tails r.f.width (r.lever g l)
def Q := r.f.d^s 614
def P₀ := r.f.d^s 613

/-- Dependent fields, before clamping. -/
def cargo (g) (l) := (r.setting g l, Chirp.q (r.pair g l) r.Q,
  Chirp.p (r.pair g l) r.Q r.P₀)

theorem cargo_narrow (g l) :
    (r.spool g).dependent l = r.cargo g (r.narrow l) := rfl

/-- Inputs to calculate the focus width at a hinge. -/
structure Entry (G : K → Background K) (v : K) (l : Launch K) (k : ℝ) : Prop where
  aloft : r.Aloft (G v)
  atLabel : |l 2| ≤ r.f.range
  rich : r.base ≤ k
  packet : FairZ k (v,(l,0)) (fun x =>
    let d := r.paint (G x.1)
    (d.Z x.2 - r.hinge l, d.g (d.Z x.2)))

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI]
variable {G : K → Background K} {v : K} {l : Launch K} {k : ℝ}

theorem entry (hc : r.Cycle G) (hf : r.Aloft (G v)) (hl : |l 2| ≤ r.f.range)
    (hb : r.Broad G k v (r.align (l,0))) :
    r.Entry G v l (Geod.fee (r.toll k)) := by
  obtain ⟨⟨_,p⟩,j⟩ := r.paint_joint hc (r.inside_run (r.hinge_run hl)) hb le_rfl
  have h := ShootAPI.ride_joint (d := fun t => r.paint (G t)) (v := v) p j
  rw [r.paint_hinge] at h
  exact ⟨hf,hl, by price [r.base0], h.fst.fst.pair h.snd⟩

namespace Entry
variable {r} (h : r.Entry G v l k)
include h

omit [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI] in
theorem nn : 0 ≤ k := h.packet.nonneg

/- Get variation in a label/time direction from the joint packet. -/

omit [AxK.Theory] [GenericTheory] [ShootAPI] in
theorem field {u : K × Coord K → Coord K} {p}
    (hu : FairZ p (v,(l,0)) u) :
    FairZ (2*k+p) (v,(l,0)) (fun x => difZ (r.paint (G x.1)).Z x.2 (u x)) := by
  apply (h.packet.fst.dif_fair ((FairZ.zero.mono hu.nonneg).pair hu)).congr
  rintro ⟨z,y⟩ hy
  let f := fun x : K × Coord K => (r.paint (G x.1)).Z x.2 - r.hinge l

  have m : HolAt f (z,y) :=
    (h.packet.fst.center (disc_anti (by price [h.nn,hu.nonneg]) hy)).holAt
  have e : (r.paint (G z)).Z = fun a => f (z,a) + r.hinge l :=
    funext (fun _ => (sub_add_cancel ..).symm)
  change difZ f _ (0, u (z,y)) = difZ (r.paint (G z)).Z y (u (z,y))
  rw [e]
  conv_rhs => zdiff [id m]
  rw [add_zero]

omit [AxK.Theory] [ShootAPI] in
theorem jac : FairZ (2*k) (v,(l,0)) (fun x => r.P (G x.1) x.2) := by
  apply FairZ.matrix (by price [h.nn])
  intro i j
  have hu : Price 0 (Wing.unit j) := flat ((unit_size j).trans (by karith))
  have q := h.field (FairZ.const₀ hu)
  rw [add_zero] at q
  apply (q.apply i).congr
  intro x _
  exact (congrFun (guide_J (r.paint (G x.1)) x.2 j) i).symm

theorem J_inv : FairZ (17*k) (v,l) (fun x => (r.P (G x.1) (x.2,0))⁻¹) := by
  have low := (r.floor ((show r.f.d^s 626.6 ≤ r.f.d^s 611.2 by rodprobe r.h.ruler).trans
    (r.P_det h.aloft (r.hinge_run h.atLabel)))).mono h.rich
  have q := h.jac.matrix_inv low
  rw [Fintype.card_fin, Nat.cast_ofNat, show 2*(4*(2*k))+k=17*k by ring] at q
  exact q.pull (g := fun x : K × Launch K => (x.1,(x.2,(0 : K))))
     (Hol.id.fst.pair (Hol.id.snd.pair (Hol.const 0)))
    (fun _ hy => hy.fst.pair (hy.snd.pair (by rw [sub_self]; exact High.zero)))

omit [ArcTheory] [GenericTheory] [ShootAPI] in
theorem cost : FairZ k l (fun y => r.pendant.cost (y 2)) := by
  have hl := r.range_thin h.atLabel
  refine FairZ.mono ⟨r.base0,(r.post_hol (r.thin_here hl)).fst, fun y hy => ?_⟩ h.rich
  have c := r.cost (r.here_disc hl le_rfl hy)
  zprice +sign [r.base0,c.1,c.2]

omit [ShootAPI] in
theorem radial : FairZ (2*k) l (fun y => dr (r.hinge y)) := by
  have hl := r.range_thin h.atLabel
  have b : |srad (r.hinge l) - 3| ≤ 0.01 := r.hinge_band (r.thin_here hl)
  have low : Low 0 (srad (r.hinge l)) := by
    apply floorPrice le_rfl
    rodprobe r.h.ruler [b]
  have f : FairZ k l (fun y => r.hinge y - r.hinge l) :=
    (r.line_fair (G v) hl).fst.mono h.rich
  have hol : Hol r.hinge (disc (2*k) l) := (r.post_hol (r.thin_here hl)).snd.fst.mono
    (disc_anti (by price [h.rich,h.nn]))
  refine ⟨by price [h.nn],(hol_dr low).comp hol ?_,fun y _ =>
    (flat ((Compass.dr_size _).trans (by karith))).mono (by price [h.nn])⟩
  have m := f.mapsTo (show -k ≤ 0 by price [h.nn])
  rw [add_zero] at m
  intro y hy
  have q : High 0 ((r.hinge y - r.hinge l) - (r.hinge l - r.hinge l)) := m hy
  rwa [sub_self,sub_zero] at q

theorem arm : FairZ (20*k) (v,l) (fun x => r.lever (G x.1) x.2) := by
  have rad := h.radial.pull (z := (v,l)) Hol.id.snd (fun _ hy => hy.snd)
  have cost' := h.cost.pull (z := (v,l)) Hol.id.snd (fun _ hy => hy.snd)
  have b : FairZ (19*k) (v,l) (fun x => r.back (G x.1) x.2) :=
    (h.J_inv.mulVec rad).mono (by price [])
  apply FairZ.pi'
  intro i; fin_cases i
  · exact (cost'.mul (b.apply 1)).neg.mono (by price [])
  · exact (b.apply 1).mono (by price [h.nn])
  · exact (b.apply 2).mono (by price [h.nn])

theorem extent :
    FairZ (45*k) (v,(l,0)) (fun x => r.length (G x.1) x.2.1 x.2.2) := by
  have a := h.arm.pull (z := (v,(l,(0 : K)))) (Hol.id.fst.pair Hol.id.snd.fst)
    (fun _ hy => hy.fst.pair hy.snd.fst)
  have u := h.field (a.pair (FairZ.zero.mono a.nonneg))
  exact (u.dot (h.packet.snd.mulVec u)).mono (by price [])

theorem rate : FairZ (90*k) (v,l) (fun x => difZ (r.length (G x.1) x.2) 0 1) := by
  let f := fun x : K × Coord K => r.length (G x.1) x.2.1 x.2.2
  have h' : FairZ (45*k) (v,(l,0)) f := h.extent
  have q := (h'.dif (v := (0,(0,1))) (by zprice [])).mono
    (show _ ≤ 90*k by price [])
  let g := fun x : K × Launch K => (x.1,(x.2,(0 : K)))
  have m : MapsTo g (disc (90*k) (v,l)) (disc (90*k) (v,(l,0))) :=
    fun _ hy => hy.fst.pair (hy.snd.pair (by rw [sub_self]; exact High.zero))
  apply (q.pull (g := g) (Hol.id.fst.pair (Hol.id.snd.pair (Hol.const 0))) m).congr
  intro x hx
  have hf : HolAt f (x.1,(x.2,0)) :=
    (h'.center ((m hx).mono (by price [h.nn]))).holAt
  change difZ f _ _ = difZ (fun t => f (x.1,(x.2,t))) 0 1
  conv_rhs => zdiff [id hf]

end Entry

section
omit [GenericTheory] [AxK.Theory] [ArcTheory] [ShootAPI]

theorem values_hol (t) : Hol r.w.values (disc r.base t) :=
  (r.hw.uniform.hol t).mono (disc_anti (by price [r.h.now]))

theorem chi (t) : FairZ r.base t r.w.χ :=
  ⟨r.base0, (r.values_hol t).snd.snd.snd.fst, fun y _ => by
    zprice +sign [r.base0,(r.hw.χ y).1,(r.hw.χ y).2]⟩

theorem reserve_fair (l) : FairZ r.base l r.reserve :=
  ⟨r.base0, (r.hol_values l).snd.snd.snd.snd.snd, fun y _ => by
    have q : r.reserve y ∈ Icc 0 1 := by
      unfold reserve; rodprobe r.h.ruler [r.hw.reserve (y 2)]
    zprice +sign [r.base0,q.1,q.2]⟩

theorem pair_det (g l) : (r.pair g l).det = -(r.lever g l 1 * r.f.μ⁻¹) := by
  simp [pair,tails,Forge.width,Matrix.det_fin_two]
end

section
variable [MatchAPI] {g : Background K}
variable (hf : r.Aloft g) (hl : |l 2| ≤ r.f.range)
include hf hl

theorem pair_lower : r.f.d^s 612 ≤ |(r.pair g l).det| := by
  rw [r.pair_det,abs_neg,abs_mul]
  exact (r.lever_lower hf hl).trans
    (le_mul_of_one_le_right (abs_nonneg _) (by unfold Forge.μ; rodprobe r.h.ruler))

theorem throw_lower : r.f.d^s 625.1 ≤ |r.throw g l| := by
  rw [throw,reserve,abs_mul]
  rodprobe r.h.ruler [r.hw.reserve (l 2),r.lever_lower hf hl]
end

namespace Entry
variable {r} (h : r.Entry G v l k)
include h

theorem drift :
    FairZ (22*k) (v,l) (fun x => difZ r.w.χ (x.2 2) (r.lever (G x.1) x.2 2)) := by
  have c := ((r.chi (l 2)).mono h.rich).dif (v := 1) Price.one
  have w := c.pull (z := (v,l)) (Hol.id.snd.apply 2) (fun _ hx => hx.snd.apply 2)
  apply (((h.arm.apply 2).mul w).mono (show _ ≤ 22*k by price [])).congr
  intro x _
  have e := (r.chi (x.2 2)).holAt.difZ_dir_smul (r.lever (G x.1) x.2 2) 1
  rw [smul_eq_mul,mul_one] at e
  exact e.symm

variable [MatchAPI]

theorem focus : FairZ (200*k) (v,l) (fun x => r.setting (G x.1) x.2) := by
  have t : FairZ (21*k) (v,l) (fun x => r.throw (G x.1) x.2) :=
    ((((r.reserve_fair l).mono h.rich).pull (z := (v,l)) Hol.id.snd
      (fun _ hx => hx.snd)).mul (h.arm.apply 1)).mono (by price [])
  have low : Low k ((r.throw (G v) l)^2) := by
    refine (r.floor ?_).mono h.rich
    rw [abs_pow]
    rodprobe r.h.ruler [r.throw_lower h.aloft h.atLabel]
  have b := h.rate.div (FairZ.const₀ (a := (2:K)) (by zprice [])) (show Low 0 _ by zprice [])
  exact ((b.sub ((h.drift.mul t).mono (by price [h.nn]))).div (t.pow 2) low).mono
    (by norm_num; price [h.nn])

theorem inverse : FairZ (81*k) (v,l) (fun x => (r.pair (G x.1) x.2)⁻¹) := by
  have n : 0 ≤ 20*k := by price [h.nn]
  have f : FairZ (20*k) (v,l) (fun x => r.pair (G x.1) x.2) := by
    apply FairZ.matrix n
    intro i j; fin_cases i <;> fin_cases j
    · exact FairZ.zero.mono n
    · exact h.arm.apply 1
    · exact FairZ.const n
        (((r.floor (x := r.f.μ) (by unfold Forge.μ; rodprobe r.h.ruler)).mono
          (by price [h.rich,h.nn])).inv)
    · exact h.arm.apply 2
  have low : Low k (r.pair (G v) l).det :=
    (r.floor (le_trans (by rodprobe r.h.ruler) (r.pair_lower h.aloft h.atLabel))).mono h.rich
  exact (f.matrix_inv low).mono (by rw [Fintype.card_fin,Nat.cast_ofNat]; price [])

theorem cargo : FairZ (200*k) (v,l) (fun x => r.cargo (G x.1) x.2) := by
  have m {g : Mat2 K} (p : Price 0 g) :
      FairZ (200*k) (v,l) (fun x => mix (r.pair (G x.1) x.2)⁻¹ g) :=
    ((h.inverse.transpose.matMul (FairZ.const₀ p)).matMul h.inverse).mono
      (by price [h.nn])
  have q : Price 0 r.Q := flat (by rw [Cart.size_k,Q]; rodprobe r.h.ruler)
  have p : Price 0 r.P₀ := flat (by rw [Cart.size_k,P₀]; rodprobe r.h.ruler)
  refine h.focus.pair ((m ?_).pair (m ?_)) <;> zprice [id p,id q]
end Entry

/-! ## The clamp -/

section
omit [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI]

theorem cut_fair (l : Launch K) :
    FairZ r.base l (fun y => r.w.cut (y 2)) :=
  ⟨r.base0,(r.hol_values l).snd.snd.snd.snd.fst, fun y _ => by
    have h : |r.w.cut (y 2)| ≤ 1 :=
      (r.hw.cut _).trans (by unfold Forge.range; rodprobe r.h.ruler)
    zprice +sign [id h,r.base0]⟩

theorem narrow_hol (l) : Hol r.narrow (disc r.base l) :=
  hol_triple (Hol.id.apply 0) (Hol.id.apply 1) (r.cut_fair l).hol
end

omit [AxK.Theory] [GenericTheory] [ShootAPI] in
theorem narrow_disc {k u : ℝ} (hk : 0 ≤ k) (hu : k + 2*r.base ≤ u) (l) :
    MapsTo r.narrow (disc u l) (disc k (r.narrow l)) := by
  have h := (r.cut_fair l).mapsTo (q := k) (by price [hk,r.base0])
  intro y hy
  rw [mem_disc,high_pi_iff]
  have p := hy.mono (show k ≤ u by price [hu,r.base0])
  intro i; fin_cases i
  · exact p.apply 0
  · exact p.apply 1
  · exact h (hy.mono (by price [hu]))

abbrev bobbins (G) := r.f.bobbins r.i r.σ G r.w

variable [MatchAPI]

theorem pending {u h} (hc : r.Cycle G) (hf : r.Aloft (G v))
    (hr : Forge.Room r.dw u h) (hb : r.Broad G u v (r.align (r.narrow l,0))) :
    FairZ h (v,l) (fun x => (r.bobbins G x.1).dependent x.2) := by
  have q := (r.entry hc hf (r.narrow_range l) hb).cargo
  let k := 200*Geod.fee (r.toll u)
  have k0 : 0 ≤ k := q.nonneg
  have b : k + 2*r.base ≤ h := by unfold k; price [hr,r.h.now]
  have g : k ≤ h := by price [id b,r.base0]
  /- Pull information at the clamped label back to the requested one. -/
  let n := fun x : K × Launch K => (x.1,r.narrow x.2)
  have m : MapsTo n (disc h (v,l)) (disc k (v,r.narrow l)) :=
    fun _ hy => (hy.fst.mono g).pair (r.narrow_disc k0 b l hy.snd)
  have p : Hol n (disc h (v,l)) :=
    Hol.id.fst.pair ((r.narrow_hol l).comp Hol.id.snd
      (fun _ hy => hy.snd.mono (by price [hr,r.h.now])))
  change FairZ h (v,l) (fun x => r.cargo (G (n x).1) (n x).2)
  exact ⟨k0.trans g,q.hol.comp p m, fun _ hy => (q.bound _ (m hy)).mono (neg_le_neg g)⟩

section
omit [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI] [MatchAPI]

theorem tile_hol (l) : Hol r.w.tile (disc r.base l) :=
  let h := r.hol_values l
  (h.fst.mul (Hol.id.apply 0)).add (h.snd.fst.mul (Hol.id.apply 1))

theorem base_hol (l) : Hol r.w.base (disc r.base l) :=
  ((r.hol_values l).snd.snd.fst.mul (Hol.id.apply 1)).neg
end

theorem packet {u h} (hc : r.Cycle G) (hf : r.Aloft (G v))
    (hr : Forge.Room r.dw u h) (hb : r.Broad G u v (r.align (r.narrow l,0))) :
    Hol (fun x => (r.bobbins G x.1).packet x.2) (disc h (v,l)) := by
  have p := (r.pending hc hf hr hb).hol
  have m : MapsTo Prod.snd (disc h (v,l)) (disc r.base l) :=
    fun _ hy => hy.snd.mono (by price [hr,r.h.now])
  have n : Hol (fun x => r.narrow x.2) (disc h (v,l)) :=
    (r.narrow_hol l).comp Hol.id.snd m
  have d : MapsTo (fun x => r.narrow x.2) (disc h (v,l)) (disc r.base (r.narrow l)) :=
    fun _ hy => r.narrow_disc r.base0 (by price [hr,r.h.now]) l hy.snd
  have a := ((r.post_hol (r.thin_here (r.narrow_thin l))).snd.fst).comp n d
  have b := (r.paint_fair (G v) (r.narrow_thin l)).hol.snd.comp n d

  have t := (r.tile_hol l).comp Hol.id.snd m
  have f := (r.base_hol l).comp Hol.id.snd m
  have g := (r.hol_values l).snd.snd.snd.fst.comp Hol.id.snd m
  exact a.pair (b.fst.pair (b.snd.pair (t.pair (f.pair (g.pair ((Hol.const 0).pair p))))))

end Loom

/-! ## Active affine data -/

namespace Loom
variable (r : Loom) {l y : Launch K} (g : Background K)

/-- Constant coefficients on an active disc. -/
def run (l v : Launch K) := r.w.α (l 2)*v 0 + r.w.β (l 2)*v 1
def slide (l v : Launch K) := -(r.w.slip (l 2)*v 1)

variable (hl : r.active l)
include hl

theorem reserve_eq :
    r.w.β (l 2) - r.w.α (l 2) * r.pendant.cost (l 2) = r.reserve l :=
  (hl _ mem_disc_self).2.2.2.2.1

theorem slip_eq : r.w.χ (l 2) * r.reserve l = r.w.slip (l 2) :=
  (hl _ mem_disc_self).2.2.2.2.2

theorem beta_bound : |r.w.β (l 2)| ≤ 1 := by
  have h := r.reserve_eq hl
  unfold reserve at h
  rodprobe r.h.ruler [id h,r.hw.reserve (l 2), r.hw.α (l 2),r.cost (r.active_here hl)]

theorem slip_bound : |r.w.slip (l 2)| ≤ 11*r.f.d^s 625 := by
  rw [← r.slip_eq hl,reserve]
  rodprobe r.h.ruler [r.hw.reserve (l 2),r.hw.χ (l 2)]

theorem affine (hy : y ∈ disc r.base l) :
    r.w.tile y = r.run l y ∧ r.w.base y = r.slide l y := by
  obtain ⟨_,a,b,c,_⟩ := hl (y 2) ((hy.apply 2).mono (by price [r.h.now]))
  rw [Band.tile,Band.base,a,b,c]
  exact ⟨rfl,rfl⟩

theorem run_price (hy : y ∈ disc r.base l) :
    Price 0 (r.w.tile y - r.w.tile l) := by
  have e : r.w.tile y - r.w.tile l = r.run l (y-l) := by
    rw [(r.affine hl hy).1,(r.affine hl mem_disc_self).1]
    simp only [run,Pi.sub_apply,mul_sub]
    exact add_sub_add_comm ..
  rw [e,run]
  zprice +sign [hy,r.base0,(r.hw.α (l 2)).1,(r.hw.α (l 2)).2,r.beta_bound hl]

theorem slide_price (hy : y ∈ disc r.base l) :
    Price 0 (r.w.base y - r.w.base l) := by
  have e : r.w.base y - r.w.base l = r.slide l (y-l) := by
    rw [(r.affine hl hy).2,(r.affine hl mem_disc_self).2]
    simp only [slide,Pi.sub_apply,mul_sub,neg_sub,sub_neg_eq_add]
    abel
  have b : |r.w.slip (l 2)| ≤ 1 := (r.slip_bound hl).trans (by rodprobe r.h.ruler)
  rw [e,slide]
  zprice +sign [hy,r.base0,id b]

theorem run_dif (v) : difZ r.w.tile l v = r.run l v := by
  have h : r.w.tile =ᶠ[nhdsZ l] r.run l :=
    Filter.eventually_of_mem (disc_mem_nhdsZ _) (fun _ hy => (r.affine hl hy).1)
  rw [difZ_congr h]
  unfold run
  conv_lhs => zdiff
  simp

theorem slide_dif (v) : difZ r.w.base l v = r.slide l v := by
  have h : r.w.base =ᶠ[nhdsZ l] r.slide l :=
    Filter.eventually_of_mem (disc_mem_nhdsZ _) (fun _ hy => (r.affine hl hy).2)
  rw [difZ_congr h]
  unfold slide
  conv_lhs => zdiff
  simp

theorem slope_dot (v) :
    (r.clamp g).j l ⬝ᵥ v = difZ r.w.base l v + r.w.χ (l 2) * difZ r.w.tile l v := by
  rw [r.clamp_j g hl,r.paint_dot,r.slide_dif hl,r.run_dif hl,
    slide,run,factor, ← r.slip_eq hl, ← r.reserve_eq hl]
  ring

theorem slope :
    (r.clamp g).j l = grad3 (r.fringe g).base l +
      (r.fringe g).tilt l • grad3 (r.fringe g).tile l := by
  funext i
  have h := r.slope_dot g hl (Pi.single i 1)
  rw [dotProduct_single,mul_one] at h
  exact h

theorem tile_u : difZ r.w.tile l r.f.width = 0 := by
  rw [r.run_dif hl]
  simp [run,Forge.width]

theorem tile_v : difZ r.w.tile l (r.lever g l) = r.throw g l := by
  rw [r.run_dif hl,run,throw,← r.reserve_eq hl]
  have e : r.lever g l 0 = -(r.pendant.cost (l 2) * r.lever g l 1) := rfl
  rw [e]
  ring

omit hl

variable [ArcTheory]

theorem tilt_dif (l v) :
    difZ (r.fringe g).tilt l v = difZ r.w.χ (l 2) (v 2) := by
  change difZ (fun y : Launch K => r.w.χ (y 2)) l v = _
  conv_lhs => zdiff [(r.chi (l 2)).holAt]

include hl

theorem tilt_lb : 1 ≤ |difZ (r.fringe g).tilt l r.f.width| := by
  let x := l 2
  have k := r.guide (r.active_here hl)
  have hc : HolAt r.pendant.cost x := by
    let y (t) := ![l 0,l 1,t]
    have h : HolAt (fun a : Launch K => r.pendant.cost (a 2)) (y x) := by
      rw [show y x = l from funext (by intro i; fin_cases i <;> rfl)]
      exact ⟨_,k.hol.fst⟩
    exact h.comp (f := y) ⟨0, hol_triple (Hol.const _) (Hol.const _) Hol.id⟩
  have e : (fun t => r.w.χ t * (r.w.β x - r.w.α x * r.pendant.cost t)) =ᶠ[nhdsZ x]
      (fun _ => r.w.slip x) := by
    apply Filter.eventually_of_mem (disc_mem_nhdsZ (Forge.fee r.dw 626.5))
    intro y hy
    obtain ⟨_,a,b,c,p,q⟩ := hl y hy
    change r.w.β y - r.w.α y * r.pendant.cost y = _ at p
    rw [a,b] at p
    change r.w.χ y * (r.w.β (l 2) - _ ) = _
    rw [p,q,c]
  have d := difZ_congr e r.f.μ⁻¹
  conv at d =>
    lhs
    zdiff [(r.chi x).holAt,id hc]
  conv at d => rhs; zdiff
  have q : difZ r.pendant.cost x r.f.μ⁻¹ ∈ Icc (-66) (-63) := by
    rw [show r.f.μ⁻¹ = r.f.μ⁻¹ • (1:K) by simp,hc.difZ_dir_smul,smul_eq_mul,
      ← div_eq_inv_mul]
    exact k.slope
  dsimp [x] at d q
  rw [zero_mul,zero_add,r.reserve_eq hl,reserve] at d
  rw [r.tilt_dif]
  change 1 ≤ |difZ r.w.χ (l 2) r.f.μ⁻¹|
  by_contra! s
  apply (ne_of_gt _ d)
  rodprobe r.h.ruler [id q,id s, r.hw.reserve (l 2), r.hw.χ (l 2),r.hw.α (l 2)]
end Loom

namespace Loom
variable [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI] [MatchAPI]
variable (r : Loom)

theorem ready {G v a u h} (hc : r.Cycle G) (hf : r.Aloft (G v))
    (ha : r.tests a) (hr : Forge.Room r.dw u h)
    (hb : r.Broad G u v (r.align a)) :
    Spool.Ready h (r.bobbins G) v a := by
  have kk : r.toll u ≤ h := by price [hr,r.h.now]
  have k := (max_le_iff.mp kk).2
  have hb0 : r.Broad G u v (r.align (r.narrow a.1,0)) := by
    rw [r.narrow_fixed ha.1,r.at_hinge]
    intro t ht
    change t ∈ uIcc r.i.hinge r.i.hinge at ht
    rw [uIcc_self,mem_singleton_iff] at ht
    subst t
    exact hb _ left_mem_uIcc
  have f := r.pending hc hf hr hb0
  obtain ⟨p,q⟩ := r.clamp_joint hc ha hb kk
  let T := r.w.tile a.1
  let B := r.w.base a.1
  have t : FairZ h a.1 (fun y => r.w.tile y - T) :=
    FairZ.mono ⟨r.base0,(r.tile_hol _).sub (Hol.const _),
      fun _ hy => (r.run_price ha.1 hy).mono (neg_nonpos.mpr r.base0)⟩ k
  have b : FairZ h a.1 (fun y => r.w.base y - B) :=
    FairZ.mono ⟨r.base0,(r.base_hol _).sub (Hol.const _),
      fun _ hy => (r.slide_price ha.1 hy).mono (neg_nonpos.mpr r.base0)⟩ k

  have w : FairZ h (v,a.1) (fun x => (r.fringe (G x.1)).probe T B x.2) := by
    have T' := t.pull (z := (v,a.1)) Hol.id.snd (fun _ hy => hy.snd)
    have B' := b.pull (z := (v,a.1)) Hol.id.snd (fun _ hy => hy.snd)
    have C := ((r.chi (a.1 2)).mono k).pull (z := (v,a.1)) (Hol.id.snd.apply 2)
      (fun _ hy => hy.snd.apply _)
    exact T'.pair (B'.pair (C.pair (f.fst.pair (FairZ.zero.mono t.nonneg))))
  have w' := w.pull (z := a.1) ((Hol.const v).pair Hol.id)
    (fun _ hy => High.pair (by rw [sub_self]; exact High.zero) hy)
  refine ⟨p,⟨w',fun y hy => r.slope _ (r.active_disc ha.1 (hy.mono k)),?_,?_⟩,q,⟨w⟩,f⟩
  · exact dotProduct_zero _
  · change difZ r.w.tile a.1 0 = 0
    rw [r.run_dif ha.1]
    simp [run]

end Loom

theorem Rack.static (r : Rack) {g} (hg : r.Season g) : r.Cycle (fun _ => g) := by
  obtain ⟨u,hw⟩ := hg.width
  obtain ⟨g',hm⟩ := hw.lifts
  exact ⟨fun _ => hg,u, ⟨fun x => g' x.2, fun _ _ _ hx => hm trivial hx.snd⟩,
    fun x => (hw.hol x.2).comp Hol.id.snd (fun _ hy => hy.snd)⟩

theorem Rack.any_broad (r : Rack) {G u} (hw : UniformZ u (Function.uncurry G)) (v a) :
    r.Broad G u v a := fun _ _ => hw.hol _

namespace Loom

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI] [MatchAPI]
variable (r : Loom)

/-- Static ready pair at active launches. -/
theorem prepared {g a} (hf : r.Aloft g) (ha : r.tests a) :
    ∃ h w, (r.clamp g).Ready h w a ∧ (r.fringe g).Ready h (r.clamp g) a.1 := by
  have hc := r.static hf.season
  obtain ⟨u,m⟩ := hc.width
  let h := max (Forge.fee r.dw 627) (10^24 * max u 0)
  have hr : Forge.Room r.dw (max u 0) h :=
    ⟨le_max_right ..,le_max_left ..,le_max_right ..⟩
  have p := r.ready (v := 0) hc hf ha hr
    (fun _ _ => (m.hol _).mono (disc_anti (le_max_left ..)))
  obtain ⟨w,q⟩ := p.guide
  exact ⟨_,w,q,p.fringe⟩
end Loom

/-! ## Locality under rigid motions -/

section
omit [Request] [Design] [Block]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem near_near {x : A} {p : A → Prop} (h : ∀ᶠ y in nhdsZ x, p y) :
    ∀ᶠ z in nhdsZ x, ∀ᶠ y in nhdsZ z, p y :=
  let ⟨k,hk⟩ := mem_nhdsZ.mp h
  Filter.eventually_of_mem (disc_mem_nhdsZ k) (fun _ hz => mem_nhdsZ.mpr
    ⟨k,(disc_subset hz).trans hk⟩)

theorem at_center {x : A} {p : A → Prop} (h : ∀ᶠ y in nhdsZ x, p y) : p x :=
  let ⟨_,hk⟩ := mem_nhdsZ.mp h
  hk mem_disc_self

theorem near_jet [ArcTheory] {x b : A} {f g : A → K4} {m : Motion}
    (hf : HolAt f x) (hg : HolAt g (x+b))
    (e : ∀ᶠ y in nhdsZ x, g (y+b) = m.pos (f y)) :
    ∀ᶠ y in nhdsZ x, ∀ v, difZ g (y+b) v = m.A *ᵥ difZ f y v := by
  have c : HolAt (fun y => y+b) x := HolAt.id.add (HolAt.const _)
  filter_upwards [hf.eventually,c.contAtZ.tendsto.eventually hg.eventually,near_near e]
    with y p q h v

  have d := difZ_congr (f := fun z => g (z+b)) (g := fun z => m.A *ᵥ f z + m.c) h v
  conv at d => lhs; zdiff [id q]
  conv at d => rhs; zdiff [id p]
  simpa using d
end

namespace Loom

variable (r : Loom)

def other (b : Bool) : Loom := { r with σ := b }

theorem setting_eq (g l) : r.setting g l =
    (difZ (r.lengthSq g l (r.lever g l)) 0 1 / 2 -
      difZ r.w.χ (l 2) (r.lever g l 2) * r.throw g l) / (r.throw g l)^2 :=
  rfl
variable [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI] [MatchAPI]
variable {g g' : Background K} {b : Bool} {t z : K} {l : Launch K}
variable (hf : r.Season g) (hg : r.Season g') (hl : r.active l)
variable (he : Echo (motion r.σ b t z) g g' (r.hinge l))
include hf hg hl he

theorem localized_jet :
    let d := r.paint g
    let d' := (r.other b).paint g'
    let m := motion r.σ b t z
    ∀ᶠ x in nhdsZ (l,(0:K)),
      (∀ v, difZ d'.Z (x+(jump t z,0)) v = m.A *ᵥ difZ d.Z x v) ∧
      g (d.Z x) = m.Aᵀ * g' (d'.Z (x+(jump t z,0))) * m.A := by
  intro d d' m
  obtain ⟨u,wu⟩ := hf.width
  obtain ⟨u',wu'⟩ := hg.width
  let k := max (r.toll u) (r.toll u')
  have hl' : (r.other b).thin (l+jump t z) := by
    rw [Rack.thin,add_jump]; exact r.active_thin hl

  obtain ⟨_,p⟩ := r.paint_ready (k := k) hf (r.hinge_inside (r.active_thin hl)) wu
    (le_max_left ..)
  obtain ⟨_,q⟩ : ∃ w, d'.Ready k w ((l,0)+(jump t z,0)) := by
    rw [Prod.mk_add_mk,add_zero]
    exact (r.other b).paint_ready hg ((r.other b).hinge_inside hl') wu' (le_max_right ..)
  have e : Echo m g g' (d.Z (l,0)) := (r.paint_hinge g l).symm ▸ he
  have h : m.Match k d d' (l,0) (jump t z) := by
    refine ⟨motion_det _ _ _ _, (orthogonal_price (motion_iso ..)).mono
      (neg_nonpos.mpr p.wide.nonneg), ⟨r.base,fun y hy => ?_⟩,?_⟩
    · obtain ⟨a,c⟩ := r.h.shift r.i r.σ b t z (r.active_here (r.active_disc hl hy))
      refine ⟨a,c,?_⟩
      simp only [d,d',paint,Band.painted,add_jump]; rfl
    · intro t _
      dsimp only
      rw [zero_mul]
      obtain ⟨j,hj⟩ := mem_nhdsZ.mp e
      exact ⟨j,fun _ hx => hj hx⟩
  have eq : ∀ᶠ x in nhdsZ (l,0), d'.Z (x+(jump t z,0)) = m.pos (d.Z x) :=
    Filter.eventually_of_mem (disc_mem_nhdsZ (Geod.fee k)) (fun x hx => by
      rw [Guide.Z,h.ride p q _ hx]; rfl)
  have f : HolAt d.Z (l,0) := (Rack.hol_ride p).fst

  apply Filter.Eventually.and
  · exact near_jet f (Rack.hol_ride q).fst eq
  · filter_upwards [eq,f.contAtZ.tendsto.eventually e] with x a h
    rwa [a]

theorem localized_point :
    ((r.other b).spool g').dependent (l+jump t z) = (r.spool g).dependent l := by
  let r' := r.other b
  let l' := l+jump t z
  let m := motion r.σ b t z
  let d := r.paint g
  let d' := r'.paint g'
  have h₂ : l' 2 = l 2 := add_jump ..
  have hl' : r'.active l' := by rw [active,h₂]; exact hl
  have hj := r.localized_jet hf hg hl he
  have J : r'.P g' (l',0) = m.A * r.P g (l,0) := by
    have a := (at_center hj).1
    rw [Prod.mk_add_mk,add_zero] at a
    unfold P
    apply Matrix.ext_col
    intro i
    rw [col_mul, guide_J,guide_J]
    exact a _
  have q : r'.hinge l' = m.pos (r.hinge l) := Forge.Strung.shift_pos ..
  have back' : r'.back g' l' = r.back g l := by
    rw [back,J,q,show dr (m.pos (r.hinge l)) = m.A *ᵥ dr (r.hinge l) from motion_dr ..,
      Matrix.mulVec_mulVec,Matrix.mul_inv_rev,mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (motion_det _ _ _ _)), mul_one]
    rfl
  have lev : r'.lever g' l' = r.lever g l := by
    change ![-(r'.pendant.cost (l' 2) * r'.back g' l' 1), r'.back g' l' 1, r'.back g' l' 2] = _
    rw [back',h₂]; rfl

  have len (v) : r'.lengthSq g' l' v =ᶠ[nhdsZ (0 : K)] r.lengthSq g l v := by
    have a : HolAt (fun t => (l,t)) (0:K) := (HolAt.const _).pair HolAt.id
    apply (a.contAtZ.tendsto.eventually hj).mono
    rintro s ⟨df,eq⟩
    rw [Prod.mk_add_mk,add_zero] at df eq
    change ∀ v, difZ d'.Z (l',s) v = m.A *ᵥ difZ d.Z (l,s) v at df
    change g (d.Z (l,s)) = m.Aᵀ * g' (d'.Z (l',s)) * m.A at eq
    change Geod.bil (g' (d'.Z (l',s))) (difZ d'.Z (l',s) (v,0)) (difZ d'.Z (l',s) (v,0)) =
      Geod.bil (g (d.Z (l,s))) (difZ d.Z (l,s) (v,0)) (difZ d.Z (l,s) (v,0))
    rw [eq, df, Geod.bil, Geod.bil, ←Matrix.mulVec_mulVec, ←Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec _ m.Aᵀ _,Matrix.vecMul_transpose]

  change (r'.spool g').dependent l' = _
  rw [cargo_narrow,cargo_narrow,r.narrow_fixed hl,r'.narrow_fixed hl']
  unfold cargo pair
  rw [setting_eq,setting_eq,throw,reserve,lev,difZ_congr (len _),h₂]; rfl

theorem localized :
    ∀ᶠ k in nhdsZ l, ((r.other b).spool g').dependent (k+jump t z) =
      (r.spool g).dependent k := by
  have a := r.hinge_hol (r.active_here hl)
  filter_upwards [a.contAtZ.tendsto.eventually (near_near he),
    disc_mem_nhdsZ r.base] with y e hy
  exact r.localized_point hf hg (r.active_disc hl hy) e

end Loom

/-! ## Rendering -/

namespace Loom.Raw

def unit (i : Fin 4) : Coord ℝ :=
  (fun j => if j.castSucc = i then 1 else 0, if 3 = i then 1 else 0)

variable (τ : ℝ) (w : Band ℝ) (p : Pendant ℝ) (g : Background ℝ)

/-- Render the position and then its differential. -/
def Z (a : Coord ℝ) := (Geod.Raw.ride τ (w.painted p g) a).1
def dZ := Render.difZ τ (Z τ w p g)

def jac (l : Launch ℝ) : Mat4 ℝ := Matrix.of fun i j => dZ τ w p g (l,0) (unit j) i

def arm (l : Launch ℝ) :=
  let a := (jac τ w p g l)⁻¹ *ᵥ Ax.dr (p.q l)
  ![-(p.cost (l 2) * a 1),a 1,a 2]

def extent (l v : Launch ℝ) (s : ℝ) :=
  let x := dZ τ w p g (l,s) (v,0)
  Geod.bil (g (Z τ w p g (l,s))) x x

/-- Render another derivative for the tuning. -/
def focus (l : Launch ℝ) :=
  let v := arm τ w p g l
  let t := w.reserve (l 2) * v 1
  (Render.difZ τ (extent τ w p g l v) 0 1 / 2 - Render.difZ τ w.χ (l 2) (v 2) * t) / t^2

def load (k : ScaleData ℝ) (l : Launch ℝ) :=
  let v := arm τ w p g l
  let D : Mat2 ℝ := !![0,v 1;k.μ⁻¹,v 2]
  (focus τ w p g l, Chirp.q D k.Q, Chirp.p D k.Q k.P)

def finish : Finisher := fun t a b c k l => load t a b c k (a.narrow l)

end Loom.Raw

section
omit [Request] [Design] [Block]

theorem reads_unit (j) : Reads (Wing.unit j) (fun [UIdx] => Loom.Raw.unit j) := by
  unfold Wing.unit Loom.Raw.unit
  apply Reads.pair
  · intro i; dsimp only; split; exact .one; exact .zero
  · split; exact .one; exact .zero

theorem reads_bil {g : Mat4 K} {g' : Hy (Mat4 ℝ)}
    {x : K4} {x' : Hy (Vec4 ℝ)} (a : Reads g g') (b : Reads x x') :
    Reads (Geod.bil g x x) (Geod.bil g' x' x') := by
  unfold Geod.bil dotProduct
  apply Reads.sum
  intro i _
  exact (b i).mul ((a.mulVec b) i)

theorem reads_mat {a b c d : K} {p q r s : Hy ℝ} (e : Reads a p) (f : Reads b q)
    (g : Reads c r) (h : Reads d s) :
    Reads !![a,b;c,d] (fun [UIdx] => !![p,q;r,s] : Hy (Mat2 ℝ)) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact e
  · exact f
  · exact g
  · exact h

theorem reads_mix {A B : Mat2 K} {A' B' : Hy (Mat2 ℝ)} (a : Reads A A') (b : Reads B B') :
    Reads (mix A B) (mix A' B') :=
  let c : Reads Aᵀ A'ᵀ := fun i j => a j i
  (c.matMul b).matMul a
end

namespace Loom

/-- Input representations and global width data for the rendering. -/
structure Stamp (r : Loom) where
  g : Background K
  τ : Hy ℝ
  w : Hy (Band ℝ)
  p : Hy (Pendant ℝ)
  m : Hy (Background ℝ)
  u : ℝ
  h : ℝ
  aloft : r.Aloft g
  wide : UniformZ u g
  room : Forge.Room r.dw u h
  fine : Fine h τ
  band : Models r.w.values w.values
  post : r.Printed p
  metric : Models g m

namespace Stamp

variable {r : Loom} (s : r.Stamp)

theorem paint_j {l} {y : Hy (Launch ℝ)} (hl : r.here l) (hy : Reads l y) :
    Reads ((r.paint s.g).j l) ((s.w.painted s.p s.m).j y) :=
  let b := s.band trivial (hy.apply 2)
  (b.snd.snd.snd.fst.mul b.fst).smul (reads_triple .one (s.post hl hy).fst .zero)

theorem toll : r.toll s.u ≤ s.h := by price [r.h.now,s.room]

variable [AxK.Theory] [GenericTheory] [ArcTheory] [ShootAPI]

theorem entry {l} (hl : |l 2| ≤ r.f.range) :
    r.Entry (fun _ => s.g) 0 l (Geod.fee (r.toll s.u)) := by
  apply r.entry (r.static s.aloft.season) s.aloft hl
  intro t _
  exact (s.wide.hol _).comp Hol.id.snd (fun _ hy => hy.snd)

theorem position {a} (ha : r.inside (r.align a)) {y : Hy (Coord ℝ)} (hy : Reads a y) :
    Reads ((r.paint s.g).Z a) (Raw.Z s.τ s.w s.p s.m y) := by
  obtain ⟨_,p⟩ := r.paint_ready s.aloft.season ha s.wide s.toll
  suffices m : (r.paint s.g).Models s.h (s.w.painted s.p s.m) a from
    (p.ride_reads m s.fine hy).fst

  have k {l} : l ∈ disc s.h a.1 → r.here l :=
    r.here_disc ha.1 ((le_max_right ..).trans s.toll)
  exact ⟨fun _ hl _ hx => (s.post (k hl) hx).snd.fst, fun _ hl _ hx =>
    (s.post (k hl) hx).snd.snd.snd, fun _ hl _ hx => s.paint_j (k hl) hx,
    fun _ _ => s.metric.mono (subset_univ _)⟩

variable {l : Launch K} (hl : |l 2| ≤ r.f.range)
include hl

theorem germZ :
    Hol (r.paint s.g).Z (disc s.h (l,0)) ∧
    ModelsOn (r.paint s.g).Z (Raw.Z s.τ s.w s.p s.m) (disc s.h (l,0)) := by
  have h := ((s.entry hl).packet.fst.mono (q := s.h) (by price [s.room,r.h.now])).hol
  constructor
  · apply Hol.congr ((h.comp ((Hol.const 0).pair Hol.id)
      (fun _ hx => High.pair (by rw [sub_self]; exact High.zero) hx)).add (Hol.const (r.hinge l)))
    exact fun _ _ => sub_add_cancel ..
  · intro a ha y hy
    refine s.position ?_ hy
    have b : r.thin a.1 := r.thin_disc hl (ha.fst.mono (by price [s.room,r.h.now]))
    refine ⟨b, ?_⟩
    change |r.i.hinge + r.stretch a.1 * a.2| ≤ 2
    have t : |a.2 - 0| < |(0.1 : K)| :=
      ha.snd.abs_lt (by zprice [s.room,r.h.now])
    rw [sub_zero] at t
    rodprobe r.h.ruler [id t,r.i.hinge_abs,r.stretch_bounds (r.thin_here b)]

variable [TransferTheory] [FilterTheory]

theorem chart_dif {a : Coord K} (ha : a ∈ disc s.h (l,0)) {v : Coord K}
    {x y : Hy (Coord ℝ)} (hx : Reads a x) (hy : Reads v y) :
    Reads (difZ (r.paint s.g).Z a v) (Raw.dZ s.τ s.w s.p s.m x y) :=
  let ⟨_,_,hp,hq,b,k⟩ := s.fine
  let ⟨w,p⟩ := s.germZ hl
  (p.mono (disc_subset ha)).render_difZ (w.mono (disc_subset ha)) hp hq b k hx hy

variable {x : Hy (Launch ℝ)} (hx : Reads l x)
include hx

theorem jac :
    Reads (r.P s.g (l,0)) (Raw.jac s.τ s.w s.p s.m x) := by
  intro i j
  change Reads ((r.P s.g (l,0)).col j i) _
  rw [P,guide_J]
  exact (s.chart_dif hl mem_disc_self (hx.pair .zero) (reads_unit j)).apply i

theorem lever :
    Reads (r.lever s.g l) (Raw.arm s.τ s.w s.p s.m x) := by
  have k := r.thin_here (r.range_thin hl)
  have m := s.post k hx
  have d : Reads (dr (r.hinge l)) (Ax.dr (s.p.q x)) := by
    have b : |srad (r.hinge l) - 3| ≤ 0.01 := r.hinge_band k
    exact model_dr (show 0 < _ by karith [(abs_le.mp b).1]) m.snd.fst
  have low := abs_pos.mp
    ((pow_pos r.h.d_pos _).trans_le (r.P_det s.aloft (r.hinge_run hl)))
  have a := ((s.jac hl hx).inv_mat low).mulVec d
  exact reads_triple (m.fst.mul (a.apply 1)).neg (a.apply 1) (a.apply 2)

theorem rate :
    Reads (difZ (r.length s.g l) 0 1)
      (Render.difZ s.τ (Raw.extent s.τ s.w s.p s.m x (Raw.arm s.τ s.w s.p s.m x)) 0 1) := by
  obtain ⟨_,_,p,q,b,k⟩ := s.fine
  refine ModelsOn.render_difZ ?_ ?_ p q b k .zero .one
  · intro t ht y hy
    have a : (l,t) ∈ disc s.h (l,0) := High.pair (by rw [sub_self]; exact High.zero) ht
    exact reads_bil (s.metric trivial ((s.germZ hl).2 a (hx.pair hy)))
      (s.chart_dif hl a (hx.pair hy) ((s.lever hl hx).pair .zero))

  · have h := ((s.entry hl).extent.mono (q := s.h) (by price [s.room,r.h.now])).hol
    exact h.comp (f := fun t => (0,l,t)) ((Hol.const 0).pair ((Hol.const l).pair Hol.id))
      (fun _ hy => High.pair (by rw [sub_self]; exact High.zero)
        (High.pair (by rw [sub_self]; exact High.zero) hy))

variable [MatchAPI]

theorem focus : Reads (r.setting s.g l) (Raw.focus s.τ s.w s.p s.m x) := by
  obtain ⟨_,_,p,q,b,k⟩ := s.fine
  have arm := s.lever hl hx
  have c : Reads (difZ r.w.χ (l 2) (r.lever s.g l 2))
      (Render.difZ s.τ s.w.χ (x 2) (Raw.arm s.τ s.w s.p s.m x 2)) :=
    ModelsOn.render_difZ (fun _ _ _ hy => (s.band trivial hy).snd.snd.snd.fst)
      (r.chi _).hol p q b ((le_trans (le_max_right ..) s.toll).trans k)
      (hx.apply 2) (arm.apply 2)
  have t : Reads (r.throw s.g l) (s.w.reserve (x 2) * Raw.arm s.τ s.w s.p s.m x 1) :=
    (s.band trivial (hx.apply 2)).snd.snd.snd.snd.snd.mul (arm.apply 1)
  have low := abs_pos.mp ((pow_pos r.h.d_pos _).trans_le (r.throw_lower s.aloft hl))
  exact (((s.rate hl hx).div (Reads.ofNat 2) (show (2:K) ≠ 0 by karith)).sub (c.mul t)).div
    (t.pow 2) (pow_ne_zero _ low)

theorem cargo {k : Hy (ScaleData ℝ)} (hk : Finisher.ReadsScale r.f.scaleData k) :
    Reads (r.cargo s.g l) (Raw.load s.τ s.w s.p s.m k x) := by
  have a := s.lever hl hx
  have n : r.f.μ ≠ 0 := by unfold Forge.μ; rodprobe r.h.ruler

  have rd : Reads (r.pair s.g l)
      (fun [UIdx] => let y := Raw.arm s.τ s.w s.p s.m x; !![0,y 1;k.μ⁻¹,y 2] : Hy (Mat2 ℝ)) :=
    reads_mat .zero (a.apply 1) (hk.μ.inv n) (a.apply 2)
  have low := abs_pos.mp ((pow_pos r.h.d_pos _).trans_le (r.pair_lower s.aloft hl))
  have i := rd.inv_mat low
  have q : Reads (-r.Q * r.P₀ / 2) (-k.Q * k.P / 2) :=
    (hk.Q.neg.mul hk.P).div (Reads.ofNat 2) (show (2:K) ≠ 0 by karith)
  exact (s.focus hl hx).pair ((reads_mix i (reads_mat .zero .zero .zero hk.Q)).pair
    (reads_mix i (reads_mat .zero q q .zero)))

omit hl hx

theorem packet {k : Hy (ScaleData ℝ)} (hk : Finisher.ReadsScale r.f.scaleData k) :
    Models (r.spool s.g).packet (Raw.finish.raw s.τ s.w s.p s.m k).packet := by
  intro y _ z hz
  have b := s.band trivial (hz.apply 2)
  have a : Reads (r.narrow y) (s.w.narrow z) :=
    reads_triple (hz.apply 0) (hz.apply 1) b.snd.snd.snd.snd.fst
  have p := r.thin_here (r.narrow_thin y)
  have m := s.post p a
  have t : Reads (r.w.tile y) (s.w.tile z) :=
    (b.fst.mul (hz.apply 0)).add (b.snd.fst.mul (hz.apply 1))
  have u : Reads (r.w.base y) (s.w.base z) := (b.snd.snd.fst.mul (hz.apply 1)).neg
  have q := s.cargo (r.narrow_range y) a hk
  exact m.snd.fst.pair (m.snd.snd.snd.pair ((s.paint_j p a).pair
    (t.pair (u.pair (b.snd.snd.snd.fst.pair (
      (Reads.zero (A := Launch K)).pair q))))))

end Stamp

variable [GenericTheory] [AxK.Theory] [ArcTheory] [ShootAPI] [MatchAPI]
  [TransferTheory] [FilterTheory]

theorem renders (r : Loom) {g u h} (hf : r.Aloft g) (hw : UniformZ u g)
    (hr : Forge.Room r.dw u h)
    {τ : Hy ℝ} {w : Hy (Band ℝ)} {p : Hy (Pendant ℝ)} {m : Hy (Background ℝ)}
    {k : Hy (ScaleData ℝ)}
    (ht : Fine h τ) (hp : r.Printed p) (hb : Models r.w.values w.values)
    (hm : Models g m) (hk : Finisher.ReadsScale r.f.scaleData k) :
    Models (r.spool g).packet (Raw.finish.raw τ w p m k).packet :=
  Stamp.packet (r := r) ⟨g,τ,w,p,m,u,h,hf,hw,hr,ht,hb,hp,hm⟩ hk

theorem wide (r : Loom) {G u h} (hc : r.Cycle G) (hf : ∀ v, r.Aloft (G v))
    (hr : Forge.Room r.dw u h) (hw : UniformZ u (Function.uncurry G)) :
    Spool.Wide h (r.bobbins G) := by
  refine ⟨?_, fun x => r.packet hc (hf x.1) hr (r.any_broad hw x.1 _)⟩
  obtain ⟨m,hm⟩ := hw.lifts
  obtain ⟨p,hp⟩ := r.printed_exists
  obtain ⟨b,hb⟩ := r.hw.uniform.lifts
  let w : Hy (Band ℝ) :=
    ⟨fun x => (b x).1,fun x => (b x).2.1,fun x => (b x).2.2.1,
      fun x => (b x).2.2.2.1,fun x => (b x).2.2.2.2.1,fun x => (b x).2.2.2.2.2⟩
  have bw : Models r.w.values w.values := hb
  obtain ⟨τ,ht⟩ := fine_exists h
  let k : Hy (ScaleData ℝ) := ⟨rep r.f.μ,rep r.Q,rep r.P₀⟩
  have hk : Finisher.ReadsScale r.f.scaleData k := ⟨Reads.rep _,Reads.rep _,Reads.rep _⟩
  refine ⟨fun y => (Raw.finish.raw τ w p (fun z => m (y.1,z)) k).packet y.2, ?_⟩
  intro x _ y hy
  have metric : Models (G x.1) (fun z => m (y.1,z)) :=
    fun _ _ _ hz => hm trivial (hy.fst.pair hz)
  exact r.renders (hf x.1) (r.slice_width hc hw x.1) hr ht hp bw metric hk trivial hy.snd

end Loom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
