module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Gauge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Sample
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Projection

/-!
# Calibration survives zooming down

Absolute design means design at a large scale, replayable with all
the necessary uniform constants at every lesser scale. Indeed, the
return map calibration on the Hot region projects, as do the price
tests on the Hot region. To project jets we bound them locally
upstairs at a scale comparable to the capped distance to centers.
-/

open OAI.Analysis.AsymptoticField ChangeOfScale
open Flow StandardScale
open scoped Zoom OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Projecting pillows: descend locally, then recover global properties -/

namespace HarmonicTransfer.Asymptotic.Zoom

open Meridian Long Filter Set
open scoped Topology FastCol

variable [Zoom] {x y : ↑z[Plane]} {x' y' : ↓z[Plane]}

theorem Rel.half : (1 : 𝓡) / 2 ↡ (1 : 𝓡) / 2 := Zoom.Rel.one.div (Zoom.Rel.ofNat 2) two_ne_zero

theorem Rel.pin (i) : pin i ↡ pin i := by
  unfold Long.pin
  split_ifs
  · exact half.prod .zero
  · exact Zoom.Rel.zero.prod half
  · exact half.prod half

theorem Rel.deck (hx : x ↡ x') (h : ↑z[Deck x]) : ↓z[Deck x'] :=
  ⟨hx.fst.int h.1, hx.snd.int h.2⟩

theorem Rel.center (hx : x ↡ x') (h : ↑z[Center x]) : ↓z[Center x'] :=
  Rel.deck (hx.add hx) h

theorem lift_deck (h : ↓z[Deck x']) : ∃ x, ↑z[Deck x] ∧ x ↡ x' := by
  obtain ⟨a, ha, ha'⟩ := Zoom.lift_int h.1
  obtain ⟨b, hb, hb'⟩ := Zoom.lift_int h.2
  exact ⟨(a, b), ⟨ha, hb⟩, ha'.prod hb'⟩

theorem M.of_anear (hx : Zoom.M x) (h : ↑z[x ≈ₛ y]) : Zoom.M y := by
  let := Zoom.big
  have hm : Zoom.M (x - y) := Zoom.m_of_limited (by ptrop [h])
  simpa using hx.sub hm

theorem Rel.clear (hx : x ↡ x') (h : ↓z[Clear x']) : ↑z[Clear x] := by
  simp only [Long.clear_iff] at *
  intro c hc he
  obtain ⟨c', hc'⟩ := (M.of_anear hx.m he).exists ↓z[Plane]
  exact h _ (Rel.center hc' hc) ((hx.anear_iff hc').mp he)

theorem Rel.double {a a'} (ha : a ↡ a') (hx : x ↡ x') (h : x' ≠ 0) :
    double a x ↡ double a' x' :=
  (ha.csqrt.div (Rel.rsq hx) ↓z[(rsq_pos.mpr h).ne']).smul (Rel.cmul hx hx)

theorem Rel.bud (hx : x ↡ x') : bud x ↡ bud x' := by
  rcases eq_or_ne x' 0 with rfl | h
  · rw [↓z[bud_zero]]
    have hx0 := Rel.rad hx
    rw [↓z[rad_zero]] at hx0
    exact hx0.of_le_zero ↑z[(cmag_le_rad _).trans (rad_bud _).le]
  exact Rel.double (Rel.rsq hx) hx h

theorem Rel.brim {k k'} (hk : k ↡ k') (hx : x ↡ x') (h : x' ≠ 0) :
    brim k x ↡ brim k' x' :=
  Rel.double (Zoom.Rel.one.sub (hk.mul (Rel.rsq hx))) (Rel.mirror hx) ↓z[mirror_ne h]

end HarmonicTransfer.Asymptotic.Zoom

namespace HarmonicTransfer.Meridian.Long.Pillow
open Analysis.AsymptoticField Asymptotic.Zoom Set Filter
open scoped FastCol

variable [Zoom]

/-- Compatibility of pillow projections under zoom. -/
structure Link (p : ↑z[Pillow]) (q : ↓z[Pillow]) : Prop where
  J : p.J ↡ q.J
  proj {x y} : x ↡ y → ↓z[¬ Deck y] → p.proj x ↡ q.proj y

variable {p : ↑z[Pillow]} {q : ↓z[Pillow]} {y z : ↓z[Plane]}

lemma Link.mark (h : p.Link q) (i) : p.mark i ↡ q.mark i :=
  h.proj (Rel.pin i) ↓z[not_deck_pin i]

lemma Link.equator (h : p.Link q) {s t} (e : s ↡ t) :
    p.proj (s, -(1 / 4)) ↡ q.proj (t, -(1 / 4)) :=
  h.proj (e.prod (Zoom.Rel.one.div (.ofNat _) (by norm_num)).neg)
    ↓z[fun k => (equator_clear _).not_center k.center]

lemma Link.latitude (h : p.Link q) : p.latitude ↡ q.latitude :=
  Rel.rad (h.equator .zero)

def Value (p : ↑z[Pillow]) (y z : ↓z[Plane]) :=
  ∀ ⦃x⦄, x ↡ y → p.proj x ↡ z

def drop (p : ↑z[Pillow]) : ↓z[Pillow] :=
  letI := Zoom.wee
  { proj y := Classical.epsilon (Value p y)
    budChart i := Zoom.shadow Plane Plane ↑z[p.budChart i]
    J := Zoom.lower 𝓡 ↑z[p.J]
    size := Zoom.lower 𝓡 ↑z[p.size] }

lemma Value.eq (v : p.Value y z) : ↓z[p.drop.proj y = z] :=
  have e : p.Value y ↓z[p.drop.proj y] := Classical.epsilon_spec ⟨z, v⟩
  (e (Zoom.rel_raise _ y)).eq (v (Zoom.rel_raise _ _))

namespace Descent

variable (h : ↑z[p.Good])
include h

lemma deck (d : ↓z[Deck (y - z)]) : Value p y = Value p z := by
  obtain ⟨k, a, e⟩ := lift_deck d
  ext r
  constructor
  · intro v x hx
    rw [← ↑z[h.deck x a]]
    apply v
    simpa using hx.add e
  · intro v x hx
    rw [← ↑z[h.deck x a.neg]]
    apply v
    simpa [← sub_eq_add_neg] using hx.add e.neg

lemma neg : Value p (-y) = Value p y := by
  ext r
  constructor <;> intro v x hx <;> rw [← ↑z[h.even x]] <;> apply v
  · exact hx.neg
  · simpa using hx.neg

lemma area : p.J ↡ p.drop.J :=
  (Zoom.m_of_limited ↑z[limited_real.mpr h.J_bdd]).rel _

lemma ratio : p.ratio ↡ p.drop.ratio :=
  (area h).div (.ofNat 2) two_ne_zero

lemma width : ↑z[Disk.Fat p.size] :=
  letI := Zoom.big
  ⟨h.size_pos, by ctrop [h.size_pos, h.size_bounds.2], h.size_fat⟩

lemma size : p.size ↡ p.drop.size :=
  (Zoom.m_of_limited ↑z[(width h).limited]).rel _

lemma flower {x} (i) (r : ↓z[rad y < p.drop.size]) (e : x ↡ y) :
    ↓z[AvRegAt (p.drop.budChart i) y] ∧ Zoom.Match ↑z[p.budChart i] ↓z[p.drop.budChart i] x y :=
  e.shadow_av ↑z[h.bud_avr i ((Rel.rad e).lt (size h) r)]

lemma pin_value (i) (r : ↓z[rad y < p.drop.size]) :
    Value p ↓z[pin i + y] ↓z[p.drop.budChart i (bud y)] := by
  let := Zoom.big
  intro x e
  have e' : x - pin i ↡ y := by simpa using e.sub (Rel.pin i)
  have f := h.bud_chart i ((Rel.rad e').lt (size h) r)
  rw [add_sub_cancel] at f
  rw [f]
  exact (flower h i (↓z[rad_bud y].trans_lt r) (Rel.bud e')).2.value

lemma brim_value (r : ↓z[rad y < p.drop.size]) (n : y ≠ 0) :
    Value p y ↓z[brim p.drop.ratio y] := by
  intro x e
  rw [↑z[h.brim_chart ((Rel.rad e).lt (size h) r) (e.ne_zero n)]]
  exact Rel.brim (ratio h) e n

lemma size_above : ↓z[Above p.drop.size] :=
  have u := Disk.descend_fat (size h) (width h)
  ↓z[⟨u.pos, u.unit⟩]

lemma link : p.Link p.drop where
  J := area h
  proj {x y} e n := by
    let := Zoom.wee
    suffices ∃ z, Value p y z by
      obtain ⟨z, v⟩ := this
      rw [v.eq]
      exact v e
    by_cases b : Clear y
    · exact ⟨_, fun _ r => (r.shadow_av ↑z[h.avr (Rel.clear r b)]).2.value⟩
    obtain ⟨c, a, u⟩ := near_of_not_clear b
    have r : rad (y - c) < p.drop.size :=
      u.mem ((rad_basis c).mem_of_mem (size_above h))
    rcases a.cases with d | ⟨i, d⟩
    · rw [deck h (z := y - c) (by simpa)]
      exact ⟨_, brim_value h r (sub_ne_zero.mpr (fun E => n (E.symm ▸ d)))⟩
    · rw [deck h (z := pin i + (y - c)) (by convert d using 1; abel)]
      exact ⟨_, pin_value h i r⟩

lemma on_clear (a : ↓z[Clear y]) :
    ↓z[AvRegAt p.drop.proj y ∧ jac p.drop.proj y = p.drop.J] := by
  let := Zoom.wee
  have e := Zoom.rel_raise ↑z[Plane] y
  obtain ⟨u, v⟩ := e.av ↑z[h.avr (Rel.clear e a)] (S := {z | Clear z}) (clear_eventually a)
    (fun _ _ b f => (link h).proj f (fun k => Clear.not_center b k.center))
  refine ⟨u, (Match.jac v).eq ?_⟩
  rw [↑z[h.area (Rel.clear e a).not_center]]
  exact area h

lemma good : ↓z[p.drop.Good] := by
  let := Zoom.wee
  have a := Disk.descend_fat (area h) ↑z[⟨h.J_pos, h.J_bdd, h.J_fat⟩]
  have L : p.drop.Local := {
    J_pos := a.pos
    J_bdd := a.2.1
    J_fat := a.unit
    deck y _ d := congrArg Classical.epsilon (deck h (by simpa))
    even y := congrArg Classical.epsilon (neg h)
    avr c := (on_clear h c).1
    size_bounds := ⟨(size_above h).pos,
      (size h).le (Zoom.Rel.one.div (.ofNat _) (by norm_num)) ↑z[h.size_bounds.2]⟩
    size_fat := (size_above h).fat
    bud_chart i _ r := (pin_value h i r).eq
    bud_avr i _ r := (flower h i r (Zoom.rel_raise _ _)).1
    brim_range := ((ratio h).mul ((size h).pow _)).le Rel.half ↑z[h.brim_range]
    brim_chart r n := (brim_value h r n).eq }
  refine L.good (fun _ c => (on_clear h c).2) ?_ ?_
  · intro i y r
    have e := Zoom.rel_raise ↑z[Plane] y
    apply (Match.jac (flower h i r e).2).eq
    rw [↑z[h.bud_area i ((Rel.rad e).lt (size h) r)]]
    exact ratio h
  · intro _ t
    have e := Zoom.rel_raise ↑z[𝓡] t
    apply ((link h).equator e).eq
    rw [↑z[h.equator]]
    exact Rel.rot e.neg ((link h).equator .zero)

end Descent

theorem Good.descend (h : ↑z[p.Good]) : ∃ q, ↓z[q.Good] ∧ p.Link q :=
  ⟨_, Descent.good h, Descent.link h⟩

end HarmonicTransfer.Meridian.Long.Pillow

/-!
## Single-branch profile and dynamics across scales

Off the mesh-scale core the formulas project exactly. Project the
Hamiltonian; get the velocity by matching jets; thus project the
limiting-scale ODE.
-/

namespace HarmonicTransfer.Meridian.Long.Replay

open Analysis.AsymptoticField Asymptotic.Zoom Set Filter
open scoped FastCol Topology

section
variable [Zoom] {x : ↑z[Plane]} {x' : ↓z[Plane]}

lemma tilt_rel : tilt ↡ tilt := (Zoom.Rel.ofNat 26).csqrt.sub (.ofNat _)

lemma base_rel : base ↡ base := (Zoom.Rel.ofNat _).add ((Zoom.Rel.ofNat _).mul tilt_rel)

lemma duration_rel : duration ↡ duration := base_rel.clog ↓z[base_pos.ne']

lemma eu_rel : eu ↡ eu :=
  ((Zoom.Rel.one.add (tilt_rel.pow 2)).csqrt.inv ↓z[by ptrop]).smul (Zoom.Rel.one.prod tilt_rel)

lemma corner_rel : cornerX ↡ cornerX :=
  ((Zoom.Rel.ofNat 2).csqrt.inv ↓z[by ptrop]).smul (eu_rel.sub (Rel.perp eu_rel))

lemma world_rel (h : x ↡ x') : world x ↡ world x' := Rel.cmul corner_rel h

lemma diag_rel (h : x ↡ x') : diag x ↡ diag x' := Rel.cmul (Rel.mirror corner_rel) h

lemma cat_rel (h : x ↡ x') : cat 1 x ↡ cat 1 x' := by
  simp only [cat_one]
  exact .prod (((Zoom.Rel.ofNat _).mul h.fst).add ((Zoom.Rel.ofNat _).mul h.snd))
    (((Zoom.Rel.ofNat _).mul h.fst).add h.snd)

lemma radius_rel : radius ↡ radius := Zoom.Rel.one.div (.ofNat _) (by norm_num)

open Corner (η b_C hi T σ S L)

lemma η_rel : η ↡ η :=
  Zoom.Rel.one.min
    ((Zoom.Rel.one.div ((Zoom.Rel.ofNat _).mul ((Zoom.Rel.ofNat _).pow _)) (by norm_num)).div
      ((Zoom.Rel.ofNat _).mul (Zoom.Rel.fixed _)) ↓z[b_C.ne])

variable {a : ↑z[𝓡]} {a' : ↓z[𝓡]}

lemma σ_rel (h : a ↡ a') : σ a ↡ σ a' := (h.mul η_rel).cstep

lemma T_rel (h : a ↡ a') : T a ↡ T a' :=
  Zoom.Rel.zero.ci h ↑z[Corner.regular_σ.ni.mono (subset_univ _)] (fun _ _ _ => σ_rel)

lemma lift_sound (h : x ↡ x') (hs : ↓z[Sound x']) : ↑z[Sound x] := by
  obtain ⟨l, hl, e⟩ := Zoom.lift_clogN
  have hp := e.pos ↓z[clogN_pos]
  let := Zoom.big
  unfold Sound at *
  have hm := (e.inv ↓z[clogN_pos.ne']).archLT (Rel.rad h) hs
  unfold mesh
  ptrop [hm, hl, hp]

variable (i : Corner)

lemma factors (h : x ↡ x') (hs' : ↓z[Sound x']) :
    (i.g (S x) ↡ i.g (S x')) ∧ (i.m (S x) ↡ i.m (S x')) := by
  have hs := lift_sound h hs'
  have e : hi - S x ↡ hi - S x' :=
    (radius_rel.clog ↓z[radius_fat.ne]).sub ((Rel.rad h).clog ↓z[hs'.rad_pos.ne'])
  obtain ⟨l, m⟩ := ↑z[i.law (s := S x) (Corner.reach hs.rad_pos hs)]
  obtain ⟨l', m'⟩ := ↓z[i.law (s := S x') (Corner.reach hs'.rad_pos hs')]
  have r : L (S x) ↡ L (S x') := by rw [l, l']; exact (T_rel e).neg
  rw [m, m']
  exact ⟨(r.cexp ↑z[Corner.ok _] ↓z[Corner.ok _]).pow _, (Zoom.Rel.natCast _).mul (σ_rel e)⟩

lemma gain_rel (h : x ↡ x') (hs : ↓z[Sound x']) :
    i.gain x ↡ i.gain x' := by
  rw [↑z[i.gain_eq (lift_sound h hs).ne], ↓z[i.gain_eq hs.ne]]
  exact (factors i h hs).1

lemma wait_rel (h : x ↡ x') (hs : ↓z[Sound x']) :
    i.wait x ↡ i.wait x' :=
  (gain_rel i h hs).inv ↓z[(i.gain_mem _).1.ne']

lemma stream_over :
    Zoom.Over ↓z[{x | Sound x}] ↑z[i.h] ↓z[i.h] := by
  intro x x' (hs : ↓z[Sound x']) h
  have d := (h.fst.pow 2).sub (h.snd.pow 2)
  have z := d.div (Rel.rsq h) ↓z[(rsq_pos.mpr hs.ne).ne']
  obtain ⟨hg, hm⟩ := factors i h hs
  exact d.mul (hg.mul ((Zoom.Rel.one.div (.ofNat _) (by norm_num)).add
    ((hm.mul (z.pow 2)).div (.ofNat _) (by norm_num))))

lemma stream_match (h : x ↡ x') (hs : ↓z[Sound x']) :
    Zoom.Match ↑z[i.h] ↓z[i.h] x x' := by
  let := Zoom.big
  refine (stream_over i).matchAt ↓z[sound_open] (i.regular_h.mono (subset_univ _)) ?_ h hs
  rintro y ⟨y', (hy : ↓z[Sound y']), e⟩
  have sm : size y = rad y := by
    have lt := lift_sound e hy
    unfold Sound at lt
    exact max_eq_right (by ptrop [lt])
  refine Zoom.bounds_vjet (i.local_jets y).2 (size_pos y).ne' ?_ ?_
  · rw [sm]
    exact ((Rel.rad e).inv ↓z[hy.rad_pos.ne']).m
  · rw [sm]
    exact ((gain_rel i e hy).mul ((Rel.rad e).pow 2)).m

lemma vel_rel (h : x ↡ x') (hs : ↓z[Sound x']) :
    i.vel x ↡ i.vel x' :=
  let f := stream_match i h hs
  (f.fderiv (.prod .zero .one)).neg.prod (f.fderiv (.prod .one .zero))

lemma cflow_rel (h : x ↡ x') (hs : ↓z[Sound x']) :
    cflow i.Field 0 duration x ↡ cflow i.Field 0 duration x' := by
  let := Zoom.big
  have hw := i.wind
  have tr := hw.path stint_l stint_r x
  refine Zoom.cflow_of_traj .zero duration_rel tr
    (i.regular_vel.ni.comp tr.ni (mapsTo_univ ..)) ?_ ?_
    (by simpa only [cflow_self] using h)
    ↓z[i.wind.good stint_l stint_r trivial]
  · intro t ht
    rw [stint_u] at ht
    exact Zoom.m_of_arch (Rel.rad h).m (by ptrop [(i.flow_like stint_l ht x).1])
  · intro t _ y ht _ e
    rw [stint_u] at ht
    exact vel_rel i e (show ↓z[Sound y] from
      have hl := (Rel.rad h).arch (Rel.rad e) (i.flow_like stint_l ht x).2
      ↓z[by unfold Sound at *; ptrop [hs, hl]])

lemma foot_rel (h : x ↡ x') (hs : ↓z[Sound x']) :
    i.foot x ↡ i.foot x' :=
  world_rel (cflow_rel i (diag_rel h) ↓z[hs.diag])

end

/-! ## Patching the projections and matching the calibration -/

section
variable [Scale]

lemma hot_open : IsOpen {x : Plane | Hot x} := by
  refine isOpen_iff_mem_nhds.mpr fun x (hx : Hot x) => ?_
  filter_upwards [(weight_continuous.continuousAt (x := x)).eventually
    (gt_mem_nhds (lt_add_one _))] with y (hy : weight y < weight x + 1)
  unfold Hot at *
  ptrop [hx, hy, weight_pos y, one_fuse]

end

variable [Zoom] {x : ↑z[Plane]} {x' : ↓z[Plane]} {i : Corner}

lemma post_rel (i) : post i ↡ post i := by
  cases i with
  | none => exact .zero
  | some i => exact Rel.pin i

lemma lift_site {c'} (m : ↓z[Site i c']) :
    ∃ c, ↑z[Site i c] ∧ c ↡ c' := by
  obtain ⟨d, hd, h⟩ := lift_deck m
  have e := h.add (post_rel i)
  rw [sub_add_cancel] at e
  exact ⟨_, ↑z[by rwa [Site, add_sub_cancel_right]], e⟩

lemma maps (h : x ↡ x') (ht : ↓z[Hot x']) :
    (weight x ↡ weight x') ∧ (coast x ↡ coast x') := by
  let := Zoom.wee
  obtain ⟨i, c', z, t, r', rfl⟩ := presentation x'
  obtain ⟨c, s, e⟩ := lift_site t
  obtain ⟨y, rfl⟩ : ∃ y, x = c + y := ⟨_, (add_sub_cancel c x).symm⟩
  have f : y ↡ z := by simpa using h.sub e
  have r := (Rel.rad f).lt ((Zoom.Rel.ofNat _).div (.ofNat _) (by norm_num)) r'
  rw [weight_core t r', coast_core t r', ↑z[weight_core s r], ↑z[coast_core s r]]
  have k : Sound z := by simpa [Sound] using below_clearance ht.below.le t.center
  exact ⟨wait_rel i f k, (cat_rel e).add (foot_rel i f k)⟩

lemma hot (h : x ↡ x') (ht : ↓z[Hot x']) : ↑z[Hot x] := by
  obtain ⟨l, hl, e⟩ := Zoom.lift_clogN
  have ep := e.pos ↓z[clogN_pos]
  have f : crpow l (103 / 100) ↡ fuse := e.crpow ↓z[clogN_pos.ne'] _
  have hw := ((maps h ht).1.arch_iff f ↓z[fuse_pos.ne']).mpr ht
  exact ↑z[by unfold Hot fuse; ptrop [hw, ep, hl]]

variable {p : ↑z[Pillow]} {p' : ↓z[Pillow]}

lemma bounds (hp : ↑z[p.Good])
    (hx : x ∈ Zoom.roof ↑z[Plane] ↓z[{x | Hot x}]) :
    Zoom.Bounds ↑z[weight] x ∧ Zoom.Bounds ↑z[coast] x ∧
      Zoom.Bounds ↑z[p.proj] x ∧ ∀ a, Zoom.Bounds ↑z[p.tab a] x := by
  obtain ⟨x', ht, h⟩ := hx
  let := Zoom.big
  obtain ⟨i, s, d, g, u⟩ := hp.readout (hot h ht).below.le
  obtain ⟨c, m, r, t⟩ := u.slot
  have hn := u.radius.ne'
  have b : Zoom.M (x - c) := Zoom.m_of_limited (by ptrop [r])
  have cm : Zoom.M c := by simpa using h.m.sub b
  obtain ⟨c', e⟩ := cm.exists ↓z[Plane]
  have n : x' - c' ≠ 0 := sub_ne_zero.mpr fun k =>
    ↓z[ht.pclear.not_center] (k.symm ▸ (Rel.center e) m.center)
  have hi : Zoom.M s⁻¹ := by
    rw [t]
    exact ((Rel.rad (h.sub e)).inv ↓z[(rad_pos.mpr n).ne']).m
  obtain ⟨a, l⟩ := maps h ht
  have j : AO s coast x s := i.chart_jet .arch (by rw [t]; ptrop [rad_size (x - c)])
    (coast_chart m r)
  have k : AJ s coast x (1 + cmag (coast x)) :=
    (j.mono (by ptrop [t, r])).vjet (by ptrop)
  exact ⟨Zoom.bounds_vjet u.weight_jet hn hi a.m, Zoom.bounds_vjet k hn hi (Zoom.M.one.add l.cmag.m),
    Zoom.bounds_vjet u.projection hn hi .one,
    fun a => Zoom.bounds_vjet (u.tab hp a) hn hi (Zoom.m_of_limited (by ptrop [u.g_lim]))⟩

lemma weight_match (hp : ↑z[p.Good]) (h : x ↡ x') (ht : ↓z[Hot x']) :
    Zoom.Match ↑z[weight] ↓z[weight] x x' :=
  Zoom.Over.matchAt (fun _ _ ht h => (maps h ht).1) ↓z[hot_open]
    ↑z[weight_regular.mono (subset_univ _)] (fun _ hx => (bounds hp hx).1) h ht

lemma coast_match (hp : ↑z[p.Good]) (h : x ↡ x') (ht : ↓z[Hot x']) :
    Zoom.Match ↑z[coast] ↓z[coast] x x' :=
  Zoom.Over.matchAt (fun _ _ ht h => (maps h ht).2) ↓z[hot_open]
    ↑z[coast_return.reg.mono (subset_univ _)] (fun _ hx => (bounds hp hx).2.1) h ht

lemma roof_clear :
    Zoom.roof ↑z[Plane] ↓z[{x | Hot x}] ⊆ ↑z[{x | ¬ Center x}] := by
  rintro _ ⟨_, ht, h⟩
  exact ↑z[(hot h ht).pclear.not_center]

lemma proj_match (hp : ↑z[p.Good]) (l : p.Link p')
    (h : x ↡ x') (ht : ↓z[Hot x']) : Zoom.Match ↑z[p.proj] ↓z[p'.proj] x x' :=
  Zoom.Over.matchAt (fun _ _ (u : ↓z[Hot _]) e =>
    l.proj e ↓z[u.not_deck]) ↓z[hot_open]
    ↑z[hp.reg.mono roof_clear] (fun _ hx => (bounds hp hx).2.2.1) h ht

variable {u v : ↑z[Plane]} {u' v' : ↓z[Plane]} {a : ↑z[𝓡]} {a' : ↓z[𝓡]}

lemma light_rel (hp : ↑z[p.Good]) (hv : v ↡ v') (h : x ↡ x') (ht : ↓z[Hot x']) :
    light v x ↡ light v' x' :=
  let e := diag_rel ((coast_match hp h ht).fderiv (world_rel hv))
  (maps h ht).1.mul (e.fst.min e.snd)

lemma tab_match (hp : ↑z[p.Good]) (hp' : ↓z[p'.Good]) (l : p.Link p')
    (ha : a ↡ a') (h : x ↡ x') (ht : ↓z[Hot x']) :
    Zoom.Match ↑z[p.tab a] ↓z[p'.tab a'] x x' := by
  let := Zoom.big
  have reg : RegularOn (p.tab a) (Zoom.roof Plane ↓z[{x | Hot x}]) :=
    (hp.tab_reg.comp ((RegularOn.const a).prod .id) (fun _ k => ⟨trivial, roof_clear k⟩)).congr
      (fun _ _ => rfl)
  refine Zoom.Over.matchAt ?_ ↓z[hot_open] reg
    (fun _ hx => (bounds hp hx).2.2.2 a) h ht
  intro y z (ht : ↓z[Hot z]) h
  have e := l.proj h ↓z[ht.not_deck]
  have w := ((Zoom.Rel.ofNat 2).sub (ha.mul (maps h ht).1)).cstep
  exact (w.mul (((Rel.rsq e).sub .one).pow 3)).mul (l.J.inv ↓z[hp'.J_pos.ne'])

lemma price_rel (hp : ↑z[p.Good]) (hp' : ↓z[p'.Good]) (l : p.Link p')
    (hu : u ↡ u') (hv : v ↡ v') (ha : a ↡ a') (h : x ↡ x') (ht : ↓z[Hot x']) :
    p.price u v a x ↡ p'.price u' v' a' x' := by
  have w := weight_match hp h ht
  have t := tab_match hp hp' l ha h ht
  have j := proj_match hp l h ht
  have d : p.nick (p.proj x) ↡ p'.nick (p'.proj x') :=
    have r i := (j.value.sub (l.mark i)).cmag
    (Zoom.Rel.one.min (r 0)).min ((r 1).min (r 2))
  have fu := (d.pow 4).mul (j.cd hu).cmag
  have fv := (d.pow 4).mul (j.cd hv).cmag
  have j₂ := j (.cons hv (.cons hu .nil))
  have t₂ := t (.cons hv (.cons hu .nil))
  simp only [cds] at j₂ t₂
  have s := (((d.pow 3).mul (j.cd hv).cmag).mul (j.cd hu).cmag).add ((d.pow 4).mul j₂.cmag)
  have F := ((t.cd hu).abs.mul (d.pow 5)).add (t.value.abs.mul fu)
  have S := ((t₂.abs.mul (d.pow 5)).add ((t.cd hu).abs.mul fv)).add
    (((t.cd hv).abs.mul fu).add (t.value.abs.mul s))
  exact ((w.cd hv).abs.mul F).max (w.value.mul S)

lemma advance_rel (h : a ↡ a') (ha : ↓z[Limited a']) : advance a ↡ advance a' :=
  have hl := h.limited_iff.mpr ha
  (duration_rel.mul h).cexp ↑z[advance_ok (by ptrop [hl])] ↓z[advance_ok (by ptrop [ha])]

lemma tolerance_rel : advance 1.000001 ↡ advance 1.000001 := by
  apply advance_rel _ ↓z[decimal_limited]
  rw [↑z[show (1.000001 : 𝓡) = 1 + 1 / 10 ^ 6 by norm_num],
      ↓z[show (1.000001 : 𝓡) = 1 + 1 / 10 ^ 6 by norm_num]]
  exact Zoom.Rel.one.add (Zoom.Rel.one.div ((Zoom.Rel.ofNat _).pow _) (by norm_num))

lemma rate_rel : advance rate ↡ advance rate :=
  advance_rel (Zoom.Rel.one.add
    (Zoom.Rel.one.div ((Zoom.Rel.ofNat _).pow _) (by norm_num))) ↓z[rate_fat.limited]

lemma lift_axis (h : ↓z[Axis v']) : ∃ v, ↑z[Axis v] ∧ v ↡ v' := by
  rcases h with rfl | rfl
  · exact ⟨_, .inl rfl, Zoom.Rel.one.prod .zero⟩
  · exact ⟨_, .inr rfl, Zoom.Rel.zero.prod .one⟩

lemma gauge {τ ε τ' ε'} (hp : ↑z[p.Good]) (hp' : ↓z[p'.Good]) (l : p.Link p')
    (h : ↑z[Gauge p τ ε]) (ht : τ ↡ τ') (he : ε ↡ ε') :
    ↓z[Gauge p' τ' ε'] := by
  have T : toll τ ↡ toll τ' := ((Zoom.Rel.ofNat _).mul rate_rel).mul ht
  let := Zoom.wee
  refine ⟨Disk.descend_fat ht ↑z[h.fat],
    ht.le (Zoom.Rel.one.div (.ofNat 4) (by norm_num)) ↑z[h.small],
    T.le (tolerance_rel.sub rate_rel) ↑z[h.slack], ?_,
    he.le (Zoom.Rel.one.sub (l.latitude.pow 2)) ↑z[h.inner], ?_⟩
  · intro x hx v hv
    obtain ⟨v₁, hv₁, ev⟩ := lift_axis hv
    have f := Zoom.rel_raise ↑z[Plane] x
    exact T.le (light_rel hp ev f hx) ↑z[h.light _ (hot f hx) _ hv₁]
  · intro u v hu hv a ha x hx hhot
    obtain ⟨u₁, hu₁, eu⟩ := lift_axis hu
    obtain ⟨v₁, hv₁, ev⟩ := lift_axis hv
    have ea := Zoom.rel_raise ↑z[𝓡] a
    have ex := Zoom.rel_raise ↑z[Plane] x
    exact (he.mul (price_rel hp hp' l eu ev ea ex hhot)).le (ht.div (.ofNat 4) (by norm_num))
      ↑z[h.charge _ _ hu₁ hv₁ _ (ea.abs.lt .one ha) _ (ex.cmag.lt .one hx) (hot ex hhot)]

lemma reflects {D D'} (hp : ↑z[p.Good]) (l : p.Link p')
    (hr : ↑z[Reflects p D])
    (e : ∀ {y y'}, ↑z[Limited y] → y ↡ y' → D y ↡ D' y') :
    ↓z[Reflects p' D'] := by
  intro z hs
  have h := Zoom.rel_raise ↑z[Plane] z
  have e₁ := e ↑z[by ptrop [hp.inside (hot h hs).not_deck]] (l.proj h ↓z[hs.not_deck])
  rw [↑z[hr _ (hot h hs)]] at e₁
  exact e₁.eq (l.proj (maps h hs).2
    ↓z[(hs.transfer (coast_ride.change _)).not_deck])

lemma marks (l : p.Link p') :
    ↑z[p.marks].map (Zoom.lower ↓z[Plane]) = ↓z[p'.marks] := by
  simp only [Pillow.marks, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => ((l.mark i).m.rel _).eq (l.mark i))

end HarmonicTransfer.Meridian.Long.Replay

end

end OAI.MathematicalPhysics.NavierStokes
