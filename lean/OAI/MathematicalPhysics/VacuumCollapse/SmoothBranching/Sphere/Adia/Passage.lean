module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Adia
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Gas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Reverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Unique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The adiabatic passage

CLK S6–7; SB Io1.2. Assembly of the two legs and proof of `Adia.API`.
We build the I leg from left to right, starting with Minkowski data.
Each anchor is an edge from the preceding patch. Pasting is along
curves noncharacteristic for the gas. Finally we reverse orientation
at the seam for the E leg.

We call the solution *sound* through a model domain if we have tracking
of the model, regularity and the equations even throughout its halo, as
well as exact early gas localization and exact late agreement on the
domain itself.

All the width parameters and edge clearances are standard; the rate
of the slow path is infinitesimal. We return ordinary witnesses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances

open scoped FilterAll
open Ultra

/-! ## Tracking a leg -/

namespace Schedule
open scoped RealArith

structure Point (S : Schedule) (c : Side) (w : Hy Pulse)
    (s y : Hy ℝ) (x z : ℝ) : Prop where
  zone : S.route.Zone c x z
  regular : Ev (w.Regular S.route.m (s,y))
  solves : Ev (w.Solves 1 (s,y))
  follows : Follows (S.route.profile c x) z (read w (s,y))

variable {S : Schedule} {c : Side} {w u : Hy Pulse} {s y : Hy ℝ} {x z : ℝ}

lemma one (S : Schedule) : 1 ≤ S.route.m := le_trans (by decide) S.route.two_le

namespace Point
variable (h : S.Point c w s y x z)
include h

lemma congr (e : Ev (u.Agree w (s,y))) : S.Point c u s y x z :=
  ⟨h.zone, filter_all _ => (¡h.regular).congr ¡e, filter_all _ => (¡h.solves).congr ¡e,
    h.follows.congr (filter_all _ => same_iff.mp (¡e).same.symm)⟩

lemma here : Ev (Unique.Here w 1 (10000^2) (s,y)) :=
  filter_all _ => ⟨(¡h.regular).mono S.one, (¡h.solves).toAlong,
    ¡(h.follows.tracks.support h.zone.q_le)⟩

lemma positive : Ev (w.Positive (s,y)) :=
  let f := h.follows
  let g := h.zone.frozen
  filter_all _ => ⟨¡(f.R.ev_pos g.R_pos), ¡(f.l.ev_pos g.l_pos),
    ¡(f.P.ev_pos g.P_pos), ¡f.tracks.nonneg⟩

lemma dyk : Pulse.dy w.k (s,y) ≲ 1 := by
  have f := h.follows
  have m := f.tracks.moment h.zone
    (filter_all _ => continuous_iff_continuousAt.mpr fun v =>
      ((¡h.regular).cd_gas v).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    (.inl rfl)
  have C := (f.R.pow 2).mul m
  have A := ((Near.const 2).mul f.l).mul f.P
  exact ((((Near.const (-2)).add ((Near.const 3).mul A)).add ((Near.const 3).mul C)).congr
    (filter_all _ => (¡h.solves).dy_k.symm)).limitedR

lemma bounds {M : Hy ℝ} (hm : Near atTop M) :
    Ev (|w.q (s,y)| ≤ M ∧ |w.k (s,y)| ≤ M ∧ |Pulse.dy w.k (s,y)| ≤ M ∧
      w.R (s,y) ∈ Icc M⁻¹ M ∧ w.l (s,y) ∈ Icc M⁻¹ M ∧ w.P (s,y) ∈ Icc M⁻¹ M ∧
      w.Support M (s,y)) := by
  have up {v : Hy ℝ} (hv : v ≲ 1) : Ev (|v| ≤ M) := by
    obtain ⟨_,e⟩ := bound_one_iff.mp hv
    exact filter_all _ => (¡e).trans ¡(hm.ev (eventually_ge_atTop _))
  have inv : Near (𝓝 0) M⁻¹ := tendsto_inv_atTop_zero.comp hm.tendsto
  have ineq {a : ℝ} {v : Hy ℝ} (hv : Near (𝓝 a) v) (hp : 0 < a) : Ev (v ∈ Icc M⁻¹ M) :=
    filter_all _ => ⟨(¡(inv.ev_lt hv hp)).le, le_of_abs_le ¡(up hv.limitedR)⟩
  have f := h.follows
  have g := h.zone.frozen
  exact filter_all _ => ⟨¡(up f.q.limitedR), ¡(up f.k.limitedR), ¡(up h.dyk),
    ¡(ineq f.R g.R_pos), ¡(ineq f.l g.l_pos), ¡(ineq f.P g.P_pos),
    (¡h.here).supp.mono ¡(hm.ev (eventually_ge_atTop _))⟩

end Point

structure Sound (S : Schedule) (c : Side) (p : Hy (ℝ → ℝ)) (dom : ℝ → Set ℝ)
    (w : Hy Pulse) : Prop where
  slow : Slow S.route.m p
  point {s y : Hy ℝ} {x z} : Near (𝓝 x) (p s) → Near (𝓝 z) y →
    z ∈ dom x → S.Point c w s y x z
  early : Ev (∀ᶠ s in atBot, ∀ y ∈ dom (p s), ∀ v, w.gas ((s,y),v) ≠ 0 →
    |y - S.route.root c (p s)| < S.ε/2)
  late : Ev (∀ᶠ s in atTop, ∀ y ∈ dom (p s),
    read w (s,y) = frozen (S.route.profile c 1) y)

lemma sound_patch {p : Hy (ℝ → ℝ)} (hp : Slow S.route.m p)
    {r : Region} (h : (S.patch r).Piece p w) :
    S.Sound r.side p (S.patch r).box.inside w := by
  have safe := S.safe_patch r
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro s y x z nx ny hz
    have i := (nx.prodMk ny).ev (safe.regular.eventually hz)
    exact ⟨safe.zone (Ioo_subset_Icc_self hz),
      filter_all _ => (¡h.regular) s y ¡i, filter_all _ => (¡h.solves) s y ¡i,
      h.follows ⟨filter_all _ => Ioo_subset_Icc_self ¡i, nx, ny⟩⟩
  · exact filter_all _ => (¡h.early).mono fun _ k _ hy _ pop =>
      (k _ (Ioo_subset_Icc_self hy) _ pop).2
  · exact filter_all _ => (¡h.late).mono fun _ k _ hy => k _ (Ioo_subset_Icc_self hy)

variable {p : Hy (ℝ → ℝ)} {dom : ℝ → Set ℝ}

/-- Data induced on a curve away from the root. -/
structure Trace (S : Schedule) (c : Side) (p : Hy (ℝ → ℝ)) (b : ℝ → ℝ)
    (a : Hy (ℝ → Sample)) : Prop where
  varies : Ev (Varies S.route.m a)
  follows {s : Hy ℝ} {x} : Near (𝓝 x) (p s) →
    Follows (S.route.profile c x) (b x) (a s)
  constrained : Ev (Constrained (b ∘ p) a)
  start : Ev (∀ᶠ s in atBot, ∀ v, (a s).gas v = 0)
  late : Ev (∀ᶠ s in atTop, a s = frozen (S.route.profile c 1) (b 1))

lemma Sound.trace (h : S.Sound c p dom w) {b : ℝ → ℝ} (cb : ContDiff ℝ S.route.m b)
    (mem : ∀ x, b x ∈ dom x) (off : ∀ x, S.ε/2 ≤ |b x - S.route.root c x|) :
    S.Trace c p b (take w (b ∘ p)) := by
  have pt {s : Hy ℝ} {x} (n : Near (𝓝 x) (p s)) :=
    h.point n (n.map_nhds cb.continuous.continuousAt) (mem _)
  have reg : Ev (∀ s, w.Regular S.route.m (s,b (p s)) ∧ w.Solves 1 (s,b (p s))) := by
    refine ev_forall.mpr fun s => ?_
    obtain ⟨_,n⟩ := h.slow.near s
    exact ev_and.mpr ⟨(pt n).regular,(pt n).solves⟩
  refine ⟨?_, fun n => (pt n).follows, ?_, ?_, ?_⟩
  · exact filter_all _ => varies (cb.comp ¡h.slow.cd) (fun s => ((¡reg) s).1)
  · exact filter_all _ => constrained ((cb.comp ¡h.slow.cd).differentiable S.route.m_ne)
      (fun s => ((¡reg) s).1.mono S.one) (fun s => ((¡reg) s).2)
  · exact filter_all _ => (¡h.early).mono fun _ k v => by
      by_contra pop; exact (off _).not_gt (k _ (mem _) v pop)
  · filter_upwards [h.late,h.slow.stop] with _ l st
    filter_upwards [l,st] with s l st
    exact (l _ (mem _)).trans (by rw [st])

/-! ## Joining along a curve -/

def pack (f : ℝ × ℝ → Sample) : Pulse where
  q t := (f t).q
  k t := (f t).k
  R t := (f t).R
  l t := (f t).l
  P t := (f t).P
  gas p := (f p.1).gas p.2

def join (w u : Pulse) (b : ℝ → ℝ) :=
  pack fun t => if t.2 ≤ b t.1 then read w t else read u t

structure Joint (w u : Pulse) (b : ℝ → ℝ) : Prop where
  left {s y : ℝ} : y ≤ b s → (join w u b).Agree w (s,y)
  right {s y : ℝ} : b s ≤ y → (join w u b).Agree u (s,y)

lemma joint {w u : Pulse} {b : ℝ → ℝ} (cb : Continuous b)
    (h : ∀ s, w.Agree u (s,b s)) : Joint w u b := by
  have e (t) : read (join w u b) t = if t.2 ≤ b t.1 then read w t else read u t := rfl
  have atEq s : (join w u b).Agree w (s,b s) :=
    (h s).mono fun t ht => same_iff.mpr (by rw [e, ← same_iff.mp ht, ite_self])
  have cb' := cb.comp continuous_fst (X := ℝ × ℝ)
  constructor
  · intro s y hy
    rcases hy.lt_or_eq with l|rfl
    · exact ((isOpen_lt continuous_snd cb').eventually_mem (x := (s,y)) l).mono
        fun t (ht : t.2 < b t.1) => same_iff.mpr (by rw [e, ite_eq_left ht.le])
    · exact atEq s
  · intro s y hy
    rcases hy.lt_or_eq with l|rfl
    · exact ((isOpen_lt cb' continuous_snd).eventually_mem (x := (s,y)) l).mono
        fun t (ht : b t.1 < t.2) => same_iff.mpr (by rw [e, ite_eq_right ht.not_ge])
    · exact ((atEq s).and (h s)).mono fun _ k => k.1.trans k.2

lemma speed_ne {q z : ℝ} (hne : q ≠ 0) (hq : |q| < 1/4) (b : Band q z) :
    q + z^2/2 ≠ 0 := by
  intro e
  have b1 := b.1
  rw [abs_of_nonneg (by rarith [e,sq_nonneg z])] at b1
  have p := b.pos hne
  have : 1 ≤ z := by_contra fun n => by rarith [b1, e, p * lt_of_not_ge n]
  rarith [e, abs_lt.mp hq, this, this*this]

lemma Point.gap (h : S.Point c w s y x z) (h' : S.Point c u s y x z)
    (hne : (S.route.profile c x).q z ≠ 0)
    (hq : |(S.route.profile c x).q z| < 1/4)
    {d v : Hy ℝ} (hd : Near (𝓝 0) d) (hv : Near (𝓝 0) v) :
    Ev (∀ t, w.gas ((s,y),t) ≠ u.gas ((s,y),t) → d ≤ |w.q (s,y)+t/2-v|) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ne => ?_
  obtain ⟨z',b,n⟩ : ∃ z', Band ((S.route.profile c x).q z) z' ∧ Near (𝓝 (z'^2)) t := by
    by_cases e : Ev (w.gas ((s,y),t) = 0)
    · exact h'.follows.tracks.population (filter_all _ => (¡e) ▸ (¡ne).symm)
    · exact h.follows.tracks.population (ev_not.mpr e)
  have lt := hd.ev_lt (((h.follows.q.add (n.div (.const 2) (by norm_num))).sub hv).absR)
    (by rw [sub_zero]; exact abs_pos.mpr (speed_ne hne hq b))
  exact filter_all _ => (¡lt).le

lemma Sound.joint {dom' : ℝ → Set ℝ}
    (h : S.Sound c p dom w) (h' : S.Sound c p dom' u)
    {b : ℝ → ℝ} (cb : ContDiff ℝ S.route.m b)
    (mem : ∀ x, b x ∈ dom x) (mem' : ∀ x, b x ∈ dom' x)
    (eq : Ev (take u (b ∘ p) = take w (b ∘ p)))
    (small :
      (∀ x, (S.route.profile c x).q (b x) ≠ 0 ∧ |(S.route.profile c x).q (b x)| < 1/4) ∨
      Ev (∀ s, ∀ᶠ t in 𝓝 (s,b (p s)), ∀ v, w.gas (t,v) = u.gas (t,v))) :
    Ev (Joint w u (b ∘ p)) := by
  obtain ⟨d,hd⟩ := exists_near (𝓝[>] (0:ℝ))
  let ok := ∀ x, (S.route.profile c x).q (b x) ≠ 0 ∧ |(S.route.profile c x).q (b x)| < 1/4
  have vac : Ev (¬ok → ∀ s, ∀ᶠ t in 𝓝 (s,b (p s)), ∀ v, w.gas (t,v) = u.gas (t,v)) := by
    rcases small with sm|vac
    · exact .of_forall fun n => (n sm).elim
    · exact filter_all _ => fun _ => ¡vac
  have band : Ev (∀ s y, |y-b (p s)| < d →
      Unique.Here w 1 (10000^2) (s,y) ∧ Unique.Here u 1 (10000^2) (s,y) ∧
      (ok → ∀ v, w.gas ((s,y),v) ≠ u.gas ((s,y),v) →
        d ≤ |w.q (s,y)+v/2-deriv (b ∘ p) s|)) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨x,n⟩ := h.slow.near s
    have ny := (n.map_nhds cb.continuous.continuousAt).transR
      (hd.of_within.squeezeR (filter_all _ => (¡hy).le))
    have r := h.point n ny (mem x)
    have r' := h'.point n ny (mem' x)
    refine ev_and.mpr ⟨r.here, ev_and.mpr ⟨r'.here, ev_imp.mpr fun hok => ?_⟩⟩
    obtain ⟨_,k⟩ := hok.exists
    exact r.gap r' (k x).1 (k x).2 hd.of_within
      (h.slow.deriv_comp S.route.m_ne cb S.route.one_le s)
  filter_upwards [band,h.slow.cd,hd.mem_of_within,eq,vac] with _ band cp hp e vac
  have diff := (cb.comp cp).differentiable S.route.m_ne
  refine Schedule.joint diff.continuous fun s =>
    Unique.across (ν := 1) _ diff rfl (sq_nonneg 10000) hp ?_
  have v : ∀ᶠ t in 𝓝 (s,b (p s)), ¬ok → ∀ v, w.gas (t,v) = u.gas (t,v) := by
    by_cases sm : ok
    · exact .of_forall fun _ n => (n sm).elim
    · exact (vac sm s).mono fun _ g _ => g
  have a : Continuous (fun t : ℝ × ℝ => |t.2-b (p t.1)|) :=
    (continuous_snd.sub (diff.continuous.comp continuous_fst)).abs
  filter_upwards [v, a.continuousAt.eventually (gt_mem_nhds (by simpa using hp))] with t vt ht
  obtain ⟨l,r,g⟩ := band _ _ ht
  refine ⟨l,r, fun h => ?_, fun v ne => g (by_contra fun n => ne (vt n v)) _ ne⟩
  rcases t with ⟨s,y⟩; dsimp only at h; subst y
  exact same_iff.mpr (congrFun e.symm s)

/-! ## Building I from left to right -/

structure Prefix (S : Schedule) (p : Hy (ℝ → ℝ)) (b : ℝ → ℝ) (w : Hy Pulse) : Prop
    extends S.Sound .I p (fun x => Iic (b x)) w where
  flat : Ev (∀ s y, y ≤ -4 → w.Same Pulse.flat (s,y) (s,y))

variable {b e : ℝ → ℝ}

lemma Prefix.extend (h : S.Prefix p b w) (cb : Continuous b)
    (h' : S.Sound .I p dom u) (lo : ∀ x, -4 ≤ b x)
    (sub : ∀ x, Icc (b x) (e x) ⊆ dom x)
    (j : Ev (Joint w u (b ∘ p))) : S.Prefix p e (join w u (b ∘ p)) where
  slow := h.slow
  point {s y x z} n ny hz := by
    have nb := n.map_nhds cb.continuousAt
    by_cases l : Ev (y ≤ b (p s))
    · exact (h.point n ny (ny.le nb l)).congr (filter_all _ => (¡j).left ¡l)
    · have r : Ev (b (p s) ≤ y) := filter_all _ => le_of_not_ge ¡(ev_not.mpr l)
      exact (h'.point n ny (sub _ ⟨nb.le ny r, hz⟩)).congr (filter_all _ => (¡j).right ¡r)
  flat := filter_all _ => fun _ _ hy =>
    ((¡j).left (hy.trans (lo _))).same.trans ((¡h.flat) _ _ hy)
  early := by
    filter_upwards [j,h.early,h'.early] with _ j k k'
    filter_upwards [k,k'] with s k k' y hy v pop
    rcases le_total y ((b ∘ p) s) with l|r
    · exact k y l v ((j.left l).same.gas_eq v ▸ pop)
    · exact k' y (sub _ ⟨r,hy⟩) v ((j.right r).same.gas_eq v ▸ pop)
  late := by
    filter_upwards [j,h.late,h'.late] with _ j k k'
    filter_upwards [k,k'] with s k k' y hy
    rcases le_total y ((b ∘ p) s) with l|r
    · exact (same_iff.mp (j.left l).same).trans (k y l)
    · exact (same_iff.mp (j.right r).same).trans (k' y (sub _ ⟨r,hy⟩))

variable {r : Region}

local notation "B" => (S.patch r)

-- geometry of anchors used in the I leg

lemma anchors (hi : r.side = .I) (x : ℝ) :
    let y := (B).box.a x
    let z := S.route.root .I x;
    -4 ≤ y ∧ S.ε/2 ≤ |y-z| ∧ y ≤ (B).edge x ∧
      (r ≠ .core → |y-z| ≤ 2*S.ε) := by
  have p := S.safe.pos
  have c := S.safe.core x
  have t := S.safe.gap x
  match r with
  | .core =>
    dsimp only [Patch.box, Patch.edge, Patch.center, patch, Region.side]
    rw [abs_of_neg (by rarith [p,c])]
    exact ⟨le_rfl, by rarith [p,c], by rarith [p,c], fun n => (n rfl).elim⟩
  | .third =>
    dsimp only [Patch.box, Patch.edge, Patch.center, patch, Region.side]
    rw [abs_of_pos (by rarith [p])]
    exact ⟨by rarith [p,c], by rarith [p], by rarith [p,t], fun _ => by rarith [p]⟩
  | .strip .I =>
    dsimp only [Patch.box, Patch.edge, Patch.center, patch, Region.side]
    rw [abs_of_neg (by rarith [p])]
    exact ⟨by rarith [p,c], by rarith [p], by rarith [p], fun _ => by rarith [p]⟩
  | .strip .E => cases hi

lemma step (ready : (B).Ready) (hi : r.side = .I)
    (h : S.Prefix p (B).box.a w)
    (lim : LimitedDiff (traceGas w.gas ((B).box.a ∘ p)))
    (vac : r = .core → Ev (∀ t, w.gas t = 0))
    (endPt : ∀ x, e x ∈ (B).box.inside x) :
    ∃ u : Hy Pulse, S.Prefix p e u ∧ (r.Feeds →
      LimitedDiff (traceGas u.gas ((B).edge ∘ p))) := by
  have geom := anchors (S := S) hi
  let b := (B).box.a
  let a : Hy (ℝ → Sample) := take w (b ∘ p)
  have T : S.Trace r.side p b a := by
    rw [hi]
    exact h.toSound.trace (B).cd_a (fun _ => self_mem_Iic) (fun x => (geom x).2.1)
  have i : (B).Entry p a :=
    ⟨h.slow, T.varies, T.follows, T.constrained, fun eq => filter_all _ => fun _ _ => (¡(vac eq)) _,
      T.start, T.late, fun _ => lim⟩
  obtain ⟨u,k,eq⟩ := ready.build i
  have K := sound_patch h.slow k
  rw [hi] at K
  have mem := ready.safe.a_inside
  have j : Ev (Joint w u (b ∘ p)) := by
    refine h.toSound.joint K (B).cd_a (fun _ => self_mem_Iic) mem eq ?_
    by_cases core : r = .core
    · subst r
      exact .inr (filter_all _ => fun s => ((¡(k.core rfl)) s).mono fun _ hz v =>
        ((¡(vac rfl)) _).trans (hz v).symm)
    · exact .inl fun x =>
        ⟨by rw [← hi]; exact ready.safe.a_q_ne x,
          (S.safe.collar .I x _ ((geom x).2.2.2 core)).2⟩
  refine ⟨_, h.extend (B).cd_a.continuous K (fun x => (geom x).1)
    (fun x _ hy => ⟨(mem x).1.trans_le hy.1, hy.2.trans_lt (endPt x).2⟩) j, ?_⟩
  have eq : Ev (traceGas (join w u (b ∘ p)).gas ((B).edge ∘ p) =
      traceGas u.gas ((B).edge ∘ p)) :=
    filter_all _ => funext fun _ => ((¡j).right (geom _).2.2.1).same.gas_eq _
  exact fun hr s v => (k.limited hr s v).congr
    (filter_all _ => congrArg (fun d : Data => ‖fderiv ℝ d (s,v)‖) (¡eq).symm) (.of_forall rfl)

lemma flat_eq (S : Schedule) (x z s : ℝ) (hz : z ≤ -4) :
    read Pulse.flat (s,z) = frozen (S.route.profile .I x) z :=
  (same_iff (t' := (s,z))).mp (((S.route.roll.frozen x).core z hz).pulse_same (t := (s,z))
    (by dsimp; rarith [hz])).symm

lemma start (hp : Slow S.route.m p) : S.Prefix p (fun _ => -4) Pulse.flat where
  slow := hp
  point {s y x z} _ ny hz := by
    change z ≤ -4 at hz
    have zone : S.route.Zone .I x z :=
      (hz.trans_lt (S.route.core_lt x)).trans (S.route.root_lt x)
    have nz : z ≠ 0 := by rarith [hz]
    have n := ny.ev_ne (.const 0) nz
    have tr := zone.tracks (.const x) (.const z)
    have flat := S.flat_eq x z 0 hz
    refine ⟨zone, filter_all _ => Pulse.flat_regular ¡n _,
      filter_all _ => Pulse.flat_solves ¡n, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change Near (𝓝 (frozen (S.route.profile .I x) z).q) _
      rw [← flat]
      exact ((ny.pow 2).add ((Near.const 2).mul ny)).neg.div (.const 2) (by norm_num)
    · change Near (𝓝 (frozen (S.route.profile .I x) z).k) _
      rw [← flat]
      exact ny.add (.const 1)
    · change Near (𝓝 (frozen (S.route.profile .I x) z).R) _
      rw [← flat]
      exact ny.neg
    · change Near (𝓝 (frozen (S.route.profile .I x) z).l) _
      rw [← flat]
      exact (Near.const (-1)).div ny nz
    · change Near (𝓝 (frozen (S.route.profile .I x) z).P) _
      rw [← flat]
      exact ny.neg.div (.const 2) (by norm_num)
    · exact tr.congr (.of_forall (congrArg Sample.gas flat.symm))
  flat := .of_forall fun _ _ _ => .refl ..
  late := .of_forall (.of_forall fun _ _ hz => S.flat_eq _ _ _ hz)
  early := .of_forall (.of_forall fun _ _ _ _ pop => (pop rfl).elim)

def full (S : Schedule) (x : ℝ) := S.edge x + S.ε/4

lemma full_in (S : Schedule) (x : ℝ) :
    S.full x ∈ (S.patch .third).box.inside x := by
  change S.route.root .I x + S.ε/2 < _ ∧ _ < S.route.top x - S.ε/2
  unfold full edge
  constructor <;> rarith [S.safe.pos, S.safe.gap x]

lemma entire (ready : ∀ r, (S.patch r).Ready)
    (hp : Slow S.route.m p) : ∃ w : Hy Pulse, S.Prefix p S.full w := by
  have lim : LimitedDiff (fun _ => 0) := by
    intro s v
    simpa using! Bound.const (0:ℝ)
  obtain ⟨_,h,hl⟩ := step (ready .core) rfl (start hp) lim
    (fun _ => .of_forall (fun _ => rfl)) (S.safe_patch _).edge_inside
  obtain ⟨_,k,kl⟩ := step (ready (.strip .I)) rfl h (hl (.inl rfl))
    (by intro e; cases e) (S.safe_patch _).edge_inside
  obtain ⟨w,l,_⟩ := step (ready .third) rfl k (kl (.inr rfl))
    (by intro e; cases e) S.full_in
  exact ⟨w,l⟩

/-! ## End properties -/

structure Shape (S : Schedule) (c : Side) (dom : ℝ → Set ℝ)
    (l : ℝ) (e : ℝ → ℝ) : Prop where
  left : ∀ x, l + S.ε ≤ S.route.root c x
  right : ∀ x, S.route.root c x + S.ε ≤ e x
  sub : ∀ x, Icc (l-S.ε/4) (e x+S.ε/4) ⊆ dom x
  cd : ContDiff ℝ S.route.m e

lemma shapeI (S : Schedule) : S.Shape .I (fun x => Iic (S.full x)) (-4) S.edge where
  left x := by rarith [S.safe.pos,S.safe.core x]
  right x := by unfold edge; rarith [S.safe.pos,S.safe.gap x]
  sub _ _ hy := hy.2
  cd := S.cd_edge.of_le le_self_add

lemma shapeE (S : Schedule) : S.Shape .E (S.patch (.strip .E)).box.inside
    (S.route.final.h - S.ε) (fun _ => S.b) where
  left _ := by unfold Route.root; rarith
  right _ := le_rfl
  sub x y hy := by
    unfold Schedule.b at hy
    change S.route.final.h - 2*S.ε < y ∧ y < S.route.final.h + 2*S.ε
    constructor <;> rarith [hy.1,hy.2,S.safe.pos]
  cd := contDiff_const

namespace Sound

variable {l : ℝ}
variable (h : S.Sound c p dom w) (sh : S.Shape c dom l e)
include h sh

local notation "L" => Leg.mk w l (e ∘ p) (S.ε/4)

lemma segment (n : Near (𝓝 x) (p s)) (hy : Ev (y ∈ (L).seg s)) :
    ∃ z, Near (𝓝 z) y ∧ S.Point c w s y x z := by
  obtain ⟨z,m,k⟩ := (Near.const (l-S.ε/4)).exists_IccR (z := y)
    ((n.map_nhds sh.cd.continuous.continuousAt).add (.const (S.ε/4))) hy
  exact ⟨z,k,h.point n k (sh.sub _ m)⟩

lemma early_leg : Ev (L).Early := by
  obtain ⟨d,hd⟩ := exists_near (𝓝[>] (0:ℝ))
  have nd := hd.of_within
  let root := S.route.root c 0
  let a := root-S.ε/2
  let b := root+S.ε/2
  have signs : Ev (∀ s, p s = 0 → ∀ y ∈ (L).seg s,
      (y ∈ Icc a b → w.k (s,y) ≤ -d) ∧ (y ≤ a → w.q (s,y) ≤ -d) ∧ (b ≤ y → d ≤ w.q (s,y))) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨z,n,r⟩ := h.segment sh ((Near.const 0).congr (filter_all _ => (¡hs).symm)) hy
    refine ev_and.mpr ⟨ev_imp.mpr fun ny => ?_, ev_and.mpr
      ⟨ev_imp.mpr fun ny => ?_, ev_imp.mpr fun ny => ?_⟩⟩
    · obtain ⟨l₀,r₀⟩ := n.closed isClosed_Icc ny
      unfold a b root at *
      have neg := (S.safe.collar c 0 z (abs_le.mpr
        ⟨by rarith [l₀,S.safe.pos],by rarith [r₀,S.safe.pos]⟩)).1.2
      exact filter_all _ => (¡(r.follows.k.ev_lt nd.neg (by simpa))).le
    · unfold a root at ny
      have neg := r.zone.q_neg ((n.le (.const _) ny).trans_lt (by rarith [S.safe.pos]))
      exact filter_all _ => (¡(r.follows.q.ev_lt nd.neg (by simpa))).le
    · unfold b root at ny
      have pos := r.zone.q_pos (lt_of_lt_of_le (by rarith [S.safe.pos]) ((Near.const _).le n ny))
      exact filter_all _ => (¡(nd.ev_lt r.follows.q pos)).le
  have p₀ := S.safe.pos
  filter_upwards [hd.mem_of_within,h.slow.start,h.early,signs] with _ dp st er g
  refine ⟨e 0, a,b,d,?_,?_,?_,dp,?_⟩
  · change l < S.route.root c 0 - S.ε/2
    rarith [p₀,sh.left 0]
  · unfold a b; rarith [p₀]
  · unfold b root; rarith [p₀,sh.right 0]
  filter_upwards [st,er] with s hs er
  refine ⟨congrArg e hs, fun y hy => ?_⟩
  obtain ⟨k,l₀,r₀⟩ := g s hs y hy
  refine ⟨k,l₀,r₀,fun v pop => ?_⟩
  have k := er y (sh.sub _ hy) v pop
  rw [hs] at k
  unfold a b root
  constructor <;> rarith [abs_lt.mp k]

lemma good {m : ℕ} (hm : m ≤ S.route.m) : Ev ((L).Good m) := by
  obtain ⟨M,k⟩ := exists_near (atTop (α := ℝ))
  have all : Ev (∀ s, ∀ y ∈ (L).seg s,
      w.Regular m (s,y) ∧ w.Solves 1 (s,y) ∧ w.Positive (s,y) ∧
      |w.q (s,y)| ≤ M ∧ |w.k (s,y)| ≤ M ∧ |Pulse.dy w.k (s,y)| ≤ M ∧
      w.R (s,y) ∈ Icc M⁻¹ M ∧ w.l (s,y) ∈ Icc M⁻¹ M ∧ w.P (s,y) ∈ Icc M⁻¹ M ∧
      w.Support M (s,y)) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨_,n⟩ := h.slow.near s
    obtain ⟨_,_,r⟩ := h.segment sh n hy
    exact filter_all _ => ⟨(¡r.regular).mono hm, ¡r.solves, ¡r.positive, ¡(r.bounds k)⟩
  have pos := S.safe.pos
  have lt x : l < e x := by rarith [pos,sh.left x,sh.right x]
  have sides : Ev (∀ s, w.q (s,l) < 0 ∧ deriv (e ∘ p) s < w.q (s,e (p s))) := by
    refine ev_forall.mpr fun s => ?_
    obtain ⟨x,n⟩ := h.slow.near s
    have a := h.point n (.const l) (sh.sub _ (by constructor <;> rarith [lt x,pos]))
    have d := h.point n (n.map_nhds sh.cd.continuous.continuousAt)
      (sh.sub _ (by constructor <;> rarith [lt x,pos]))
    exact ev_and.mpr
      ⟨a.follows.q.ev_lt (.const _) (a.zone.q_neg (by rarith [sh.left x,pos])),
       (h.slow.deriv_comp S.route.m_ne sh.cd S.route.one_le s).ev_lt d.follows.q
         (d.zone.q_pos (by rarith [sh.right x,pos]))⟩
  filter_upwards [all,k.ev (eventually_gt_atTop 0),h.slow.cd,sides,h.early_leg sh]
    with _ a k cd d er
  exact ⟨(sh.cd.comp cd).of_le (by exact_mod_cast hm),
    div_pos pos (by norm_num), fun _ => lt _,
    fun _ _ hy => (a _ _ hy).1, fun _ _ hy => (a _ _ hy).2.1,
    fun _ _ hy => (a _ _ hy).2.2.1, ⟨M,k,fun _ _ hy => (a _ _ hy).2.2.2⟩,
    fun s => (d s).1, fun s => (d s).2, er⟩

end Sound

/-! ## Assembly -/

lemma outgoing (h : S.Prefix p S.full w) (cd : Ev (ContDiff ℝ (S.route.m + 1) p)) :
    S.Outgoing p (take w (S.edge ∘ p)) := by
  have pos := S.safe.pos
  have t := h.toSound.trace S.shapeI.cd (fun x => show _ ≤ S.full x by unfold full; rarith [pos])
    (fun x => (le_abs_self _).trans' (by rarith [S.shapeI.right x,pos]))
  exact ⟨h.slow,cd,t.varies,t.follows,t.constrained,t.start,t.late⟩

lemma pair (ready : ∀ r, (S.patch r).Ready) (hp : Slow S.route.m p)
    (cd : Ev (ContDiff ℝ (S.route.m + 1) p))
    {m : ℕ} (hm : m ≤ S.route.m) :
    ∃ a : Pair, a.Good m S.route.final S.route.lo S.b := by
  obtain ⟨w,h⟩ := entire ready hp
  obtain ⟨p',a',T,i,M⟩ := reverse (outgoing h cd)
  obtain ⟨u,k,eq⟩ := (ready _).build i
  have E := sound_patch i.slow k
  have L := h.toSound.good S.shapeI hm
  have R := E.good S.shapeE hm
  have pos := S.safe.pos
  have d := S.safe.gap 1
  simp only [Route.root, Route.top, S.route.path_one] at d
  have same {r : Radial} {y s : ℝ} {q : Pulse} (g : read q (s,y) = frozen r y) :
      q.Same r.pulse (s,y) (s,y) := same_iff.mpr g
  apply ev_const.mp
  filter_upwards [L,R,M,eq,h.flat,h.late,E.late,hp.stop] with _ l r m eq flat late late' st
  refine ⟨⟨⟨w, -4, S.edge ∘ p, S.ε/4⟩,
    ⟨u,S.route.final.h - S.ε,fun _ => S.b,S.ε/4⟩,T⟩,
    l,r,rfl,?_,?_,?_,flat,fun _ => rfl,
    m.cd.of_le (by exact_mod_cast hm), m.speed, m.onto, m.seam _ _ rfl rfl eq, ?_,?_⟩
  · dsimp; constructor <;> rarith [pos,S.safe.lo]
  · dsimp [Schedule.b]; rarith [pos]
  · dsimp [Schedule.b]; rarith [d,pos]
  · filter_upwards [late,st,m.late] with s late hp shift
    refine ⟨?_,shift,fun y hy => same ?_⟩
    · change S.edge (p s) = _; rw [hp,S.edge_eq,S.route.path_one]
    · rw [← S.route.path_one]
      exact late y hy
  · filter_upwards [late'] with s late y hy
    apply same
    rw [← S.route.path_one]
    exact late y (S.shapeE.sub _ hy)

end Schedule

/-! ## Slow path and widths -/

open Real

lemma bounded_transition : ∃ M, ∀ x, |deriv smoothTransition x| ≤ M := by
  obtain ⟨B,h⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    (smoothTransition.contDiff.continuous_deriv le_rfl).continuousOn
  refine ⟨max B 0, fun x => ?_⟩
  rcases lt_or_ge x 0 with n|n
  · rw [((hasDerivAt_const x 0).congr_of_eventuallyEq
      ((eventually_le_nhds n).mono fun _ => smoothTransition.zero_of_nonpos)).deriv, abs_zero]
    exact le_max_right ..
  rcases le_or_gt x 1 with l|l
  · exact (h x ⟨n,l⟩).trans (le_max_left ..)
  · rw [((hasDerivAt_const x 1).congr_of_eventuallyEq
      ((eventually_ge_nhds l).mono fun _ => smoothTransition.one_of_one_le)).deriv, abs_zero]
    exact le_max_right ..

lemma exists_slow (m : ℕ) : ∃ p : Hy (ℝ → ℝ), Slow m p ∧ Ev (ContDiff ℝ (m+1) p) := by
  obtain ⟨d,n⟩ := exists_near (𝓝[>] (0:ℝ))
  let p : Hy (ℝ → ℝ) := fun s => smoothTransition (d*s)
  have cd : Ev (ContDiff ℝ (m+1) p) :=
    .of_forall (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have dp : Ev (0 < d) := n.mem_of_within
  refine ⟨p, ⟨filter_all _ => (¡cd).of_le le_self_add, ?_, ?_, ?_, ?_⟩, cd⟩
  · exact .of_forall fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · exact filter_all _ => (eventually_le_atBot 0).mono fun _ hs =>
      smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (¡dp).le hs)
  · exact filter_all _ => (eventually_ge_atTop (1/d)).mono fun _ hs =>
      smoothTransition.one_of_one_le ((div_le_iff₀' ¡dp).mp hs)
  · intro s
    obtain ⟨M,h⟩ := bounded_transition
    have b : deriv smoothTransition (d*s) ≲ 1 := bound_one_iff.mpr ⟨M,.of_forall (h _)⟩
    refine (b.mul_nearR n.of_within).congr (.of_forall ?_)
    exact ((smoothTransition.contDiff.differentiable one_ne_zero _).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul d).congr_deriv (mul_one d))).deriv.symm

public theorem makeAPI [FiniteAPI] [StripAPI] : API where
  passage {m n shot F lo} le roll := by
    let R : Route := ⟨n,m+2,shot,F,lo, by omega, by omega, roll⟩
    obtain ⟨p,hp,cd⟩ := exists_slow R.m
    have ok : ∀ᶠ ε in 𝓝[>] (0:ℝ), R.Safe ε ∧ ∀ r, Patch.Ready ⟨R,r,ε⟩ := by
      filter_upwards [R.eventually_safe, Patch.ready R .core, Patch.ready R .third,
        Patch.ready R (.strip .I), Patch.ready R (.strip .E)] with _ s c t i e
      exact ⟨s,fun | .core => c | .third => t | .strip .I => i | .strip .E => e⟩
    have tend : Tendsto (fun b => b-shot.h) (𝓝[>] shot.h) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono ?_⟩
      · rw [← sub_self shot.h]
        exact (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi shot.h)
          (tendsto_id.sub (tendsto_const_nhds (x := shot.h))))
      · exact fun b h => show 0 < b-shot.h from sub_pos.mpr h
    filter_upwards [tend.eventually ok] with b k
    let S : Schedule := ⟨R,b-shot.h,k.1⟩
    have eq : b = S.b := (add_sub_cancel _ _).symm
    rw [eq]
    exact Schedule.pair (S := S) k.2 hp cd (Nat.le_add_right ..)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Adia.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia
