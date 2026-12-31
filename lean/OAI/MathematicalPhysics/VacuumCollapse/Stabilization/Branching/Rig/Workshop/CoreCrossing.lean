module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop.CoreDoor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop

/-!
# Latitude crossings

Ray crossing uniqueness in the collar and stability of the
target time. These use only the underlying geometry (not good launch
assumptions).
-/

set_option autoImplicit false

@[expose] public section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Ultra SmoothBranching.Cyl SmoothBranching.Rig.Pulse Matrix Set Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

noncomputable section

open SmoothBranching.Bichar Branching.Rig.Flight SmoothBranching.Rig.Flight

/-- On crossing a level, the sign can only change forwards. -/
lemma cross_up {f : ℝ → ℝ} {c a b : ℝ} (l : a < b)
    (h : ∀ t ∈ Icc a b, ContinuousAt f t ∧
      (f t = c → ∃ u : ℝ, 0 < u ∧ HasDerivAt f u t)) :
    c ≤ f a → c < f b := by
  refine Lor.chain_Icc (fun x y => c ≤ f x → c < f y) l
    (fun g k p => k (g p).le) (fun t m => mem_nhdsWithin_of_mem_nhds ?_)
  rcases lt_trichotomy (f t) c with k | k | k
  · exact ((h t m).1.eventually_lt_const k).mono fun _ e =>
      ⟨fun _ p => (e.not_ge p).elim,fun _ p => (k.not_ge p).elim⟩
  · obtain ⟨u,pos,d⟩ := (h t m).2 k
    filter_upwards [eventually_nhdsWithin_iff.mp
      ((hasDerivAt_iff_tendsto_slope.mp d).eventually (lt_mem_nhds pos))] with s e
    simp only [slope_def_field,k] at *
    constructor
    · intro g p; linarith [(lt_div_iff_of_neg (sub_neg.mpr g)).mp (e g.ne)]
    · intro g p; linarith [(lt_div_iff₀ (sub_pos.mpr g)).mp (e g.ne')]
  · exact ((h t m).1.eventually (lt_mem_nhds k)).mono fun _ e => ⟨fun _ _ => k,fun _ _ => e⟩

def altitude (g : Met) (x : V 4) (p : V 3) (q : ℝ) := lat (pos g x p q)

def ascent (g : Met) (x : V 4) (p : V 3) (q : ℝ) :=
  fderiv ℝ lat (pos g x p q) (glide g x p q)

/-- Crossing hypothesis at one latitude. -/
def Rising (g : Met) (c : ℝ) :=
  ∀ ⦃x p q⦄, Reach g x p q → altitude g x p q = c → 0 < ascent g x p q

lemma rising {f : Fabric} (h : Base f) {c} (hc : c ∈ collar) : Rising (met f) c :=
  fun _ _ _ r e => lat_tang h r.finish r.reverse.nonzero (by rw [← e] at hc; exact hc)

section

variable {g : Met} {x : V 4} {p : V 3} {a b q c : ℝ}

lemma altitude_deriv (r : Reach g x p q) :
    HasDerivAt (altitude g x p) (ascent g x p q) q :=
  ((contDiffAt_lat r.finish).differentiableAt_one.hasFDerivAt).comp_hasDerivAt q r.deriv

lemma Rising.cross (h : Rising g c) (sa : Reach g x p a) (sb : Reach g x p b) (l : a < b) :
    c ≤ altitude g x p a → c < altitude g x p b := by
  apply cross_up l
  intro t m
  have r : Reach g x p t :=
    (uIcc_subset_uIcc_union_uIcc (b:=x 0) (Icc_subset_uIcc m)).elim
      (fun m => sa.sub (uIcc_comm a (x 0) ▸ m)) sb.sub
  exact ⟨(altitude_deriv r).continuousAt,fun e => ⟨_,h r e,altitude_deriv r⟩⟩

lemma Rising.lower (h : Rising g c) (sa : Reach g x p a) (sb : Reach g x p b) (l : a ≤ b)
    (k : altitude g x p b ≤ c) : altitude g x p a ≤ c :=
  l.eq_or_lt.elim (fun e => e.symm ▸ k)
    (fun e => le_of_not_gt fun d => k.not_gt (h.cross sa sb e d.le))

lemma Rising.segment (h : Rising g c) (r : Reach g x p q) {k : Half}
    (d : 0 ≤ k.sign * (q-x 0))
    (s : lat x ≤ c) (f : k = .future → altitude g x p q ≤ c) :
    Segment c g k x p q := by
  refine ⟨d,r.lives,fun u m => ⟨r.mem m,?_⟩⟩
  change altitude g x p u ≤ c
  cases k
  · have l : q ≤ x 0 := by simp at d; linarith
    apply h.lower (r.sub m) (r.sub left_mem_uIcc) (by simpa [l] using m.2)
    rw [altitude,pos_start]; exact s
  · have l : x 0 ≤ q := by simpa using d
    exact h.lower (r.sub m) r (by simpa [l] using m.2) (f rfl)

lemma seg_reach {k} (s : Segment c g k x p q) : Reach g x p q :=
  s.2.mono (fun _ m => m.1)

lemma seg_mono {k c'} (s : Segment c g k x p q) (l : c ≤ c') :
    Segment c' g k x p q :=
  ⟨s.1,s.2.mono (fun _ m => ⟨m.1,m.2.trans l⟩)⟩

lemma seg_alt {k} (s : Segment c g k x p q) : altitude g x p q ≤ c :=
  s.2.finish.2

lemma seg_sub {k} (s : Segment c g k x p q) (m : a ∈ uIcc (x 0) q) :
    Segment c g k x p a := by
  refine ⟨?_,s.2.sub m⟩
  have l := s.1
  rw [mem_uIcc] at m
  cases k <;> simp at l ⊢ <;> rcases m with m|m <;> linarith

open Classical in
def crossing (g : Met) (c : ℝ) (x : V 4) (p : V 3) :=
  if e : ∃ q, Reach g x p q ∧ altitude g x p q = c then e.choose else 0

lemma Rising.hit (h : Rising g c) (r : Reach g x p q) (e : altitude g x p q = c) :
    q = crossing g c x p := by
  have f : ∃ q, Reach g x p q ∧ altitude g x p q = c := ⟨_,r,e⟩
  rw [crossing,dite_eq_left f]
  have t := f.choose_spec
  exact le_antisymm (le_of_not_gt fun l => e.le.not_gt (h.cross t.1 r l t.2.ge))
    (le_of_not_gt fun l => t.2.le.not_gt (h.cross r t.1 l e.ge))

lemma altitude_bound (r : Reach g x p q) : altitude g x p q ≤ 1 := by
  have : pos g x p q ∈ work 1 := by rw [work_full le_rfl]; exact r.finish
  exact this.2

lemma rising_full (c1 : 1 < c) : Rising g c :=
  fun _ _ _ r e => False.elim (((altitude_bound r).trans_lt c1).ne e)

lemma Rising.unclipped (h : Rising g c) {b B ν} {k : Half} (l : c ≤ b)
    (s : lat x ≤ c) (f : Flight.Good b B ν g k x p)
    (e : ¬ Clipped c k) (d : 0 ≤ k.sign * (q - x 0)) :
    Segment c g k x p q := by
  have big (a : k = .future) : 1 ≤ c := le_of_not_gt fun lt => e ⟨lt,a⟩
  have full : k = .past ∨ 1 ≤ b := by
    cases k
    · exact .inl rfl
    · exact .inr ((big rfl).trans l)
  have r := seg_reach (f.segment full _ d)
  exact h.segment r d s fun a => (altitude_bound r).trans (big a)

lemma Rising.traverse (h : Rising g c) {b B ν} (l : c ≤ b) (b1 : b < 1)
    (s : lat x ≤ c) (f : Flight.Good b B ν g .future x p) :
    Segment c g .future x p (crossing g c x p) ∧
    altitude g x p (crossing g c x p) = c ∧
    crossing g c x p - x 0 ≤ B * rad x := by
  obtain ⟨t,k,d,e⟩ := f.future b1 rfl
  change altitude g x p t = b at e
  have it : x 0 ≤ t := by simpa using k.1
  obtain ⟨q,m,eq⟩ := intermediate_value_Icc it
    (fun _ m => (altitude_deriv ((seg_reach k).sub
      (Icc_subset_uIcc m))).continuousAt.continuousWithinAt)
    (show c ∈ Icc _ _ from ⟨by rw [altitude,pos_start]; exact s,e.symm ▸ l⟩)
  have r := (seg_reach k).sub (Icc_subset_uIcc m)
  rw [← h.hit r eq]
  exact ⟨h.segment r (by simpa using m.1) s (fun _ => eq.le),eq, (sub_le_sub m.2 le_rfl).trans d⟩

end

section
open SmoothBranching.Extensions
open scoped Vec

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev CAt (n : ℕ∞ω) (l : Filter ι) (i : ι)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ι → E → F) :=
  TendsCAt n l f (f i)

/-- A continuous family for calculating crossings. -/
structure Moves (n : ℕ∞ω) (l : Filter ι) (i : ι) (g : ι → Met) (c : ℝ) : Prop where
  one : 1 ≤ n
  top : n ≠ ω
  point : pure i ≤ l
  met : ∀ x ∈ X, CAt (n+1) l i g x
  props : ∀ᶠ j in l, (∀ x ∈ X, Regular (g j) x) ∧ Rising (g j) c

namespace Moves

variable {n l} {i : ι} {g : ι → Met} {c} (h : Moves n l i g c)
  {z : E} {x : ι → E → V 4} {p : ι → E → V 3}
include h

lemma rise : Rising (g i) c :=
  (eventually_pure.mp (h.props.filter_mono h.point)).2

lemma pos_at {q : ι → E → ℝ} (jx : CAt n l i x z) (jp : CAt n l i p z) (jq : CAt n l i q z)
    (r : Reach (g i) (x i z) (p i z) (q i z)) :
    CAt n l i (fun j y => pos (g j) (x j y) (p j y) (q j y)) z ∧
    ∀ᶠ t in l ×ˢ 𝓝 z, Reach (g t.1) (x t.1 t.2) (p t.1 t.2) (q t.1 t.2) := by
  have v : Along (g i) (x i z 0) (sp (x i z),p i z) (q i z)
      (fun y => PlotAt (n+1) l (fun j (_ : ℝ) => g j) (fun _ => g i) (0,y)) := by
    intro s m
    refine plotAt_dummy (h.met _ (r.mem m)) (r.sub m).reverse.regular ?_ _
    filter_upwards [tendsto_fst.eventually h.props,
      tendsto_snd.eventually (isOpen_X.eventually_mem (r.mem m))] with _ h m using h.1 _ m
  have a : CAt n l i (fun j y => ((0:ℝ),x j y 0,(sp (x j y),p j y),q j y)) z :=
    tendsCAt_fixed.prodMk ((jx.post (g:=fun x => x 0) (by fun_prop)).prodMk
      (((jx.post (g:=sp) contDiffAt_id.sp).prodMk jp).prodMk jq))
  have k := a.andThen (Lives.tends_param (G:=fun (_ : ℝ) => g i) r.lives h.one h.top v).1
  refine ⟨(jq.prodMk k.fst).post (contDiffAt_fst.tx contDiffAt_snd),
    (tendsto_fst.prodMk a.tendsto).eventually
      (Through.eventually_param (G:=fun (_ : ℝ) => g i) r.through isOpen_X
        (fun s m => (v s m).of_le (add_le_add_left h.one 1)))⟩

lemma crossing_at [CompleteSpace E] (jx : CAt n l i x z) (jp : CAt n l i p z)
    {q} (r : Reach (g i) (x i z) (p i z) q) (e : altitude (g i) (x i z) (p i z) q = c) :
    CAt n l i (fun j y => crossing (g j) c (x j y) (p j y)) z := by
  obtain ⟨v,w⟩ := h.pos_at (z:=(z,q)) (tendsCAt_fst.andThen jx)
    (tendsCAt_fst.andThen jp) tendsCAt_snd r
  refine (root_tends h.point h.one ((v.post (contDiffAt_lat r.finish)).sub
    (tendsCAt_fixed (c:=c))) (sub_eq_zero.mpr e) ?_ ?_).1
  · show (fderiv ℝ (fun q => altitude (g i) (x i z) (p i z) q - c) q).IsInvertible
    rw [((altitude_deriv r).sub_const c).hasFDerivAt.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (h.rise r e).ne'),
      ContinuousLinearMap.ext (fun _ => by rfl)⟩
  · filter_upwards [w,tendsto_fst.eventually h.props] with _ w m e
    exact m.2.hit w (sub_eq_zero.mp e)

end Moves

/-! Jet crossing bound given a Hop to the crossing. -/

variable [CompleteSpace E] {β : Budget} {g : Hy Met}
  {c : Hy ℝ} {x : Hy (E → V 4)} {p : Hy (E → V 3)} {z : Hy E}

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma reach_open {g : Met} {x : E → V 4} {p : E → V 3} {q : E → ℝ} {z : E}
    (hx : ContinuousAt x z) (hp : ContinuousAt p z) (hq : ContinuousAt q z)
    (r : Reach g (x z) (p z) (q z)) :
    ∀ᶠ t in 𝓝 z, Reach g (x t) (p t) (q t) :=
  (((continuous_apply 0).continuousAt.comp hx).prodMk
    ((hx.sp.prodMk hp).prodMk hq)).eventually (r.through.eventually isOpen_X)

lemma crossing_jet (bz : ‖z‖ ≲[β] 1) (rise : Ev (Rising g c))
    (jx : AllJetAt β (rad (x z)) x z) (jp : AllJetAt β (rad (x z))⁻¹ p z) :
    let q : Hy ℝ := crossing g c (x z) (p z)
    let b : Hy ℝ := radius g (x z) (p z) q
    Hop β g (x z) (p z) q → Ev (altitude g (x z) (p z) q = c) →
    b * ascent g (x z) (p z) q ≐[β] 1 →
    AllJetAt β b (fun y => crossing g c (x y) (p y)) z := by
  intro q b hop e ba
  let a : Hy ℝ := ascent g (x z) (p z) q
  change b * a ≐[β] 1 at ba
  let f : Hy (E → ℝ) := fun y => (crossing g c (x y) (p y)-q)*a
  have zero : Ev (f z = 0) := .of_forall (by simp [f,q])
  have na : Ev (a ≠ 0) := by rigrow [ba]
  have bm : q ≲[β] b := hop.base_sizes.2.2
  let r : Hy (E × ℝ → ℝ) :=
    fun t => altitude g (x t.1) (p t.1) (q + t.2/a) - c
  have jr : AllJetAt β 1 r (z,0) := by
    have jf : AllJetAt β 1 (fun t : E × ℝ => t.1) (z,0) := by rijet [bz]
    have jq : AllJetAt β b (fun t : E × ℝ => q + t.2/a) (z,0) := by rijet [bz,ba,bm,na]
    have j := (hop.plot (.of_forall (by intro; rfl)) (.of_forall (by intro; rfl)) (.of_forall (by simp))
      (jf.comp_left jx) (jf.comp_left jp) jq).1
    have m := lat_jet (by simpa using hop.reach.mono Reach.finish)
      (j.mono (by simp [radius]; rigrow []))
    have m' := m.val
    simp only [zero_div,add_zero] at m'
    unfold altitude at e
    exact m.sub (.const (by rigrow [e,m']))
  have d : Ev (fderiv ℝ (fun t => r (z,t)) (f z) = ContinuousLinearMap.id ℝ ℝ) := by
    filter_upwards [hop.reach,na,zero] with _ s n k
    rw [k]
    have d := ((hasDerivAt_id' (0:ℝ)).div_const a).const_add q
    have o : HasDerivAt (altitude g (x z) (p z)) a (q+0/a) := by simpa using altitude_deriv s
    have t : HasDerivAt (fun t => r (z,t)) 1 0 := by
      simpa [r,one_div,n] using (o.comp (h:=fun t => q + t/a) _ d).sub_const c
    rw [t.hasFDerivAt.fderiv]; ext; simp
  have j : AllJetAt β 1 f z := by
    have u : UnitOn β (ContinuousLinearMap.id ℝ ℝ) :=
      .of_near ⟨.refl ..,rfl⟩ (.const ..)
    refine (root_jet (f:=f) (p:=z) (jr.congr_point (zero.mono fun k => by rw [k]))
      ((e.and zero).mono fun p => by simp [r,p.1,p.2]) (u.congr (d.mono Eq.symm))
      (by rigrow [zero]) ?_).1
    filter_upwards [rise,hop.reach,na,zero,(jx 0).cd,(jp 0).cd] with _ h s n k dx dp
    have v : ∀ᶠ t in 𝓝 (z,f z), Reach g (x t.1) (p t.1) (q+t.2/a) :=
      reach_open (dx.continuousAt.comp (f:=Prod.fst) continuousAt_fst)
        (dp.continuousAt.comp (f:=Prod.fst) continuousAt_fst)
        (by fun_prop) (by simpa [k])
    refine v.mono fun t w et => ?_
    dsimp only [f]
    rw [← h.hit w (sub_eq_zero.mp et),add_sub_cancel_left,div_mul_cancel₀ _ n]
  have v : AllJetAt β b (fun y => q + f y / a) z := by rijet [j,na,bm,ba]
  exact v.congr (na.mono fun n => .of_forall fun _ => by simp [f,n])

end
end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Workshop
