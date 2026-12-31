module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell.Crowd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesCylAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Paying for shell estimates

Ml4, Mn1, Xj. Using the absolute tests of `Spaces.SharpKit`.
Localize the payment term and its scales under a violation hypothesis;
use `WaveAPI` on the resulting thin sets.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open scoped SmoothBranching.Rig.Pulse.PJ SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shell

open Set Filter SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Dome Matrix
open SmoothBranching.Cyl hiding back
open SmoothBranching.Rig.Flight hiding age Cone
open Branching.Rig.Flight hiding age Cone
open SmoothBranching.Bichar hiding mom
open Optic SmoothBranching.Rig.Spaces MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

-- Bundle the scale hypotheses for all lemmas.

set_option linter.unusedSectionVars false

section
variable {α ι : Type} {β : Budget} {M : Hy (Set α → ℝ)} {p : Hy ℝ} {U : Hy (Set α)}

lemma Heavy.either (h : Heavy β M p U) (f : Hy (α → Prop)) :
    ∃ W : Hy (Set α), W ⊏ U ∧ Heavy β M p W ∧
      ((∀ {x : Hy α}, Ev (x ∈ W) → Ev (f x)) ∨
       (∀ {x : Hy α}, Ev (x ∈ W) → Ev (¬ f x))) := by
  classical
  obtain ⟨i,W,_,wu,hw,g⟩ := h.label Finset.univ (by ugrow []) (fun x => decide (f x))
    (fun _ _ => .of_forall (Finset.mem_univ _))
  refine ⟨W,wu,hw,?_⟩
  by_cases hi : Ev (i = true)
  · left; exact fun hx => ((g _ hx).and hi).mono fun ⟨e,h⟩ => of_decide_eq_true (e.trans h)
  · right; exact fun hx => ((g _ hx).and (ev_not.mpr hi)).mono fun ⟨e,h⟩ f => h (by rw [← e]; simp [f])

/-- Unpack a cost dominated by an envelope: can arrange it is cheap
or dominated by one fixed term. -/
lemma Heavy.unwrap (s : Hy (α → ι → Prop)) (g : Hy (α → ι → ℝ)) (a : Hy (α → ℝ))
    (h : Heavy β M p U)
    (e : ∀ x : Hy α, Ev (x ∈ U) → Encloses (s x) (g x) (a x))
    {S : Hy (Finset ι)} (hs : S.card ≲[β] 1)
    (inc : ∀ x : Hy α, Ev (x ∈ U) → ∀ i : Hy ι, Ev (s x i) → Ev (i ∈ S)) :
    ∃ W : Hy (Set α), W ⊏ U ∧ Heavy β M p W ∧
      ((∀ x : Hy α, Ev (x ∈ W) → a x ≲ 1) ∨
       ∃ i : Hy ι, ∀ x : Hy α, Ev (x ∈ W) → Ev (s x i) ∧ a x ≲ g x i) := by
  obtain ⟨W,wu,hw,k|k⟩ := h.either (fun x => a x < 2)
  · exact ⟨W,wu,hw,.inl (fun x hx => by ugrow [k hx,(e x (wu hx)).one])⟩
  obtain ⟨i,F,_,fw,hf,r⟩ := hw.pick S hs
    (fun i => {x | s x i ∧ a x ≤ 2 * g x i}) (by
      intro x hx
      obtain ⟨i,hi,hg⟩ := (e x (wu hx)).selection.resolve_left (ev_not.mp (k hx))
      exact ⟨i,inc x (wu hx) _ hi,hi.and hg⟩)
  refine ⟨F,fw.trans wu,hf,.inr ⟨i,fun x hx => ⟨(r hx).left,?_⟩⟩⟩
  ugrow [(r hx).right,(e x (wu (fw hx))).one]

end

variable [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Deep] [Brief]

variable {n : Hy ℤ} {U : Hy (Set (V 4))} {x : Hy (V 4)} {D L : Hy ℝ} {i : Hy Lift}

lemma neighbors (i : Hy Lift) :
    ∃ S : Hy (Finset Lift), S.card ≲[subp] 1 ∧
      Ev (∀ j, Adj kit i j → j ∈ S) := by
  have c : Ev (∀ s : Finset Lift, (∀ j ∈ s, Adj kit i j) → (s.card : ℝ) ≤ budget) := by
    cases wk : weak with
    | false =>
      filter_upwards [good.strongTests wk] with _ h s g
      exact h.degree i s (fun j hj => (g j hj).2)
    | true =>
      filter_upwards [budget_one] with _ h s g
      have : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
        Bool.noConfusion (wk.symm.trans (g j hj).1)
      simpa [this] using zero_le_one.trans h
  have e : Ev (∃ S : Finset Lift, (∀ j, Adj kit i j → j ∈ S) ∧
      0 ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ budget) := by
    filter_upwards [c] with _ c
    have f : {j | Adj kit i j}.Finite := by
      by_contra inf
      obtain ⟨n,hn⟩ := exists_nat_gt budget
      obtain ⟨t,ts,tc⟩ := Set.Infinite.exists_subset_card_eq inf n
      exact hn.not_ge (tc ▸ c t (fun _ h => ts h))
    exact ⟨_,fun _ g => f.mem_toFinset.mpr g,Nat.cast_nonneg _, c _ (fun _ => f.mem_toFinset.mp)⟩
  obtain ⟨S,e⟩ := ev_exists.mp e
  exact ⟨S, by ugrow [e.right,box_tick,mac_subp], e.left⟩

abbrev shine : Hy (Lift → V 4 → ℝ) := glint kit

lemma spin (s : Grain n i D L x) :
    Ev (1 ≤ shine i (dy n x)) ∧ shine i (dy n x) ≲[poly] L / D := by
  have a := s.seat
  ugrow [a.glint_tick,a.ratio,s.age,s.width,s.ticks,subp_poly]

/-- If the angular price on a swatch is at least Q, we may charge a
factor 1/Q² in volume. In the high-cost case we can find one relevant
neighbor/payment direction and use the sky cap volume bound. -/
lemma Swatch.blink {Q : Hy ℝ} (s : Swatch n i D L U) (hp : Ev (0 < Q))
    (hq : ∀ x : Hy (V 4), Ev (x ∈ U) → Q ≲[poly] shine i (dy n x)) :
    volume.real U ≲[poly] Q⁻¹ ^ 2 * D * L^3 := by
  by_cases big : Q ≲[poly] 1
  · ugrow [big,hp,s.vol,subp_poly]
  have large : 1 ≺[poly] Q := big
  refine vol_contra s.sub fun hu => ?_
  obtain ⟨x,hx⟩ := hu.point
  obtain ⟨S,hs,inc⟩ := neighbors i
  obtain ⟨W,wu,hw,k⟩ := hu.unwrap
    (fun x j => Adj kit i j ∧ AimCone kit i j (dy n x))
    (fun x j => (angle kit i j (dy n x) + aspect kit i (dy n x))⁻¹)
    (fun x => shine i (dy n x))
    (fun _ hx => (s.at_mem hx).seat.glint_env)
    (hs.mono subp_poly) (fun _ _ _ h => (inc.and h).mono fun g => g.1 _ g.2.1)
  rcases k with k|⟨j,k⟩
  · obtain ⟨y,hy⟩ := hw.point
    exact big (by ugrow [hq y (wu hy), k y hy])
  apply hw.false
  refine (s.subset wu).cap_vol (h := (aim kit i j).half) (w := (aim kit i j).sky)
    (by ugrow [hp]) (by ugrow [large]) ?_ ?_
  · ugrow [spin (s.at_mem hx),s.size,hq x hx,hp]
  · intro y hy
    obtain ⟨f,g⟩ := k y hy
    have a := (s.at_mem (wu hy)).seat
    refine ⟨⟨a,f.right⟩, ?_⟩
    unfold angle at g
    ugrow [hq y (wu hy),g,
      radius_tick (ν i (aim kit i j).half (dy n y) - (aim kit i j).sky),a.ratio,hp]

variable {p : Hy ℝ} {M : Hy (Set (V 4) → ℝ)}

/-- Localize also in angular price. -/
lemma Heavy.star (h : Heavy poly M p U) (s : Swatch n i D L U) :
    ∃ (W : Hy (Set (V 4))) (Q : Hy ℝ), W ⊏ U ∧ Heavy poly M p W ∧ Ev (0 < Q) ∧
      (∀ x : Hy (V 4), Ev (x ∈ W) → shine i (dy n x) ≲ Q) ∧
      volume.real W ≲[poly] Q⁻¹ ^ 2 * D * L^3 := by
  obtain ⟨Q,W,_,wu,hw,v⟩ := h.pick bins (bin_count.mono subp_poly)
    (fun Q => {x | InBin Q (shine i (dy n x))}) (fun x hx =>
      bin_cover (by ugrow [spin (s.at_mem hx),(s.at_mem hx).ticks,r_pos,r_lt,subp_poly]))
  obtain ⟨x,hx⟩ := hw.point
  have hp := (bin_same (v hx)).1.left
  exact ⟨W,Q,wu,hw,hp,fun _ hx => (bin_same (v hx)).2.1,
    (s.subset wu).blink hp (fun _ hx => by ugrow [bin_same (v hx)])⟩

lemma visible (h : Ev (View kit i x)) : Seat i x := window (view_window h)

/-- Single-site envelope: unpack and also localize in the two scales. -/
lemma Heavy.shred (g : Hy (Lift → V 4 → ℝ)) (a : Hy (V 4 → ℝ))
    (h : Heavy poly M p U) (hu : U ⊏ ringSet)
    (env : ∀ x : Hy (V 4),
      Encloses (fun i => View kit i x) (fun i => g i x) (a x))
    (n : Hy ℤ) :
    ∃ W : Hy (Set (V 4)), W ⊏ U ∧ Heavy poly M p W ∧
      ((∀ x : Hy (V 4), Ev (x ∈ W) → a (dy n x) ≲ 1) ∨
      ∃ (i : Hy Lift) (D L : Hy ℝ), Swatch n i D L W ∧
        ∀ x : Hy (V 4), Ev (x ∈ W) → a (dy n x) ≲ g i (dy n x)) := by
  obtain ⟨W,wu,hw,k⟩ := h.unwrap
    (fun x i => View kit i (dy n x)) (fun x i => g i (dy n x)) (fun x => a (dy n x))
    (fun _ _ => env _) (slot_poly n)
    (fun _ hx _ hi => slot (hu hx) (visible hi))
  rcases k with k|⟨i,k⟩
  · exact ⟨W,wu,hw,.inl k⟩
  obtain ⟨D,L,F,fw,hf,s⟩ := hw.swatch subp_poly (wu.trans hu)
    (fun hx => visible (k _ hx).1)
  exact ⟨F,fw.trans wu,hf,.inr ⟨i,D,L,s,fun _ hx => (k _ (fw hx)).2⟩⟩

/-! ## Atom estimates -/

/-- Payment gain against a test wave z on U. -/
abbrev Tested (z : Hy (V 4 → ℝ)) (U : Hy (Set (V 4))) (c : Hy ℝ) :=
  z ≲g[poly, Gauge.L2 (volume.restrict (closure U))] c

def Mild (z : Hy (V 4 → ℝ)) :=
  ∀ {U : Hy (Set (V 4))} {D L : Hy ℝ}, Thin poly D L (closure U) → Tested z U √D

structure Warm (n : Hy ℤ) (z : Hy (V 4 → ℝ)) : Prop where
  mild : Mild z
  shell {U : Hy (Set (V 4))} {D L : Hy ℝ} {i : Hy Lift} (s : Swatch n i D L U) :
    Tested z U √(L*D)
  pair {U : Hy (Set (V 4))} {D L E F : Hy ℝ} {i j : Hy Lift}
    (s : JointCut n i j D L E F U) : Tested z U √(D*E)

variable {z : Hy (V 4 → ℝ)}

section
variable [WaveAPI] {k m : Hy ℝ}

lemma mild {a : Hy Spaces.Coeff} (tz : Ev (Atom a 4 k m z)) : Mild z := by
  have t := AtomBd.ofAtom tz
  intro U D L s
  have size : z ≲g[poly, Gauge.L2 Micro.tvol] 1 / √k :=
    (t.size.mono subp_poly).trans (by ugrow [t.k1,t.m1])
  simpa only [one_mul] using WaveAPI.thin_half (by norm_num) t.k1 t.band size s

lemma warm {g : Hy Fabric} (hg : Like kit g)
    (tz : Ev (Atom (torInv (met g) n) 4 k m z)) :
    Warm n z := by
  have t := AtomBd.ofAtom tz
  have w := WaveAPI.est (hg.good.torMet_good n) (by norm_num) t
  refine ⟨mild tz, ?_, ?_⟩
  · intro U D L i s
    exact (w.shell (s.shell _)).trans (by ugrow [cuts D k⁻¹,t.k1,s.size])
  · intro U D L E F i j s
    by_cases le : D ≲[poly] E
    · exact (w.slab (s.thin le) (s.close.slab le hg)).trans
        (by ugrow [cuts D k⁻¹,t.k1,s.fst.size,s.snd.size])
    · have le : E ≲[poly] D := by ugrow [le]
      exact (w.slab (s.swap.thin le) (s.swap.close.slab le hg)).trans
        (by ugrow [cuts E k⁻¹,t.k1,s.fst.size,s.snd.size])
end

lemma finite (hu : U ⊏ ringSet) : Ev (volume U < ⊤) :=
  hu.sub.mono fun h => (measure_mono h).trans_lt ring_compact.measure_lt_top

lemma vol (hu : U ⊏ ringSet) : volume.real U ≲[poly] 1 := by
  have v : Ev (0 ≤ volume.real U ∧ volume.real U ≤ volume.real ringSet) :=
    hu.sub.mono fun h => ⟨measureReal_nonneg,measureReal_mono h ring_compact.measure_lt_top.ne⟩
  ugrow [v]

lemma vol_ball {l : Hy ℝ} (b : U ⊏ Metric.closedBall x l) : volume.real U ≲[poly] l^4 :=
  (volume0 (β := poly) (R := l) (z := x) (fun y hy => by
    have h := b hy
    simp only [Metric.mem_closedBall,dist_eq_norm] at h
    ugrow [h])).trans (by ugrow [])

lemma Mild.all (hz : Mild z) (hu : U ⊏ ringSet) : Tested z U 1 := by
  have t : Thin poly 1 1 (closure U) := by
    refine ⟨.of_forall isClosed_closure.measurableSet,Part.sub (in_closure hu),by ugrow [],
      (vol (in_closure hu)).trans (by ugrow []), ?_⟩
    intro x l hp hl
    exact (vol_ball (U := closure U ∩ Metric.closedBall x l)
      (fun hx => hx.right)).trans (by ugrow [cuts 1 l,hp,hl])
  simpa only [Real.sqrt_one] using hz t

lemma Mild.one (hz : Mild z) (s : Swatch n i D L U) : Tested z U √D :=
  hz ((s.shell 0).toThin.budget subp_poly)

abbrev Toll : Hy ((V 4 → ℝ) → Set (V 4) → ℝ) := piece Gauge.OneTwo.one volume

variable {f : Hy (V 4 → ℝ)}

/-- Apply a payment gain and a volume bound to the piece cost on U
(no measurability needed). -/
lemma test {a c : Hy ℝ} (hu : U ⊏ ringSet)
    (hz : Tested z U c)
    (hf : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] a * z x) :
    Toll f U ≲[poly] a * (√(volume.real U) * c) := by
  let W : Hy (Set (V 4)) := closure U ∩ toMeasurable volume U
  have wz : Tested z U c := hz
  have sub : U ⊏ W := Part.of (A := U) (D := W)
    (.of_forall (fun hx => ⟨subset_closure hx,subset_toMeasurable _ _ hx⟩))
  have eq : Ev (volume W = volume U) := by
    filter_upwards [Part.sub sub] with _ h
    exact le_antisymm ((measure_mono inter_subset_right).trans (measure_toMeasurable _).le)
      (measure_mono h)
  have fin : Ev (IsFiniteMeasure (volume.restrict W)) := (eq.and (finite hu)).mono fun ⟨e,h⟩ =>
    ⟨by rwa [Measure.restrict_apply_univ,e]⟩
  refine piece_pay sub
    (.of_forall (isClosed_closure.measurableSet.inter (measurableSet_toMeasurable ..)))
    (((wz.lsubset (.of_forall (fun h => h.left))).lto1 fin).trans ?_)
    (fun x hx => by ugrow [hf x hx])
  exact .of_ev_eq (eq.mono fun e => by simp [Measure.real,e])

/-! ## Singular weight tests -/

lemma Heavy.light (h : Heavy poly (Toll f) p U) (hu : U ⊏ ringSet)
    (hz : Mild z) (pay : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p * z x) : False :=
  h.false ((test hu (hz.all hu) pay).trans (by ugrow [vol hu]))

lemma Heavy.one (h : Heavy poly (Toll f) p U) (s : Swatch n i D L U)
    (hz : Mild z)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p * (L * D)⁻¹ * z x) : False :=
  h.false ((test s.sub (hz.one s) pay).trans (by ugrow [s.vol,s.size,subp_poly]))

lemma Heavy.glint (h : Heavy poly (Toll f) p U) (s : Swatch n i D L U)
    (hz : Warm n z)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) →
      f x ≲[poly] p * shine i (dy n x) / (L^2 * D) * z x) : False := by
  obtain ⟨W,Q,wu,hw,pq,hi,v⟩ := h.star s
  refine hw.false ((test (a := p * Q / (L^2 * D)) (s.subset wu).sub
    (hz.shell (s.subset wu)) (fun x hx => by ugrow [pay x (wu hx),hi x hx])).trans ?_)
  ugrow [v,s.size,pq]

lemma Heavy.pair {j : Hy Lift} {E F : Hy ℝ}
    (h : Heavy poly (Toll f) p U) (s : Swatch n i D L U) (t : Swatch n j E F U)
    (off : Ev (Off kit i j)) (hz : Warm n z)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) →
      f x ≲[poly] p * (D*E)⁻¹ * z x) : False := by
  by_cases hd : 1 ≲[poly] D
  · exact h.one t hz.mild (fun x hx => by ugrow [pay x hx,hd,t.size,subp_poly])
  by_cases he : 1 ≲[poly] E
  · exact h.one s hz.mild (fun x hx => by ugrow [pay x hx,he,s.size,subp_poly])
  have w : JointCut n i j D L E F U := ⟨s,t,off,hd,he⟩
  exact h.false ((test s.sub (hz.pair w) pay).trans (by ugrow [w.vol,s.size,t.size]))

lemma heavy_wool (h : Heavy poly (Toll f) p U) (hu : U ⊏ ringSet)
    (hz : Mild z)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p * wool kit (dy n x) * z x) :
    False := by
  obtain ⟨W,wu,hw,k⟩ := h.shred (fun i x => (R i x * d i x)⁻¹)
    (wool kit) hu venue.wool_env n
  rcases k with k|⟨i,D,L,s,k⟩
  · exact hw.light (wu.trans hu) hz (fun x hx => by ugrow [pay x (wu hx),k x hx])
  exact hw.one s hz fun x hx => by
    have a := s.at_mem hx
    ugrow [pay x (wu hx),k x hx,a.age,a.width,subp_poly]

lemma heavy_off (h : Heavy poly (Toll f) p U) (hu : U ⊏ ringSet)
    (hz : Warm n z)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p * offDues kit (dy n x) * z x) :
    False := by
  obtain ⟨W,wu,hw,k⟩ := h.unwrap
    (fun x ij => View kit ij.1 (dy n x) ∧ View kit ij.2 (dy n x) ∧ Off kit ij.1 ij.2)
    (fun x ij => (d ij.1 (dy n x) * d ij.2 (dy n x))⁻¹) (fun x => offDues kit (dy n x))
    (fun _ _ => venue.off_env _) (S := slots n ×ˢ slots n)
    (by ugrow [slot_poly n,count_product (slots n) (slots n)]) (fun _ hx _ f =>
      ((slot (hu hx) (visible f.left)).and (slot (hu hx) (visible f.right.left))).mono
        fun e => Finset.mem_product.mpr e)
  rcases k with k|⟨ij,k⟩
  · exact hw.light (wu.trans hu) hz.mild (fun x hx => by ugrow [pay x (wu hx),k x hx])
  obtain ⟨x,hx⟩ := hw.point
  obtain ⟨D,L,A,aw,ha,s⟩ := hw.swatch subp_poly (wu.trans hu)
    (fun h => visible (k _ h).1.left)
  obtain ⟨E,F,B,ba,hb,t⟩ := ha.swatch subp_poly s.sub
    (fun h => visible (k _ (aw h)).1.right.left)
  refine hb.pair (s.subset ba) t (k x hx).1.right.right hz fun y hy => ?_
  ugrow [pay y (wu (aw (ba hy))), (k y (aw (ba hy))).2,
    (s.at_mem (ba hy)).width, (t.at_mem hy).width, subp_poly]

lemma heavy_dues (h : Heavy poly (Toll f) p U) (hu : U ⊏ ringSet)
    (hz : Warm n z)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p * dues kit (dy n x) * z x) :
    False := by
  obtain ⟨W,wu,hw,k⟩ := h.shred (fun i x => shine i x / (R i x ^ 2 * d i x))
    (dues kit) hu venue.dues_env n
  rcases k with k|⟨i,D,L,s,k⟩
  · exact hw.light (wu.trans hu) hz.mild (fun x hx => by ugrow [pay x (wu hx),k x hx])
  exact hw.glint s hz fun x hx => by
    have a := s.at_mem hx
    ugrow [pay x (wu hx),k x hx,a.age,a.width,subp_poly]

lemma heavy_ledger (h : Heavy poly (Toll f) p U) (hu : U ⊏ ringSet)
    (hz : Warm n z)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p * ledger kit (dy n x) * z x) :
    False := by
  obtain ⟨W,wu,hw,k|k⟩ := h.either (fun x => dues kit (dy n x) ≤ offDues kit (dy n x))
  · exact heavy_off hw (wu.trans hu) hz fun x hx => by
      ugrow [pay x (wu hx),k hx,venue.ledger_eq (dy n x)]
  exact heavy_dues hw (wu.trans hu) hz fun x hx => by
    ugrow [pay x (wu hx),k hx,venue.ledger_eq (dy n x)]

/-! ## Layer estimate -/

lemma toll_bound (hu : U ⊏ ringSet) (hf : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p) :
    Toll f U ≲[poly] p * volume.real U :=
  piece_size (t := .one) (finite hu) (fun x hx => by ugrow [hf x hx])

lemma heavy_fee {l : Hy ℝ} (h : Heavy poly (Toll f) (p*l^3) U) (hu : U ⊏ ringSet)
    (ball : U ⊏ Metric.closedBall x l) (hl : Ev (0 < l ∧ l ≤ 1))
    (pay : ∀ x : Hy (V 4), Ev (x ∈ U) → f x ≲[poly] p * fee kit (dy n x)) :
    False := by
  obtain ⟨W,wu,hw,k⟩ := h.shred (fun i x => (d i x)⁻¹)
    (fee kit) hu venue.fee_env n
  apply hw.false
  rcases k with k|⟨i,D,L,s,k⟩
  · exact (toll_bound (p := p) (wu.trans hu)
      (fun x hx => by ugrow [pay x (wu hx),k x hx])).trans
      (by ugrow [vol_ball (wu.trans ball),hl])
  have v := s.vol_local hl.left (fun _ _ hx hy => ball_diam (ball (wu hx)) (ball (wu hy)))
  exact (toll_bound (p := p * D⁻¹) s.sub
    (fun x hx => by ugrow [pay x (wu hx),k x hx,(s.at_mem hx).width,subp_poly])).trans
    (by ugrow [v,cuts D l,cuts L l,s.size,hl,subp_poly])

lemma film (pay : ∀ x : Hy (V 4), Ev (x ∈ ringSet) →
    f x ≲[poly] p * r * fee kit (dy n x)) : Solve.Film f p := by
  have sup (x : Hy (V 4)) (hx : Ev (x ∈ ringSet)) : f x ≲[poly] p := by
    ugrow [pay x hx,venue.fee_tick (dy n x),r_pos]
  refine ⟨sup, ?_⟩
  intro x l hl
  have lr : Ev (0 < l ∧ l ≤ 1) :=
    (hl.and r_pos).mono fun ⟨⟨hx,k⟩,p⟩ => ⟨p.trans_le hx,k⟩
  let W : Hy (Set (V 4)) := ringSet ∩ Metric.closedBall x l
  have m : Ev (MeasurableSet W) :=
    .of_forall (ring_compact.measurableSet.inter measurableSet_closedBall)
  have v : W.indicator f ≲g[poly, Gauge.L1 volume] p*r*l^3 :=
    l_of_heavy_on ((Solve.Film.crude sup x l (lr.mono (·.1.le))).lindicator m).mem
      (fun h => heavy_fee h (fun hx => hx.left) (fun hx => hx.right) lr
        (n := n) (fun x hx => pay x hx.left))
  exact v.lrestrict.ldomOn (· ∈ W) (m.mono ae_restrict_mem)
    (fun _ hx => .of_ev_eq (hx.mono fun g => by rw [indicator_of_mem g]))

/-! ## Recentered jets -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : Hy (V 4 → E)} {β : Budget} {A s : Hy ℝ}

lemma recentered (hx : Ev (x ∈ ringSet)) (hs : Ev (s ≠ 0))
    (h : RawJet β A s u (dy n x)) :
    Solo β A s (recenter n u) x := by
  have j : Solo β A (2^n * s) u (dy n x) := Solo.narrow h
    (by ugrow [scale n hx,hs]) (by ugrow [scale n hx])
  apply AllJetAt.congr j
  exact .of_forall (.of_forall fun y => by
    change u (dy n (x+s • y)) = _
    rw [dy,smul_add,smul_smul]; rfl)

lemma ann_ne (n : Hy ℤ) (hx : Ev (x ∈ ringSet)) : Ev (dy n x ≠ 0) :=
  hx.mono fun g => (dy_eq_zero n).not.mpr (ring_ne g)

lemma regular (a : Hy (V 4 → ℝ)) (z : Ev (u 0 = 0))
    (pay : ∀ x : Hy (V 4), Ev (x ≠ 0) → RawJet β (a x) r u x)
    (k : ℕ) : Ev (IsCd k u) := by
  have h : Ev (∀ x, x ≠ 0 → ContDiffAt ℝ k u x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      Solo.cd (pay x hx) (by ugrow [r_pos,hx.mono rad_pos_iff.mpr]) k
  exact (z.and h).mono fun ⟨e,g⟩ => ⟨e,fun hx => g _ hx⟩

variable {g : Hy Fabric}

lemma metric_jet (hg : Like kit g) (hx : Ev (x ≠ 0)) :
    Solo subp 1 (rad x) (met g) x := by
  have h : Solo subp 1 (1 * rad x) (met g) x := (cd_iff_raw.mp hg.good.bound).2 x hx
  simpa only [one_mul] using h

lemma inv_metric (hg : Like kit g) (hx : Ev (x ≠ 0)) :
    Solo poly 1 (rad x) (fun y => (met g y)⁻¹) x := by
  have t : Temper (met g x) :=
    let ⟨_,s,e⟩ := hg.good.range
    ⟨_,s,(e.and hx).mono fun ⟨⟨c,g,h⟩,x⟩ => ⟨h _ x,c,g⟩⟩
  have h := (metric_jet hg hx).minv (t.sliced.mono (·.det_ne))
    (by ugrow [t.sizes,mac_subp])
  simp only [inv_one] at h
  exact AllJetAt.mono_budget h subp_poly

lemma met_close (hg : Like kit g) (hx : Ev (x ≠ 0)) :
    Solo poly r (rad x) (fun y => met g y - gph y) x := by
  unfold met gph
  simp only [met,← map_sub]
  have v : Solo poly r (rad x) (g-kit.g) x := by
    have f : Solo poly r (1*rad x) (g-kit.g) x := hg.close hx
    simpa only [one_mul] using f
  exact AllJetAt.map EAlg.mat v

/-- Trace coefficient: changing metric because of the norm. -/
lemma small_inverse (hg : Like kit g) (hx : Ev (x ≠ 0)) :
    AtScale poly x r r (fun _ y => (met g y)⁻¹ - (gph y)⁻¹) := by
  have p := hx.mono rad_pos_iff.mpr
  have j : Solo poly r (rad x)
      (fun y => -((met g y)⁻¹ * (met g y - gph y) * (gph y)⁻¹)) x := by
    pjet [inv_metric hg hx,inv_metric good.like hx,met_close hg hx]
  have k : Solo poly r (rad x) (fun y => (met g y)⁻¹ - (gph y)⁻¹) x := by
    apply AllJetAt.congr j
    filter_upwards [hg.good.sliced,good.like.good.sliced,hx] with _ h l hx
    have ne : ∀ᶠ y in 𝓝 (0 : V 4), x+rad x • y ≠ 0 :=
      (show ContinuousAt (fun y => x+rad x • y) 0 by fun_prop).eventually_ne (by simpa)
    filter_upwards [ne] with y ny
    unfold gph
    rw [mul_sub,sub_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h _ ny).det_ne),
      one_mul,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (l _ ny).det_ne),mul_one,neg_sub]
  exact (k.narrow (by ugrow [p]) (by ugrow [r_pos,r_lt])).joint

lemma inv_radial (hx : Ev (x ∈ ringSet)) :
    Solo poly 1 r (fun y => (rad y)⁻¹) x := by
  have j := (solo_rad (β := poly) (hx.mono ring_ne)).narrow (t := r)
    (by ugrow [ann hx]) (by ugrow [ann hx,r_pos,r_lt])
  have e : Ev (rad (x+r • 0) = rad x) := .of_forall (by simp)
  pjet [j,e, ann hx]

lemma pd_rc (u : V 4 → E) (n : ℤ) (i : Fin 4) :
    pd i (recenter n u) = ((2:ℝ)^n) • recenter n (pd i u) := by
  funext x
  change pd i (fun y => u ((2^n:ℝ) • y)) x = _
  rw [pd,fderiv_comp_smul]
  rfl

lemma bend_rc (u : V 4 → E) (n : ℤ) (i j : Fin 4) (x : V 4) :
    bend u (dy n x) i j = bend (recenter n u) x i j := by
  rw [bend_apply,bend_apply,pd_rc u n j,pd_const_smul,pd_rc,rad_dy,
    Pi.smul_apply,recenter_apply,smul_smul,smul_smul]
  congr 1
  ring

def sweeps (g u : Fabric) (y : V 4) := sweepTrace (met g y)⁻¹ (bend u y)

lemma trace_rc (g u : Fabric) (n : ℤ) {x : V 4} (hx : rad x ≠ 0) :
    traceBox (recenter n (met g))⁻¹ (recenter n u) x =
      ((rad x)⁻¹)^2 • recenter n (sweeps g u) x := by
  unfold traceBox
  rw [recenter_apply]
  unfold sweeps sweepTrace
  simp only [Finset.smul_sum, Pi.inv_apply, recenter_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [bend_rc,bend_apply,smul_comm ((rad x)⁻¹ ^ 2),inv_pow,inv_smul_smul₀ (pow_ne_zero 2 hx)]

lemma r_shift_pos (hx : Ev (x ∈ ringSet)) :
    Ev (∀ᶠ y in 𝓝 (0 : V 4), rad (x+r • y) ≠ 0) :=
  (ann hx).1.mono fun p =>
    (continuous_rad.continuousAt.comp
      (show ContinuousAt (fun y => x+r • y) 0 by fun_prop)).eventually_ne (by simpa using p.ne')

lemma to_trace {v : Hy Fabric} (hx : Ev (x ∈ ringSet))
    (hv : RawJet poly A r (sweeps g v) (dy n x)) :
    Solo poly A r (traceBox (recenter n (met g))⁻¹ (recenter n v)) x := by
  have j : Solo poly A r
      (fun y => ((rad y)⁻¹)^2 • recenter n (sweeps g v) y) x := by
    pjet [inv_radial hx,recentered hx (by ugrow [r_pos]) hv]
  exact AllJetAt.congr j ((r_shift_pos hx).mono fun ne => ne.mono fun _ h => trace_rc _ _ _ h)

lemma to_pd {j : Fin 4} (hx : Ev (x ∈ ringSet))
    (hv : RawJet poly A r (rpd j u) (dy n x)) :
    Solo poly A r (pd j (recenter n u)) x := by
  have a := recentered hx (by ugrow [r_pos]) hv
  have t := AllJetAt.smul (inv_radial hx) a
  apply (t.mono (by ugrow [])).congr
  exact (r_shift_pos hx).mono fun ne => ne.mono fun _ h => by
    dsimp only
    rw [← rpd_recenter, rpd, inv_smul_smul₀ h]

/-! ## Paying -/

variable [WaveAPI]

lemma pay_y (hg : Like kit g)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ ringSet) →
      Solo poly (p * ledger kit (dy n x)) r u x) (k : ℕ) :
    Pays poly k (torInv (met g) n) u p := by
  intro _ _ z hz
  refine integral_of_heavy (.of_forall ring_compact.measurableSet)
    (fun h => heavy_ledger h Part.refl (warm hg hz) ?_)
  intro x hx
  have b : zoomJet r k u x ≲[poly] p * ledger kit (dy n x) := (pay x hx k).bound
  ugrow [b]

lemma pay_h (n : Hy ℤ)
    (pay : ∀ x : Hy (V 4), Ev (x ∈ ringSet) →
      Solo poly (p * wool kit (dy n x)) r u x) (k : ℕ) :
    Pays poly k 0 u p := by
  intro _ _ z hz
  refine integral_of_heavy (.of_forall ring_compact.measurableSet)
    (fun h => heavy_wool (n := n) h Part.refl (mild hz) ?_)
  intro x hx
  have b : zoomJet r k u x ≲[poly] p * wool kit (dy n x) := (pay x hx k).bound
  ugrow [b]

variable [CylAPI]

lemma pay_x {a : Hy (Fans (EAlg.Ten ℝ))} (hg : Like kit g) (ha : Mold kit A a) (k : ℕ) :
    chorus a ≲g[poly, Spaces.X (met g) (tw r k)] A*r := by
  refine (spaces subp_poly).x_criterion hg.good k ?_ (fun n => pay_h n (fun x hx => ?_) k)
    (fun n j => pay_h n (fun x hx => ?_) k) (fun n => pay_y hg (fun x hx => ?_) k)
  · exact regular (fun _ => A) ha.support.chorus_origin
      (β := subp) (fun _ hx => (ha.size venue hx).solo) _
  · exact recentered hx (by ugrow [r_pos]) (ha.wool_first venue (ann_ne n hx)).fst.solo
  · exact to_pd hx ((ha.wool_first venue (ann_ne n hx)).snd.apply j).solo
  · have nx := ann_ne n hx
    exact to_trace hx (ha.trace_pert venue nx (inv_metric good.like nx) (small_inverse hg nx)).solo

lemma costs : ShellCosts kit where
  y hg _ _ _ _ a _ zero pay k :=
    (spaces subp_poly).y_criterion hg.good k
      (regular (fun x => a * ledger kit x) zero pay k)
      (fun n => pay_y hg (fun x hx => recentered hx (by ugrow [r_pos]) (pay _ (ann_ne n hx))) k)
  h := by
    intro _ _ _ _ a _ zero pay k
    rw [neg_div]
    exact (spaces subp_poly).h_criterion k
      (regular (fun x => a * wool kit x) zero pay k)
      (fun n => pay_h n (fun x hx => recentered hx (by ugrow [r_pos]) (pay _ (ann_ne n hx))) k)
  layer pay :=
    Solve.Layer.of_film fun k n => film (n := n) fun _ hx =>
      (recentered hx (by ugrow [r_pos]) (pay _ (ann_ne n hx)) k).bound
  x hg _ _ hm := pay_x hg hm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell
