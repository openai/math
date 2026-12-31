module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet.JointCurrent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Short packets

These use the temporal calculus as on long legs. For spatial calculus
the localization is now just a combination of widths and the center
neck rule; there are no middle boxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet

set_option autoImplicit false

-- We deliberately use common ambient assumptions across groups of
-- helper lemmas for these proofs of the parcel API.

set_option linter.unusedSectionVars false

public section
noncomputable section

section
open ZoomCalc Wave Echo Wave.Lab
open Echo.Rays (Dir)
open scoped FastAdd

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [KmanTheory] [GenericTheory] [IntegrationTheory]
variable [Channel.Theory]
variable {S : Stage} {T : BandSpec} {x y : K}
variable [TimeTheory] [TimeTestTheory] [TorusAPI.SpaceTheory]
variable [Neck.ExpansionTheory] [Neck.FamilyTheory] [Neck.NeckTheory]

/-! ## Widths -/

section
variable (S T)

@[expose] def Mode : Dock → K → ℝ → Prop
  | .center, x, w => w = S.w ∨ w = S.P.p ∧ High 0 (T.shortY x)
  | .wall, _, w => w = S.P.p

@[expose] def arcBall : Dock → ℝ → K → Set K
  | .center => shortBall
  | .wall => fun _ => kBall 0

/-- Arc probe for all three widths, allowing yaw throughout. -/
structure Peek (d : Dock) where
  x : K
  n : KS2
  here : x ∈ T.reach S.w d
  w : ℝ
  mode : Mode S T d x w
  r : K → K
  φ : K → K
  l : K → KS2
  ar : Arc r
  aφ : Arc φ
  al : Arc l
  radial (t) : t ∈ delta → r t ∈ arcBall d w x
  yawing (t) : t ∈ delta → φ t ∈ kBall S.P.p 0
  angular (t) : t ∈ delta → l t ∈ kBall w (yaw S.Q (φ t) n)

end

variable {d : Dock} {w : ℝ}

lemma arc_self : x ∈ arcBall d w x := by cases d; exact self_shortBall; exact mem_kBall

lemma arc_near : arcBall d w x ⊆ kBall 0 x := by
  cases d
  · exact Set.inter_subset_left
  · exact Set.Subset.rfl

lemma Mode.stay (h : Mode S T d x w) (hs : S.OK) (hx : x ∈ T.reach S.w d) :
    arcBall d w x ⊆ T.reach S.w d := by
  cases d
  · rcases h with e|⟨e,hy⟩
    · subst w; exact fun _ h => T.reach_rel hs.good.w0 hx h.2
    · subst w
      exact fun _ h => T.reach_rel_far hs.good.nonneg (T.reach_pos hs.good.w0 hx) hy h.2
  · exact T.reach_wall_ball hx

lemma Mode.bounds (h : Mode S T d x w) (hs : S.OK) : S.P.p ≤ w ∧ w ≤ S.w := by
  have a := hs.good.lt.le
  cases d
  · rcases h with rfl|⟨rfl,-⟩
    · exact ⟨a,le_rfl⟩
    · exact ⟨le_rfl,a⟩
  · rw [show w = _ from h]; exact ⟨le_rfl,a⟩

lemma Mode.exists (S : Stage) (T : BandSpec) (d x) : ∃ w, Mode S T d x w := by
  cases d
  · exact ⟨_,.inl rfl⟩
  · exact ⟨_,rfl⟩

namespace Peek
variable (z : Peek S T d) {t : K}

lemma step (hs : S.OK) (h : t ∈ delta) : z.r t ∈ T.reach S.w d :=
  z.mode.stay hs z.here (z.radial _ h)

lemma near (h : t ∈ delta) : z.r t ∈ kBall 0 z.x := arc_near (z.radial _ h)

lemma small (hs : S.OK) (h : t ∈ delta) : z.l t ∈ kBall S.P.p z.n :=
  kBall_trans (kBall_anti (z.mode.bounds hs).1 (z.angular _ h)) (by
    simpa only [Yaw.zero hs.good.ortho] using
      Yaw.ball hs.good.ortho hs.good.nonneg (z.yawing _ h) (mem_kBall (x:=z.n)))

lemma buffered (ht : T.OK) (h : t ∈ delta) :
    Price (-T.β) (z.r t) ↔ Price (-T.β) z.x := by
  zprice [show High _ _ from z.near h,ht.β_pos]

/-- Probe with no yaw. -/
@[expose] def plain (hs : S.OK) (hx : x ∈ T.reach S.w d) (m : Mode S T d x w)
    {r : K → K} {l : K → KS2} {n}
    (ar : Arc r) (al : Arc l)
    (hr : ∀ t ∈ delta, r t ∈ arcBall d w x)
    (hl : ∀ t ∈ delta, l t ∈ kBall w n) : Peek S T d :=
  ⟨x,n,hx,w,m,r,(fun _ => 0),l,ar,.const _,al,hr,
    (fun _ _ => mem_kBall),
    (fun _ h => by rw [Yaw.zero hs.good.ortho]; exact hl _ h)⟩

end Peek

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable {f g : Slip A}

/-- The spatial width rule, optionally at a single radius. -/
@[expose] def See (S : Stage) (T : BandSpec) (d : Dock) (F : K → KS2 → A) : Prop :=
  ∀ z : Peek S T d, Arc (fun t => F (z.r t) (z.l t))

lemma of_width (hs : S.OK) (z : Peek S T d) {F : K → KS2 → A}
    (wall : d = .wall → Hol (Function.uncurry F) (kBall 0 z.x ×ˢ kBall S.P.p z.n))
    (center : d = .center →
      Hol (fun a => F a.1 (yaw S.Q a.2.1 a.2.2))
        (shortBall S.w z.x ×ˢ kBall S.P.p 0 ×ˢ kBall S.w z.n))
    (far : d = .center → High 0 (T.shortY z.x) →
      Hol (Function.uncurry F) (shortBall S.P.p z.x ×ˢ kBall S.P.p z.n)) :
    Arc (fun t => F (z.r t) (z.l t)) := by
  cases d with
  | wall => exact wall rfl (z.ar.pair z.al) (fun _ h => ⟨z.near h,z.small hs h⟩)
  | center =>
    rcases z.mode with e|⟨e,y⟩
    · have m : Arc (fun t => yaw S.Q (-z.φ t) (z.l t)) :=
        Paint.yaw_arc hs.good z.aφ.neg (fun t h => by
          rw [kBall_eq_disc,mem_disc]
          zprice [show High _ _ from z.yawing _ h]) z.al
      have a := center rfl (z.ar.pair (z.aφ.pair m)) (fun t h =>
        ⟨by rw [← e]; exact z.radial _ h, z.yawing _ h, by
          simpa only [e,← Yaw.add hs.good.ortho,neg_add_cancel,Yaw.zero hs.good.ortho] using
            Yaw.move hs.good.ortho (z.angular _ h) (-z.φ t)⟩)
      simpa only [← Yaw.add hs.good.ortho,add_neg_cancel,Yaw.zero hs.good.ortho] using a
    · exact far rfl y (z.ar.pair z.al)
        (fun _ h => ⟨by rw [← e]; exact z.radial _ h,z.small hs h⟩)

lemma see (hf : Close S T d f) (hs : S.OK) (q) : See S T d (f q) :=
  fun z => of_width hs z (fun e => hf.wall e q _ z.here _)
    (fun e => hf.center e q _ z.here _) (fun e y => hf.far e q _ z.here y _)

lemma brush {F : K → KS2 → A} (hf : Brush S T d F) (hs : S.OK)
    (z : Peek S T d) (hp : Price (-T.β) z.x) :
    Arc (fun t => F (z.r t) (z.l t)) :=
  of_width hs z (fun e => hf.wall e _ z.here hp _)
    (fun e => hf.center e _ z.here hp _) (fun e y => hf.far e _ z.here hp y _)

lemma width {F : K → KS2 → A} (hs : S.OK)
    (hx : x ∈ T.reach S.w d) (m : Mode S T d x w) (n)
    (h : ∀ z : Peek S T d, z.x = x → Arc (fun t => F (z.r t) (z.l t))) :
    Hol (Function.uncurry F) (arcBall d w x ×ˢ kBall w n) :=
  fun _ ha hm => h (Peek.plain hs hx m ha.fst ha.snd
    (fun _ h => (hm h).1) (fun _ h => (hm h).2)) rfl

lemma yaw_width {F : K → KS2 → A} (hs : S.OK)
    (hx : x ∈ T.reach S.w .center) (n)
    (h : ∀ z : Peek S T .center, z.x = x → Arc (fun t => F (z.r t) (z.l t))) :
    Hol (fun a => F a.1 (yaw S.Q a.2.1 a.2.2))
      (shortBall S.w x ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n) :=
  fun _ ha hm => h ⟨x,n,hx,S.w,.inl rfl,_,_,_,ha.fst,ha.snd.fst,
    Paint.yaw_arc hs.good ha.snd.fst (fun _ h => (hm h).2.1) ha.snd.snd,
    (fun _ h => (hm h).1),(fun _ h => (hm h).2.1),
    (fun _ h => Yaw.move hs.good.ortho (hm h).2.2 _)⟩ rfl

@[expose] def zone (S : Stage) (T : BandSpec) (d : Dock) : Set (K × K × KS2) :=
  Set.univ ×ˢ T.reach S.w d ×ˢ Set.univ

@[expose] def BothEnds (T : BandSpec) (d : Dock) (F : K → KS2 → A) : Prop :=
  d = .center → ∀ n, Neck.Both T.gap (fun X => F (T.b * X) n)

section
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

lemma reach_shape (hs : S.OK) (ht : T.OK) (d) :
    ∃ w a p, Mode S T d a w ∧ Price 0 a ∧ 0 ≤ p ∧
      arcBall d w a = kBall p a ∧ ∀ x, x ∈ T.reach S.w d ↔ HaloLE p a x := by
  cases d with
  | wall => exact ⟨_,_,_,rfl,.zero,le_rfl,rfl,fun _ => T.reach_wall⟩
  | center =>
    have h : 0 ≤ S.w + ((s 800 : ℝ) - T.r) := by price [hs.good.w0,ht.eps_cost]
    exact ⟨_,_,_,.inl rfl,T.floor_exact.price.mono (by price [ht.eps_cost]),h,
      by rw [arcBall,shortBall_eq_kBall _ T.floor_exact,max_eq_right h],
      fun _ => T.reach_center⟩

/-- Automatic coarse bound including across the lower halo. -/
lemma price_zone (hs : S.OK) (ht : T.OK) (l : LiftsOn f.eval (zone S T d))
    (h : ∀ q (z : Peek S T d), Price (-T.β) z.x → Arc (fun t => f q (z.r t) (z.l t))) :
    ∃ p, ∀ q, Price (-T.β) q → ∀ x ∈ T.reach S.w d, Price (-T.β) x → ∀ n, Price p (f q x n) := by
  obtain ⟨w,a,p,m,ha,hp,e,r⟩ := reach_shape hs ht d
  let b := mon (-T.β - 1)
  have ab : a ≤ b := by unfold b; zprice +sign [ha,ht.β_pos]
  obtain ⟨_,cu,mu⟩ := price_compact (-T.β)
  obtain ⟨v,hv⟩ := ((cu.prod ((icc_compact ab).prod sphere_compact)).image
    (l.mono fun _ h => ⟨trivial,(r _).mpr (.le h.2.1.1),trivial⟩)).exists_price
  refine ⟨v,fun q hq x hx px n => ?_⟩
  have k y (hy : y ∈ Set.Icc a b) : Price v (f q y n) :=
    hv _ ⟨(q,y,n),⟨mu _ hq,hy,trivial⟩,rfl⟩
  rcases (r _).mp hx with hx|hx
  · exact k x ⟨hx,by unfold b; zprice +sign [px]⟩
  have j : Hol (fun x => f q x n) (kBall p a) := by
    rw [← e]
    exact (width hs ((r _).mpr (.le le_rfl)) m n
      (fun z e => h q z (e.symm ▸ ha.mono (by price [ht.β_pos])))).comp
      (.pair .id (.const n)) (fun _ hy => ⟨hy,mem_kBall⟩)
  exact (ribbon_border (p:=p) (q:=p) ab (by unfold b; zprice [hp,ha,ht.β_pos])).through_left.price_of j
    (fun _ h => k _ h.2) x hx

lemma mk_brush (hs : S.OK) (ht : T.OK) {F : K → KS2 → A}
    (l : LiftsOn (Function.uncurry F) (T.reach S.w d ×ˢ Set.univ))
    (h : ∀ z : Peek S T d, Price (-T.β) z.x → Arc (fun t => F (z.r t) (z.l t)))
    (b : BothEnds T d F) : Brush S T d F where
  lifts_coord := LiftsOn.coord_iff.mp l
  bound :=
    let ⟨_,k⟩ := price_zone hs ht (f:=fun _ => F)
      (l.comp (.snd .id) (fun _ h => h.2)) (fun _ => h)
    ⟨_,k 0 .zero⟩
  wall e x hx px n := by
    subst d
    exact width hs hx (w:=S.P.p) rfl n (fun z e => h z (e.symm ▸ px))
  center e x hx px n := by
    subst d
    exact yaw_width hs hx n (fun z e => h z (e.symm ▸ px))
  far e x hx px y n := by
    subst d
    exact width hs hx (.inr ⟨rfl,y⟩) n (fun z e => h z (e.symm ▸ px))
  both := b

lemma mk_close (hs : S.OK) (ht : T.OK) (l : LiftsOn f.eval (zone S T d))
    (s : ∀ x ∈ T.reach S.w d, ∀ n, T.string (fun q => f q x n))
    (off : ∀ q, ∀ x ∈ T.reach S.w d, ∀ n, ¬ Price (-T.β) x → f q x n = 0)
    (h : ∀ q (z : Peek S T d), Price (-T.β) z.x → Arc (fun t => f q (z.r t) (z.l t)))
    (b : ∀ q, BothEnds T d (f q)) : Close S T d f := by
  have a q : See S T d (f q) := by
    intro z
    by_cases hp : Price (-T.β) z.x
    · exact h q z hp
    · exact (Arc.const 0).congr (fun _ e =>
        (off q _ (z.step hs e) _ (mt (z.buffered ht e).mp hp)).symm)
  exact {
    lifts_coord := LiftsOn.coord_iff.mp l
    bound := by
      obtain ⟨p,hp⟩ := price_zone hs ht l h
      refine ⟨p,fun q x hx n => ?_⟩
      by_cases e : f q x n = 0
      · rw [e]; exact .zero
      exact hp q ((s x hx n).support q e) x hx (not_imp_comm.mp (off q x hx n) e) n
    string := s
    support q x hx n := not_imp_comm.mp (off q x hx n)
    wall e q x hx n := by
      subst d
      exact width hs hx (w:=S.P.p) rfl n (fun z _ => a q z)
    center e q x hx n := by
      subst d
      exact yaw_width hs hx n (fun z _ => a q z)
    far e q x hx y n := by
      subst d
      exact width hs hx (.inr ⟨rfl,y⟩) n (fun z _ => a q z)
    both e q := b q e
  }

lemma short_lifts (hf : Close S T d f) (hx : x ∈ T.reach S.w d) (n) :
    Lifts (fun q => f q x n) :=
  hf.lifts.comp (.pair .id (.const (x,n))) (fun _ _ => ⟨trivial,hx,trivial⟩)

end

lemma peek_arc (hf : Close S T d f) (hs : S.OK) (z : Peek S T d) {q0 : K} {q}
    (a : Arc q) (h : ∀ t ∈ delta, q t ∈ kBall (T.h-T.r) q0) :
    Arc (fun t => f (q t) (z.r t) (z.l t)) :=
  arc_diag (fun t u => f (q t) (z.r u) (z.l u))
    (fun _ _ => see hf hs _ z)
    (fun _ hu => (hf.string _ (z.step hs hu) _).band.hol _ a h)

lemma off_short (hf : Close S T d f) (hx : x ∈ T.reach S.w d)
    (h : ¬ Price (-T.β) x) (q n) : f q x n = 0 :=
  not_ne_iff.mp fun he => h (hf.support q x hx n he)

/-! ## Elementary operations -/

lemma close_congr (hf : Close S T d f) (hs : S.OK) (ht : T.OK)
    (e : ∀ q, ∀ x ∈ T.reach S.w d, ∀ n, f q x n = g q x n) : Close S T d g :=
  withRaw A fun _ => mk_close hs ht
    (hf.lifts.congr (fun _ h => e _ _ h.2.1 _))
    (fun x hx n => (funext fun q => e q x hx n) ▸ hf.string x hx n)
    (fun q x hx n h => (e q x hx n).symm.trans (off_short hf hx h q n))
    (fun q z _ => (see hf hs q z).congr (fun _ h => e q _ (z.step hs h) _))
    (fun q hd n => by
      subst d; exact (hf.both rfl q n).congr (fun _ h => e q _ (T.reach_belt h) n))

lemma close_bilin {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C] {g : K → KS2 → B}
    (hf : Close S T d f) (hg : Brush S T d g) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Close S T d (fun q x n => L (f q x n) (g x n)) :=
  withRaw A fun _ => withRaw B fun _ => withRaw C fun _ => mk_close hs ht
    (hf.lifts.bilinear (hg.lifts.comp (.snd .id) (fun _ h => h.2)) L)
    (fun x hx n => (hf.string x hx n).linear (L.flip (g x n)))
    (fun q x hx n h => by simp [off_short hf hx h q n])
    (fun q z h => (see hf hs q z).bilinear (brush hg hs z h) L)
    (fun q hd n => (hf.both hd q n).bilinear (hg.both hd n) L)

lemma brush_cut (hs : S.OK) (ht : T.OK) {X} (hX : Low 0 X) (hx : 0 < X) :
    Brush S T d (fun x _ => rise X x) :=
  mk_brush hs ht ((lifts_rise X).comp (.fst .id) (fun _ _ => trivial))
    (fun z _ => rise_arc hX z.ar (fun _ h => by
      zprice [show High _ _ from kBall_trans (z.near h) (kBall_symm (z.near zero_mem_delta))]))
    (fun _ _ => (Neck.Both.const ht.gap_ok 0).congr (fun _ h =>
      (rise_zero hx (by zprice +sign [ht.belt_high h,hx,hX])).symm))

lemma brush_inv (hs : S.OK) (ht : T.OK) :
    Brush S T .center (fun r _ => r⁻¹) := by
  apply mk_brush hs ht
  · exact LiftsOn.id.fst.inv (fun _ h => (T.reach_pos hs.good.w0 h.1).ne')
  · intro z _
    have ne := (T.reach_pos hs.good.w0 z.here).ne'
    obtain ⟨p,e⟩ := exists_exact ne
    have a := fun t h => relBall_val (hs.good.nonneg.trans (z.mode.bounds hs).1) ne (z.radial t h).2
    exact z.ar.inv (p := p) (fun _ h => by zprice [a _ h,e])
      (by zprice [a _ zero_mem_delta,e])
  · intro _ _
    simp only [mul_inv]
    exact (Neck.Both.inv_id ht.gap_ok T.gap_ne).const_smul _

theorem shortFields : ParcelAPI.ShortFields where
  congr := close_congr
  bilinear := close_bilin
  inv_center := brush_inv
  cut hs ht _ h := brush_cut hs ht (by zprice +sign [h]) (zero_lt_one.trans_le h)
  zero {A} _ _ _ _ _ _ _ _ hs ht :=
    withRaw A fun _ => mk_close hs ht (.const 0) (fun _ _ _ => .zero)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ => .const 0) (fun _ _ _ => .const ht.gap_ok 0)
  add {A} _ _ _ _ _ _ _ _ _ _ hf hg hs ht :=
    withRaw A fun _ => mk_close hs ht (hf.lifts.add hg.lifts)
      (fun x hx n => (hf.string x hx n).add (hg.string x hx n))
      (fun _ _ hx _ h => by rw [off_short hf hx h, off_short hg hx h, add_zero])
      (fun q z _ => (see hf hs q z).add (see hg hs q z))
      (fun q e n => (hf.both e q n).add (hg.both e q n))
  linear {A} _ _ _ _ _ B _ _ _ _ _ _ _ _ _ hf hs ht L :=
    withRaw A fun _ => withRaw B fun _ => mk_close hs ht (hf.lifts.linear L)
      (fun x hx n => (hf.string x hx n).linear L)
      (fun _ _ hx _ h => by rw [off_short hf hx h,map_zero])
      (fun q z _ => (see hf hs q z).linear L) (fun q e n => (hf.both e q n).linear L)
  qsmul {A} _ _ _ _ _ _ _ _ _ hf hs ht :=
    withRaw A fun _ => mk_close hs ht (LiftsOn.id.fst.smul hf.lifts)
      (fun x hx n => string_q ht (hf.string x hx n) (short_lifts hf hx n))
      (fun _ _ hx _ h => by rw [off_short hf hx h,smul_zero])
      (fun q z _ => (Arc.const q).smul (see hf hs q z))
      (fun q e n => (hf.both e q n).const_smul q)
  hol_wall hf _ _ q x hx n :=
    hol_prod (fun q _ => hf.wall rfl q x hx n)
      (fun z h => (hf.string z.1 (BandSpec.reach_wall_ball _ hx h.1) z.2).band.hol q)
  hol_center {_} _ _ _ _ _ S T _ hf hs _ q x hx n :=
    hol_prod (fun q _ => hf.center rfl q x hx n)
      (fun z h => (hf.string z.1 (T.reach_rel hs.good.w0 hx h.1.2)
        (yaw S.Q z.2.1 z.2.2)).band.hol q)
  hol_far {_} _ _ _ _ _ _ T _ hf hs _ q x hx y n :=
    hol_prod (fun q _ => hf.far rfl q x hx y n)
      (fun z h => (hf.string z.1 (T.reach_rel_far hs.good.nonneg
        (T.reach_pos hs.good.w0 hx) y h.1.2) z.2).band.hol q)
  radius hs ht := mk_brush hs ht (.fst .id) (fun z _ => z.ar)
    (fun _ _ => (Neck.Both.id ht.gap_ok).const_smul _)
  angle hs ht := mk_brush hs ht LiftsOn.id.snd.ksph_val (fun z _ => z.al.ksph_val)
    (fun _ _ => .const ht.gap_ok _)

/-! ## Derivatives -/

lemma close_dq (hf : Close S T d f) (hs : S.OK) (ht : T.OK) : Close S T d f.dq := by
  apply withRaw A
  intro R _ _ _ _
  obtain ⟨_,p⟩ := hf.bound
  refine mk_close hs ht (lifts_dq ht hf.lifts (fun z h => hf.string z.1 h.1 z.2)
    (fun q z h => p q z.1 h.1 z.2))
    (fun x hx n => string_dq ht (hf.string x hx n) (short_lifts hf hx n)) ?_ ?_ ?_
  · intro q x hx n h
    simp only [Slip.dq,off_short hf hx h]
    exact difZ_const ..
  · intro q z _
    exact arc_difZ (f := fun t q => f q (z.r t) (z.l t)) (x := fun _ => q) (v := fun _ => 1)
      (fun _ h => dq_arc ht (hf.string _ (z.step hs h) _) q)
      (fun _ _ => see hf hs _ z)
  · intro q hd n
    subst d
    exact Neck.both_difZ (f := fun q x => f q (T.b*x) n)
      (fun _ _ => hf.both rfl _ n)
      (fun _ h => dq_arc ht (hf.string _ (T.reach_belt h) _) q)

lemma arc_translate {r} (hr : r ∈ arcBall d w x) {a}
    (ha : x + a ∈ arcBall d w x) : r + a ∈ arcBall d w x := by
  have h₀ := arc_near ha
  have hn : r+a ∈ kBall 0 x := kBall_trans (by
    simpa only [kBall_eq_disc,mem_disc,add_sub_cancel_left] using h₀
    ) (arc_near hr)
  cases d
  · refine ⟨hn,mem_relBall.mpr ?_⟩
    have h := mem_relBall.mp ha.2
    rw [add_sub_cancel_left] at h
    rw [add_sub_right_comm,add_div]
    exact (mem_relBall.mp hr.2).add h
  · exact hn

lemma arc_coeff {F : K → K → A} (h : ∀ x ∈ delta, Arc (F x))
    (k : ∀ y ∈ delta, Arc (fun x => F x y)) :
    Arc (fun x => coeffZ (F x) 1) := by
  simp only [coeffZ_one]
  refine arc_difZ ?_ ?_
  · simpa using h
  · simpa using k

lemma close_spatial (hf : Close S T d f) (hs : S.OK) (ht : T.OK)
    (c : K) (u : K → K) (k : K → KS2 → KS2)
    (ua : Arc u)
    (small : ∀ x ∈ T.reach S.w d, ∀ w, Mode S T d x w →
      ∀ t ∈ delta, x + u t ∈ arcBall d w x)
    (kl : ∀ t ∈ delta, Lifts (k t))
    (ka : ∀ n, Arc (fun t => k t n))
    (km : ∀ t ∈ delta, ∀ n, k t n ∈ kBall S.w n)
    (kh : ∀ t ∈ delta, Hol (k t) Set.univ)
    (he : ∀ q, ∀ x ∈ T.reach S.w d, ∀ n, Arc (fun t => f q (x + u t) (k t n)) →
      g q x n = c • coeffZ (fun t => f q (x + u t) (k t n)) 1)
    (hb : (∀ q, ∀ x ∈ T.reach S.w d, ∀ n,
        Arc (fun t => f q (x + u t) (k t n)) ∧
        g q x n = c • coeffZ (fun t => f q (x + u t) (k t n)) 1) →
      ∀ q, BothEnds T d (g q)) : Close S T d g := by
  apply withRaw A
  intro R _ _ _ _
  have move x (hx : x ∈ T.reach S.w d) t (h : t ∈ delta) : x + u t ∈ T.reach S.w d :=
    let ⟨_,m⟩ := Mode.exists S T d x
    m.stay hs hx (small _ hx _ m _ h)
  have a q x (hx : x ∈ T.reach S.w d) n : Arc (fun t => f q (x+u t) (k t n)) :=
    let ⟨_,m⟩ := Mode.exists S T d x
    see hf hs q (Peek.plain hs hx m ((Arc.const x).add ua) (ka n)
      (small x hx _ m) (fun _ h => kBall_anti (m.bounds hs).2 (km _ h _)))
  have e q x hx n := he q x hx n (a q x hx n)
  refine mk_close hs ht ?_ ?_ ?_ ?_ (hb (fun q x hx n => ⟨a q x hx n, e q x hx n⟩))
  · obtain ⟨_,p⟩ := hf.bound
    exact ((LiftsOn.const c).smul (lifts_coeffs (s := zone S T d)
      (fun z h => a z.1 _ h.2.1 z.2.2) (fun _ h _ ht => p _ _ (move _ h.2.1 _ ht) _)
      (fun t ht => hf.lifts.comp
        (.pair (.fst .id) (.pair (.add (.fst (.snd .id)) (.const _))
          (.post (.snd (.snd .id)) (kl t ht))))
        (fun _ h => ⟨trivial,move _ h.2.1 _ ht,trivial⟩)) 1)).congr (fun _ h => (e _ _ h.2.1 _).symm)
  · intro x hx n
    simp only [e _ x hx]
    exact (string_coeff (fun _ h => hf.string _ (move x hx _ h) _)
      (fun _ h => short_lifts hf (move x hx _ h) _) (fun q => a q x hx n)).const_smul _
  · intro q x hx n h
    obtain ⟨_,m⟩ := Mode.exists S T d x
    rw [e q x hx, coeffZ_one,difZ_congr (g:=fun _ => 0) ?_, difZ_const,smul_zero]
    filter_upwards [disc_mem_nhdsZ 0] with t ht'
    have hd : t ∈ delta := mem_delta.mpr (by simpa using mem_disc.mp ht')
    exact off_short hf (move x hx t hd) (by
      zprice [show High _ _ from arc_near (small x hx _ m t hd),ht.β_pos,h]) _ _
  · intro q z _
    refine ((Arc.const c).smul (arc_coeff (fun t h => a q _ (z.step hs h) (z.l t))
      (fun t h => see hf hs q { z with
        r := fun a => z.r a + u t
        l := fun a => k t (z.l a)
        ar := z.ar.add (.const (u t))
        al := kh t h z.al (fun _ _ => trivial)
        radial := fun _ hx => arc_translate (z.radial _ hx) (small _ z.here _ z.mode t h)
        angular := fun _ hx => kBall_trans
          (kBall_anti (z.mode.bounds hs).2 (km t h _)) (z.angular _ hx)
      }))).congr (fun _ h => (e q _ (z.step hs h) _).symm)

lemma close_rot (hf : Close S T d f) (hs : S.OK) (ht : T.OK) (i) :
    Close S T d (f.rot i) := by
  refine close_spatial hf hs ht (mon S.w)⁻¹ (fun _ => 0) (Spin.turn i S.w)
    (.const 0) (fun _ _ _ _ _ _ => by rw [add_zero]; exact arc_self)
    (Spin.lifts i hs.good.w0) (Spin.arc i hs.good.w0) (Spin.near i hs.good.w0)
    (fun t h _ a _ => Spin.map_arc i hs.good.w0 t h a) ?_ ?_
  · simp only [add_zero]
    exact fun q x _ _ => difZ_coeff_one (f := fun y => f q x (KSph.toSph y)) (mon_pos _).ne'
  · simp only [add_zero]
    intro h q hd n
    subst d
    exact ((both_coeff_one (fun _ hx => (h q _ (T.reach_belt hx) n).1)
      (fun _ _ => hf.both rfl q _)).const_smul _).congr
        (fun _ hx => (h q _ (T.reach_belt hx) n).2.symm)

lemma close_ds (hf : Close S T d f) (hs : S.OK) (ht : T.OK) : Close S T d f.ds := by
  let c := mon (S.w + ((s 800 : ℝ) - T.r))
  refine close_spatial hf hs ht c⁻¹ (fun t => t • c • 1) (fun _ n => n)
    (Arc.id.smul (.const _)) ?_ (fun _ _ => .id) (fun _ => .const _)
    (fun _ _ _ => mem_kBall) (fun _ _ => .id)
    (fun q _ _ n => difZ_coeff_one (f := fun x => f q x n) (mon_pos _).ne') ?_
  · intro x hx w m t h
    have small : x + t • c • 1 ∈ kBall 0 x := by
      rw [kBall_eq_disc,mem_disc,add_sub_cancel_left]
      unfold c; zprice [mem_delta.mp h,hs.good.w0,ht.eps_cost]
    cases d
    · refine ⟨small,mem_relBall.mpr ?_⟩
      rw [add_sub_cancel_left]
      unfold c
      zprice [mem_delta.mp h,(m.bounds hs).2,T.reach_low hs.good.w0 hx]
    · exact small
  · intro _ q hd n
    have h := hf.both hd q n
    refine ((h.both_prime T.gap_ne).const_smul T.b⁻¹).congr (fun x hx => ?_)
    beta_reduce
    rw [Neck.prime, ← (h.holAt hx).difZ_eq_smul,← difZ_line,Slip.ds,
      ← difZ_line (x := T.b*x)]
    simp only [smul_eq_mul,mul_one,mul_add, mul_left_comm T.b _ (T.b⁻¹),
      mul_inv_cancel₀ T.b_ne]

/-! ## Time integration -/

lemma both_act {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {e : K} {F : K → K → A}
    (b : ∀ q, Neck.Both e (F q))
    (l : LiftsOn (Function.uncurry F) (Set.univ ×ˢ Neck.belt e)) {p}
    (h : ∀ q, ∀ x ∈ Neck.belt e, Price p (F q x))
    {s : Spool} (hs : s.OK) (q) :
    Neck.Both e (fun x => s.act (fun t => F t x) q) := by
  obtain ⟨a,ha⟩ := (Spool.sheet.compact_set.image hs.amp).exists_price
  refine (Neck.both_integralZ (μ := Spool.sheet) (b q).gap
    (fun u _ => (b (q - s.step u)).const_smul (s.amp u)) ?_
    ⟨a+p,fun u hu _ hx => (ha _ ⟨u,hu,rfl⟩).smul (h _ _ hx)⟩).congr (fun x hx => ?_)
  · exact (hs.amp.comp (.fst .id) (fun _ h => h.1)).smul (l.comp
      (.pair (.sub (.const q) (hs.step.comp (.fst .id) (fun _ h => h.1))) (.snd .id))
      (fun _ h => ⟨trivial,h.2⟩))
  · exact (hs.integral (l.comp (.pair .id (.const x)) (fun _ _ => ⟨trivial,hx⟩)) q).symm

lemma close_act (hf : Close S T d f) (hs : S.OK) (ht : T.OK)
    {s : Spool} (hm : s.OK)
    (h : ∀ x ∈ T.reach S.w d, ∀ n, T.string (s.act (fun t => f t x n))) :
    Close S T d (fun q x n => s.act (fun t => f t x n) q) := by
  apply withRaw A
  intro R _ _ _ _
  have l := lifts_act hm hf.lifts
  refine mk_close hs ht l h ?_
    (fun q z _ => hm.arc (fun t h => short_lifts hf (z.step hs h) (z.l t))
      (fun q => see hf hs q z) q) ?_
  · intro q x hx n h
    simp only [off_short hf hx h,s.act_zero,Pi.zero_apply]
  · intro q hd n
    subst d
    obtain ⟨_,p⟩ := hf.bound
    exact both_act (F := fun t x => f t (T.b*x) n) (fun t => hf.both rfl t n)
      (hf.lifts.comp (.pair (.fst .id) (.pair (.mul (.const _) (.snd .id)) (.const n)))
        (fun _ h => ⟨trivial,T.reach_belt h.2,trivial⟩))
      (fun _ _ h => p _ _ (T.reach_belt h) _) hm q

lemma close_pre (hf : Close S T d f) (hs : S.OK) (ht : T.OK) : Close S T d f.pre := by
  apply withRaw A
  intro R _ _ _ _
  unfold Slip.pre
  rw [← lopSpool_act]
  apply close_act hf hs ht (lopSpool_ok _)
  intro x hx n
  rw [lopSpool_act]
  exact string_lop ht (hf.string x hx n) (short_lifts hf hx n)

lemma close_peel (hf : Close S T .wall f) (hs : S.OK) (ht : T.OK)
    (hz : ∀ q n, f q 0 n = 0) : Close S T .wall f.peel := by
  apply withRaw A
  intro R _ _ _ _
  have hd := close_ds hf hs ht
  have stay x (hx : x ∈ T.reach S.w .wall) : Set.uIcc 0 x ⊆ T.reach S.w .wall := by
    intro y hy
    rcases Set.mem_uIcc.mp hy with h|h
    · exact Or.inl h.1
    · exact T.reach_wall.mpr ((T.reach_wall.mp hx).trans (.le h.1))
  have move x (hx : x ∈ T.reach S.w .wall) (t : K) (h : t ∈ unitZ.set) : x*t ∈ T.reach S.w .wall := by
    refine stay x hx ?_
    simpa only [boxZ_set_k,boxMap_formula,sub_zero,zero_add] using Cart.mapsTo_boxMap 0 x h
  have e q x (hx : x ∈ T.reach S.w .wall) n :
      f.peel q x n = ∫ᶻ t, f.ds q (x*t) n ∂unitZ := by
    unfold Slip.peel
    split
    · subst x
      simp [integralZ_const]
    rename_i hne
    have l {g : Slip A} (hg : Close S T .wall g) :
        LiftsOn (fun y => g q y n) (Set.uIcc 0 x) :=
      hg.lifts.comp (.pair (.const q) (.pair .id (.const n)))
        (fun _ h => ⟨trivial, stay x hx h,trivial⟩)
    have rad y (hy : y ∈ Set.uIoo 0 x) : HolAt (fun y => f q y n) y :=
      ⟨_,(hf.wall rfl q y (stay x hx (Set.uIoo_subset_uIcc_self hy)) n).comp
        (.pair .id (.const n)) (fun _ h => ⟨h,mem_kBall⟩)⟩
    have k := integralZ_eq_sub (l hf) (l hd) (fun y h => (rad y h).hasDifZ 1)
    rw [hz, sub_zero,boxZ_eq_unitZ (by rw [boxZ_set_k]; exact l hd)] at k
    simp only [Cart.content_k,boxMap_formula,sub_zero,zero_add] at k
    rw [← k, inv_smul_smul₀ hne]
  apply mk_close hs ht
  · exact (LiftsOn.integralZ_finite (f:=fun z t => f.ds z.1 (z.2.1*t) z.2.2) (μ:=unitZ)
      (s := zone S T .wall) (hd.lifts.comp
        (.pair LiftsOn.id.fst.fst
          (.pair (LiftsOn.id.fst.snd.fst.mul LiftsOn.id.snd) LiftsOn.id.fst.snd.snd))
        (fun _ h => ⟨trivial,move _ h.1.2.1 _ h.2,trivial⟩))).congr
      (fun _ h => (e _ _ h.2.1 _).symm)
  · intro x hx n
    by_cases h : x = 0
    · simpa only [Slip.peel, ite_eq_left h] using hd.string x hx n
    · simpa only [Slip.peel, ite_eq_right h] using (hf.string x hx n).const_smul x⁻¹
  · intro q x hx n h
    unfold Slip.peel; split
    · exact off_short hd hx h q n
    · rw [off_short hf hx h, smul_zero]
  · intro q z _
    refine (arc_integralZ_finite (f:=fun u t => f.ds q (z.r u*t) (z.l u)) (μ:=unitZ)
      ?_ (fun u hu => hd.lifts.comp
        (.pair (.const q) (.pair (.mul (.const (z.r u)) .id) (.const (z.l u))))
        (fun _ h => ⟨trivial,move _ (z.step hs hu) _ h,trivial⟩))).congr
      (fun _ hu => (e q _ (z.step hs hu) _).symm)
    intro t h
    change Arc (fun u => Function.uncurry (f.ds q) ((z.r u*t), z.l u))
    refine hd.wall rfl q _ (move _ z.here t h) z.n
      ((z.ar.mul (.const t)).pair z.al) (fun _ hu => ⟨?_,z.small hs hu⟩)
    rw [kBall_eq_disc,mem_disc,← sub_mul]
    rw [unitZ_set_k] at h
    zprice +sign [show High _ _ from z.near hu,h.1,h.2]
  · intro _ h
    cases h

/-! ## Relaxation -/

variable {U : BandSpec}

lemma N_rebase (T U : BandSpec) : T.N = mon (U.r - T.r) * U.N := by
  rw [BandSpec.N,BandSpec.N,← mon_add]; congr 1; ring

lemma scale_reach (e : T.r ≤ U.r) (hx : x ∈ U.reach w d) :
    mon (U.r-T.r) * x ∈ T.reach w d := by
  cases d with
  | wall => rcases hx with h|h
            · exact Or.inl (mul_nonneg (mon_pos _).le h)
            · exact Or.inr (by zprice [e,h])
  | center =>
    have k : T.floor = mon (U.r-T.r) * U.floor := by
      unfold BandSpec.floor; rw [N_rebase T U]; ring
    rcases hx with h|h
    · exact Or.inl (k ▸ mul_le_mul_of_nonneg_left h (mon_pos _).le)
    · exact Or.inr (k ▸ (relBall_mul _ (mon_pos _).ne').mpr h)

lemma close_scale (hf : Close S T d f) (hs : S.OK) (hu : U.OK) (e : T.Loosen U) :
    Close S U d (fun q x => f (mon (U.r-T.r) * q) (mon (U.r-T.r) * x)) := by
  apply withRaw A
  intro R _ _ _ _
  let c := mon (U.r - T.r)
  have cp : Price 0 c := by unfold c; zprice [e.freq]
  have pos : 0 < c := mon_pos _
  refine mk_close hs hu
    (hf.lifts.comp (.pair (.mul (.const c) (.fst .id))
      (.pair (.mul (.const c) (.fst (.snd .id))) (.snd (.snd .id))))
      (fun _ h => ⟨trivial,scale_reach e.freq h.2.1,trivial⟩))
    (fun _ hx n => (hf.string _ (scale_reach e.freq hx) n).loosen e)
    (fun _ _ hx _ h => off_short hf (scale_reach e.freq hx) (by zprice [h,e.buffer]) _ _) ?_ ?_
  · intro q z _
    refine see hf hs (c*q)
      ⟨c*z.x,z.n,scale_reach e.freq z.here,z.w,?_,_,_,_,
        (Arc.const c).mul z.ar,z.aφ,z.al,?_,z.yawing,z.angular⟩
    · cases d
      · have k : T.shortY (c*z.x) = U.shortY z.x := by
          unfold BandSpec.shortY
          rw [show T.N = c * U.N from N_rebase _ _, mul_left_comm _ c,
            mul_div_mul_left _ _ pos.ne']
        rw [Mode,k]
        exact z.mode
      · exact z.mode
    · intro t h
      have k : c * z.r t ∈ kBall 0 (c*z.x) := by
        rw [kBall_eq_disc,mem_disc,← mul_sub]
        zprice [cp,show High _ _ from z.near h]
      cases d
      · exact ⟨k,(relBall_mul c pos.ne').mpr (z.radial _ h).2⟩
      · exact k
  · intro q hd n
    let u := c * U.b / T.b
    have pu : Price 0 u := by unfold u; zprice [cp,U.b_exact,T.b_exact,e.neck]
    have up := div_pos (mul_pos pos U.b_pos) T.b_pos
    have gap : T.gap = u * 1 * U.gap := by
      unfold u BandSpec.gap
      rw [show T.N = c * U.N from N_rebase _ _]
      field_simp [U.b_ne,T.b_ne]
    have k := (hf.both hd (c*q) n).scale hu.gap_ok gap up pu .one
    simpa only [← mul_assoc, u, mul_div_cancel₀ _ T.b_ne] using k

theorem shortCalculus : ParcelAPI.ShortCalculus where
  dq := close_dq
  ds := close_ds
  rot := close_rot
  pre := close_pre
  peel := close_peel
  loosen hf hs _ := close_scale hf hs

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.Packet.shortFields
  SmoothBranching.ADS.Screen.Pulse.Packet.shortCalculus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet
