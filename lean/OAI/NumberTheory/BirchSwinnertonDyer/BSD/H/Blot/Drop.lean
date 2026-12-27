module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.MaskAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Reel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Force
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Detector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Accessor

/-!
# Single mask for a profile; detector criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.Blot

abbrev Spin := Base ≃ₗᵢ[ℝ] Base

structure Form where
  I : Type
  [fin : Fintype I]
  a : Option I → Pair Base
  neg : (a none).2 < 0
  f : Plane → ℝ
  profile : IsProfile f
  le (q i) : f q ≤ max 0 ((a i).eval q.fst)
  eq (q) : ∃ i, f q = max 0 ((a i).eval q.fst)

attribute [instance] Form.fin

lemma form {f} (h : IsProfile f) : ∃ F : Form, f = F.f := by
  obtain ⟨g,⟨s,hs,lo,has⟩,neg,e⟩ := h.1
  obtain ⟨a,ha,eq⟩ := has 0
  let d : Option s → Pair Base := (Option.elim · a Subtype.val)
  have := hs.fintype
  refine ⟨⟨s,d,?_,f,h,?_,?_⟩,rfl⟩
  · change a.2 < 0
    simpa [eq] using neg
  · intro q i
    rw [e]
    refine max_le_max le_rfl (lo q _ ?_)
    cases i with
    | none => exact ha
    | some i => exact i.property
  · intro q
    obtain ⟨b,hb,eq⟩ := has q
    exact ⟨some ⟨b,hb⟩, (e q).trans (congrArg _ eq)⟩

namespace Form

variable (F : Form) (R : Spin)

def foot : Set Base := insert 0 (Set.range fun i => (F.a i).1)

lemma finite : F.foot.Finite := (Set.finite_range _).insert _


def target : Plane → ℝ := fun q => F.f (Span.map R.symm.toLinearIsometry q)
def offset (i : Option F.I) : Base := R (F.a i).1

lemma isProfile : IsProfile (F.target R) := F.profile.rotate _

lemma target_le (q i) :
    F.target R q ≤ max 0 (⟪(F.offset R i).plane, q⟫ + (F.a i).2) := by
  rw [← inner_adj, adj_plane]
  simpa [Pair.eval,target,offset,R.inner_map_eq_flip] using
    F.le (Span.map R.symm.toLinearIsometry q) i

lemma target_eq (q : Plane) :
    ∃ i, F.target R q = max 0 (⟪(F.offset R i).plane, q⟫ + (F.a i).2) := by
  obtain ⟨i,h⟩ := F.eq (Span.map R.symm.toLinearIsometry q)
  use i
  rw [← inner_adj, adj_plane]
  simpa [Pair.eval,target,offset,R.inner_map_eq_flip] using h

def stretch (w : ℝ) (q : Plane) : ℝ := w * F.target R (w⁻¹ • q)

lemma measurable (w) : Measurable (F.stretch R w) :=
  (continuous_const.mul ((F.isProfile R).continuous.comp (by fun_prop))).measurable

lemma nonneg {w} (pos : 0 < w) (q) : 0 ≤ F.stretch R w q :=
  mul_nonneg pos.le ((F.isProfile R).nonneg _)

lemma integrable {w} (pos : 0 < w) : Integrable (F.stretch R w) Lam := by
  obtain ⟨b,h⟩ := (F.isProfile R).bounded
  let s := Function.support (F.stretch R w)
  have ht : Tendsto (fun q : Plane => w⁻¹ • q) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul (T := Plane) w⁻¹).tendsto 0
  have away : sᶜ ∈ 𝓝 0 := by
    filter_upwards [ht.eventually (F.isProfile R).away] with q hq
    simp [s,stretch,hq]
  have : Integrable (s.indicator (fun _ => w*b)) Lam :=
    (integrable_indicator_iff (measurableSet_support (F.measurable R w))).mpr
      (integrableOn_const (Lam_finite away).ne)
  refine this.mono' (F.measurable R w).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (F.nonneg R pos q)]
  by_cases hq : q ∈ s
  · rw [Set.indicator_of_mem hq]
    exact mul_le_mul_of_nonneg_left (h _) pos.le
  · rw [Set.indicator_of_notMem hq]
    exact le_of_eq (not_not.mp hq)

variable (w : ℝ) (t : Temp)

/-- Ties at zero broken infinitesimally, so the center can serve
as row head in that case. -/
def tweak (t : Temp) (r : ℝ) : ℝ :=
  if r = 0 then -(t : ℝ)⁻¹ else r

lemma tweak_ne (r) : tweak t r ≠ 0 := by
  unfold tweak
  split
  · exact neg_ne_zero.mpr (by positivity)
  · assumption

lemma tweak_le (r) : tweak t r ≤ r := by
  unfold tweak
  split
  · subst r; exact neg_nonpos.mpr (by positivity)
  · exact le_rfl

lemma tweak_lim {ι : Type} (z : Zoom ι) (r) :
    Tendsto (fun i => tweak (z.t i) r) z.ul (𝓝 r) := by
  by_cases h : r = 0
  · subst r; simpa [tweak] using (tendsto_inv_atTop_zero.comp z.grow).neg
  · simp [tweak,h]

def edge (i : Option F.I) : Pair Base := ((F.a i).1, tweak t (w * (F.a i).2))

def ink : Mask Base F.I :=
  ⟨.single (F.edge w t none), fun i =>
    let e := F.edge w t (some i)
    ⟨if 0 < e.2 then e else 0,[e,0]⟩⟩

lemma pairs (i p) :
    p ∈ ((F.ink w t).clause i).pairs ↔ p = F.edge w t i ∨ (i ≠ none ∧ p = 0) := by
  cases i with
  | none => simp [ink]
  | some i =>
    simp only [ink,Mask.clause_some]
    split <;> simp
    tauto

lemma inside {i p} (h : p ∈ ((F.ink w t).clause i).pairs) : p.1 ∈ F.foot := by
  rcases (F.pairs ..).mp h with rfl|⟨_,rfl⟩
  · exact .inr ⟨i,rfl⟩
  · exact .inl rfl

def castMask : Mask Plane F.I :=
  (F.ink w t).map (Pair.mapX (Base.plane.comp R.toLinearIsometry))

variable {w}

lemma proper (pos : 0 < w) : (F.ink w t).Proper := by
  constructor
  · intro i
    have ne : (F.edge w t (some i)).2 ≠ 0 := tweak_ne _ _
    simp only [ink]
    split
    · simp only [Clause.Proper,List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl)
      · exact .inr rfl
      · exact .inl (by assumption)
    · simp only [Clause.Proper,List.mem_cons,List.not_mem_nil,or_false]
      rintro _ (rfl|rfl)
      · exact .inl (ne.lt_of_le (not_lt.mp ‹_›))
      · exact .inr rfl
  · intro i
    have neg : (F.edge w t none).2 < 0 :=
      (tweak_le ..).trans_lt (mul_neg_of_pos_of_neg pos F.neg)
    simp only [ink,Clause.single_pairs,List.mem_singleton]
    rintro _ rfl
    split
    · exact .inl (neg.trans ‹_›)
    · exact .inl neg

lemma cast_proper (pos : 0 < w) : (F.castMask R w t).Proper :=
  (F.proper t pos).mapX _

lemma cast_base (pos : 0 < w) :
    (F.castMask R w t).base t = (F.ink w t).base t :=
  Mask.base_mapX _ _ _ (F.proper t pos) (by positivity)

lemma cast_profile (pos : 0 < w) (q) :
    (F.castMask R w t).profile q ≤ F.stretch R w q := by
  obtain ⟨i,h⟩ := F.target_eq R (w⁻¹ • q)
  refine (Mask.le_clause _ q i).trans ((Clause.profile_le ..).mpr ?_)
  rw [castMask,Mask.map_clause,Clause.map_pairs]
  intro _ hp'
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hp'
  rcases (F.pairs ..).mp hp with rfl|⟨_,rfl⟩
  · rw [stretch,h,real_inner_smul_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) pos.le)
    rw [mul_add,mul_inv_cancel_left₀ pos.ne']
    exact add_le_add le_rfl (tweak_le ..)
  · simpa [Pair.eval] using F.nonneg R pos q

end Form

end BSD.H.Blot

/-!
## Deployments seen in theater; detector criterion
-/

namespace BSD.H.Blot

open BN BN.World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z} {D : Type}

/-- Settings for mounting an archive. -/
structure Venue (v : View K z) (D : Type) where
  c : ι → Base
  r : Feed v D
  vocal : Vocal c r

namespace Venue

variable (e : Venue v D)

def plug (R : Spin) : Plug v D :=
  ⟨e.r, fun i => shift (e.c i) ∘ Space.map R,
    fun _ => (shift_iso _).injective.comp (Space.isometry_map R.isometry).injective, 0⟩

@[simp]
lemma plug_row (R : Spin) (i u) : ((e.plug R).row i u).2 = u.2 := zero_add _

lemma plug_base (R : Spin) (i x) :
    (e.plug R).f i (Base.place x) = Base.place (e.c i + R x) := by
  rw [add_comm]; rfl

def emit (w : World v) : (D → K) →ₐ[K] BN.bounded w e.c :=
  (beam e.r).codRestrict _ fun _ => e.vocal.air.mono bot_le _

variable {w : World v}

def speaker (T : Theater w) : Listener D (T.band e.c) :=
  ⟨(T.eval e.c).comp (e.emit w), fun h =>
    T.deep (((e.vocal.cheap h).val).mono bot_le)⟩

lemma deep_iff (T : Theater w) (t b) :
    Deep b ((e.speaker T).hear t) ↔ Pin w e.c e.r t b := by
  refine (T.deep_iff e.c (e.emit w) t b).trans ?_
  exact ⟨fun h s l x => h s x l,fun h s x l => h s l x⟩

def Already (Q : Gaze K D) : Prop :=
  ∀ (w : World v) (T : Theater w), Q _ (e.speaker T)

end Venue

def spun (R : Spin) (a : Archive K D) : Reel Temp K D :=
  Reel.map (fun _ => Space.map R) a.factor

def placed (z : Zoom ι) (c : ι → Base) (R : Spin) (a : Archive K D) : Reel ι K D :=
  z.play c id (spun R a)

lemma play {L : Type} (z : Zoom ι) (c : ι → Base) (s : L → D) (R : Spin) (a : Archive K D) :
    z.play c s (spun R a) = Reel.pull s (placed z c R a) := by
  ext; simp [placed,Factor.pull_map]

lemma Venue.mount (e : Venue v D) (R : Spin) (a : Archive K D) :
    (account (a.mount (e.plug R))).Logs (bg v * pull e.r (placed z e.c R a)) (a.base z) := by
  refine .of_forall fun i => ?_
  change (v.s i).bg * (a.mount _).factor i =
    (v.s i).bg * Factor.pull (e.r i) (placed _ _ _ _ i) * _
  rw [a.factor_mount,mul_assoc]
  simp [placed,spun,Factor.pull_map]
  rfl

structure Rate (w r : World v) (b : ι → ℝ) (fee : ℝ) (discount : Prop) : Prop where
  bill : Bill w r b
  toll (s : w.Sound) : Toll w r b fee
  free (s : w.Sound) (d : discount) : Toll w r b 0

namespace Rate

variable {w r s : World v} {b c : ι → ℝ} {f g : ℝ} {D : Prop}

lemma empty : Rate w ⊥ 0 0 D :=
  ⟨.free _ _, fun _ => .of_le bot_le,fun _ _ => .of_le bot_le⟩

lemma step (h : Rate ⊥ w b f D) (k : Rate w r c g D) :
    Rate ⊥ (r ++ w) (c+b) (g+f) D := by
  rw [← append_bot w] at k
  exact ⟨k.bill.before h.bill,
    fun s => (k.toll ((h.toll s).sound s)).before (h.toll s),
    fun s d => (k.free ((h.toll s).sound s) d).both_free (h.free s d)⟩

end Rate

structure Plot (Q S : Gaze K D) (R : Spin) (a : Archive K D) (fee : ℝ)
    (e : Venue v D) : Prop where
  rate : Rate ⊥ (a.mount (e.plug R)) (a.base z) fee (e.Already Q)
  show_test (T : Theater (a.mount (e.plug R))) : S _ (e.speaker T)

variable {L : Type} [Finite L] {F : Reel ι K L} {c : ι → Base} {s : L → D}

def booth (τ : Trial z F) (held : z.Holds F (locs c) s) : Venue τ.v D :=
  ⟨c,_,τ.vocal held⟩

variable [IsUltrametricDist K] [CompleteSpace K]

lemma booth_refines [Nonempty L] (τ : Trial z F) (live : z.Live F)
    (held : z.Holds F (locs c) s) {w : World τ.v} (T : Theater w) :
    ((booth τ held).speaker T).Refines (z.mic F c s) := by
  intro t b h
  rw [Venue.deep_iff]
  intro r _ x render
  exact ((unlocked _ (released K) z F).word live held t).mp h τ r x render

theorem detector {Q S : Gaze K D} (persist : Q.Persistent)
    (close : ClosedTest (fun l => S _ l)) (imp : S ≤ Q)
    {a : Archive K D} {R : Spin} (fee : ℝ)
    (h : ∀ {ι : Type} {z : Zoom ι} {v : View K z} (e : Venue v D), Plot Q S R a fee e) :
    Detector Q (spun R a) where
  persistent := persist
  enforce {ι L} _ _ {z F c s} live held dvd := by
    refine imp _ _ (close _ fun t b entails => ?_)
    rw [play] at dvd
    refine (unlocked _ (released K) z F).force live held dvd ?_
    intro v r ok
    let e : Venue v D := ⟨c,r,ok⟩
    refine ⟨_,_,e.mount R a,fun sound => ?_⟩
    obtain ⟨T⟩ := sound.theater
    exact (e.deep_iff T ..).mp (entails _ ((h e).show_test T))
  safe {ι L} _ _ {l F c s} good held := by
    have : l.Range F (l.play c s (spun R a)) 0 fee := by
      rw [play]
      refine range_offer good (fun τ sound => ?_)
      let e := booth τ held
      exact ⟨_,_,e.mount R a,(h e).rate.bill,(h e).rate.toll sound⟩
    exact ⟨this.good,sub_nonneg.mp this.lo⟩
  free {ι L} _ _ {l F c s} good held ok := by
    have : l.Range F (l.play c s (spun R a)) 0 0 := by
      rw [play]
      refine range_offer good (fun τ sound => ?_)
      let e := booth τ held
      refine ⟨_,_,e.mount R a,(h e).rate.bill,(h e).rate.free sound (fun _ T => ?_)⟩
      exact persist (booth_refines τ good.live held T) ok
    exact sub_nonpos.mp this.hi

end BSD.H.Blot

/-!
## One physical drop (single digit mask)
-/

namespace BSD.H.Blot

open BN BN.World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z} {D : Type}

def baseWire : (D → K) →+* Wire K D :=
  RingHom.pi fun _ => Signal.C

def Frame (F : Form) (N : ℕ) : Set Row :=
  {r | (loc r).1 ∈ Base.place '' F.foot ∧ r.2 < N}

def cabinet (F : Form) (N : ℕ) : Subring (Wire K D) where
  carrier := {x | ∀ t, Signal.vars (x t) ⊆ Frame F N}
  add_mem' h k t := (Signal.vars_add ..).trans (Set.union_subset (h t) (k t))
  mul_mem' h k t := (Signal.vars_mul ..).trans (Set.union_subset (h t) (k t))
  neg_mem' h t := by simpa using h t
  zero_mem' t := by simp
  one_mem' t := by rw [Pi.one_apply,← map_one Signal.C,Signal.vars_C]; simp

structure InBox (F : Form) (N : ℕ) (a : Archive K D) : Prop where
  vars (t) : Bose.vars (a.t t) ⊆ Frame F N
  taps (t) : ∀ x ∈ a.t t, x.2.1 ∈ Base.place '' F.foot

variable {F : Form} {M N : ℕ}

lemma frame_mono (h : N ≤ M) : Frame F N ⊆ Frame F M :=
  fun _ k => ⟨k.1,k.2.trans_le h⟩

lemma cabinet_mono (h : N ≤ M) :
    cabinet (K := K) (D := D) F N ≤ cabinet F M :=
  fun _ k t => (k t).trans (frame_mono h)

lemma baseWire_mem (x : D → K) : baseWire x ∈ cabinet F N := by
  intro t
  change (Signal.C x).vars ⊆ _
  simp

lemma cabinet_low {x : Wire K D} (h : x ∈ cabinet F N) (e : Venue v D) (R) :
    Low (fun _ => N) ((e.plug R).play x) := by
  intro i r hr
  obtain ⟨s,hs,rfl⟩ := Signal.vars_rename _ _ hr
  simpa using (h _ (Signal.vars_pull _ _ hs)).2

namespace InBox

variable {a b : Archive K D}

lemma empty : InBox F N (.empty : Archive K D) :=
  ⟨by simp [Archive.empty],by simp [Archive.empty]⟩

lemma mono (h : InBox F N a) (l : N ≤ M) : InBox F M a :=
  ⟨fun t => (h.vars t).trans (frame_mono l),h.taps⟩

lemma append (h : InBox F N a) (k : InBox F N b) : InBox F N (a ++ b) where
  vars t := by
    change Bose.vars (a.t t ++ b.t t) ⊆ _
    rw [Bose.vars_append]
    exact Set.union_subset (h.vars t) (k.vars t)
  taps t x hx := (List.mem_append.mp hx).elim (h.taps t x) (k.taps t x)

lemma on (h : InBox F N a) (t) : (a.factor t).On (Base.place '' F.foot) :=
  (Bose.fac_on _ _ (fun _ hr => (h.vars _ hr).1) (h.taps t)).mul (Factor.on_cash _)

lemma trim (h : InBox F N a) (e : Venue v D) (R) :
    Trim (fun _ => N) (a.mount (e.plug R)) := by
  intro i r hr
  obtain ⟨s,hs,rfl⟩ := Bose.vars_rename _ _ hr
  rw [Bose.vars_move] at hs
  simpa using (h.vars _ (Bose.vars_pull _ _ hs)).2

end InBox

def centerRing (e : Venue v D) (w : World v) : Subring (Run v) where
  carrier := {x | Cheap w (locs e.c) 0 x}
  zero_mem' := Cheap.zero
  one_mem' := Cheap.one
  add_mem' := Cheap.add
  neg_mem' := Cheap.neg
  mul_mem' h k := (Cheap.mul h k).lower (by simp)

def Venue.side (e : Venue v D) (F : Form) (R : Spin) (j) :=
  fun i => e.c i + F.offset R j

structure Wet (e : Venue v D) (w : World v) (F : Form) (R : Spin) (m : ℝ)
    (j : Option F.I) (x : Run v) : Prop where
  center : x ∈ centerRing e w
  side : Val w (e.side F R j) (m * (F.a j).2) x

namespace Wet

variable {e : Venue v D} {w s : World v} {R : Spin} {m : ℝ} {j : Option F.I} {x : Run v}

lemma zero : Wet e w F R m j 0 := ⟨Cheap.zero,.zero⟩

lemma mono (h : Wet e w F R m j x) (l : w ≤ s) : Wet e s F R m j x :=
  ⟨Cheap.mono h.center l,h.side.mono l⟩

lemma neg (h : Wet e w F R m j x) : Wet e w F R m j (-x) :=
  ⟨neg_mem h.center,h.side.neg⟩

lemma by_tap (ch : x ∈ centerRing e w)
    (h : ∀ i, (x i,(F.edge m (z.t i) j).mapX ((e.plug R).f i ∘ Base.place)) ∈ w.t i) :
    Wet e w F R m j x := by
  refine ⟨ch, fun b l => ?_⟩
  intro s hs
  apply Cap.of_le
  filter_upwards [hs,(Form.tweak_lim z _).eventually (le_mem_nhds l)] with i hi li
  have hi' := hi (h i)
  simp only [Form.edge, Pair.mapX,Function.comp_apply,Venue.plug_base] at hi'
  exact le_of_eq (Bose.price_lower _ _ _ _ (tpos _) hi' li)

end Wet

structure Drop (K D : Type) [NontriviallyNormedField K] where
  form : Form
  m : ℝ
  pos : 0 < m
  N : ℕ
  x : Wire K D
  bound : x ∈ cabinet form N

namespace Drop

variable (d : Drop K D)

def count : ℕ := d.N + Fintype.card d.form.I

def row (t : Temp) (j : d.form.I) : Row :=
  ((d.form.ink d.m t).loc Base.place j, d.N + ((Fintype.equivFin _) j).val)

def bead (j : d.form.I) : Wire K D :=
  fun t => Signal.X (d.row t j)

def output : Option d.form.I → Wire K D
  | none => d.x + ∑ j, d.bead j
  | some j => -d.bead j

lemma sum_output : ∑ j, d.output j = d.x := by
  simp [Fintype.sum_option,output]

def page : Archive K D :=
  ⟨fun t => (d.form.ink d.m t).taps Base.place (d.row t) (d.x t),
   fun t => (d.form.ink d.m t).base t⟩

lemma le_count : d.N ≤ d.count := Nat.le_add_right ..

lemma frame (t j) : d.row t j ∈ Frame d.form d.count := by
  constructor
  · exact ⟨_,d.form.inside d.m t (i := some j) (by simp),rfl⟩
  · exact Nat.add_lt_add_left (Fin.isLt _) _

lemma inBox : InBox d.form d.count d.page where
  vars t := by
    refine (Mask.vars_taps ..).trans (Set.union_subset ?_
      ((d.bound t).trans (frame_mono d.le_count)))
    rintro _ ⟨j,rfl⟩; exact d.frame t j
  taps t x hx := by
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact ⟨_,d.form.inside d.m t (i := none) hp,rfl⟩
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
      exact ⟨_,d.form.inside d.m t (i := some j) (List.mem_cons_of_mem _ hp),rfl⟩

lemma bead_mem (j) : d.bead j ∈ cabinet d.form d.count :=
  fun t => (Signal.vars_X _).trans (Set.singleton_subset_iff.mpr (d.frame t j))

lemma output_mem (j) : d.output j ∈ cabinet d.form d.count := by
  cases j with
  | none => exact add_mem (cabinet_mono d.le_count d.bound) (sum_mem fun j _ => d.bead_mem j)
  | some j => exact neg_mem (d.bead_mem j)

variable (e : Venue v D) (R : Spin)

private lemma transfer {a : Archive K D} {x : Wire K D} {i p}
    (h : (x (z.t i), Pair.mapX Base.place p) ∈ a.t (z.t i)) :
    ((e.plug R).play x i, Pair.mapX ((e.plug R).f i ∘ Base.place) p)
      ∈ (a.mount (e.plug R)).t i :=
  List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem h))

private lemma bead_pair (j i p)
    (h : p ∈ [d.form.edge d.m (z.t i) (some j),0]) :
    ((e.plug R).play (d.bead j) i, Pair.mapX ((e.plug R).f i ∘ Base.place) p)
      ∈ (d.page.mount (e.plug R)).t i :=
  transfer e R (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,by simp,List.mem_map.mpr ⟨p,h,rfl⟩⟩))

lemma wet_bead (j) :
    Wet e (d.page.mount (e.plug R)) d.form R d.m (some j) ((e.plug R).play (d.bead j)) := by
  apply Wet.by_tap _ (fun i => d.bead_pair e R j i _ (by simp))
  refine Cheap.of_mem (.of_forall fun i => ?_)
  simpa only [Pair.mapX,Prod.fst_zero,Function.comp_apply,Venue.plug_base,map_zero,add_zero] using!
    d.bead_pair e R j i 0 (by simp)

lemma wet {w : World v} (ch : (e.plug R).play d.x ∈ centerRing e w) (j) :
    Wet e (d.page.mount (e.plug R) ++ w) d.form R d.m j ((e.plug R).play (d.output j)) := by
  cases j with
  | none =>
    apply Wet.by_tap
    · rw [output,map_add,map_sum]
      exact add_mem (Cheap.mono ch right)
        (sum_mem fun j _ => Cheap.mono (d.wet_bead e R j).center left)
    · intro i
      rw [append_t]
      refine List.mem_append_left _ (transfer e R (List.mem_append_left _
        (List.mem_map.mpr ⟨_,by exact List.mem_cons_self,?_⟩)))
      simp [Mask.tested,output,bead,Form.ink]
  | some j =>
    rw [output,map_neg]
    exact (d.wet_bead e R j).neg.mono left

variable (P : Page)

def job : Job v d.form.I :=
  ⟨e.c,P,fun i => d.form.castMask R d.m (z.t i),(e.plug R).play d.x⟩

def rows (i : ι) : d.form.I → Row :=
  (e.plug R).row i ∘ d.row (z.t i)

lemma base : d.page.base z = (d.job e R P).base :=
  funext fun _ => (d.form.cast_base R _ d.pos).symm

private lemma station (i) (p : Pair Base) :
    (p.mapX (fun x => Base.plane (R x))).mapX (place e.c P i) =
      p.mapX ((e.plug R).f i ∘ Base.place) := by
  simp [Pair.mapX,Venue.plug_base,place,← map_add]
  rw [add_comm]

lemma mount : d.page.mount (e.plug R) = (d.job e R P).taps (d.rows e R) := by
  apply World.ext; funext i
  dsimp only [page,Archive.mount,Plug.tape,job,Job.taps]
  rw [Mask.pull_taps,Mask.move_taps,Mask.rename_taps,Plug.run]
  simp [Form.castMask, Mask.taps,rows, Function.comp_def,station]

lemma fits {w : World v} (tr : Trim (fun _ => d.N) w) :
    (d.job e R P).Fits w (d.rows e R) := by
  refine Job.fits (d.job e R P) tr (cabinet_low d.bound e R) (fun i => ?_) (fun i j => ?_) (fun i j => ?_)
  · refine ((e.plug R).inj_row _).comp ?_
    intro j k h
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel (congrArg Prod.snd h)))
  · exact (station e R P i ((d.form.ink d.m _).row j).head).symm
  · simp [rows,row]

def fee : ℝ := ∫ q, d.form.stretch R d.m q ∂Lam

lemma rate {w : World v} (tr : Trim (fun _ => d.N) w)
    (ch : (e.plug R).play d.x ∈ centerRing e w) {discount : Prop}
    (high : w.Sound → discount → ∀ᵐ q ∂Lam,
      OpenAt w e.c P ((e.plug R).play d.x) q (d.form.stretch R d.m q)) :
    Rate w (d.page.mount (e.plug R)) (d.page.base z) (d.fee R) discount := by
  rw [d.mount e R P,d.base e R P]
  have fit := d.fits e R P tr
  have proper : (d.job e R P).proper :=
    .of_forall fun _ => d.form.cast_proper R _ d.pos
  let f := d.form.stretch R d.m
  have bound : ∀ᶠ i in z.ul, ∀ q, ((d.job e R P).M i).profile q ≤ f q :=
    .of_forall fun _ => d.form.cast_profile R _ d.pos
  have nonneg := d.form.nonneg R d.pos
  have int := d.form.integrable R d.pos
  have cheap : Cheap w (locs (d.job e R P).c) 0 (d.job e R P).x := ch
  refine ⟨fit.bill proper, fun _ => ?_,fun sound disc => ?_⟩
  · refine Job.upper_read proper cheap.flat int (.of_forall nonneg) ?_ _ fit
    filter_upwards [bound] with i h
    exact .of_forall fun q => sub_nonpos.mpr (h q)
  · rw [← integral_zero (μ := (Lam : Measure Plane)) (G := ℝ)]
    refine Job.upper_germ proper (d.form.measurable ..) bound cheap ?_
      (g := fun _ => 0) (by simp) ?_ _ fit
    · simpa [max_eq_left (nonneg _)] using int
    · filter_upwards [high sound disc] with q h
      exact ⟨le_rfl,by rw [sub_zero]; exact h⟩

end Drop

end BSD.H.Blot

end OAI.NumberTheory.BirchSwinnertonDyer
