module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet.JointSound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointGate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI

/-!
# Repeated pulses

Rolling into lab coordinates. We handle qualitative properties here;
further operator properties and splitting follow.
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

open scoped KArith

variable [Request] [Design] [Block] [Loom]
variable {S : Stage} {T : BandSpec} {x y t : K} {σ τ : Dir} {d : Dock} {o : Option Dir}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-! ## Linear generators -/

section
variable [ParcelAPI.Staves] [ParcelAPI.ShortFields]

lemma parcel_long {f : Rail A} (hf : Long S T σ f) (hs : S.OK) (ht : T.OK) :
    Parcel S T (lay S T σ f) := by
  cases σ
  · refine ⟨(fun | .plus => f | _ => 0),0,?_,(fun _ => .zero hs ht),?_⟩
    · rintro (_|_); exact hf; exact .zero hs ht
    · intro θ p _
      let a := lay S T .plus f θ p
      change a = a + 0 + 0 + 0
      simp
  · refine ⟨(fun | .minus => f | _ => 0),0,?_,(fun _ => .zero hs ht),?_⟩
    · rintro (_|_); exact .zero hs ht; exact hf
    · intro θ p _
      let a := lay S T .minus f θ p
      change a = 0 + a + 0 + 0
      simp

lemma batch_parcel {f : TField A} (hf : Batch S T o f) (hs : S.OK) (ht : T.OK) :
    Parcel S T f := by
  cases o
  · exact hf
  · obtain ⟨_,h,e⟩ := hf
    exact (parcel_long h hs ht).congr (fun θ => (e θ).symm)

lemma parcel_close {f : Slip A} (hf : Close S T d f) (hs : S.OK) (ht : T.OK) :
    Parcel S T (pit S T d f) := by
  cases d
  · refine ⟨0,(fun | .center => f | _ => 0),(fun _ => .zero hs ht),?_,?_⟩
    · rintro (_|_); exact hf; exact .zero hs ht
    · intro θ p _
      let a := pit S T .center f θ p
      change a = 0 + 0 + a + 0
      simp
  · refine ⟨0,(fun | .wall => f | _ => 0),(fun _ => .zero hs ht),?_,?_⟩
    · rintro (_|_); exact .zero hs ht; exact hf
    · intro θ p _
      let a := pit S T .wall f θ p
      change a = 0 + 0 + 0 + a
      simp

lemma dispatch_add (u u' : Dir → Rail A) (v v' : Dock → Slip A) (θ p) :
    dispatch S T u v θ p + dispatch S T u' v' θ p = dispatch S T (u+u') (v+v') θ p := by
  have k (a b c d r s t u : A) :
      a+b+c+d+(r+s+t+u) = (a+r)+(b+s)+(c+t)+(d+u) := by abel
  simp only [dispatch,Pi.add_apply]
  rw [k]
  rfl

lemma batch_add {f g : TField A} (hf : Batch S T o f) (hg : Batch S T o g)
    (hs : S.OK) (ht : T.OK) : Batch S T o (f + g) := by
  cases o
  · obtain ⟨u,v,hu,hv,e⟩ := hf
    obtain ⟨u',v',hu',hv',e'⟩ := hg
    exact ⟨u+u',v+v',(fun σ => (hu σ).add (hu' σ) hs ht),
      (fun d => (hv d).add (hv' d) hs ht),
      fun θ _ hp => (congrArg₂ (·+·) (e θ hp) (e' θ hp)).trans (dispatch_add ..)⟩
  · obtain ⟨_,hu,e⟩ := hf
    obtain ⟨_,hu',e'⟩ := hg
    exact ⟨_,hu.add hu' hs ht,fun θ _ hp => congrArg₂ (·+·) (e θ hp) (e' θ hp)⟩

lemma batch_linear {f : TField A} (hf : Batch S T o f) (hs : S.OK) (ht : T.OK)
    (L : A →ₗ[K] B) : Batch S T o (fun θ p => L (f θ p)) := by
  cases o
  · obtain ⟨u,v,hu,hv,e⟩ := hf
    refine ⟨_,_,(fun σ => (hu σ).linear hs ht L),(fun d => (hv d).linear hs ht L),fun θ p hp => ?_⟩
    beta_reduce
    rw [e θ hp]
    simp only [dispatch,Pi.add_apply,map_add]
    rfl
  · obtain ⟨_,hu,e⟩ := hf
    exact ⟨_,hu.linear hs ht L,fun θ _ hp => congrArg L (e θ hp)⟩

lemma batch_zero (hs : S.OK) (ht : T.OK) : Batch S T o (0 : TField A) := by
  cases o
  · exact parcel_long (σ := .plus) (.zero hs ht) hs ht
  · exact Long.loaf (.zero hs ht)

theorem batches : ParcelAPI.Batches where
  parcel := batch_parcel
  of_close := parcel_close
  zero := batch_zero
  add hf hg hs ht := batch_add hf hg hs ht
  linear := batch_linear

end

@[expose] def Equal (S : Stage) (T : BandSpec) (f g : TField A) : Prop :=
  ∀ θ, Set.EqOn (f θ) (g θ) (sea S.w T.r)

lemma generate {f : TField A} (hf : Batch S T o f) {P : TField A → Prop}
    (congr : ∀ f g, P f → Equal S T g f → P g)
    (add : ∀ f g, P f → P g → P (f+g))
    (long : ∀ σ u, (o = none ∨ o = some σ) → Long S T σ u → P (lay S T σ u))
    (close : ∀ d v, o = none → Close S T d v → P (pit S T d v)) : P f := by
  cases o
  · obtain ⟨_,_,hu,hv,e⟩ := hf
    exact congr _ _ (add _ _ (add _ _ (add _ _
      (long _ _ (.inl rfl) (hu _)) (long _ _ (.inl rfl) (hu _)))
      (close _ _ rfl (hv _))) (close _ _ rfl (hv _))) e
  · obtain ⟨_,hu,e⟩ := hf
    exact congr _ _ (long _ _ (.inr rfl) hu) e

/-! ## Polar clock rules -/

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [Channel.Theory]

lemma on_at (f : TField A) (θ) (p) :
    f θ p = S.on f (θ - p 0 • S.ν) (p 0) (angleAt p) (dirAt p) := by
  rw [Stage.on,pt_at,stamp_apply,sub_add_cancel]

lemma Equal.on' {f g} (e : Equal S T (A:=A) f g) (hs : S.OK) (ht : T.OK)
    (θ t) (hx : x ∈ voyage S.w T.r) (n) :
    S.on f θ t x n = S.on g θ t x n :=
  e _ (pt_mem_sea hs.good.w0 ht.r_pos.le hx t n)

lemma eq_on (hs : S.OK) (ht : T.OK) {f g : TField A}
    (e : ∀ θ t, ∀ x ∈ voyage S.w T.r, ∀ n, S.on f θ t x n = S.on g θ t x n) :
    Equal S T f g := by
  intro θ p hp
  rw [on_at (S:=S) f,on_at (S:=S) g]
  exact e _ _ _ ((angleAt_mem_voyage hs.good.w0 ht.r_pos.le).mpr hp) _

@[expose] def Turn (d j : K) : Prop := IntK j ∧ |d - K.pi*j| ≤ 3

lemma chosen (d : K) : Turn d (clockTurn d) :=
  ⟨(Gate.spec d).1,(Gate.spec d).2.trans (by karith [wallAngle_bounds])⟩

lemma at_zero (h : |x| ≤ 3) : Turn x 0 := ⟨.zero,by simpa using h⟩

lemma turn_zero (θ) : S.turnPhase θ 0 = θ := by simp [Stage.turnPhase]

lemma alone {d i j} (hi : Turn d i) (hj : Turn d j)
    (h : High 0 (d-K.pi*i)) : i = j := by
  have a : |d-K.pi*i| < 1/10 := by zprice +sign [h]
  have b := hj.2
  rw [abs_lt] at a
  rw [abs_le] at b
  rcases lt_trichotomy i j with e|e|e
  · have l := mul_le_mul_of_nonneg_left (hi.1.add_one_le hj.1 e) K.pi_pos.le
    rw [mul_add,mul_one] at l
    karith [l,a,b,pi_bounds]
  · exact e
  · have l := mul_le_mul_of_nonneg_left (hj.1.add_one_le hi.1 e) K.pi_pos.le
    rw [mul_add,mul_one] at l
    karith [l,a,b,pi_bounds]

abbrev Stroke (A : Type) := Phase → K → K → KS2 → A

/-- A field is read at any loose turn by an unrolled stroke. -/
@[expose] def Rolls (S : Stage) (T : BandSpec) (f : TField A) (mark : K → K)
    (stroke : Stroke A) : Prop :=
  ∀ θ t, ∀ x ∈ voyage S.w T.r, ∀ n j, Turn (t - mark x) j →
    S.on f θ t x n = stroke (S.turnPhase θ j) (t - K.pi*j) x n

lemma reel_rolls (hs : S.OK) (ht : T.OK) {m} {g : Stroke A}
    (h : ∀ θ t, ∀ x ∈ voyage S.w T.r, ∀ n, g θ t x n ≠ 0 → High 0 (t-m x)) :
    Rolls S T (reel S.ν m g) m g := by
  intro θ t x hx n j hj
  have a := afloat hs ht hx
  rw [Stage.on,reel,stamp_unstamp]
  simp only [pt_time,angleAt_pt t n a.sector a.pos,dirAt_pt t n a.sector a.pos]
  have hi := chosen (t-m x)
  have off r s (hr : Turn (t-m x) r) (hs : Turn (t-m x) s) (hne : r ≠ s) (φ) :
      g φ (t-K.pi*r) x n = 0 := by
    by_contra ne
    exact hne (alone hr hs (by rw [sub_right_comm]; exact h _ _ _ hx _ ne))
  by_cases e : clockTurn (t-m x) = j
  · rw [e]; rfl
  · rw [off _ _ hi hj e, off _ _ hj hi (Ne.symm e)]

lemma Rolls.at_zero {f : TField A} {m g} (hf : Rolls S T f m g)
    (θ t) (hx : x ∈ voyage S.w T.r) (h : |t-m x| ≤ 3) (n) :
    S.on f θ t x n = g θ t x n := by
  rw [hf θ t _ hx n 0 (Packet.at_zero h), turn_zero,mul_zero,sub_zero]

lemma Rolls.congr {f f' : TField A} {m g} (hf : Rolls S T f m g)
    (hs : S.OK) (ht : T.OK) (e : Equal S T f' f) :
    Rolls S T f' m g :=
  fun θ t _ hx n _ h => (e.on' hs ht θ t hx n).trans (hf θ t _ hx n _ h)

lemma track_of (hs : S.OK) (hx : x ∈ voyage S.w T.r) : x ∈ track T.r :=
  voyage_track hs.good.w0 hx

@[expose] def faceStroke (S : Stage) (T : BandSpec) (σ : Dir) (u : Rail A) : Stroke A :=
  fun θ t x n => u (T.N * (t - S.G.face σ θ x n)) θ x n

lemma fits (ht : T.OK) (h : Price (-T.β) x) : Fits x :=
  h.mono (by price [ht.buffer.2])

lemma by_face (hs : S.OK) (ht : T.OK) (hx : x ∈ track T.r) {θ n}
    (h : Fits (T.N * (t-S.G.face σ θ x n))) :
    High 0 (t-σ.val*x) := by
  rw [← sub_add_sub_cancel t (S.G.face σ θ x n) (σ.val*x)]
  unfold Fits at h
  zprice [h,hs.price σ θ x n (sub ht hx),ht.high,T.N_exact]

lemma rolls_lay {f : Rail A} (hf : Long S T σ f) (hs : S.OK) (ht : T.OK) :
    Rolls S T (lay S T σ f) (fun x => σ.val*x) (faceStroke S T σ f) :=
  reel_rolls hs ht fun θ _ _ hx n ne =>
    by_face hs ht (track_of hs hx) (fits ht ((hf.string θ _ (track_of hs hx) n).support _ ne))

@[expose] def dockStroke (S : Stage) (T : BandSpec) (d : Dock) (u : Slip A) : Stroke A :=
  fun _ t x n => u (T.N * (t - S.event d n)) (T.short d x) n

lemma event_face (hs : S.OK) (d θ n) :
    S.event d n = S.G.face .plus θ d.home n := by
  cases d
  · exact (hs.start _ _ _).symm
  · exact (hs.plus _ _).symm

lemma track_home {r : ℝ} (d : Dock) : d.home ∈ track r := by
  cases d <;> [exact track_zero; exact track_wall]

lemma by_event (hs : S.OK) (ht : T.OK) {n} (h : Fits (T.N * (t-S.event d n))) :
    High 0 (t-d.home) := by
  rw [event_face hs d 0] at h
  simpa using by_face hs ht (track_home d) h

lemma rolls_pit {f : Slip A} (hf : Close S T d f) (hs : S.OK) (ht : T.OK) :
    Rolls S T (pit S T d f) (fun _ => d.home) (dockStroke S T d f) :=
  reel_rolls hs ht fun _ _ _ hx n ne =>
    by_event hs ht (fits ht ((hf.string _ (reach hs ht d hx) n).support _ ne))

theorem clocks : ParcelAPI.Clocks where
  clock_spec := Gate.spec
  clock_lifts := Gate.lifts K.pi_pos
  clock_deck hp hd := Gate.deck hp hd
  lay_eq hf hs ht θ t _ hx := (rolls_lay hf hs ht).at_zero θ t hx
  pit_eq hf hs ht θ t _ hx := (rolls_pit hf hs ht).at_zero θ t hx

/-! ## Decoding a single long leg -/

lemma within (h : High 0 x) : |x| ≤ 3 := by zprice +sign [h]

lemma follow_eq {f : TField A} {u : Rail A} (hu : Long S T σ u) (hs : S.OK) (ht : T.OK)
    (e : Equal S T f (lay S T σ u)) (q θ) (hx : x ∈ track T.r) (n) :
    follow S T σ f q θ x n = u q θ x n := by
  unfold follow; split
  · rename_i h
    have k : x ∈ voyage S.w T.r := of_long ht hx (by zprice +sign [h.2 .center])
    have a := (rolls_lay hu hs ht).congr hs ht e
    let t := S.G.face σ θ x n + q / T.N
    have eq : T.N * (t - S.G.face σ θ x n) = q := by simp [t, mul_div_cancel₀ _ T.N_ne]
    have hq : Fits (T.N * (t - S.G.face σ θ x n)) := eq.symm ▸ fits ht h.1
    rw [a.at_zero θ t k (within (by_face hs ht hx hq)), faceStroke,eq]
  · by_contra he
    rename_i h
    exact h ⟨(hu.string θ x hx n).support q (Ne.symm he),
      hu.support q θ x hx n (Ne.symm he)⟩

lemma lay_congr (hs : S.OK) (ht : T.OK) {f g : Rail A}
    (e : ∀ q θ, ∀ x ∈ track T.r, ∀ n, f q θ x n = g q θ x n) :
    Equal S T (lay S T σ f) (lay S T σ g) := by
  intro θ p hp
  exact e _ _ _ (track_of hs ((angleAt_mem_voyage hs.good.w0 ht.r_pos.le).mpr hp)) _

/-- Transition index from event chart to face chart. -/
@[expose] def hop : Dock → Dir → K
  | .wall, .minus => 1
  | _, _ => 0

lemma int_hop (d σ) : IntK (hop d σ) := by
  cases d <;> cases σ <;> simp [hop, IntK.zero, IntK.one]

lemma hop_exact (d) (σ : Dir) : σ.val * d.home = d.home - K.pi * hop d σ := by
  cases d <;> cases σ <;> simp [Dock.home,hop]
  unfold wallAngle; ring

lemma face_event (hs : S.OK) (d σ θ n) :
    S.G.face σ θ d.home n = S.event d n - K.pi * hop d σ := by
  cases d
  · cases σ <;> simp [Dock.home,hop,hs.start,Stage.event]
  · cases σ <;> simp [Dock.home,hop,hs.plus,hs.minus,Stage.event,hs.cut]

lemma near_home (hx : x ∈ sector) : ∃ d : Dock, |x-d.home| ≤ 1 := by
  rcases le_total x (wallAngle/2) with h|h
  · use .center; rw [abs_le,Dock.home,sub_zero]
    constructor
    · change x ∈ track 0 at hx
      rw [track_eq] at hx
      rcases hx.1 with a|a <;> zprice +sign [a]
    · karith [h,wallAngle_bounds]
  · use .wall; rw [abs_le,Dock.home]
    have a := (abs_le.mp (sector_abs hx)).2
    constructor <;> karith [a,h,wallAngle_bounds]

lemma both_turn (σ) (h : High 0 (t-τ.val*x)) (hx : |x-d.home| ≤ 1) :
    Turn (t-σ.val*x) (hop d σ - hop d τ) := by
  refine ⟨(int_hop d σ).sub (int_hop d τ), ?_⟩
  have k : |t-τ.val*x| ≤ 1 := by zprice +sign [h]
  have a := hop_exact d σ
  have b := hop_exact d τ
  rw [abs_le] at k hx ⊢
  rw [mul_sub]
  cases σ <;> cases τ <;> simp only [Dir.val] at a b k ⊢ <;>
    constructor <;> karith [k,hx,a,b]

@[expose] def faceQ (S : Stage) (T : BandSpec) (σ : Dir) (θ : Phase) (t x : K) (n : KS2) :=
  T.N * (t-S.G.face σ θ x n)

lemma faceQ_span (hs : S.OK) (ht : T.OK) (ne : σ ≠ τ) (hx : x ∈ track T.r)
    (d θ φ t n) :
    valZ (faceQ S T σ φ (t-K.pi*(hop d σ - hop d τ)) x n - faceQ S T τ θ t x n)
      = valZ (T.short d x) := by
  have h : d.home ∈ track T.r := track_home _
  obtain ⟨e,he,a⟩ := radial hs σ φ n (sub ht hx) (sub ht h)
  obtain ⟨f,hf,b⟩ := radial hs τ θ n (sub ht hx) (sub ht h)
  have v : ExactPrice 0 (τ.val - σ.val) := by
    cases σ <;> cases τ <;> first | exact (ne rfl).elim | norm_num [Dir.val]; zprice []
  have k : faceQ S T σ φ (t-K.pi*(hop d σ - hop d τ)) x n - faceQ S T τ θ t x n
      = T.N * ((τ.val - σ.val + (f-e)) * (x-d.home)) := by
    rw [faceQ,faceQ,← mul_sub]
    congr 1
    rw [face_event hs] at a b
    linear_combination b - a
  rw [k]
  cases d
  · rw [Dock.home,BandSpec.short]
    zprice [v,he,hf,val_rho (sect ht hx)]
  · rw [Dock.home,BandSpec.short,depth]
    zprice [v,he,hf]

lemma separate (hs : S.OK) (ht : T.OK) {u : Rail A} (hu : Long S T σ u)
    (hx : x ∈ voyage S.w T.r) (big : ∀ d, ¬ Price (-T.β) (T.short d x))
    (ne : σ ≠ τ) {θ n} (h : Price (-T.β) (faceQ S T τ θ t x n)) :
    S.on (lay S T σ u) θ t x n = 0 := by
  obtain ⟨d,hd⟩ := near_home (afloat hs ht hx).sector
  have m := track_of hs hx
  have turn := both_turn σ (by_face hs ht m (fits ht h)) hd
  rw [rolls_lay hu hs ht θ t x hx n _ turn,faceStroke]
  apply (hu.string _ _ m _).off
  intro k
  have v := faceQ_span hs ht ne m d θ (S.turnPhase θ (hop d σ - hop d τ)) t n
  apply big d
  unfold faceQ at v h
  zprice [k,h,v]

theorem decode [ParcelAPI.Staves] : ParcelAPI.Decode where
  follow_lay hu hs ht q θ _ hx n := follow_eq hu hs ht (fun _ _ _ => rfl) q θ hx n
  long hf hs ht :=
    let ⟨_,hu,e⟩ := hf
    hu.congr hs ht (fun _ _ _ hx _ => (follow_eq hu hs ht e _ _ hx _).symm)
  recover hf hs ht θ :=
    let ⟨_,hu,e⟩ := hf
    (lay_congr hs ht (fun _ _ _ hx => follow_eq hu hs ht e _ _ hx) θ).trans (e θ).symm
  separate hf hs ht _ ne _ _ _ hx big _ h :=
    let ⟨_,hu,e⟩ := hf
    (Equal.on' e hs ht _ _ hx _).trans (Packet.separate hs ht hu hx big ne h)

/-! ## Periods and phase order -/

structure Loops (S : Stage) (T : BandSpec) (f : TField A) : Prop where
  phase (t x : K) (hx : x ∈ voyage S.w T.r) (n) : Phase.Per (fun θ => S.on f θ t x n)
  order (t x : K) (hx : x ∈ voyage S.w T.r) (n φ) : Phase.Order 2 (fun θ => S.on f (θ+φ) t x n)
  turn (θ) (t x : K) (hx : x ∈ voyage S.w T.r) (n j) (hj : IntK j) :
    S.on f (S.turnPhase θ j) (t-K.pi*j) x n = S.on f θ t x n

lemma Rolls.turn {f : TField A} {m g} (hf : Rolls S T f m g)
    (θ t) (hx : x ∈ voyage S.w T.r) (n j) (hj : IntK j) :
    S.on f (S.turnPhase θ j) (t-K.pi*j) x n = S.on f θ t x n := by
  let i := clockTurn (t-m x)
  have hi : Turn (t-m x) i := chosen _
  have h : Turn (t-K.pi*j-m x) (i-j) :=
    ⟨hi.1.sub hj, by rw [show t-K.pi*j-m x-K.pi*(i-j) = t-m x-K.pi*i by ring]; exact hi.2⟩
  rw [hf _ _ _ hx _ _ h, hf _ _ _ hx _ _ hi]
  rw [show t-K.pi*j-K.pi*(i-j) = t-K.pi*i by ring]
  rw [Stage.turnPhase,Stage.turnPhase,Stage.turnPhase,add_assoc,← add_smul]
  congr 3; abel

lemma loops [Rays.Theory] {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) :
    Loops S T f := by
  apply generate hf.batch
  · intro f g h e
    refine ⟨fun t _ hx n => ?_,fun t _ hx n φ => ?_,fun θ t _ hx n j hj => ?_⟩ <;>
      simp only [fun θ t => e.on' hs ht θ t hx n]
    · exact h.phase _ _ hx _
    · exact h.order _ _ hx _ _
    · exact h.turn _ _ _ hx _ _ hj
  · intro f g hf hg
    exact ⟨fun _ _ hx _ => (hf.phase _ _ hx _).add (hg.phase _ _ hx _),
      fun _ _ hx _ _ => (hf.order _ _ hx _ _).add (hg.order _ _ hx _ _),
      fun _ _ _ hx _ _ hj => congrArg₂ (·+·) (hf.turn _ _ _ hx _ _ hj) (hg.turn _ _ _ hx _ _ hj)⟩
  · intro σ u _ hu
    have a := rolls_lay hu hs ht
    refine ⟨?_,?_,fun _ _ _ hx => a.turn _ _ hx⟩
    · intro t x hx n θ k hk
      have h := track_of hs hx
      beta_reduce
      rw [a _ _ _ hx _ _ (chosen _), a _ _ _ hx _ _ (chosen _)]
      unfold faceStroke Stage.turnPhase
      have e ψ : S.G.face σ (ψ + (2*K.pi) • k) x n = S.G.face σ ψ x n :=
        (hs.cool σ).per _ (sub ht h) n _ k hk
      rw [add_right_comm θ,e]
      exact (hu.cool _).per _ h n _ k hk
    · intro t x hx n φ
      obtain ⟨_,_,v⟩ := hs.good.valid
      obtain ⟨i,j,c⟩ := Rays.Theory.hit_pair v (Channel.axis σ x n)
      classical
      refine .of_depends (s := {i,j}) ((Finset.card_insert_le ..).trans (by simp)) ?_
      intro θ ψ e
      have k z l (hl : Rays.Hit S.P (Channel.axis σ x n) l) :
          (S.turnPhase (θ+φ) z).1 l = (S.turnPhase (ψ+φ) z).1 l :=
        congrArg (· + _) (congrArg (· + _) (e l (by simpa using c l hl)))
      have h := track_of hs hx
      rw [a _ _ _ hx _ _ (chosen _), a _ _ _ hx _ _ (chosen _),faceStroke,faceStroke,
        (hs.cool σ).depends (wid hs).ready _ (sub ht h) n _ _ (k _)]
      exact (hu.cool _).depends (wide hs ht).ready _ h n _ _ (k _)
  · intro d v _ hv
    have a := rolls_pit hv hs ht
    refine ⟨?_,?_,fun _ _ _ hx => a.turn _ _ hx⟩
    · intro t x hx n θ k hk
      exact (a _ _ _ hx n _ (chosen _)).trans (a θ t _ hx n _ (chosen _)).symm
    · intro t x hx n φ
      simp only [fun θ => a θ t x hx n _ (chosen _), dockStroke]
      exact .const _ _

lemma voyage_of (hs : S.OK) (ht : T.OK) {p} (hp : p ∈ sea S.w T.r) :
    angleAt p ∈ voyage S.w T.r :=
  (angleAt_mem_voyage hs.good.w0 ht.r_pos.le).mpr hp

lemma Loops.lab {f : TField A} (h : Loops S T f) (hs : S.OK) (ht : T.OK) :
    PerT f (sea S.w T.r) ∧ DeckT f (sea S.w T.r) := by
  have per p (hp : p ∈ sea S.w T.r) : Phase.Per (fun θ => f θ p) := by
    intro θ k hk
    beta_reduce
    rw [on_at (S:=S) f,on_at (S:=S) f, add_sub_right_comm]
    exact h.phase _ _ (voyage_of hs ht hp) _ _ _ hk
  have rule θ t v (hp : ktx t v ∈ sea S.w T.r) j (hj : IntK j) :
      f θ (ktx (t+K.pi*j) v) = f (θ+j • Phase.deck) (ktx t v) := by
    rw [on_at (S:=S) f,on_at (S:=S) f]
    have e : S.turnPhase (θ - (t+K.pi*j) • S.ν) j = θ+j • Phase.deck - t • S.ν := by
      rw [Stage.turnPhase,smul_add,← mul_smul, mul_comm j,add_smul]
      abel
    have g := h.turn (θ - (t+K.pi*j) • S.ν) (t+K.pi*j) _ (voyage_of hs ht hp)
      (dirAt (ktx t v)) j hj
    rw [e,add_sub_cancel_right] at g
    exact g.symm
  refine ⟨⟨per,?_⟩,?_⟩
  · intro θ t v hp j hj
    rw [mul_comm 2,mul_assoc, rule _ _ _ hp _ (by rw [two_mul]; exact hj.add hj)]
    exact Gate.phase_shift (per _ hp) θ hj
  · intro θ t v hp
    rw [← mul_one K.pi, rule _ _ _ hp _ .one]
    simpa [two_smul,add_assoc] using Gate.phase_shift (per _ hp) θ .one

/-! ## Lifting through -/

lemma Rolls.lifts {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : TField A} {m g}
    (hf : Rolls S T f m g) (hs : S.OK) (ht : T.OK) (lm : Lifts m)
    (lg : LiftsOn (fun z => g z.2.1 z.1 z.2.2.1 z.2.2.2)
      (Set.univ ×ˢ Channel.belt (voyage S.w T.r))) :
    LiftsOn (Function.uncurry f) (Set.univ ×ˢ sea S.w T.r) := by
  let H (z : Phase × KV 4) (j : K) :=
    g (S.turnPhase (z.1 - z.2 0 • S.ν) j) (z.2 0 - K.pi*j) (angleAt z.2) (dirAt z.2)
  open ZoomCalc.LiftsOn in
    refine Gate.lifts (H := H) K.pi_pos ((id.snd.apply 0).sub
      (lm.comp (lifts_angleAt.comp id.snd (fun _ _ => trivial)) (fun _ _ => trivial))) ?_ ?_
    · refine lg.comp (((id.fst.snd.apply 0).sub ((const K.pi).mul id.snd)).pair
        (((id.fst.fst.sub ((id.fst.snd.apply 0).smul (const S.ν))).add
          (id.snd.smul (const _))).pair
          ((lifts_angleAt.comp id.fst.snd (fun _ _ => trivial)).pair
            (lifts_dirAt.comp id.fst.snd (fun _ h => sea_space_ne hs.good.w0 h.1.2))))) ?_
      exact fun _ h => ⟨trivial,voyage_of hs ht h.1.2⟩
    · intro z hz j hj d
      exact (on_at f z.1 z.2).trans (hf _ _ _ (voyage_of hs ht hz.2) _ j
        ⟨hj,d.trans (by karith [pi_bounds])⟩)

open ZoomCalc.LiftsOn in
lemma event_lifts (hs : S.OK) (d) : Lifts (S.event d) := by
  simp_rw [show S.event d = fun n => S.G.face .plus 0 d.home n from funext (event_face hs d 0)]
  exact (hs.cool _).lifts.comp ((const _).pair ((const _).pair id)) (fun _ _ => track_home _)

variable [KmanTheory] [GenericTheory] [TorusAPI.SpaceTheory] [TimeTheory] [TimeTestTheory]

open ZoomCalc.LiftsOn in
lemma parcel_lifts {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : TField A}
    (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) :
    LiftsOn (Function.uncurry f) (Set.univ ×ˢ sea S.w T.r) := by
  apply generate hf.batch
  · exact fun _ _ h e => h.congr (fun _ hz => (e _ hz.2).symm)
  · exact fun _ _ h g => h.add g
  · intro σ u _ hu
    refine (rolls_lay hu hs ht).lifts hs ht ((const _).mul id) ?_
    refine hu.lifts.comp (((const _).mul (id.fst.sub
      ((hs.cool _).lifts.comp id.snd (fun _ hz => sub ht (track_of hs hz.2))))).pair id.snd) ?_
    exact fun _ hz => ⟨trivial,track_of hs hz.2⟩
  · intro d v _ hv
    refine (rolls_pit hv hs ht).lifts hs ht (const _) ?_
    refine hv.lifts.comp (((const _).mul (id.fst.sub
      ((event_lifts hs d).comp id.snd.snd.snd (fun _ _ => trivial)))).pair
      (((lifts_short T d).comp id.snd.snd.fst (fun _ hz => (afloat hs ht hz.2).sector)).pair
        id.snd.snd.snd)) ?_
    exact fun _ hz => ⟨trivial,reach hs ht d hz.2,trivial⟩

lemma parcel_bound {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) :
    ∃ v, ∀ θ, ∀ p ∈ sea S.w T.r, Price v (f θ p) := by
  apply generate hf.batch
  · rintro _ _ ⟨v,h⟩ e
    exact ⟨v,fun θ _ hp => e θ hp ▸ h θ _ hp⟩
  · rintro _ _ ⟨v,h⟩ ⟨u,g⟩
    exact ⟨min v u,fun _ _ hp =>
      ((h _ _ hp).mono (min_le_left ..)).add ((g _ _ hp).mono (min_le_right ..))⟩
  · intro σ u _ hu
    obtain ⟨v,h⟩ := hu.bound
    exact ⟨v,fun _ _ hp => h _ _ _ (track_of hs (voyage_of hs ht hp)) _⟩
  · intro d u _ hu
    obtain ⟨v,h⟩ := hu.bound
    exact ⟨v,fun _ _ hp => h _ _ (reach hs ht d (voyage_of hs ht hp)) _⟩

/-! ## Temporal band -/

lemma turn_move {u v : K} (h : High 0 (v-u)) : Turn v (clockTurn u) := by
  obtain ⟨i,a⟩ := Gate.spec u
  have b : |v-u| < 1 := by zprice +sign [h]
  rw [abs_le] at a; rw [abs_lt] at b
  exact ⟨i,abs_le.mpr (by constructor <;> karith [a,b,wallAngle_bounds])⟩

lemma band_raw {g : K → A} (h : T.string g) (x) :
    TimeBand T.lower T.l T.h (fun t => g (T.N * (t-x))) := by
  simpa [sub_eq_add_neg,BandSpec.N] using (h.band.rebase (-T.r)).shift (-x)

lemma on_lifts {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : TField A}
    (hf : LiftsOn (Function.uncurry f) (Set.univ ×ˢ sea S.w T.r))
    (hs : S.OK) (ht : T.OK) (θ) (hx : x ∈ voyage S.w T.r) (n) :
    Lifts (fun t => S.on f θ t x n) :=
  open ZoomCalc.LiftsOn in
  hf.comp (((const θ).add (id.smul (const S.ν))).pair
    (lifts_pt.comp (id.pair (const (x,n)))
      (fun _ _ => ⟨trivial,(afloat hs ht hx).sector,trivial⟩)))
    (fun _ _ => ⟨trivial,pt_mem_sea hs.good.w0 ht.r_pos.le hx _ _⟩)

lemma parcel_band {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) (θ)
    (hx : x ∈ voyage S.w T.r) (n) :
    TimeBand T.lower T.l T.h (fun t => S.on f θ t x n) := by
  have h : 0 < T.l := by price [ht.high,ht.narrow]
  refine withRaw A ?_
  intros
  refine .of_local (on_lifts (parcel_lifts hf hs ht) hs ht θ hx n)
    (h.le.trans ht.span) (fun _ => h) (fun t => ?_)
  have r r t' (ht' : t' ∈ kBall 0 t) : Turn (t'-r) (clockTurn (t-r)) :=
    turn_move (by simpa using (show High 0 (t'-t) from ht'))
  apply generate hf.batch
  · rintro _ _ ⟨g,hg,eq⟩ e
    exact ⟨g,hg,fun _ h => (e.on' hs ht _ _ hx _).trans (eq h)⟩
  · rintro _ _ ⟨_,hg,eg⟩ ⟨_,hk,ek⟩
    exact ⟨_,hg.add hk,fun _ h => congrArg₂ (·+·) (eg h) (ek h)⟩
  · intro σ u _ hu
    refine ⟨_,?_,fun _ h => rolls_lay hu hs ht θ _ x hx n _ (r _ _ h)⟩
    unfold faceStroke
    simp_rw [sub_sub]
    exact band_raw (hu.string _ _ (track_of hs hx) n) _
  · intro d v _ hv
    refine ⟨_,?_,fun _ h => rolls_pit hv hs ht θ _ x hx n _ (r _ _ h)⟩
    unfold dockStroke
    simp_rw [sub_sub]
    exact band_raw (hv.string _ (reach hs ht d hx) n) _

/-! ## By an endpoint -/

variable [Neck.ExpansionTheory] [Neck.FamilyTheory] [Neck.NeckTheory]
  [ParcelAPI.StaveCalculus] [ParcelAPI.Staves]

lemma within_dock (ht : T.OK) (hx : x ∈ sector) (h : Fits (T.short d x)) :
    High (s 459) (x-d.home) := by
  have e := short_motion T d (track_home d) hx
  rw [home,sub_zero] at e
  unfold Fits at h
  zprice [ht.high,h,T.N_exact,e]

lemma distinct (ht : T.OK) (hx : x ∈ sector) {d'} (h : Fits (T.short d x))
    (h' : Fits (T.short d' x)) : d = d' := by
  have a := (within_dock ht hx h).sub (within_dock ht hx h')
  rw [sub_sub_sub_cancel_left] at a
  have w : 1 ≤ wallAngle := by karith [wallAngle_bounds]
  cases d <;> cases d' <;> first | rfl | exfalso; simp [Dock.home] at a; zprice +sign [a,w]

lemma fits_lt (hs : S.OK) (hx : x ∈ T.reach S.w d) (h : x < 1) : Fits x := by
  unfold Fits
  cases d
  · zprice +sign [h,T.reach_pos hs.good.w0 hx]
  · rcases hx with a|a <;> zprice +sign [h,a]

lemma pit_other (hs : S.OK) (ht : T.OK) {d' : Dock} (ne : d ≠ d')
    {v : Slip A} (hv : Close S T d' v) (hx : x ∈ voyage S.w T.r)
    (h : Fits (T.short d x)) (θ t n) :
    S.on (pit S T d' v) θ t x n = 0 := by
  rw [rolls_pit hv hs ht θ t x hx n _ (chosen _)]
  exact off_short hv (reach hs ht d' hx)
    (fun a => ne (distinct ht (afloat hs ht hx).sector h (fits ht a))) _ _

lemma dispatch_end (hs : S.OK) (ht : T.OK) {u : Dir → Rail A} {v : Dock → Slip A}
    (hu : ∀ σ, Long S T σ (u σ)) (hv : ∀ d, Close S T d (v d))
    (hx : x ∈ voyage S.w T.r) (h : T.short d x < 1) (θ t n) :
    S.on (dispatch S T u v) θ t x n = S.on (pit S T d (v d)) θ t x n := by
  let L σ := S.on (lay S T σ (u σ)) θ t x n
  let C d := S.on (pit S T d (v d)) θ t x n
  change L _ + L _ + C _ + C _ = C d
  have e σ : L σ = 0 := by
    unfold L
    rw [rolls_lay (hu σ) hs ht θ t x hx n _ (chosen _)]
    exact off (hu σ) (track_of hs hx) (fun k => h.not_ge (k d)) _ _ _
  have o d' (ne : d ≠ d') : C d' = 0 :=
    pit_other hs ht ne (hv d') hx (fits_lt hs (reach hs ht d hx) h) θ t n
  rw [e,e,zero_add,zero_add]
  cases d
  · rw [o .wall (by decide),add_zero]
  · rw [o .center (by decide),zero_add]

@[expose] def vertexQ (S : Stage) (T : BandSpec) (t : K) :=
  T.N * (t - K.pi * clockTurn (t-Dock.center.home) - S.G.vertex)

structure Core (S : Stage) (T : BandSpec) (f : TField A) (v : Slip A) : Prop where
  close : Close S T .center v
  eq (θ) (t x : K) (hx : x ∈ voyage S.w T.r) (h : T.short .center x < 1) (n) :
    S.on f θ t x n = v (vertexQ S T t) (T.short .center x) n

lemma core {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK) :
    ∃ v, Core S T f v := by
  obtain ⟨_,_,hu,hv,e⟩ := hf
  exact ⟨_,hv .center,fun θ t _ hx h n =>
    (Equal.on' e hs ht _ _ hx _).trans ((dispatch_end hs ht hu hv hx h θ t n).trans
      (rolls_pit (hv _) hs ht θ t _ hx n _ (chosen _)))⟩

lemma Core.lab {f : TField A} {v} (e : Core S T f v) (hs : S.OK) (ht : T.OK)
    (θ) {p} (hp : p ∈ sea S.w T.r) (h : T.N * rhoAt p < 1) :
    f θ p = v (vertexQ S T (p 0)) (T.short .center (angleAt p)) (dirAt p) := by
  rw [on_at (S:=S) f]
  exact e.eq _ _ _ (voyage_of hs ht hp) (by rwa [BandSpec.short,rho_angleAt]) _

/-! ## Widths -/

variable {a b : ℝ} {θ φ : Phase} {n n' : KS2}
open Channel
open scoped Classical in
@[expose] def cost (S : Stage) (x : K) : ℝ :=
  if x ∈ middle S.P then 2*S.P.p else S.P.p

lemma costs (hs : S.OK) (x) : 0 ≤ cost S x ∧ cost S x ≤ 3 := by
  unfold cost; split <;> constructor <;> price [hs.good.tier.2,hs.good.nonneg]

@[expose] def boxHere (S : Stage) (θ : Phase) (x : K) (n : KS2) (r : ℝ) :=
  disc 0 θ ×ˢ kBall r x ×ˢ kBall (cost S x) n

lemma box_hol {r : ℝ} {f : Channel.Field A} (hf : Cool S.P σ r f) (w : Wide S.P r)
    (θ) (hx : x ∈ track r) (n) :
    Hol f.flat (boxHere S θ x n r) := by
  unfold boxHere cost
  split
  · exact hf.hol w.broad _ hx θ n
  rename_i h
  apply (hf.hol_end w.ready _ hx h n).mono
  obtain ⟨ne,p⟩ := w.broad.radius _ hx h
  intro z hz
  have d : High r (z.2.1 - x) := hz.2.1
  refine ⟨trivial,⟨(z.2.1-x)/(halo S.P r).rad x,?_,?_⟩,hz.2.2⟩
  · change High 0 _
    zprice [d,p,ne]
  · beta_reduce; rw [mul_div_cancel₀ _ ne]; abel

lemma face_phase (hs : S.OK) (σ) (hx : x ∈ track (c 160)) (ha : 0 < a)
    (h : High a (φ-θ)) (n) :
    High a (S.G.face σ φ x n - S.G.face σ θ x n) := by
  let v := (mon a)⁻¹ • (φ-θ)
  let k (t : K) := θ + t • v
  have ar : Arc (fun t : K => S.G.face σ (k t) x n) := by
    refine box_hol (hs.cool _) (wid hs) θ hx n (.pair ?_ (.const (x,n))) ?_
    · exact Phase.arc_iff.mpr (fun i => .line (θ i) (v i))
    · intro t ht
      refine ⟨?_,mem_kBall,mem_kBall⟩
      change High 0 (θ + t • v - θ)
      rw [add_sub_cancel_left]
      change High 0 t at ht
      unfold v
      zprice [ht,h]
  have hz : mon a ∈ delta := show High 0 _ by zprice [ha]
  have p := (ar.sub (.const (σ.val*x))).price_sub
    (fun _ _ => hs.price _ _ _ _ hx) hz zero_mem_delta
    (show Price a (mon a-0) by zprice [])
  have e : k (mon a) = φ := by simp [k,v,smul_smul,show mon a ≠ 0 by zprice []]
  have e' : k 0 = θ := by simp [k]
  rw [e,e',sub_sub_sub_cancel_right] at p
  zprice [p]

lemma face_angle (hs : S.OK) (σ θ) (hx : x ∈ track (c 160)) (p : Price b x)
    (w : High (cost S x) (n'.1-n.1)) (h : High (a-b) (n'.1-n.1)) :
    High a (S.G.face σ θ x n' - S.G.face σ θ x n) := by
  let z := S.G.vertex + σ.val*x
  have cost m : Price (s 570 + b) (S.G.face σ θ x m - z) := by
    obtain ⟨e,he,k⟩ := radial hs σ θ m hx track_zero
    rw [hs.start,sub_zero,add_mul] at k
    rw [show S.G.face σ θ x m - z = e*x by unfold z; linear_combination k]
    zprice [p,he]
  have hol : Hol (S.G.face σ θ x) (kBall (Packet.cost S x) n) :=
    (box_hol (hs.cool _) (wid hs) θ hx n).comp
      (.pair (.const _) (.pair (.const _) .id)) (fun _ h => ⟨mem_kBall,mem_kBall,h⟩)
  have g := ((hol.pull_ksph (costs hs _).1).sub (.const z)).high_sub_disc
    (fun _ _ => cost _) w mem_kBall h
  rw [KSph.toSph_val_self,KSph.toSph_val_self,sub_sub_sub_cancel_right] at g
  zprice [g,(costs hs x).2]

lemma cost_le (hs : S.OK) (ht : T.OK) (ha : T.r ≤ a) (w : S.w ≤ a-b)
    (p : Price b x) : cost S x ≤ a-b := by
  by_cases h : (c 160 : ℝ) ≤ b
  · rw [cost,ite_eq_right ((wid hs).center_of_price (p.mono h)).not_middle]
    exact hs.good.lt.le.trans w
  · price [lt_of_not_ge h,ha,ht.high,(costs hs x).2]

section
variable {ti : K → K} {ph : K → Phase} {r : K → K} {l : K → KS2}

lemma flight {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    (ha : T.r ≤ a) (hx : x ∈ voyage S.w T.r)
    (p : ExactPrice b x) (w : S.w ≤ a-b)
    (atime : Arc ti) (aph : Arc ph) (ar : Arc r) (al : Arc l)
    (mt : ∀ u ∈ delta, High a (ti u - t))
    (mp : ∀ u ∈ delta, High a (ph u - θ))
    (mr : ∀ u ∈ delta, High a (r u - x))
    (ml : ∀ u ∈ delta, High (a-b) ((l u).1 - n.1))
    (voy : ∀ u ∈ delta, r u ∈ voyage S.w T.r) :
    Arc (fun u => S.on f (ph u) (ti u) (r u) (l u)) := by
  have xr := track_of hs hx
  have a0 : 0 < a := ht.r_pos.trans_le ha
  apply generate hf.batch
  · exact fun _ _ h e => h.congr (fun _ hu => (e.on' hs ht _ _ (voy _ hu) _).symm)
  · exact fun _ _ h g => h.add g
  · intro σ g _ hg
    let j := clockTurn (t-σ.val*x)
    let ψ u := S.turnPhase (ph u) j
    let φ := S.turnPhase θ j
    have dp u (h : u ∈ delta) : High a (ψ u-φ) := by
      simpa [ψ,φ,Stage.turnPhase] using mp u h
    have dl u (h : u ∈ delta) := (ml _ h).mono (cost_le hs ht ha w p.price)
    have box k (hk : k ≤ a) u (h : u ∈ delta) :
        (ψ u,r u,l u) ∈ boxHere S φ x n k :=
      ⟨(dp _ h).mono a0.le,(mr _ h).mono hk,dl _ h⟩
    have z : Arc (fun u => (ψ u,r u,l u)) :=
      .pair (Phase.arc_iff.mpr (fun i => ((Phase.arc_iff.mp aph) i).add (.const _))) (ar.pair al)
    have graph := box_hol (hs.cool σ) (wid hs) φ (sub ht xr) n z
      (box _ (by price [ht.high,ha]))
    have eq u (h : u ∈ delta) := rolls_lay hg hs ht (ph u) (ti u) _ (voy _ h) (l u) j
      (turn_move (by
        beta_reduce
        rw [sub_sub_sub_comm,← mul_sub]
        zprice [mt _ h,mr _ h,a0,val_dir σ]))
    let q := T.N*(t-K.pi*j-S.G.face σ φ x n)
    refine Arc.congr (joint hg.toStave ?_ (fun q => box_hol (hg.cool q) (wide hs ht) φ xr n)
      q (.pair ((Arc.const T.N).mul ((atime.sub (.const _)).sub graph)) z) ?_)
      (fun u h => (eq u h).symm)
    · exact fun _ h => track_stay xr h.2.1
    · intro u h
      refine ⟨?_,box _ ha u h⟩
      obtain ⟨e,he,rad⟩ := radial hs σ (ψ u) (l u)
        (sub ht (track_of hs (voy _ h))) (sub ht xr)
      have da := face_angle hs σ (ψ u) (sub ht xr) p.price (dl _ h) (ml _ h)
      have db := face_phase hs σ (sub ht xr) a0 (dp _ h) n
      have d : High a (S.G.face σ (ψ u) (r u) (l u) - S.G.face σ φ x n) := by
        rw [← sub_add_sub_cancel _ (S.G.face σ (ψ u) x (l u)),rad]
        refine High.add (by zprice [val_dir σ,he,mr _ h]) ?_
        simpa only [sub_add_sub_cancel] using da.add db
      change High (T.h-T.r) (T.N*(ti u-K.pi*j-S.G.face σ (ψ u) (r u) (l u))-q)
      unfold q
      rw [← mul_sub,sub_sub_sub_comm,sub_sub_sub_cancel_right]
      zprice [d,mt _ h,T.N_exact,ht.freq,ha]
  · intro d v _ hv
    let j := clockTurn (t-d.home)
    have eq u (h : u ∈ delta) := rolls_pit hv hs ht (ph u) (ti u) _ (voy _ h) (l u) j
      (turn_move (by simpa using (mt _ h).mono a0.le))
    have sx := sect ht xr
    have sectors u h := (afloat hs ht (voy u h)).sector
    have motions d u h := short_motion T d sx (sectors u h)
    have near d u (h : u ∈ delta) : High 0 (T.short d (r u)-T.short d x) := by
      zprice [motions d u h,mr _ h,ha,T.N_exact]
    by_cases fits0 : Fits (T.short d x)
    case neg =>
      refine (Arc.const 0).congr (fun u h => ((eq u h).trans
        (off_short hv (reach hs ht d (voy u h)) ?_ _ _)).symm)
      intro k
      apply fits0
      unfold Fits
      zprice [near d u h,k,ht.buffer.2]
    have pp : Price b d.home := by
      have k := within_dock ht sx fits0
      cases d
      · exact .zero
      · have lo : Low 0 Dock.wall.home := by
          have z : 1 ≤ Dock.wall.home := by rw [Dock.home]; karith [wallAngle_bounds]
          zprice +sign [z]
        zprice [p,k,lo]
    have dl u (h : u ∈ delta) := (ml _ h).mono (cost_le hs ht ha w pp)
    have ae : Arc (fun u => S.event d (l u)) :=
      (box_hol (hs.cool _) (wid hs) 0 (track_home d) n
        (.pair (.const _) (.pair (.const _) al)) (fun u h => ⟨mem_kBall,mem_kBall,dl u h⟩)).congr
        (fun u _ => (event_face hs d 0 (l u)).symm)
    obtain ⟨_,m⟩ := Mode.exists S T d (T.short d x)
    have mw := (m.bounds hs).2.trans w
    refine (peek_arc hv hs (Peek.plain hs (reach hs ht d hx) m
        (hol_short T d ar sectors) al ?_ (fun u h => (ml _ h).mono mw))
        (q0:=T.N*(t-K.pi*j-S.event d n))
        ((Arc.const T.N).mul ((atime.sub (.const (K.pi*j))).sub ae)) ?_).congr
      (fun u h => (eq u h).symm)
    · intro u h
      cases d
      · refine ⟨near _ u h, mem_relBall.mpr ?_⟩
        have z := short_motion T .center (track_home .center) sx
        rw [home,sub_zero,Dock.home,sub_zero] at z
        zprice [z,motions .center u h,mr _ h,p,T.N_exact,mw]
      · exact near _ u h
    · intro u h
      have k : High a (S.event d (l u)-S.event d n) := by
        rw [event_face hs d 0,event_face hs d 0]
        exact face_angle hs _ _ (track_home d) pp (dl u h) (ml u h)
      change High (T.h-T.r) (T.N*(ti u-K.pi*j-S.event d (l u))-T.N*(t-K.pi*j-S.event d n))
      rw [← mul_sub,sub_sub_sub_comm,sub_sub_sub_cancel_right]
      zprice [k,mt u h,T.N_exact,ht.freq,ha]

end

lemma hol_stamp {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    {p} (hp : p ∈ sea S.w T.r) (ha : T.r ≤ a) (hl : Low (a-S.w) (rhoAt p)) :
    Hol (Function.uncurry (stamp S.ν f)) (kBall a (θ,p)) := by
  obtain ⟨b,h⟩ := exists_exact (show rhoAt p ≠ 0 by zprice [hl])
  have w : S.w ≤ a-b := by zprice [hl,h]
  intro g ag m
  have d u hu : High a ((g u).2-p) := (mem_kBall_prod.mp (m (show u ∈ delta from hu))).2
  have move u hu := polar_move hs ht hp ha hl (d u hu)
  have rad u (hu : u ∈ delta) : ExactPrice b (rhoAt (g u).2) := by
    zprice [hs.good.w0,w,d u hu,h,val_rhoAt_sub (g u).2 p]
  have x := voyage_of hs ht hp
  refine (flight hf hs ht ha x ?_ w (ag.snd.apply 0) ag.fst
    (hol_angleAt b ag.snd rad) (hol_dirAt b ag.snd rad)
    (fun u hu => (d u hu).apply 0) (fun _ hu => (mem_kBall_prod.mp (m hu)).1)
    (fun u hu => (move u hu).2.1) (n:=dirAt p) ?_
    (fun u hu => voyage_of hs ht (move u hu).1)).congr ?_
  · have e := val_rho (afloat hs ht x).sector
    rw [rho_angleAt] at e; zprice [e,h]
  · intro u hu
    zprice [d u hu,h,val_dirAt_sub (g u).2 p]
  · intro u _
    simp only [Stage.on,pt_at,Function.uncurry]

lemma hol_lab {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    {p} (hp : p ∈ sea S.w T.r) (ha : T.r ≤ a) (hl : Low (a-S.w) (rhoAt p)) :
    Hol (Function.uncurry f) (kBall a (θ,p)) := by
  intro g ag m
  have ar : Arc (fun u => (g u).1 - (g u).2 0 • S.ν) :=
    Phase.arc_iff.mpr fun _ =>
      ((Phase.arc_iff.mp ag.fst) _).sub ((ag.snd.apply 0).smul (.const _))
  refine (hol_stamp hf hs ht hp ha hl (θ:=θ-p 0 • S.ν) (ar.pair ag.snd) ?_).congr ?_
  · intro u hu
    obtain ⟨d,e⟩ := mem_kBall_prod.mp (m hu)
    refine mem_kBall_prod.mpr ⟨?_,e⟩
    change High a ((g u).1 - (g u).2 0 • S.ν - (θ-p 0 • S.ν))
    rw [sub_sub_sub_comm,← sub_smul]
    exact High.sub d (by
      have k : High a ((g u).2 0-p 0) := High.apply e 0
      zprice [k,hs.rate])
  · intro u _; simp [Function.uncurry,stamp_apply]

lemma order [Rays.Theory] {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    (p) (hp : p ∈ sea S.w T.r) : Phase.Order 2 (fun θ => f θ p) := by
  simp_rw [fun θ => on_at (S:=S) f θ p]
  simpa only [sub_eq_add_neg] using
    (loops hf hs ht).order (p 0) _ (voyage_of hs ht hp) (dirAt p) (-(p 0 • S.ν))

theorem qualities [Rays.Theory] : ParcelAPI.Qualities where
  per hf hs ht := ((loops hf hs ht).lab hs ht).1
  deck hf hs ht := ((loops hf hs ht).lab hs ht).2
  lifts := parcel_lifts
  bound := parcel_bound
  hol hf hs ht _ _ hp _ ha hl := hol_lab hf hs ht hp ha hl
  hol_stamp hf hs ht _ _ hp _ ha hl := hol_stamp hf hs ht hp ha hl
  band hf hs ht θ t x hp := by
    have h := parcel_band hf hs ht θ (voyage_of hs ht hp) (dirAt (ktx t x))
    simp only [Stage.on,pt_at_time] at h
    exact h
  order := order
  neutral hf hs ht θ θ' _ hp h :=
    let ⟨_,e⟩ := core hf hs ht
    (e.lab hs ht θ hp h).trans (e.lab hs ht θ' hp h).symm
  near_yaw hf hs ht θ t _ hx h n := by
    obtain ⟨_,e⟩ := core hf hs ht
    simp_rw [e.eq θ t _ hx h]
    exact (e.close.center rfl _ _ (reach hs ht _ hx) n).comp
      (.pair (.const _) .id) (fun _ hz => ⟨self_shortBall,hz⟩)
  near_support hf hs ht θ p hp h ne := by
    obtain ⟨_,e⟩ := core hf hs ht
    rw [e.lab hs ht θ hp h] at ne
    refine ⟨_,(chosen (p 0-Dock.center.home)).1,?_⟩
    rw [sub_right_comm]
    exact (e.close.string _ (reach hs ht _ (voyage_of hs ht hp)) _).support _ ne
  both hf hs ht θ t n := by
    rename_i S T f
    obtain ⟨_,e⟩ := core hf hs ht
    refine (e.close.both rfl (vertexQ S T t) n).congr ?_
    intro X h
    beta_reduce
    have a := ht.belt_high h
    rw [e.eq,sa_cancel]
    · exact from_reach hs ht (BandSpec.reach_belt _ h) (by unfold Fits; zprice [a])
    · rw [sa_cancel]; zprice +sign [a]

/-! ## Changing scales -/

variable [ParcelAPI.ShortFields] [ParcelAPI.ShortCalculus]
  [ParcelAPI.LongCalculus] [ParcelAPI.Batches] {U : BandSpec}

lemma for_long {f : Rail A} (hf : Long S T σ f)
    (hs : S.OK) (ht : T.OK) (h : o = none ∨ o = some σ) :
    Batch S T o (lay S T σ f) := by
  rcases h with rfl|rfl
  · exact parcel_long hf hs ht
  · exact hf.loaf

lemma batch_loosen {f : TField A} (hf : Batch S T o f) (hs : S.OK) (ht : T.OK) (hu : U.OK)
    (e : T.Loosen U) : Batch S U o f := by
  apply generate hf
  · exact fun _ _ h g => h.congr (fun θ _ hp => (g θ (sea_anti le_rfl e.freq hp)).symm)
  · exact fun _ _ h g => h.add g hs hu
  · intro σ u h k
    have z := for_long (k.loosen hs ht hu e) hs hu h
    unfold lay at z ⊢
    simpa only [N_rebase T U,mul_assoc] using z
  · rintro d v rfl k
    have z := (parcel_close (k.loosen hs ht hu e) hs hu).batch
    unfold pit at z ⊢
    cases d <;> simpa only [BandSpec.short,N_rebase T U,mul_assoc] using z

/-! ## Projecting -/

/-- Four choices of temporal operator for picking out the band. -/
inductive Selector where
  | all
  | low
  | gap
  | high

namespace Selector

@[expose] def apply (k : Selector) (l h : ℝ) (f : K → A) : K → A :=
  match k with
  | .all => f
  | .low => LP h f
  | .gap => LP h f - LP l f
  | .high => f - LP l f

@[expose] def q (k : Selector) (T : BandSpec) : (K → A) → K → A :=
  k.apply (T.l-T.r) (T.h-T.r)

@[expose] def lab (k : Selector) (S : Stage) (T : BandSpec) (f : TField A) : TField A :=
  match k with
  | .all => f
  | .low => passLP S.ν T.h f
  | .gap => passLP S.ν T.h f - passLP S.ν T.l f
  | .high => f - passLP S.ν T.l f

variable (k : Selector)

lemma passLP_on (p) (f : TField A) (θ t x n) :
    S.on (passLP S.ν p f) θ t x n = LP p (fun u => S.on f θ u x n) t := by
  rw [Stage.on,passLP,passTime,stamp_stamped]
  rfl

lemma lab_on (f : TField A) (θ t x n) :
    S.on (k.lab S T f) θ t x n = k.apply T.l T.h (fun u => S.on f θ u x n) t := by
  have e p := passLP_on (S:=S) p f θ t x n
  cases k
  · rfl
  · exact e _
  · exact congrArg₂ (·-·) (e T.h) (e T.l)
  · exact congrArg (S.on f θ t x n - ·) (e T.l)

lemma lab_congr (hs : S.OK) (ht : T.OK) {f g : TField A} (e : Equal S T f g) :
    Equal S T (k.lab S T f) (k.lab S T g) := by
  refine eq_on hs ht (fun θ t _ hx n => ?_)
  simp only [lab_on,fun u => e.on' hs ht θ u hx n]

lemma add (p r) (f g : K → A) (t) :
    k.apply p r (fun t => f t + g t) t = k.apply p r f t + k.apply p r g t := by
  cases k <;> simp [apply,LP_add] <;> abel

lemma lab_add (f g : TField A) :
    k.lab S T (f+g) = k.lab S T f + k.lab S T g := by
  funext θ p
  rw [Pi.add_apply,Pi.add_apply,on_at (S:=S) (k.lab S T _),on_at (S:=S) (k.lab S T _),
    on_at (S:=S) (k.lab S T _),lab_on,lab_on,lab_on]
  exact add ..

lemma rebase_lp (p) (f : K → A) (b c t : K) :
    LP p (fun u => f (T.N*(u-b-c))) t = LP (p-T.r) f (T.N*(t-b-c)) := by
  simp only [sub_eq_add_neg,add_assoc]
  rw [LP_shift p (fun u => f (T.N*u))]
  unfold BandSpec.N
  rw [LP_rebase, add_comm (-T.r)]

lemma rebase (f : K → A) (b c t : K) :
    k.apply T.l T.h (fun u => f (T.N*(u-b-c))) t = k.q T f (T.N*(t-b-c)) := by
  cases k <;> simp only [q,apply,Pi.sub_apply,rebase_lp]

lemma localize (ht : T.OK) {f g : K → A} (e : Set.EqOn f g (kBall 0 t)) :
    k.apply T.l T.h f t = k.apply T.l T.h g t := by
  have l : 0 < T.l := by price [ht.narrow,ht.high]
  have h p (hp : 0 < p) : LP p f t = LP p g t :=
    LP_congr (fun _ h => e (show High 0 _ by zprice +sign [hp,h]))
  cases k <;> simp only [apply,Pi.sub_apply,h _ l,h _ (l.trans_le ht.span),e mem_kBall]

lemma chosen_eq (hs : S.OK) (ht : T.OK) (m) (g : Stroke A)
    (θ t) (hx : x ∈ voyage S.w T.r) (n) :
    S.on (reel S.ν m g) θ t x n =
      g (S.turnPhase θ (clockTurn (t-m x))) (t-K.pi*clockTurn (t-m x)) x n := by
  have a := afloat hs ht hx
  rw [Stage.on,reel,stamp_unstamp]
  simp only [pt_time,angleAt_pt t n a.sector a.pos,dirAt_pt t n a.sector a.pos]
  rfl

@[expose] def rail (T : BandSpec) (u : Rail A) : Rail A :=
  fun r θ x n => k.q T (fun y => u y θ x n) r

@[expose] def slip (T : BandSpec) (v : Slip A) : Slip A :=
  fun r x n => k.q T (fun y => v y x n) r

lemma face (hs : S.OK) (ht : T.OK) {f} {u : Rail A}
    (hf : Rolls S T f (fun x => σ.val*x) (faceStroke S T σ u)) :
    Equal S T (lay S T σ (k.rail T u)) (k.lab S T f) := by
  refine eq_on hs ht (fun θ t x hx n => ?_)
  rw [lab_on,lay, chosen_eq hs ht _ _ _ _ hx]
  symm
  refine (k.localize ht (fun y h => hf θ y x hx n (clockTurn (t-σ.val*x))
    (turn_move (by beta_reduce; rw [sub_sub_sub_cancel_right]; exact h)))).trans ?_
  exact k.rebase (fun y => u y _ x n) _ _ t

lemma dock (hs : S.OK) (ht : T.OK) {f} {v : Slip A}
    (hf : Rolls S T f (fun _ => d.home) (dockStroke S T d v)) :
    Equal S T (pit S T d (k.slip T v)) (k.lab S T f) := by
  refine eq_on hs ht (fun θ t x hx n => ?_)
  rw [lab_on,pit,chosen_eq hs ht _ _ _ _ hx]
  symm
  refine (k.localize ht (fun y h => hf θ y x hx n (clockTurn (t-d.home))
    (turn_move (by beta_reduce; rw [sub_sub_sub_cancel_right]; exact h)))).trans ?_
  exact k.rebase (fun y => v y _ n) _ _ t

lemma lp_off {f : K → A} (h : ∀ x, ¬ Price (-T.β) x → f x = 0)
    {p : ℝ} (hp : -T.β ≤ p) (x) (hx : ¬ Price (-T.β) x) :
    LP p f x = 0 :=
  LP_eq_zero (fun _ hy => h _ (by zprice +sign [hx,hy,hp]))

lemma operations (ht : T.OK) {P : ((K → A) → K → A) → Prop} (id : P (fun f => f))
    (lp : ∀ p, -T.β ≤ p → P (LP p))
    (sub : ∀ F G, P F → P G → P (fun f => F f - G f)) :
    P (k.q T) := by
  have l := lp (T.l-T.r) (by price [ht.narrow,ht.buffer.1])
  have h := lp (T.h-T.r) (by price [ht.narrow,ht.span,ht.buffer.1])
  cases k
  · exact id
  · exact h
  · exact sub _ _ h l
  · exact sub _ _ id l

@[expose] def NeedsGap : Selector → Prop
  | .all | .low => True
  | .gap | .high => False

@[expose] def NeedsHol : Selector → Prop
  | .all | .high => True
  | .low | .gap => False

lemma string {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : K → A} (ht : T.OK) (lf : Lifts f)
    (h : ∀ x, ¬ Price (-T.β) x → f x = 0)
    (g : k.NeedsGap → T.lower → Gap (T.l-T.r) f)
    (a : k.NeedsHol → TimeHol (T.h-T.r) f) :
    T.string (k.q T f) := by
  have le := sub_le_sub_right ht.span T.r
  constructor
  · cases k
    · exact ⟨g trivial,a trivial⟩
    · exact ⟨fun l => (g trivial l).via_LP lf _,timeHol_LP lf⟩
    · exact (timeBand_LP_sub le lf).mono le_rfl (fun _ => ⟨rfl,le_rfl⟩)
    · exact ⟨fun _ => gap_sub_LP _ lf,(a trivial).sub ((timeHol_LP lf).mono le)⟩
  · intro x
    contrapose!; intro hx
    exact k.operations (P:=fun F => F f x = 0) ht (h _ hx) (fun _ hp => lp_off h hp _ hx)
      (fun _ _ i j => sub_eq_zero.mpr (i.trans j.symm))

lemma lp_same {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : K → A}
    (hf : T.string f) (lf : Lifts f) {p} (hp : -T.β ≤ p) :
    T.string (LP p f) :=
  ⟨hf.band.via_LP lf _,fun _ h => by
    by_contra n
    exact h (lp_off (fun _ a => hf.off a) hp _ n)⟩

lemma long_lp {u : Rail A} (hu : Long S T σ u) (hs : S.OK) (ht : T.OK)
    {p} (hp : -T.β ≤ p) :
    Long S T σ (fun y θ x n => LP p (fun z => u z θ x n) y) := by
  refine withRaw A ?_
  intros
  rw [← LPSpool_act]
  refine mk_long (mk_stave hs ht (lifts_act (F:=u.eval) (LPSpool_ok p) hu.lifts)
    (color_act (f:=u) (LPSpool_ok p) (wide hs ht).ready hu.lifts hu.cool) ?_) ?_
  · intro θ x hx n
    rw [LPSpool_act]
    exact lp_same (hu.string θ x hx n) (on_string hu.toStave θ hx n) hp
  · intro y θ x hx n h
    rw [LPSpool_act]
    exact LP_eq_zero (fun _ _ => off hu hx h _ θ n)

lemma close_lp {v : Slip A} (hv : Close S T d v) (hs : S.OK) (ht : T.OK)
    {p} (hp : -T.β ≤ p) :
    Close S T d (fun y x n => LP p (fun z => v z x n) y) := by
  refine withRaw A ?_
  intros
  rw [← LPSpool_act]
  refine close_act hv hs ht (LPSpool_ok _) (fun x hx n => ?_)
  rw [LPSpool_act]
  exact lp_same (hv.string x hx n) (short_lifts hv hx n) hp

section
variable {b : ℝ} {g : Bool} {f : TField A}

lemma same (hf : Parcel S { T with h := b, lower := g } f) (hs : S.OK) (ht : T.OK)
    (hv : BandSpec.OK { T with h := b, lower := g })
    (gh : k.NeedsGap → T.lower → g) (ah : k.NeedsHol → b ≤ T.h) :
    Parcel S T (k.lab S T f) := by
  refine withRaw A ?_
  intros
  let V := { T with h := b, lower := g }
  have string {F : K → A} (h : V.string F) (l : Lifts F) : T.string (k.q T F) :=
    k.string ht l (fun _ a => h.off a)
      (fun e z => h.band.gap (gh e z))
      (fun e => h.band.hol.mono (sub_le_sub (ah e) le_rfl))
  apply generate hf.batch
  · exact fun _ _ h e => h.congr (fun θ => (k.lab_congr hs ht e θ).symm)
  · intro _ _ h i
    rw [lab_add]
    exact h.batch.add i.batch hs ht
  · intro σ u _ hu
    have j : Long S V σ (k.rail T u) :=
      k.operations (P:=fun F => Long S V σ (fun y θ x n => F (fun z => u z θ x n) y))
        ht hu (fun _ hp => long_lp hu hs hv hp) (fun _ _ i j => i.sub j hs hv)
    have h : Long S T σ (k.rail T u) :=
      ⟨⟨j.lifts_coord,j.bound,j.cool,fun θ x hx n =>
        string (hu.string θ x hx n) (on_string hu.toStave θ hx n)⟩,j.support⟩
    exact (parcel_long h hs ht).congr (k.face hs ht (rolls_lay (T:=V) hu hs hv))
  · intro d v _ h
    have j : Close S V d (k.slip T v) :=
      k.operations (P:=fun F => Close S V d (fun y x n => F (fun z => v z x n) y))
        ht h (fun _ hp => close_lp h hs hv hp) (fun _ _ i j => i.sub j hs hv)
    have i : Close S T d (k.slip T v) :=
      ⟨j.lifts_coord,j.bound,(fun x hx n => string (h.string x hx n) (short_lifts h hx n)),
        j.support,j.wall,j.center,j.far,j.both⟩
    exact (parcel_close i hs ht).congr (k.dock hs ht (rolls_pit (T:=V) h hs hv))

end

lemma project {f : TField A} (hf : Parcel S T f) (hs : S.OK) (ht : T.OK)
    (hu : U.OK) (e : T.Allows U) (g : k.NeedsGap → U.lower → T.lower ∧ U.l ≤ T.l)
    (a : k.NeedsHol → T.h ≤ U.h) : Parcel S U (k.lab S U f) := by
  classical
  let V := { U with h := max T.h U.h, lower := decide (k.NeedsGap ∧ U.lower) }
  have hv : V.OK :=
    ⟨hu.narrow,hu.span.trans (le_max_right ..),max_le (ht.freq.trans e.freq) hu.freq,hu.high,
      max_le ht.top hu.top,hu.buffer,hu.neck⟩
  have i : T.Loosen V :=
    ⟨e.freq,le_max_left ..,e.neck,e.buffer,fun h =>
      let ⟨n,l⟩ := of_decide_eq_true h
      g n l⟩
  exact k.same (batch_loosen hf.batch hs ht hv i) hs hu hv
    (fun n l => decide_eq_true ⟨n,l⟩) (fun n => max_le (a n) le_rfl)

end Selector

theorem project : ParcelAPI.Project where
  low hf hs ht hu e g :=
    Selector.low.project hf hs ht hu e (fun _ => g) (fun h => False.elim h)
  gap hf hs ht hu e :=
    Selector.gap.project hf hs ht hu e (fun h => False.elim h) (fun h => False.elim h)
  high hf hs ht hu e a :=
    Selector.high.project hf hs ht hu e (fun h => False.elim h) (fun _ => a)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Screen.Pulse.Packet.batches
  SmoothBranching.ADS.Screen.Pulse.Packet.clocks
  SmoothBranching.ADS.Screen.Pulse.Packet.decode
  SmoothBranching.ADS.Screen.Pulse.Packet.qualities
  SmoothBranching.ADS.Screen.Pulse.Packet.project

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Packet
