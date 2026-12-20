module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Install
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Lift
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Read
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Placed
import OAI.NumberTheory.BSD.RADCOM.C08.Split.PatchLabel
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Lim

/-!
# Producing tests limiting to a given cocycle
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open C08.Approx Sheet Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace Install

universe u
variable {K : Type} [MetricSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

set_option linter.unusedSectionVars false

/-! ## Meshes -/

theorem mesh {r : ℝ} (hr : 0 < r) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (_ : MeasurableSpace I) (_ : MeasurableSingletonClass I)
      (q : K → I) (k : I → K), Measurable q ∧ ∀ x, dist x (k (q x)) ≤ r := by
  classical
  obtain ⟨s,_,fin,c⟩ := isCompact_univ.finite_cover_balls hr (X := K)
  have h (x : K) : ∃ i : s, dist x i.val < r := by simpa using c (Set.mem_univ x)
  let := fin.fintype
  have : Nonempty s := ⟨(h 1).choose⟩
  obtain ⟨f,sur⟩ := exists_surjective_nat s
  have e (x : K) : ∃ n, dist x (f n).val < r := sur.exists.mp (h x)

  refine ⟨s, inferInstance, inferInstance, inferInstance, inferInstance,
    f ∘ (fun x => Nat.find (e x)), Subtype.val,
    (measurable_of_countable f).comp (measurable_find e fun _ => ?_),
    fun x => (Nat.find_spec (e x)).le⟩
  exact Metric.isOpen_ball.measurableSet

variable [UPTheory]
  {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
  {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
  {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
  {F : (UP U (fun _ => C)).Map D} [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]



/-! ## Eventual flatness on a fine measurement -/

variable {δ α r : ℝ} {I : Type} [Fintype I] {k : I → K}

theorem len_bound {x : F.UPLink} (hx : 0 < α * x.tgt.rk)
    {a} {f : x.tgt.End} (e : f = 0) (t : x.Arr x a f.arr) :
    ∀ᶠ i in (U : Filter ι), len (a i) ≤ α * (x.src i).rk := by
  rw [e] at t
  exact (t.len.eventually_lt (x.rk.const_mul α) (by simpa using hx)).mono fun _ => le_of_lt

theorem comm_bound {x : F.UPLink} (hx : 0 < α * x.tgt.rk)
    {a b} {f g : x.tgt.End} (t : x.Arr x a f.arr) (s : x.Arr x b g.arr) (e : Commute f g) :
    ∀ᶠ i in (U : Filter ι), len (a i ⊚ b i - b i ⊚ a i) ≤ α * (x.src i).rk :=
  len_bound hx (sub_eq_zero.mpr e) ((t.comp s).sub (s.comp t))

theorem badTriple (bi : Bi K) (hr : 3*r ≤ δ)
    (S : I → Set K) (hS : ∀ i, MeasurableSet (S i)) (hs : ∀ i, ∀ x ∈ S i, dist x (k i) ≤ r)
    {Y : D.Ob} {L M N : Label Y.End K} (p : Label.IsProd L M N)

    (i j l : I) (h : δ < dist (k i * k j) (k l)) :
    L.event (S i) * (M.event (S j) * N.event (S l)) = 0 := by
  obtain ⟨J,rfl,rfl,rfl⟩ := p
  rw [Label.fst, Label.snd, J.event_map measurable_fst (hS i),
    J.event_map measurable_snd (hS j), J.event_map measurable_mul (hS l),
    ← J.event_inter (measurable_snd (hS j)) (measurable_mul (hS l))]
  apply J.event_ortho
  rw [Set.disjoint_left]
  rintro ⟨x,y⟩ hx ⟨hy,hz⟩
  have t := dist_triangle4 (k i * k j) (x * k j) (x * y) (k l)
  rw [bi.right, bi.left, dist_comm _ x, dist_comm _ y] at t
  linarith [hs i x hx, hs j y hy, hs l (x*y) hz]


theorem mid_formula (X : C.Ob) (f : (X*X).End) :
    ((Slot.mid X X X).op f).arr =
      X.id * X.swap X ⊚ f.arr * X.id ⊚ X.id * X.swap X := by
  have e : X.id.inv = X.id := X.iso_id.inv_eq_of_right rfl (by simp)
  rwₒ [Slot.mid, Slot.comp_op, Slot.arr_ofIso_op, Slot.arr_right_op,
    X.iso_id.inv_mul, e, Ob.inv_swap]

theorem flat (bi : Bi K) (hr : 3*r ≤ δ) (ha : 0 < α)
    (S : I → Set K) (hS : ∀ i, MeasurableSet (S i)) (hs : ∀ i, ∀ x ∈ S i, dist x (k i) ≤ r)
    (x : F.UPLink) (hx : 0 < x.tgt.rk)
    (L : Label (x.tgt * x.tgt).End K) (hL : L.IsCocycle)
    (p : ∀ i, I → (x.src i * x.src i).End)
    (hp : ∀ j, Tracks (x*x) (fun i => p i j) (L.event (S j))) :
    ∀ᶠ i in (U : Filter ι), Flat δ α (x.src i) (p i) k := by
  rw [Label.IsCocycle, Slot.triangle] at hL
  have rk : 0 < α * (x*x*x).tgt.rk := by
    change 0 < α * (x.tgt * x.tgt * x.tgt).rk
    rw [Ob.rk_mul, Ob.rk_mul]
    exact mul_pos ha (mul_pos (mul_pos hx hx) hx)

  have event {s t} (z : Placed (x*x) (x*x*x) s t) (j : I) :
      (x*x*x).Arr (x*x*x) (fun i => ((s i).op (p i j)).arr) ((t.lab L).event (S j)).arr := by
    rw [Slot.event_lab]
    exact (z.op (hp j)).arr
  have last : Placed (x*x) (x*x*x) (fun i => Slot.last _ _ _) (Slot.last _ _ _) :=
    (Placed.ofEq (mul_assoc x x x).symm).comp (Placed.left x (x*x))
  have a := event (Placed.right (x*x) x)
  have b := event last
  have c := event (Placed.mid x x x)
  have last_formula (Y : C.Ob) (f : (Y*Y).End) :
      ((Slot.last Y Y Y).op f).arr = Y.id * f.arr := by simp [Slot.last]
  change ∀ j, (x*x*x).Arr _ (fun i =>
    ((Slot.last (x.src i) _ _).op (p i j)).arr) _ at b
  change ∀ j, (x*x*x).Arr _ (fun i =>
    ((Slot.mid _ (x.src i) _).op (p i j)).arr) _ at c
  simp only [last_formula] at b
  simp only [mid_formula] at c
  unfold Flat
  simp only [eventually_and, eventually_all]
  refine ⟨fun i j => comm_bound rk (a i) (b j) (hL.commutes _ _),
    fun i j => comm_bound rk (a i) (c j) (hL.commutes_left _ _),
    fun i j => comm_bound rk (b i) (c j) (hL.commutes_right _ _),
    fun i j l ht => len_bound rk (badTriple bi hr S hS hs hL i j l ht)
      ((a i).comp ((b j).comp (c l)))⟩


/-! ## Countably many closed constraints

Use complements of open balls around dense points, radii `rad m` and
`2 * rad m`. Verify containment of cuts with margin.
-/

open TopologicalSpace

abbrev Idx := ℕ × ℕ

def rad (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

lemma pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

lemma lim_rad : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def inner (j : Idx) : Set K := (Metric.ball (denseSeq K j.1) (2 * rad j.2))ᶜ
def outer (j : Idx) : Set K := (Metric.ball (denseSeq K j.1) (rad j.2))ᶜ

lemma margin {j : Idx} {x y : K} (h : y ∈ inner j) (d : dist x y ≤ rad j.2) : x ∈ outer j := by
  have t := dist_triangle y x (denseSeq K j.1)
  rw [dist_comm y x] at t
  simp only [inner,outer,Set.mem_compl_iff,Metric.mem_ball,not_lt] at h ⊢
  linarith

lemma detect {A : Set K} (h : IsClosed A) :
    (⋂ j : {j // A ⊆ inner j}, outer j.val) ⊆ A := by
  intro x hx
  by_contra hn
  obtain ⟨ε,e,sub⟩ := Metric.isOpen_iff.mp h.isOpen_compl x hn
  obtain ⟨m,hm⟩ := (lim_rad.eventually_lt_const (show 0 < ε/3 from by positivity)).exists

  obtain ⟨n,d⟩ := (denseRange_denseSeq K).exists_dist_lt x (pos m)
  have g : A ⊆ inner (n,m) := by
    intro y hy hlt
    have hlt' : dist y (denseSeq K n) < 2*rad m := hlt
    exact sub (Metric.mem_ball.mpr (by linarith [dist_triangle_right y x (denseSeq K n)])) hy
  exact Set.mem_iInter.mp hx ⟨_,g⟩ d

lemma of_cut {x : F.UPLink} {T : ∀ i, Label (x.src i).End K} {L : Label x.tgt.End K}
    (h : ∀ j, x.cut (fun i => (T i).cut (inner j)) ≤ L.cut (outer j)) :
    x.Lim T L := by
  refine .of_cut_closed (.of_forall fun _ => rfl) rfl (fun A hc => ?_)
  refine le_trans ?_ (L.cut_mono hc.measurableSet (detect hc))
  apply L.le_cut_iInter (fun _ => Metric.isOpen_ball.measurableSet.compl)
  · exact (x.cut_self (.of_forall fun i => (T i).cut_le_full A)).le_full
  intro j
  exact (x.cut_mono (.of_forall fun i =>
    (T i).cut_mono Metric.isOpen_ball.measurableSet.compl j.property)).trans (h j.val)


/-! ## Candidates -/

structure Candidate (K : Type) [MeasurableSpace K] (X : C.Ob) where
  S : C.Ob
  A : C.Ob
  H : C.Ob
  s : S.rk = 1
  a : A.rk = 1
  h : H.rk = 1
  T : Label (X*S*A*(X*S*A)*H).End K
  t : Test T

instance (X : C.Ob) : Nonempty (Candidate K X) :=
  ⟨1,1,1,Ob.rk_one,Ob.rk_one,Ob.rk_one,Label.const _ 1, by
    constructor <;> simp [TestCol]⟩

def Good {X : C.Ob} (c : Candidate K X) (R : Idx → C.Cut) (n : ℕ) : Prop :=
  ∀ j : Idx, j.1 ≤ n → j.2 ≤ n →
    gap (c.T.cut (inner j))
      ((Slot.ampTest (X*c.S) c.A c.H).cut ((Slot.amp X c.S).cut (R j)))
      ≤ rad n * (X*X).rk

lemma rk_one (x : F.UPLink) (h : ∀ i, (x.src i).rk = 1) : x.tgt.rk = 1 :=
  tendsto_nhds_unique x.rk (by simp_rw [h]; exact tendsto_const_nhds)

def near (k : I → K) (j : Idx) (ε : ℝ) : Set I :=
  {i | ∃ y ∈ inner j, dist (k i) y ≤ ε}


lemma eventual [LiftTask.{u}] [ReadTask] [VenueTask]
    (char : ℚ →+* (1 : C.Ob).End) (epi : EpiLift C) (ac : ExactComm C)
    (bi : Bi K) (x : F.UPLink) (hx : 0 < x.tgt.rk)
    (L : Label (x.tgt * x.tgt).End K) (hL : L.IsCocycle)
    (R : ι → Idx → C.Cut)
    (hR : ∀ j, (x*x).Cut (fun i => R i j) (L.cut (outer j))) (n : ℕ) :
    ∀ᶠ i in (U : Filter ι), ∃ c : Candidate K (x.src i), Good c (R i) n := by
  let ε := rad n / 2
  have e : 0 < ε := half_pos (pos n)
  have lt : ε < 1 := by
    have : rad n ≤ 1 := div_le_self zero_le_one (by simp)
    dsimp [ε]; linarith
  obtain ⟨δ,d,read⟩ := ReadTask.read C char ac K bi ε e lt
  obtain ⟨I,_,_,_,_,q,k,m,b⟩ := mesh (K := K) (lt_min e (show 0 < δ/3 by positivity))
  obtain ⟨α,a,read⟩ := read I
  obtain ⟨s,hs,P,t⟩ := LiftTask.lift C U D F char epi x (L.map q)
  rw [Slot.lab_map _ _ m] at t
  have ps : 0 < s.tgt.rk := by rw [rk_one s hs]; exact one_pos
  have px : 0 < (x*s).tgt.rk := by
    change 0 < (x.tgt * s.tgt).rk
    rw [Ob.rk_mul]; exact mul_pos hx ps

  have hf := flat (k := k) bi (show 3*(δ/3) ≤ δ by linarith) a
    (fun j => q ⁻¹' {j}) (fun _ => m .of_discrete)
    (fun j z hz => by rw [← show q z = j from hz]; exact (le_min_iff.mp (b z)).2)
    (x*s) px _ (amp_cocycle hx ps hL)
    (fun i j => (P i).event {j})
    (fun j => by rw [← Label.event_map _ m .of_discrete]; exact t {j})
  have hg (j : Idx) (hj : j.2 ≤ n) : ∀ᶠ i in (U : Filter ι),
      gap ((P i).cut (near k j ε)) ((Slot.amp (x.src i) (s.src i)).cut (R i j))
        < ε * ((x*x).src i).rk := by
    have ht := (t (near k j ε)).im
    have gt := ht.gap ((Placed.amp x s).cut (hR j))
    apply gt.eventually_lt ((x*x).rk.const_mul ε)
    apply lt_of_eq_of_lt (gap_eq_zero.mpr _) (mul_pos e (by
      change 0 < (x.tgt*x.tgt).rk
      rw [Ob.rk_mul]; exact mul_pos hx hx))
    rw [Label.im_proj, Label.cut_map _ m .of_discrete, ← Slot.cut_lab]
    apply Label.cut_mono _ Metric.isOpen_ball.measurableSet.compl
    rintro z ⟨y,hy,h⟩
    apply margin hy
    have jle : rad n ≤ rad j.2 :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact (dist_triangle z (k (q z)) y).trans ((add_le_add (le_min_iff.mp (b z)).1 h).trans
      (by simpa [ε] using jle))

  have he := eventually_all.mpr (fun j : Fin (n+1) => eventually_all.mpr
    fun l : Fin (n+1) => hg (j,l) (Nat.le_of_lt_succ l.isLt))
  filter_upwards [hf, he, (x*s).rk.eventually_const_lt px] with i flat close p
  let X := x.src i * s.src i
  obtain ⟨A,H,T,hA,hH,test,err⟩ := read X (P i) k p flat
  refine ⟨⟨s.src i,A,H,hs i,hA,hH,T,test⟩, ?_⟩
  have rx : (X*X).rk = ((x*x).src i).rk := by simp [X, Ob.rk_mul, hs]
  have pos : 0 < (X*X).rk := by rw [Ob.rk_mul]; exact mul_pos p p
  have ry : (X*A*(X*A)*H).rk = (X*X).rk := by simp [Ob.rk_mul,hA,hH]
  intro j j₁ j₂
  let σ := Slot.ampTest X A H
  let Y := (Slot.amp (x.src i) (s.src i)).cut (R i j)
  let Z := (P i).cut (near k j ε)
  have d' : gap (σ.cut Z) (σ.cut Y) ≤ ε * ((x*x).src i).rk := by
    rwₒ [σ.gap_cut, ry, div_self pos.ne', mul_one]
    exact (close ⟨_,Nat.lt_succ_of_le j₁⟩ ⟨_,Nat.lt_succ_of_le j₂⟩).le
  have u := err (inner j) Metric.isOpen_ball.measurableSet.compl
  rw [ry,rx] at u
  exact (gap_triangle _ (σ.cut Z) (σ.cut Y)).trans ((add_le_add u d').trans
    (by rw [← add_mul, add_halves]; exact le_rfl))


end Install

universe u
open Install in
public theorem installTask [UPTheory] [LiftTask.{u}] [ReadTask] [VenueTask] :
    InstallTask.{u} where
  install := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ _ char epi ac
      K _ _ _ _ _ _ bi x hx L hL
    choose R hR using fun j => (x*x).cut_surj (L.cut_le_full (outer j))
    obtain ⟨d,hd,he⟩ := FreeUl.diagonal (eventual char epi ac bi x hx L hL (fun i j => R j i) hR)
    let c := fun i => Classical.epsilon (fun c : Candidate K (x.src i) =>
      Good c (fun j => R j i) (d i))
    have ok := he.mono (fun i h => show Good (c i) _ _ from Classical.epsilon_spec h)
    let s := F.upLink (X := fun i => (c i).S) ⟨1, .of_forall fun i => (c i).s.le⟩
    let a := F.upLink (X := fun i => (c i).A) ⟨1, .of_forall fun i => (c i).a.le⟩
    let h := F.upLink (X := fun i => (c i).H) ⟨1, .of_forall fun i => (c i).h.le⟩
    refine ⟨s,a,h,by rw [rk_one s (fun i => (c i).s)]; exact one_pos,
      by rw [rk_one a (fun i => (c i).a)]; exact one_pos,
      by rw [rk_one h (fun i => (c i).h)]; exact one_pos,
      fun i => (c i).T, fun i => (c i).t, of_cut ?_⟩

    intro j
    let y := x*s*a*(x*s*a)*h
    have ht := y.cut_self (.of_forall fun i => (c i).T.cut_le_full (inner j))
    have hr := (Placed.ampTest (x*s) a h).cut ((Placed.amp x s).cut (hR j))
    have bound := le_of_tendsto_of_tendsto (ht.gap hr) ((lim_rad.comp hd).mul (x*x).rk) (by
      filter_upwards [ok, hd.eventually (eventually_ge_atTop j.1),
        hd.eventually (eventually_ge_atTop j.2)] with i g p q using g j p q)
    rw [zero_mul] at bound
    erw [Slot.cut_lab, Slot.cut_lab]
    exact gap_eq_zero.mp (le_antisymm bound (gap_nonneg _ _))

end OAI.NumberTheory.BSD.RADCOM.Split
