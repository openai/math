module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.TieDetection
public import OAI.Geometry.PlaneColoring.Cover.WheelsAndPods
public import OAI.Geometry.PlaneColoring.ShortArc.Antipodes

/-!
# Recurrence of wheels and doubles

Two distant N-neighbors detect a double. An odd closed walk of N-ties whose vertices
have diameter at most one detects a wheel. The diameter bound forces consecutive
ties to use the same knot. Paired pods can only give walks of even length.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker

def Two (H : Cover) (x : ℂ) : Prop :=
  ∃ y z, Tie H x y ∧ Tie H x z ∧ 1 < dist y z

def OddWalk (H : Cover) (x : ℂ) : Prop :=
  ∃ f : ℕ → ℂ, (∀ i, Tie H (f i) (f (i+1))) ∧
    (∀ i j, dist (f i) (f j) ≤ 1) ∧ f 0 = x ∧ ∃ m : ℕ, f (2*m+1) = x

private def mark : Bool → Cover → ℂ → Prop
  | false => Two
  | true => OddWalk

private lemma shift_mark (b H x z) : mark b (H.shift z) x → mark b H (x+z) := by
  cases b
  · rintro ⟨y,t,h,k,d⟩
    exact ⟨_,_,(shift_tie ..).mp h,(shift_tie ..).mp k, by rwa [dist_add_right]⟩
  · rintro ⟨f,h,d,a,m,c⟩
    exact ⟨fun i => f i + z, fun i => (shift_tie ..).mp (h i),
      fun i j => by rw [dist_add_right]; exact d i j,
      congrArg (· + z) a, m, congrArg (· + z) c⟩

private lemma seen_mark (b : Bool) : Seen fun t : Cover × ℂ => mark b t.1 t.2 := by
  cases b
  · apply Seen.proj
    apply Seen.proj
    refine .and (seen_tie ?_ ?_ ?_) (.and (seen_tie ?_ ?_ ?_) (.borel ?_))
    all_goals fun_prop
  · have e (n : ℕ) : Measurable fun t : (Cover × ℂ) × (ℕ → ℂ) => t.2 n :=
      (measurable_pi_apply _).comp measurable_snd
    apply Seen.proj
    refine .and (.all fun i => seen_tie measurable_fst.fst (e i) (e _)) (.borel ?_)
    refine .and ?_ (.and ((e 0).eq measurable_fst.snd) ?_)
    · apply Measurable.forall
      intro i
      apply Measurable.forall
      intro j
      exact measurableSet_setOfPred.mp (measurableSet_le ((e i).dist (e j)) measurable_const)
    · apply Measurable.exists
      exact fun _ => (e _).eq measurable_fst.snd

variable {H : Cover} [H.Knots]

private lemma tips_metric {k l : H.Knot} (e : k.x = l.x) (a b) :
    dist (k.tip a) (l.tip b) ≤ 1 ↔ k = l := by
  constructor
  · contrapose!
    intro ne
    apply k.arc.antipode_far (k.arc.tip_mem k.x a)
    rw [← l.arc_eq_antipode e.symm ne.symm, e]
    exact l.arc.tip_mem _ _
  · rintro rfl
    exact (k.arc.dist_lt (k.arc.tip_mem _ _) (k.arc.tip_mem _ _)).le

private lemma detect_two (x) : Two H x ↔ H.Double x := by
  simp_rw [Two, tie_iff]
  constructor
  · rintro ⟨y,z,h,j,d⟩
    obtain ⟨k,a,rfl,rfl⟩ := h.exists_tip
    obtain ⟨l,b,e,rfl⟩ := j.exists_tip
    exact ⟨k,l,rfl,e,mt (tips_metric e.symm a b).mpr d.not_ge⟩
  · rintro ⟨k,l,rfl,e,ne⟩
    exact ⟨_,_,k.ntie_tip false,e ▸ l.ntie_tip false,
      lt_of_not_ge <| mt (tips_metric e.symm false false).mp ne⟩

private lemma lift {f : ℕ → ℂ} (h : ∀ i, H.NTie (f i) (f (i+1)))
    (d : ∀ i j, dist (f i) (f j) ≤ 1) :
    ∃ k : ℕ → H.Knot, (∀ i, (k i).x = f i) ∧ (∀ i, (k i).Adj (k (i+1))) ∧
      ∀ i j, f i = f j → k i = k j := by
  choose k a pos tip using fun i => (h i).exists_tip
  refine ⟨k,pos,fun i => ?_,fun i j e => ?_⟩
  · obtain ⟨l,b,lp,t⟩ := (h i).symm.exists_tip
    have eq : l = k (i+1) := by
      refine (tips_metric (lp.trans (pos _).symm) b (a (i+1))).mp ?_
      rw [t,tip]
      apply d
    subst l
    exact ⟨⟨a i,lp.trans (tip i).symm⟩,⟨b,(pos i).trans t.symm⟩⟩
  · refine (tips_metric ((pos i).trans (e.trans (pos j).symm)) (a i) (a j)).mp ?_
    rw [tip,tip]
    apply d

omit [H.Knots] in
private lemma odd (S : Cell H) {k : ℕ → H.Knot} (h : ∀ i, (k i).Adj (k (i+1)))
    (v : k 0 ∈ S.verts) (m) : k (2*m+1) ∈ S.sides := by
  rw [← S.incident (h _)]
  induction m with
  | zero => exact v
  | succ m ih =>
    rw [Nat.mul_succ, S.incident (h (2*m+1)).symm, ← S.incident (h (2*m))]
    exact ih

variable [H.Shapes]

omit [H.Knots] in
private lemma vert_K (S : Cell H) {k : H.Knot} (hk : k ∈ S.verts) : k.x ∈ S.K :=
  S.closed.frontier_subset (Shapes.vertex_front S hk)

private lemma of_odd {x} (h : OddWalk H x) : ∃ W : Wheel H, x ∈ W.K := by
  simp_rw [OddWalk, tie_iff] at h
  obtain ⟨f,h,d,rfl,m,e⟩ := h
  obtain ⟨k,pos,adj,inj⟩ := lift h d
  obtain ⟨S,v,-⟩ := Shapes.vertex (k 0)
  cases S with
  | wheel W => exact ⟨W,(pos 0) ▸ vert_K _ v⟩
  | pod P =>
    have := odd P.toCell adj v m
    rw [inj _ _ e, ← P.partner_verts] at this
    exact (disjoint_left.mp P.disjoint_partner v this).elim

private lemma detects_wheel (W : Wheel H) : OddWalk H (W.vert 0).x := by
  obtain ⟨m,hm⟩ := W.n_odd
  have v (i) := vert_K _ (W.vert_mem i)
  refine ⟨fun i => (W.vert i).x, fun i => ?_,
    fun _ _ => Shapes.diameter _ (v _) (v _), by simp, m, ?_⟩
  · simpa only [tie_iff, Nat.cast_add, Nat.cast_one] using (W.adj i).ntie
  · change (W.vert _).x = _
    rw [← hm]
    exact congrArg _ (W.vert_eq.mpr (by simp [Int.ModEq]))

theorem recurrent (law : Cover.HasLaw) :
    ∃ H : Cover, H.Good ∧ (H.Knots → H.Shapes → H.Recurrent) := by
  obtain ⟨H,g,f⟩ := far law mark seen_mark shift_mark
  refine ⟨H,g,fun _ _ => ⟨?_,?_⟩⟩
  · intro W _ R
    obtain ⟨x,m,r⟩ := f true _ (detects_wheel W) (R + 1)
    obtain ⟨V,hx⟩ := of_odd m
    refine ⟨V,fun y hy => ?_⟩
    rw [← dist_zero_right] at r ⊢
    linarith [Shapes.diameter _ hx hy, dist_triangle x y 0]
  · intro x h R
    obtain ⟨y,m,r⟩ := f false x ((detect_two x).mpr h) R
    exact ⟨y,(detect_two y).mp m,r⟩

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.Marker
