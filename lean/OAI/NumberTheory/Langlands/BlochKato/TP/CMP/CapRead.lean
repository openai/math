module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bight
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft.Freight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pane

/-!
# A tail is a cap

"Cycles in degree zero of the completion of the port slot at a place."
This is the inverse limit of the finite band readings, with naturality
for slot maps giving continuous maps of caps. Root can change.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP
open Studio
open scoped DC

variable {R : Type} [Ring R]
variable {C C' : Curve R} {f : C.Fil} {f' : C'.Fil}

private lemma scale_ge {g : ℝ} (p : 0 < g) (a t : ℝ) :
    a ≤ t + max ((a-t)/g) 0 * g :=
  (sub_le_iff_le_add').mp ((div_le_iff₀ p).mp (le_max_left ..))

lemma Curve.Fil.Complete.tail_lim (h : f.Complete) {v t gain} (pos : 0 < gain)
    (y : ∀ u : ℝ, 0 ≤ u → f.tail v t)
    (hy : ∀ {u u'} (n : 0 ≤ u) (l : u ≤ u'), (y u' (n.trans l) - y u n).val ∈ f.tail v (t + u * gain)) :
    ∃ z, ∀ u (n : 0 ≤ u), (z - y u n).val ∈ f.tail v (t + u * gain) := by
  let w a := y (max ((a-t)/gain) 0) (le_max_right ..)
  have e {u} (n : 0 ≤ u) : w (t + u * gain) = y u n := by simp [w,n,pos.ne']
  obtain ⟨z,hz⟩ := h.complete v (fun a => (w a).val) (fun a b l =>
    f.anti _ (scale_ge pos a t)
      (hy (le_max_right ..) (max_le_max (div_le_div_of_nonneg_right (sub_le_sub_right l _) pos.le) le_rfl)))
  have m : z ∈ f.tail v t := by simpa using Submodule.add_mem _ (hz t) (w t).prop
  exact ⟨⟨z,m⟩, fun u n => by rw [← e n]; exact hz _⟩

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

namespace Port

variable {F F' : Fabric R (Paint K)} {Z Z' : DC R} {k k' : Set (Paint K)}
  {s s' : Finset ℕ} {i i' : ℕ}
  {σ : C.A →ₗ[R] Z} {σ' : C'.A →ₗ[R] Z'}
  (r : Port F k Z s i) (r' : Port F' k' Z' s' i')
  (v : VPlace) (a : Paint K) (t : ℝ) (e : ℝ →+o Paint K) (gain : ℝ)

/-- The twist a, tail depth t and window scale e are addressing
the same root slot. -/
structure Lined (i : ℕ) (v : VPlace) (a : Paint K) (t : ℝ) (e : ℝ →+o Paint K) (gain : ℝ) : Prop where
  pos : 0 < gain
  scale : ∀ u, e u = drip K i (Finsupp.single v (u*gain))
  exact : ∃ d, a = -drip K i d ∧ t = d v

def IsKnot (f : C.Fil) (σ : C.A →ₗ[R] Z)
    (h : f.tail v t →ₗ[R] (F.cap [e] k a).cycles 0) :=
  ∀ (y : f.tail v t) (x) (u) (n : 0 ≤ u),
    r.raft.Matches f σ v (t + u * gain) ((r.emb a).f x) y ↔
    (F.capEval [e] k a u n).f ((F.slotCap [e] k a).f x) =
    (F.capEval [e] k a u n).f (h y)

def knot (r : Port F k Z s i) (f : C.Fil) (σ : C.A →ₗ[R] Z)
    (v : VPlace) (a : Paint K) (t : ℝ) (e : ℝ →+o Paint K) (gain : ℝ) :
    f.tail v t →ₗ[R] (F.cap [e] k a).cycles 0 :=
  if h : ∃ k, r.IsKnot v a t e gain f σ k then h.choose else 0

variable {r r' v a t e gain}
variable (g : r.raft.On f σ) (l : Lined i v a t e gain)
include g

private lemma cap_tag (d : Holes)
    (pos : 0 < gain) (ee : ∀ u, e u = drip K i (Finsupp.single v (u * gain))) (u) (n : 0 ≤ u) :
    r.raft.Tag d v (d v + u * gain) ((F.capEval [e] k _ u n).comp (F.slotCap [e] k _)) := by
  let tw := -drip K i d
  have : (F.capEval [e] k tw u n).comp (F.slotCap [e] k _) =
      F.res (Local.subset_panes ..) tw := by ext; exact F.capEval_slot ..
  rw [this]
  change r.raft.Tag d v _ (F.cut k (e u) _)
  rw [ee u]
  exact tag g.toOK d v _ (mul_nonneg n pos.le)

include l

lemma cap_approx (y : f.tail v t) (u : ℝ) :
    ∃ x, r.raft.Matches f σ v u ((r.emb a).f x) y := by
  obtain ⟨-,-,d,rfl,rfl⟩ := l
  obtain ⟨x,-,m⟩ := g.approximate y u
  exact ⟨x,m⟩

lemma isKnot : r.IsKnot v a t e gain f σ (r.knot f σ v a t e gain) := by
  unfold knot
  split
  · exact Exists.choose_spec _
  rename_i h
  exfalso
  apply h

  obtain ⟨pos,ee,d,rfl,rfl⟩ := l
  let tw := -drip K i d
  let b u n := r.raft.bandRead f σ d v (d v + u * gain)
    ((F.capEval [e] k tw u n).comp (F.slotCap [e] k _))
  have nat (y : f.tail v (d v)) {w u} (n : 0 ≤ w) (le : w ≤ u) :
      (F.panesTo [e] k tw n le).map.f (b u (n.trans le) y) = b w n y := by
    obtain ⟨x,-,m⟩ := g.approximate y (d v + u * gain)
    unfold b
    rw [← (g.reads (cap_tag g d pos ee _ _) y x).mp m,
      ← (g.reads (cap_tag g d pos ee _ _) y x).mp (m.mono (by gcongr))]
    exact F.capEval_short [e] k tw n le ((F.slotCap [e] k tw).f x)
  let c y := F.capMk [e] k tw (fun u n => (b u n y).val) (nat y)
  have z y : c y ∈ (F.cap [e] k tw).cycles 0 :=
    (F.cap_cycles [e] k tw 0 _).mpr fun u n => by
      unfold c
      rw [F.capEval_mk]
      exact (b u n y).prop
  let g₀ : f.tail v (d v) →ₗ[R] F.cap [e] k tw :=
    { toFun := c
      map_add' := fun y z => by ext; simp [c]
      map_smul' := fun w y => by ext; simp [c] }
  refine ⟨g₀.codRestrict _ z, fun y x u n => ?_⟩
  change _ ↔ _ = (F.capEval [e] k tw u n).f (c y)
  unfold c
  rw [F.capEval_mk]
  exact g.reads (cap_tag g d pos ee u n) y x

lemma eval_knot_zero (y : f.tail v t) (u) (n : 0 ≤ u) :
    (F.capEval [e] k a u n).f (r.knot f σ v a t e gain y) = 0 ↔ y.val ∈ f.tail v (t + u * gain) := by
  have h := isKnot g l y 0 u n
  rw [map_zero,map_zero,map_zero] at h
  rw [eq_comm, ← h]
  exact ⟨fun m => (g.mem_line_iff m).mp (Submodule.zero_mem _),
    Raft.matches_logs (Submodule.zero_mem _)⟩

lemma eval_knot_eq (y z : f.tail v t) (u) (n : 0 ≤ u) :
    (F.capEval [e] k a u n).f (r.knot f σ v a t e gain y) =
      (F.capEval [e] k a u n).f (r.knot f σ v a t e gain z) ↔
      (y-z).val ∈ f.tail v (t + u * gain) := by
  rw [← eval_knot_zero g l _ u n]
  simp [sub_eq_zero]

lemma eval_knot_surj (u) (n : 0 ≤ u) (x : (F.slot (Local.panes [e] k u) a).cycles 0) :
    ∃ y, (F.capEval [e] k a u n).f (r.knot f σ v a t e gain y) = x := by
  rcases l.exact with ⟨d,rfl,rfl⟩
  have T := cap_tag g d l.pos l.scale u n
  obtain ⟨y,rfl⟩ := g.bandRead_surj T (le_add_of_nonneg_right (mul_nonneg n l.pos.le)) x
  obtain ⟨x,m⟩ := cap_approx g l y (d v + u * gain)
  exact ⟨y, ((isKnot g l y x u n).mp m).symm.trans ((g.reads T y x).mp m)⟩

theorem knot_bijective : Function.Bijective (r.knot f σ v a t e gain) := by
  constructor
  · intro y z eq
    refine sub_eq_zero.mp (Subtype.ext (g.sep _ _ fun w => ?_))
    refine f.anti _ (scale_ge l.pos w t) ?_
    apply (eval_knot_eq g l _ _ _ (le_max_right _ _)).mp
    rw [eq]
  intro x
  have ex (u) (n : 0 ≤ u) : ∃ y,
      (F.capEval [e] k a u n).f (r.knot f σ v a t e gain y) =
      (F.capEval [e] k a u n).f x :=
    eval_knot_surj g l u n ⟨_, (F.cap_cycles [e] k a 0 _).mp x.prop u n⟩
  choose y h using ex
  have hy {u u'} (n : 0 ≤ u) (le : u ≤ u') :
      (y u' (n.trans le) - y u n).val ∈ f.tail v (t + u * gain) := by
    rw [← eval_knot_eq g l _ _ u n, h u n,
      ← F.capEval_short [e] k a n le, h, F.capEval_short [e] k a n le]
  obtain ⟨z,hz⟩ := g.tail_lim l.pos y hy
  exact ⟨z,Subtype.ext (F.cap_ext [e] k a fun u n =>
    ((eval_knot_eq g l _ _ u n).mpr (hz u n)).trans (h u n))⟩

/-- Reading on a global section entering this slot. -/
theorem knot_global {y : f.tail v t} {c : C.A} {x}
    (hz : σ c = (r.emb a).f x) (hy : C.ev v c = y) :
    (F.slotCap [e] k a).f x = r.knot f σ v a t e gain y :=
  F.cap_ext [e] k a fun u n => (isKnot g l _ _ u n).mp (by rw [← hz,← hy]; exact Raft.matches_self _)

variable {gain' : ℝ} {a' : Paint K} {t' : ℝ} {e' : ℝ →+o Paint K}
  (g' : r'.raft.On f' σ') (l' : Lined i' v a' t' e' gain')
  {α : Z ⟶d Z'} {A : C.Hom C'}
  (sync : Raft.Sync f f' σ σ' α A) (bd : r.raft.Bound r'.raft α)
  {u : F.slot k a ⟶d F'.slot k' a'} (fits : r.Fits r' α u)
include g' l' sync bd fits

theorem knot_tail : f.tail v t ≤ (f'.tail v t').comap (A.loc v) := by
  rcases l.exact with ⟨d,rfl,rfl⟩
  rcases l'.exact with ⟨d',rfl,rfl⟩
  have o : r.raft.Over r'.raft α (d:=d) (d':=d') u := ⟨fits⟩
  exact sync.tail g g' (o.moves bd g.toOK v)

theorem knot_map (c : F.cap [e] k a ⟶d F'.cap [e'] k' a')
    (slot : ∀ x, c.f ((F.slotCap [e] k a).f x) = (F'.slotCap [e'] k' a').f (u.f x))
    (cont : ∀ w (n : 0 ≤ w), ∃ z, ∃ n' : 0 ≤ z,
      ∀ x, (F.capEval [e] k a z n').f x = 0 →
      (F'.capEval [e'] k' a' w n).f (c.f x) = 0)
    (y : f.tail v t) (y' : f'.tail v t') (eq : A.loc v y = y') :
    c.f (r.knot f σ v a t e gain y) = r'.knot f' σ' v a' t' e' gain' y' := by

  refine F'.cap_ext [e'] k' a' (fun w n => ?_)
  obtain ⟨z,n',h⟩ := cont w n
  obtain ⟨p,m⟩ := bd v (t' + w * gain')
  obtain ⟨x,H⟩ := cap_approx g l y (max p (t + z * gain))
  have E := (isKnot g l _ _ z n').mp (H.mono (le_max_right ..))
  have H' := sync.matched g g' m (H.mono (le_max_left ..))
  rw [fits,eq] at H'
  rw [← (isKnot g' l' _ _ w n).mp H',← slot,← sub_eq_zero, ← map_sub, ← map_sub]
  apply h
  rw [map_sub,E,sub_self]


omit g' l' sync bd fits

/-- Vanishing of a cap window restricted to a clopen set of pin points.
Here `q` is the natural restriction arrow (restriction to the pin `(w * gain) • p`). -/
theorem knot_bay (h : r.Tight) {U p} (c : Checkers v U p) (y : f.tail v t)
    (w) (n : 0 ≤ w)
    (q : F.To (Local.panes [e] k w) a (insert (tack K i ((w * gain) • p)) k) a) :
    q.map.f ((F.capEval [e] k a w n).f (r.knot f σ v a t e gain y)) = 0 ↔
    y.val ∈ r.bay f σ v U (t + w * gain) := by
  obtain ⟨x,m⟩ := cap_approx g l y (t + w * gain)
  rw [← (isKnot g l y x w n).mp m,F.capEval_slot,Fabric.res,Fabric.To.map_trans,bay_iff g m]
  rcases l.exact with ⟨d,rfl,rfl⟩
  exact h.cut_bight c d _ (mul_nonneg n l.pos.le) x

end Port
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
