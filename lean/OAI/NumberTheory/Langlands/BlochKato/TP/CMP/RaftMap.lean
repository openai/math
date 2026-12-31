module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Raft.PrefixRead

/-!
# Maps between rafts

Continuous maps on ambient colimits induce maps on Laurent expansions.
With enough depth control the diagrams reading bands and prefixes commute.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

variable {R : Type} [Ring R]
variable {C C' : Curve R}

namespace Curve

variable (F : C.Fil) (F' : C'.Fil)

def Awake (f : C.Hom C') := ∀ v t, ∃ u,
  F.tail v u ≤ (F'.tail v t).comap (f.loc v)

def Budget (h : C.A →ₗ[R] C'.A) (v : VPlace) (u t : ℝ) :=
  ∀ a, C.ev v a ∈ F.tail v u → C'.ev v (h a) ∈ F'.tail v t

variable {F F'}

lemma Awake.tail (g : F.Complete) {f : C.Hom C'} (a : Awake F F' f)
    {v u t} (b : Budget F F' f.glob v u t) :
    F.tail v u ≤ (F'.tail v t).comap (f.loc v) := by
  intro x k
  obtain ⟨w, l⟩ := a v t
  obtain ⟨y, h⟩ := g.dense v (max u w) x
  have m := Submodule.sub_mem _ k (F.anti _ (le_max_left ..) h)
  rw [sub_sub_cancel] at m
  rw [← sub_add_cancel x (C.ev v y)]
  exact Submodule.add_mem _ (l (F.anti _ (le_max_right ..) h))
    (by rw [Submodule.mem_comap, f.comm]; exact b y m)

lemma Awake.ext (g : F.Complete) (g' : F'.Complete) {f e : C.Hom C'}
    (a : Awake F F' f) (b : Awake F F' e) (he : f.glob = e.glob) : f = e := by
  have : f.loc = e.loc := by
    refine funext fun v => LinearMap.ext fun x => sub_eq_zero.mp (g'.sep v _ fun t => ?_)
    obtain ⟨w, l⟩ := a v t
    obtain ⟨z, m⟩ := b v t
    obtain ⟨y, h⟩ := g.dense v (max w z) x
    have i := Submodule.sub_mem _ (Submodule.mem_comap.mp (l (F.anti _ (le_max_left ..) h)))
      (Submodule.mem_comap.mp (m (F.anti _ (le_max_right ..) h)))
    rwa [map_sub, map_sub, f.comm, e.comm, he, sub_sub_sub_cancel_right] at i
  cases f; cases e; congr

private lemma extend_at (g : F.Complete) (g' : F'.Complete) (h : C.A →ₗ[R] C'.A)
    (v : VPlace) (u : ℝ → ℝ) (b : ∀ t, Budget F F' h v (u t) t) :
    ∃ f : C.L v →ₗ[R] C'.L v,
      (∀ t, F.tail v (u t) ≤ (F'.tail v t).comap f) ∧
      ∀ x, f (C.ev v x) = C'.ev v (h x) := by
  choose c l using g.dense v
  let k := C'.ev v ∘ₗ h
  let a (x : C.L v) (t : ℝ) := c (u t) x

  let P (x : C.L v) (y : C'.L v) :=
    ∀ t, ∃ z, x-C.ev v z ∈ F.tail v (u t) ∧ y-k z ∈ F'.tail v t
  have credit (t z z') (i : C.ev v z - C.ev v z' ∈ F.tail v (u t)) :
      k z - k z' ∈ F'.tail v t := by
    rw [← map_sub]; exact b t _ (by rwa [map_sub])
  have total x : ∃ y, P x y := by
    have aux (t r) (e : u t ≤ r) : k (c r x) - k (a x t) ∈ F'.tail v t :=
      credit _ _ _ <| by
        simpa using Submodule.sub_mem _ (l (u t) x) (F.anti _ e (l r x))
    have seq (t s : ℝ) (le : t ≤ s) : k (a x s) - k (a x t) ∈ F'.tail v t := by
      simpa using Submodule.sub_mem _ (aux t _ (le_max_left _ (u s)))
        (F'.anti _ le (aux s _ (le_max_right (u t) _)))
    obtain ⟨y, hy⟩ := g'.complete v _ seq
    exact ⟨y, fun t => ⟨a x t, l _ _, hy t⟩⟩
  have dep {x y} (p : P x y) (t) (i : x ∈ F.tail v (u t)) :
      y ∈ F'.tail v t := by
    obtain ⟨z, m, w⟩ := p t
    have : k z ∈ F'.tail v t := b t _ (by simpa using Submodule.sub_mem _ i m)
    simpa using Submodule.add_mem _ w this

  suffices ∃ f : C.L v →ₗ[R] C'.L v, ∀ x y, P x y ↔ f x = y by
    obtain ⟨f, e⟩ := this
    exact ⟨f, fun t _ hy => dep ((e _ _).mpr rfl) t hy, fun x =>
      (e _ (k x)).mp (fun _ => ⟨x, by simp, by simp⟩)⟩
  refine exists_linear_graph P total ?_ ?_ (fun p => g'.sep v _ fun t => dep p t (Submodule.zero_mem _))
  · intro _ _ _ _ p q t
    obtain ⟨x, h, i⟩ := p t; obtain ⟨y, k, l⟩ := q t
    exact ⟨x+y, by rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ h k,
      by rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ i l⟩
  · intro c _ _ p t
    obtain ⟨x, h, i⟩ := p t
    exact ⟨c • x, by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ h,
      by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ i⟩

lemma extend (g : F.Complete) (g' : F'.Complete) (h : C.A →ₗ[R] C'.A)
    (b : ∀ v t, ∃ u, Budget F F' h v u t) :
    ∃ f : C.Hom C', Awake F F' f ∧ f.glob = h := by
  choose u b using b
  choose l k e using fun v => extend_at g g' h v (u v) (b v)
  exact ⟨⟨h, l, e⟩, fun v t => ⟨_, k v t⟩, rfl⟩

lemma awake_id (F : C.Fil) : Awake F F (Hom.id C) :=
  fun _ t => ⟨t, fun _ h => h⟩

lemma Awake.comp {C'' : Curve R} {F'' : C''.Fil} {f : C.Hom C'} {g : C'.Hom C''}
    (b : Awake F' F'' g) (a : Awake F F' f) :
    Awake F F'' (g.comp f) := by
  intro v t
  obtain ⟨u, k⟩ := b v t
  obtain ⟨_, l⟩ := a v u
  exact ⟨_, fun _ h => k (l h)⟩

end Curve

namespace Raft
open scoped DC

variable {Z Z' : DC R} {U U' : Holes → DC R} {r : Raft Z U} {r' : Raft Z' U'}
variable {F : C.Fil} {F' : C'.Fil} {σ : C.A →ₗ[R] Z} {σ' : C'.A →ₗ[R] Z'}

def Moves (r : Raft Z U) (r' : Raft Z' U') (α : Z ⟶d Z') (v : VPlace) (t t' : ℝ) :=
  r.line v t ≤ (r'.line v t').comap α.f

def Bound (r : Raft Z U) (r' : Raft Z' U') (α : Z ⟶d Z') :=
  ∀ v t', ∃ t, r.Moves r' α v t t'

variable (F σ F' σ')

structure Sync (α : Z ⟶d Z') (f : C.Hom C') : Prop where
  awake : Curve.Awake F F' f
  stamp (a : C.A) : α.f (σ a) = σ' (f.glob a)

variable {F σ F' σ'} {α : Z ⟶d Z'} {f : C.Hom C'}

lemma Sync.ext (g : r.On F σ) (g' : r'.On F' σ') (s : Sync F F' σ σ' α f)
    {f'} (s' : Sync F F' σ σ' α f') : f = f' :=
  Curve.Awake.ext g.toComplete g'.toComplete s.awake s'.awake
    (LinearMap.ext fun _ => g'.mono ((s.stamp _).symm.trans (s'.stamp _)))

lemma Bound.realize (g : r.On F σ) (g' : r'.On F' σ') (b : r.Bound r' α) :
    ∃ f, Sync F F' σ σ' α f := by
  let P (a : C.A) (x : C'.A) := σ' x = α.f (σ a)
  have total a : ∃ x, P a x := by
    change _ ∈ LinearMap.range σ'
    rw [g'.range]
    exact ⟨α.homog (g.cycle a).1, α.cycle (g.cycle a).2⟩
  obtain ⟨h, k⟩ := exists_linear_graph (R:=R) P total
    (by unfold P; intros; simp_all)
    (by unfold P; intros; simp_all)
    (by unfold P; intro y e; exact g'.mono (by simp [e]))
  have comm x := (k x _).mpr rfl
  unfold P at comm

  have budget (v t') : ∃ t, Curve.Budget F F' h v t t' := by
    obtain ⟨t, m⟩ := b v t'
    exact ⟨t, fun a e => g'.tail_iff.mpr (by rw [comm]; exact m (g.tail_iff.mp e))⟩
  obtain ⟨f, a, e⟩ := Curve.extend g.toComplete g'.toComplete h budget
  exact ⟨f, a, fun x => by rw [e, comm]⟩

namespace Sync

variable (g : r.On F σ) (g' : r'.On F' σ') (s : Sync F F' σ σ' α f)
include g g' s

lemma tail {v t t'} (m : r.Moves r' α v t t') :
    F.tail v t ≤ (F'.tail v t').comap (f.loc v) :=
  s.awake.tail g.toComplete (fun a h =>
    g'.tail_iff.mpr (by rw [← s.stamp]; exact m (g.tail_iff.mp h)))

lemma matched {v t t' x y} (m : r.Moves r' α v t t') (p : r.Matches F σ v t x y) :
    r'.Matches F' σ' v t' (α.f x) (f.loc v y) := by
  obtain ⟨a, h, k⟩ := p
  exact ⟨f.glob a, by rw [← s.stamp, ← map_sub]; exact m h,
    by rw [← f.comm, ← map_sub]; exact s.tail g g' m k⟩

end Sync

structure Over (r : Raft Z U) (r' : Raft Z' U') (α : Z ⟶d Z') {d d'}
    (u : U d ⟶d U' d') : Prop where
  comm (x) : α.f ((r.inc d).f x) = (r'.inc d').f (u.f x)

variable {d d' : Holes}

lemma exists_over (g' : r'.OK) (m : ∀ v, r.Moves r' α v (d v) (d' v)) :
    ∃ u : U d ⟶d U' d', r.Over r' α u := by
  let P (x : U d) (y : U' d') := (r'.inc d').f y = α.f ((r.inc d).f x)
  obtain ⟨f, k⟩ := exists_linear_graph (R:=R) P
    (fun x => show α.f ((r.inc d).f x) ∈ r'.box d' from
      g'.all_box fun v => m v (r.box_line (show _ ∈ r.box d from ⟨x, rfl⟩) v))
    (by unfold P; intro _ _ _ _ h k; simp [h, k])
    (by unfold P; intro _ _ _ h; simp [h])
    (by unfold P; intro y h; exact g'.inj d' (by simp [h]))
  have e x := (k x _).mpr rfl
  unfold P at e
  exact ⟨⟨f, fun x => g'.inj d' (by rw [← DC.Hom.d_f, e, e]; simp),
    fun i x => g'.inj d' (by rw [← DC.Hom.p_f, e, e]; simp)⟩, ⟨fun x => (e x).symm⟩⟩

namespace Sync
variable (g : r.On F σ) (g' : r'.On F' σ') (s : Sync F F' σ σ' α f)
  {u : U d ⟶d U' d'} {S : Finset VPlace}
include g g' s

lemma cycle (l : r.Over r' α u) (x : (U d).cycles 0) :
    f.glob (g.cycleRead d x) = g'.cycleRead d' (u.cycles 0 x) := by
  apply g'.mono
  rw [← s.stamp, g.cycleRead_spec, g'.cycleRead_spec, l.comm]; rfl

lemma band {Q Q' : DC R} {q : U d ⟶d Q} {q' : U' d' ⟶d Q'} {v t t'}
    (l : r.Over r' α u) (m : r.Moves r' α v t t')
    (T : r.Tag d v t q) (T' : r'.Tag d' v t' q')
    (h : Q ⟶d Q') (hh : ∀ x, h.f (q.f x) = q'.f (u.f x))
    (y : F.tail v (d v)) (y' : F'.tail v (d' v)) (e : f.loc v y = y') :
    h.cycles 0 (r.bandRead F σ d v t q y) = r'.bandRead F' σ' d' v t' q' y' := by
  obtain ⟨x, _, k⟩ := g.approximate y t
  have k' := s.matched g g' m k
  rw [l.comm, e] at k'
  apply Subtype.ext
  change h.f (r.bandRead F σ d v t q y).val = _
  rw [← (g.reads T y x).mp k, hh]
  exact (g'.reads T' y' _).mp k'

lemma onPrefix (l : r.Over r' α u) (m : ∀ v, r.Moves r' α v (d v) (d' v))
    (hd : Here S d) (hd' : Here S d')
    (ok : F.mer S ≤ (F'.mer S).comap f.glob) (p : F.P S) :
    u.H 1 (r.readPrefix F σ S d p) =
      r'.readPrefix F' σ' S d' (f.onP S ok p) := by
  obtain ⟨x, y, k, rfl, z, e, h, w⟩ := g.prefix_cases hd p
  rw [w, u.H_cls _ h, f.onP_mk]
  exact (g'.prefix_spec hd' (α.f x) _
    ⟨fun v => s.matched g g' (m v) (k.match_at v), fun v ne => m v (k.off v ne)⟩
    (u.f z) (by rw [← l.comm, e, DC.Hom.d_f])).symm

end Sync
end Raft
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
