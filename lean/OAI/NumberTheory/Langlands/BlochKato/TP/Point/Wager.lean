module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Substitution agreement cost convergence on modules at a Point
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open Filter Topology Function

variable (E : Point)
variable {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
variable {ι : Type*} {l : Filter ι}

def wager (x : X) : ENNReal :=
  E.cost {m | m • x = 0}

theorem wager_zero : E.wager (0:X) = 0 := by
  simp [wager,E.valid.univ]

theorem wager_neg (x : X) : E.wager (-x) = E.wager x := by
  simp [wager]

theorem wager_add (x y : X) : E.wager (x+y) ≤ E.wager x + E.wager y := by
  unfold wager
  let S := {m : E.M | m • x = 0}
  let T := {m : E.M | m • y = 0}
  apply le_trans (b:=E.cost (S ∩ T))
  · apply E.valid.anti
    rintro m ⟨hx,hy⟩
    show m • (x + y) = 0
    rw [smul_add,show m • x = 0 from hx,zero_add]
    exact hy
  · exact (E.valid.trans S T).trans (add_le_add le_rfl
      (iSup_le fun p => iSup_le fun _ => E.valid.residual p T))

theorem wager_smul (m : E.M) (x : X) : E.wager (m • x) ≤ E.wager x := by
  unfold wager
  simpa only [Set.mem_ofPred_eq,mul_smul] using E.valid.residual m {t | t • x = 0}

theorem wager_map (f : X →ₗ[E.R] Y) (x) : E.wager (f x) ≤ E.wager x := by
  apply E.valid.anti
  intro m (hx : m • x = 0)
  change m • f x = 0
  rw [← E.equivar_linearMap f, hx,map_zero]

theorem wager_inj (f : X →ₗ[E.R] Y) (hf : Injective f) (x) :
    E.wager (f x) = E.wager x := by
  apply le_antisymm (E.wager_map f x)
  apply E.valid.anti
  intro m (hx : m • f x = 0)
  change m • x = 0
  apply hf
  rw [E.equivar_linearMap f,hx,map_zero]

def Firm (X : Type) [AddCommGroup X] [Module E.R X] : Prop :=
  ∀ x : X, E.wager x = 0 → x = 0

/-- Convergence for the (extended, pseudo) agreement metric. -/
def Rides (l : Filter ι) (u : ι → X) (x : X) : Prop :=
  Tendsto (fun i => E.wager (u i - x)) l (𝓝 0)

theorem rides_const (x : X) : E.Rides l (fun _ => x) x := by
  simp [Rides,wager_zero,tendsto_const_nhds]

variable {E}

theorem Stone.firm (s : E.Stone X) : E.Firm X :=
  fun x h => E.valid.reflect (B:={0}) (x:=x) s (compact_singleton (E:=E) (x:=(0:X)) (fun m => smul_zero m)) h

namespace Rides
variable {x y : X} {u v : ι → X}

theorem tendsto (h : E.Rides l u x) :
    Tendsto (fun i => E.wager (u i - x)) l (𝓝 0) := h

theorem of_le {f : ι → ENNReal} (h : Tendsto f l (𝓝 0))
    (le : ∀ i, E.wager (u i - x) ≤ f i) : E.Rides l u x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) le

theorem congr (h : E.Rides l u x) (e : u =ᶠ[l] v) : E.Rides l v x :=
  h.tendsto.congr' (by filter_upwards [e] with i hi; rw [hi])

theorem add (h : E.Rides l u x) (k : E.Rides l v y) :
    E.Rides l (fun i => u i + v i) (x+y) := by
  have e := h.tendsto.add k.tendsto
  rw [add_zero] at e
  apply of_le e
  intro i
  rw [add_sub_add_comm]
  exact E.wager_add _ _

theorem neg (h : E.Rides l u x) : E.Rides l (fun i => -u i) (-x) := by
  apply of_le h.tendsto
  intro i
  rw [← neg_sub',wager_neg]

theorem sub (h : E.Rides l u x) (k : E.Rides l v y) :
    E.Rides l (fun i => u i - v i) (x-y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem map (h : E.Rides l u x) (f : X →ₗ[E.R] Y) :
    E.Rides l (fun i => f (u i)) (f x) := by
  apply of_le h.tendsto
  intro i
  rw [← map_sub]
  exact E.wager_map f _

theorem smul (h : E.Rides l u x) (m : E.M) : E.Rides l (fun i => m • u i) (m • x) := by
  apply of_le h.tendsto
  intro i
  rw [← smul_sub]
  exact E.wager_smul m _

theorem sum {α : Type*} {f : α → ι → X} {g : α → X} (s : Finset α)
    (h : ∀ a, E.Rides l (f a) (g a)) :
    E.Rides l (fun i => ∑ a ∈ s, f a i) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using E.rides_const (l:=l) (0:X)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem pi {α : Type} [Finite α]
    {Z : α → Type} [∀ a, AddCommGroup (Z a)] [∀ a, Module E.R (Z a)]
    {f : ι → ∀ a, Z a} {g : ∀ a, Z a}
    (h : ∀ a, E.Rides l (fun i => f i a) (g a)) :
    E.Rides l f g := by
  classical
  have := Fintype.ofFinite α
  simpa only [LinearMap.single_apply,Finset.univ_sum_single] using
    sum Finset.univ (fun a => (h a).map (LinearMap.single E.R Z a))

end Rides

theorem Firm.unique [l.NeBot] (s : E.Firm X) {x y : X} {u : ι → X}
    (h : E.Rides l u x) (k : E.Rides l u y) : x = y := by
  have t := (k.sub h).tendsto
  simp only [sub_self, zero_sub,neg_sub] at t
  exact sub_eq_zero.mp (s _ (tendsto_nhds_unique tendsto_const_nhds t))

theorem Firm.align [l.NeBot] (s : E.Firm X) {x y : X} {u v : ι → X}
    (h : E.Rides l u x) (k : E.Rides l v y) (e : ∀ i, u i = v i) : x = y :=
  s.unique h (funext e ▸ k)

theorem linear_limit [l.NeBot] (s : E.Firm Y) (f : ι → X →ₗ[E.R] Y)
    (h : ∀ x, ∃ y, E.Rides l (fun i => f i x) y) :
    ∃ g : X →ₗ[E.R] Y, ∀ x, E.Rides l (fun i => f i x) (g x) := by
  choose g hg using h
  let g' : X →+ Y :=
    { toFun := g
      map_zero' := s.align (hg _) (E.rides_const _) (fun i => map_zero (f i))
      map_add' := fun x y => s.align (hg _) ((hg x).add (hg y)) (fun i => map_add (f i) x y) }
  have e : E.Equivar g' := fun m x =>
    s.align (hg _) ((hg x).smul m) (fun i => E.equivar_linearMap (f i) m x)
  exact ⟨e.linear,hg⟩

/-- A hull cluster, in terms of agreement balls, of a sequence on a Stone module.
This version gives the exact radius, and in particular metric completeness. -/
theorem Stone.cluster (s : E.Stone X) (u : ℕ → X) :
    ∃ x, ∀ (n : ℕ) (r : ENNReal), (∀ i ≥ n, E.wager (u n - u i) ≤ r) →
      E.wager (u n - x) ≤ r := by
  have t : E.Stone (ℕ → X) := Stone.pi (fun _ => s)
  let p (i) := (u,u i)
  let A (n : ℕ) := E.hull (⋃ i : Set.Ici n, MulAction.orbit E.M (p i))
  have comp n : E.Compact (A n) := (t.prod s).compact_hull _
  have anti : Antitone A := by
    intro n m h
    apply (comp n).hull_min
    refine Set.iUnion_subset fun i => ?_
    intro z hz
    apply E.subset_hull
    exact Set.mem_iUnion.mpr ⟨⟨i,h.trans i.prop⟩,hz⟩
  have : u ∈ Prod.fst '' ⋂ n, A n := by
    rw [(t.prod s).image_iInter t equivar_fst anti.directed_ge comp]
    refine Set.mem_iInter.mpr fun n => ⟨p n,E.subset_hull _ ?_,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨n,le_refl n⟩, MulAction.mem_orbit_self _⟩
  obtain ⟨⟨v,x⟩,hx,rfl⟩ := this
  refine ⟨x,?_⟩
  intro n r le
  let f (w : (ℕ → X) × X) := w.1 n - w.2
  have hf : E.Equivar f := fun m w => (smul_sub m _ _).symm
  let B := f ⁻¹' {0}
  have hb : E.Compact B := (t.prod s).preimage s hf (compact_singleton (fun m => smul_zero m))
  have e (w) : E.cost {m | m • w ∈ B} = E.wager (f w) := by
    simp only [B,Set.mem_preimage,Set.mem_singleton_iff, hf _ _,wager]
  change E.wager (f (v,x)) ≤ r
  rw [← e]
  apply (E.le_h (Set.mem_iInter.mp hx n) B).trans
  unfold A
  rw [(t.prod s).h_hull_iUnion (fun _ => compact_orbit _) hb]
  refine iSup_le fun i => ?_
  rw [h_orbit, e]
  exact le i i.prop

theorem Stone.rides_of_cauchy (s : E.Stone X) (u : ℕ → X)
    (h : ∀ ε : ENNReal, 0 < ε →
      ∃ N, ∀ n ≥ N, ∀ m ≥ N, E.wager (u n - u m) ≤ ε) :
    ∃ x, E.Rides atTop u x := by
  obtain ⟨x,a⟩ := s.cluster u
  refine ⟨x,tendsto_order.2 ⟨by simp,?_⟩⟩
  intro ε hε
  obtain ⟨δ,hδ,lt⟩ := exists_between hε
  obtain ⟨N,hN⟩ := h δ hδ
  exact eventually_atTop.mpr ⟨N,fun n hn =>
    lt_of_le_of_lt (a n δ (fun m hm => hN n hn m (hn.trans hm))) lt⟩
