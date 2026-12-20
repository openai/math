module
public import OAI.NumberTheory.BSD.C08.Pose.Basic
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Bridge between two intervals

Given poses of X (in A) and Y (in B) and f : A → B, pull the graph
of f down to the interval: this is the bridge relation on X×Y.
It need not be (graph of) a morphism unless f respects the endpoints.
The projections of the bridge are given by part/pre operations.
In the limit, if f is invertible and takes endpoints to endpoints up
to vanishing error, we will obtain an isomorphism between intervals.

This file: finite formulas; definition of `Near` endpoints.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

variable {C : Stage}
variable {A B A' B' X Y X' Y' : C.Obj}
variable (P : A.Pose X) (Q : B.Pose Y)
variable (f : A ⟶ₒ B)

/-- Pair of interval elements related by representatives mapped by f. -/
def bridge : (X ×ₒ Y).Cut := (P.prod Q).part f.graph

theorem mem_bridge {p : X ×ₒ Y} :
    p ∈ P.bridge Q f ↔ ∃ a, P.Coin a p.1 ∧ Q.Coin (f a) p.2 := by
  rw [bridge, mem_part]
  simp [prod_coin]
  exact ⟨by rintro ⟨⟨a,b⟩,e,h⟩; change f a = b at e; cases e; exact ⟨a,h⟩, fun ⟨a,h⟩ => ⟨(a,_),rfl,h⟩⟩

/-- Image under bridge relation. -/
theorem right_bridge (U : X.Cut) :
    (X.snd Y).map (P.bridge Q f ⊓ (X.fst Y).comap U) =
      Q.part (f.map (P.pre U)) := by
  ext y
  rw [Hom.mem_map, Q.mem_part]
  constructor
  · rintro ⟨p,⟨hp,hu⟩,rfl⟩
    obtain ⟨a,ep,eq⟩ := (mem_bridge ..).mp hp
    exact ⟨f a, f.map_mem ((ep.mem_pre_iff _).mpr hu), eq⟩
  · rintro ⟨b,hb,eq⟩
    obtain ⟨a,ha,rfl⟩ := Hom.mem_map.mp hb
    obtain ⟨x,hx,ep⟩ := (P.mem_pre U).mp ha
    exact ⟨(x,y),⟨(mem_bridge ..).mpr ⟨a, ep, eq⟩, hx⟩,rfl⟩

/-- Preimage under bridge relation. -/
theorem left_bridge (V : Y.Cut) :
    (X.fst Y).map (P.bridge Q f ⊓ (X.snd Y).comap V) =
      P.part (f.comap (Q.pre V)) := by
  ext x
  rw [Hom.mem_map, P.mem_part]
  constructor
  · rintro ⟨p,⟨hp,hv⟩,rfl⟩
    obtain ⟨a,ep,eq⟩ := (mem_bridge ..).mp hp
    exact ⟨a,(eq.mem_pre_iff _).mpr hv,ep⟩
  · rintro ⟨a,ha,ep⟩
    obtain ⟨y,hy,eq⟩ := (Q.mem_pre V).mp ha
    exact ⟨(x,y),⟨(mem_bridge ..).mpr ⟨a, ep, eq⟩,hy⟩,rfl⟩

theorem Desc.bridge_eq_graph {P : A.Pose X} {Q : B.Pose Y}
    {f : A ⟶ₒ B} {g : X ⟶ₒ Y} (h : P.Desc Q f g) :
    P.bridge Q f = g.graph := by
  ext p
  rw [mem_bridge, Hom.mem_graph]
  exact ⟨fun ⟨_,ep,eq⟩ => (h ep).unique eq, fun e => by
    obtain ⟨a,ep⟩ := P.coin p.1
    exact ⟨a,ep,e ▸ h ep⟩⟩

theorem map_bridge_le
    {P' : A'.Pose X'} {Q' : B'.Pose Y'} {f' : A' ⟶ₒ B'}
    {g : A ⟶ₒ A'} {h : B ⟶ₒ B'} {g' : X ⟶ₒ X'} {h' : Y ⟶ₒ Y'}
    (dp : P.Desc P' g g') (dq : Q.Desc Q' h h') (e : h.comp f = f'.comp g) :
    (g'.prodMap h').map (P.bridge Q f) ≤ P'.bridge Q' f' := by
  rw [Hom.map_le]
  intro p hp
  obtain ⟨a,ep,eq⟩ := (mem_bridge ..).mp hp
  refine (mem_bridge ..).mpr ⟨g a,dp ep,?_⟩
  change Q'.Coin ((f'.comp g) a) _
  rw [← e]
  exact dq eq

theorem gap_part_le (U V : A.Cut) :
    gap (P.part U) (P.part V) ≤ gap U V :=
  le_trans (P.ι.gap_comap_le_comap ..) (P.π.gap_map_le_map ..)

theorem d1_part_le (U V : A.Cut) :
    d1 (P.part U) (P.part V) ≤ d1 U V :=
  add_le_add (gap_part_le ..) (gap_part_le ..)

theorem d1_right_le (U V) :
    d1 (Q.part (f.map (P.pre U))) V ≤ d1 (f.map (P.pre U)) (Q.pre V) := by
  simpa only [Q.part_pre] using Q.d1_part_le (f.map (P.pre U)) (Q.pre V)

theorem d1_left_le (hf : Function.Injective f) (U V) :
    d1 (P.part (f.comap (Q.pre V))) U ≤ d1 (f.map (P.pre U)) (Q.pre V) := by
  calc
    _ ≤ d1 (f.comap (Q.pre V)) (P.pre U) := by
      simpa only [P.part_pre] using P.d1_part_le (f.comap (Q.pre V)) (P.pre U)
    _ ≤ d1 (Q.pre V) (f.map (P.pre U)) := by
      conv => lhs; rw [← Hom.comap_map_of_injective hf (P.pre U)]
      exact add_le_add (f.gap_comap_le_comap ..) (f.gap_comap_le_comap ..)
    _ = _ := d1_comm ..

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

variable {I : Type*} (u : Filter I)
variable {C : I → Stage}
variable {A B A' B' X Y X' Y' : ∀ i, (C i).Obj}

variable [∀ i, (C i).Full]
variable (P : ∀ i, (A i).Pose (X i)) (Q : ∀ i, (B i).Pose (Y i))
variable (f : ∀ i, A i ⟶ₒ B i)

/-- The two poses almost agree via f (their endpoints are close). -/
structure Near : Prop where
  bij : ∀ᶠ i in u, Function.Bijective (f i)
  lo : Tendsto (fun i => dist ((f i).map (P i).lo) (Q i).lo) u (𝓝 0)
  hi : Tendsto (fun i => dist ((f i).map (P i).hi) (Q i).hi) u (𝓝 0)

/-- A pair of cuts have close interval preimages. -/
def Close (U : ∀ i, (X i).Cut) (V : ∀ i, (Y i).Cut) : Prop :=
  Tendsto (fun i => dist ((f i).map ((P i).pre (U i))) ((Q i).pre (V i))) u (𝓝 0)

variable {u P Q f}

theorem Near.bot (h : Near u P Q f) : Close u P Q f ⊥ ⊥ := h.lo

theorem Near.top (h : Near u P Q f) : Close u P Q f ⊤ ⊤ := h.hi

theorem near_id_iff {Q : ∀ i, (A i).Pose (Y i)} :
    Near u P Q (fun i => (A i).id) ↔
      Tendsto (fun i => dist (P i).lo (Q i).lo) u (𝓝 0) ∧
      Tendsto (fun i => dist (P i).hi (Q i).hi) u (𝓝 0) :=
  ⟨fun h => by simpa using And.intro h.lo h.hi,
   fun h => ⟨.of_forall fun _ => Function.bijective_id,
      by simpa using h.1, by simpa using h.2⟩⟩

theorem close_id_iff {Q : ∀ i, (A i).Pose (Y i)} (U V) :
    Close u P Q (fun i => (A i).id) U V ↔
      Tendsto (fun i => dist ((P i).pre (U i)) ((Q i).pre (V i))) u (𝓝 0) := by
  simp [Close]

theorem Close.right {U V} (h : Close u P Q f U V) :
    Tendsto (fun i => dist ((Q i).part ((f i).map ((P i).pre (U i)))) (V i)) u (𝓝 0) := by
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  rw [dist_eq_d1, dist_eq_d1]
  exact d1_right_le ..

theorem Close.left {U V} (h : Close u P Q f U V) (hn : Near u P Q f) :
    Tendsto (fun i => dist ((P i).part ((f i).comap ((Q i).pre (V i)))) (U i)) u (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hn.bij] with i hi
  rw [dist_eq_d1, dist_eq_d1]
  exact d1_left_le _ _ _ hi.1 _ _

private theorem dist_prod {c : Stage} [c.Full] {a b : c.Obj}
    (U U' : a.Cut) (V V' : b.Cut) :
    dist (U.prod V) (U'.prod V') = dist U U' + dist V V' := by
  have inf (U U' : a.Cut) (V V' : b.Cut) :
      U.prod V ⊓ U'.prod V' = (U ⊓ U').prod (V ⊓ V') := by
    ext
    rw [Cut.mem_inf, Cut.mem_prod, Cut.mem_prod, Cut.mem_prod, Cut.mem_inf, Cut.mem_inf]
    exact and_and_and_comm
  simp only [dist_eq_d1, d1_eq, gap_eq, inf, Cut.len_prod]
  ring

private theorem map_prod {c : Stage} {a b a' b' : c.Obj}
    (g : a ⟶ₒ b) (g' : a' ⟶ₒ b') (U : a.Cut) (U' : a'.Cut) :
    (g.prodMap g').map (U.prod U') = (g.map U).prod (g'.map U') := by
  ext
  rw [Hom.mem_map, Cut.mem_prod, Hom.mem_map, Hom.mem_map]
  exact ⟨by
    rintro ⟨p,⟨h,h'⟩,rfl⟩
    exact ⟨⟨_,h,rfl⟩, ⟨_,h',rfl⟩⟩,
    fun ⟨⟨x,h,e⟩,⟨x',h',e'⟩⟩ => ⟨(x,x'),⟨h,h'⟩,Prod.ext e e'⟩⟩

variable {P' : ∀ i, (A' i).Pose (X' i)} {Q' : ∀ i, (B' i).Pose (Y' i)}
variable {f' : ∀ i, A' i ⟶ₒ B' i}

theorem Near.prod (h : Near u P Q f) (h' : Near u P' Q' f') :
    Near u (fun i => (P i).prod (P' i)) (fun i => (Q i).prod (Q' i))
      (fun i => (f i).prodMap (f' i)) where
  bij := by
    filter_upwards [h.bij, h'.bij] with _ hi hi'
    exact hi.prodMap hi'
  lo := by simpa only [prod_lo, map_prod, dist_prod, zero_add] using h.lo.add h'.lo
  hi := by simpa only [prod_hi, map_prod, dist_prod, zero_add] using h.hi.add h'.hi

theorem Close.prod {U U' V V'} (h : Close u P Q f U V) (h' : Close u P' Q' f' U' V') :
    Close u (fun i => (P i).prod (P' i)) (fun i => (Q i).prod (Q' i))
      (fun i => (f i).prodMap (f' i))
      (fun i => (U i).prod (U' i)) (fun i => (V i).prod (V' i)) := by
  unfold Close at *
  simpa only [pre_prod, map_prod, dist_prod, zero_add] using h.add h'

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose
