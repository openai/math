module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Arena

/-!
# Reading, restrictions and increments

Restrictions are distinguished by their effect on ambient readings.
This also specifies all maps of increments needed by the complex.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Pocket
open SharedCat FM Stars

variable {C : Type*} [Category* C] [Abelian C] {y : Fielding}
  {T U V : Shape} {o : ℝ → Window}
  {d e f : WithTop ℝ} {s t u : Finset ℝ} {X : C}

namespace Vox
variable (A : Vox C)

@[simp] theorem via_refl (x : A.E s) : A.via (show s ⊆ s by rfl) x = x := by
  simp [via]

theorem via_via (h : s ⊆ t) (k : t ⊆ u) (x : A.E s) :
    A.via k (A.via h x) = A.via (h.trans k) x := by
  rw [via, via, ← ap_comp, ← Functor.map_comp]; rfl

theorem mem_inc (x : El (A.Q T d)) : x ∈ A.inc T o d ↔
    ∀ i ∈ T.leaves, ap (A.res T d (T.set i (o i)) d) x = 0 := by
  simp only [inc, mem_finset_inf, mem_kernelSubobject]

theorem factors_inc (g : X ⟶ A.Q T d) :
    (A.inc T o d).Factors g ↔
      ∀ i ∈ T.leaves, g ≫ A.res T d (T.set i (o i)) d = 0 := by
  rw [FM.factors_iff]
  simp_rw [A.mem_inc, ← ap_comp]
  exact ⟨fun h i hi => ap_ext (fun x => (h x i hi).trans (ap_zero _).symm),
    fun h x i hi => by rw [h i hi, ap_zero]⟩

structure Heard (T : Shape) (d : WithTop ℝ) (U : Shape) (e : WithTop ℝ) : Prop where
  epi : Function.Surjective (A.read T d)
  sub : T.face ⊆ U.face
  zero {x} : A.read T d x = 0 → A.read U e (A.via sub x) = 0

variable {A}

namespace Heard

variable (h : A.Heard T d U e)

theorem congr {x x'} (hx : A.read T d x = A.read T d x') :
    A.read U e (A.via h.sub x) = A.read U e (A.via h.sub x') := by
  simpa [sub_eq_zero] using h.zero (x := x - x') (by simp [hx])

theorem read (x) :
    ap (A.res T d U e) (A.read T d x) = A.read U e (A.via h.sub x) := by
  let g := A.F.map (homOfLE h.sub) ≫ A.π U e
  have kg : kernel.ι (A.π T d) ≫ g = 0 := ap_ext fun z => by
    unfold g
    rw [ap_comp, ap_comp, ap_zero]
    refine h.zero ?_
    rw [Vox.read, ← ap_comp, kernel.condition, ap_zero]
  have ep := (FM.epi_iff_surjective (A.π T d)).mpr h.epi
  have k : ∃ f : A.Q T d ⟶ A.Q U e, ∀ (l : T.face ⊆ U.face) z,
      ap f (A.read T d z) = A.read U e (A.via l z) :=
    ⟨Abelian.epiDesc (A.π T d) g kg, fun l z => by
      rw [Vox.read, ← ap_comp, Abelian.comp_epiDesc]
      exact ap_comp _ _ _⟩
  exact Classical.epsilon_spec k h.sub x

include h

theorem eq (g : A.Q T d ⟶ A.Q U e) (hg : ∀ x,
    ap g (A.read T d x) = A.read U e (A.via h.sub x)) :
    g = A.res T d U e :=
  ap_ext fun z => by
    obtain ⟨x,rfl⟩ := h.epi z
    exact (hg _).trans (h.read _).symm

theorem trans (k : A.Heard U e V f) : A.Heard T d V f :=
  ⟨h.epi, h.sub.trans k.sub, fun hx => by
    simpa only [via_via] using k.zero (h.zero hx)⟩

@[reassoc] theorem comp (k : A.Heard U e V f) :
    A.res T d U e ≫ A.res U e V f = A.res T d V f :=
  (h.trans k).eq _ fun x => by rw [ap_comp, h.read, k.read, via_via]

end Heard
end Vox

namespace Pitch

variable (A : Pitch C y)

theorem surj (h : y.Ok T d) : Function.Surjective (A.read T d) := by
  cases d
  · exact A.full.epi h.toLive
  · exact A.basic.epi h

theorem path (h : y.Ok T d) (k : y.Ok U e) (p : T.Path U)
    (c : y.Pays T d U e) : A.Heard T d U e := by
  refine ⟨A.surj h, p.sub, fun {x} hx => ?_⟩
  rcases c with rfl|⟨d,e,rfl,rfl,c⟩
  · have f := A.full.path h.toLive k.toLive p x hx
    cases e
    · exact f
    · exact A.basic.coarsen k _ f
  exact A.basic.path h k p c x hx

theorem narrow (h : y.Ok T d) (k : y.Ok U e)
    (p : T.face ⊆ U.face) (r : T.root = U.root) (o : T.Over U.w) (l : e ≤ d) :
    A.Heard T d U e :=
  A.path h k (.strict p r o) (.same r l)

theorem cut (h : y.Ok T e) (l : e ≤ d) : A.Heard T d T e :=
  A.path (h.grow l) h (.refl _) (.same rfl l)

theorem cut_zero (h : y.Ok T e) (l : e ≤ d)
    {x} (hx : A.read T d x = 0) : A.read T e x = 0 := by
  simpa only [Vox.via_refl] using (A.cut h l).zero hx

theorem res_id (h : y.Ok T d) : A.res T d T d = 𝟙 _ :=
  ((A.cut h le_rfl).eq _ fun x => by simp).symm

theorem enlarge (h : y.Ok (T.on t) e)
    (st : s ⊆ t) (r : T.root ∈ s) (l : e ≤ d) :
    A.Heard (T.on s) d (T.on t) e :=
  A.path ((h.on st r).grow l) h (.on (T := T.on t) st) (.same rfl l)

theorem drop (h : y.Layer T o d) {i} (hi : i ∈ T.leaves) :
    A.Heard T d (T.set i (o i)) d :=
  A.path h.toOk (h.drop hi) (.set (h.over i hi)) (.same rfl le_rfl)

theorem clear_iff (h : y.Layer T o d) {x} :
    A.Clear T o d x ↔ A.read T d x ∈ A.inc T o d := by
  rw [A.mem_inc, Vox.Clear]
  refine forall₂_congr fun i hi => ?_
  rw [(A.drop h hi).read]
  exact iff_of_eq (congrArg (fun z => A.read (T.set i (o i)) d z = 0)
    (A.toVox.via_refl x).symm)

theorem clear_of (h : y.Layer T o d) {x} (hx : A.read T d x = 0) :
    A.Clear T o d x := (A.clear_iff h).mpr (hx.symm ▸ Subobject.zero_mem _)

theorem dead (h : y.Ok T d) (e : ∀ t, ¬ T.Pos t) (x) : A.read T d x = 0 :=
  A.cut_zero h le_top (A.full.dead h.toLive e x)

theorem dead_leaf (h : y.Ok T d) {i} (hi : i ∈ T.leaves) (w : T.w i = 0) (x) :
    A.read T d x = 0 :=
  A.dead h (fun _ p => by simpa [w] using p i hi) x

/-- Restriction at fixed offsets. -/
structure Plays (o : ℝ → Window) (T : Shape) (d : WithTop ℝ) (U : Shape) (e : WithTop ℝ) :
    Prop extends A.Heard T d U e where
  src : y.Layer T o d
  tgt : y.Layer U o e
  clear {x} : A.Clear T o d x → A.Clear U o e (A.via sub x)

namespace Plays

variable {A : Pitch C y} (h : A.Plays o T d U e)
include h

theorem trans (k : A.Plays o U e V f) : A.Plays o T d V f :=
  ⟨h.toHeard.trans k.toHeard, h.src, k.tgt, fun hx => by
    simpa only [Vox.via_via] using k.clear (h.clear hx)⟩

@[reassoc]
theorem rk : A.rk o T d U e ≫ (A.inc U o e).arrow =
    (A.inc T o d).arrow ≫ A.res T d U e := by
  suffices (A.inc U o e).Factors ((A.inc T o d).arrow ≫ A.res T d U e) from
    Classical.epsilon_spec (((A.inc U o e).factors_iff _).mp this)
  rw [FM.factors_iff]
  intro z
  obtain ⟨x,hx⟩ := h.epi (ap (A.inc T o d).arrow z)
  rw [ap_comp, ← hx, h.toHeard.read, ← A.clear_iff h.tgt]
  apply h.clear
  rw [A.clear_iff h.src, hx]
  exact arrow_mem _ _

@[reassoc]
theorem comp (k : A.Plays o U e V f) :
    A.rk o T d U e ≫ A.rk o U e V f = A.rk o T d V f := by
  rw [← cancel_mono (A.inc V o f).arrow, Category.assoc, k.rk, h.rk_assoc,
    h.toHeard.comp k.toHeard, (h.trans k).rk]

end Plays

theorem plays (h : y.Layer T o d) (k : y.Layer U o e)
    (p : T.face ⊆ U.face) (r : T.root = U.root) (ou : T.Over U.w) (l : e ≤ d)
    (free : ∀ i ∈ U.face, i ∉ T.face → o i = 0) :
    A.Plays o T d U e := by
  refine ⟨A.narrow h.toOk k.toOk p r ou l, h, k, fun hx i hi => ?_⟩
  by_cases g : i ∈ T.face
  · have it : i ∈ T.leaves :=
      Shape.mem_leaves.mpr ⟨r.symm ▸ Shape.leaf_ne hi, g⟩
    exact (A.narrow (h.drop it) (k.drop hi) p r (fun j hj => by
      by_cases e : j = i
      · simp [e]
      simpa [e] using ou j hj) l).zero (hx i it)
  · exact A.dead_leaf (k.drop hi) hi (by simp [free i (Shape.leaf_mem hi) g]) _

theorem depth (h : y.Layer T o e) (l : e ≤ d) : A.Plays o T d T e :=
  A.plays (h.grow l) h (by rfl) rfl T.over_self l (fun _ hi n => (n hi).elim)

theorem outside (h : y.Layer (T.on t) o e)
    (st : s ⊆ t) (r : T.root ∈ s) (free : ∀ i ∈ t, i ∉ s → o i = 0)
    (l : e ≤ d) :
    A.Plays o (T.on s) d (T.on t) e :=
  A.plays ((h.on st r).grow l) h st rfl (Shape.over_self _) l free

theorem rk_id (h : y.Layer T o d) : A.rk o T d T d = 𝟙 _ := by
  rw [← cancel_mono (A.inc T o d).arrow, (A.depth h le_rfl).rk,
      A.res_id h.toOk, Category.comp_id, Category.id_comp]

@[reassoc]
theorem raise_comp (h : y.Layer (T.on u) o d) (r : T.root ∈ s)
    (st : s ⊆ t) (tu : t ⊆ u) (free : ∀ i ∈ u, i ∉ s → o i = 0) :
    A.raise T o d s t ≫ A.raise T o d t u = A.raise T o d s u :=
  (A.outside (h.on tu (st r)) st r (fun i hi => free i (tu hi)) le_rfl).comp
    (A.outside h tu (st r) (fun i hi n => free i hi fun k => n (st k)) le_rfl)

theorem raise_id (h : y.Layer (T.on s) o d) : A.raise T o d s s = 𝟙 _ :=
  A.rk_id h

@[reassoc]
theorem raise_depth (h : y.Layer (T.on t) o e)
    (st : s ⊆ t) (r : T.root ∈ s) (free : ∀ i ∈ t, i ∉ s → o i = 0)
    (l : e ≤ d) :
    A.raise T o d s t ≫ A.rk o (T.on t) d (T.on t) e =
      A.rk o (T.on s) d (T.on s) e ≫ A.raise T o e s t :=
  ((A.outside (h.grow l) st r free le_rfl).comp (A.depth h l)).trans
    ((A.depth (h.on st r) l).comp (A.outside h st r free le_rfl)).symm

end Pitch

namespace Pitch

variable (A : Pitch C y)

/-- Detection with a one-fee depth charge for a one-leaf split. -/
theorem split {i : ℝ} (h : y.Ok T d) (hi : i ∈ T.leaves)
    (m a b : Window) (sep : Disjoint (tsupport a) (tsupport b)) (eq : T.w i = m + a + b)
    (fits : d ≠ ⊤ → m + a ∈ y.pool ∧ m + b ∈ y.pool ∧ m ∈ y.pool)
    (x : A.E T.face) :
    A.read (T.set i (m + a)) (d + y.fee) x = 0 →
    A.read (T.set i (m + b)) (d + y.fee) x = 0 → A.read T d x = 0 := by
  cases d
  · exact A.full.split h.toLive hi m a b sep eq x
  obtain ⟨p,q,r⟩ := fits WithTop.coe_ne_top
  exact A.basic.split h hi m a b sep eq p q r x

end Pitch

namespace Arena

variable [PartialLength C] (A : Arena C y)

theorem lift_full (h : y.Layer T o d) (x : A.E T.face)
    (hx : A.Clear T o d x) :
    ∃ z : A.E T.face, A.read T d z = A.read T d x ∧ A.Clear T o ⊤ z := by
  cases d
  · exact ⟨x,rfl,hx⟩
  · exact A.lift h _ hx

theorem rk_epi (h : y.Layer T o e) (l : e ≤ d) :
    Epi (A.rk o T d T e) := by
  rw [FM.epi_iff_surjective]
  intro v
  obtain ⟨x,hx⟩ := A.surj h.toOk (ap (A.inc T o e).arrow v)
  obtain ⟨z,hz,g⟩ := A.lift_full h x ((A.clear_iff h).mpr (hx.symm ▸ arrow_mem _ v))
  obtain ⟨w,hw⟩ := ((A.clear_iff (h.grow l)).mp (show A.Clear T o d z from by
    simpa only [Vox.via_refl] using (A.depth (h.grow l) le_top).clear g))
  refine ⟨w, injective_ap (A.inc T o e).arrow ?_⟩
  rw [← ap_comp, (A.depth h l).rk, ap_comp, hw, (A.cut h.toOk l).read,
    Vox.via_refl, hz, hx]

/-- Finite-depth form: activation at a receiving star is invisible if
the only possibly nonvanishing part is in a shared-edge kernel. -/
theorem share_zero (h : y.Layer T o d) (k : y.Ok U e)
    (st : T.Short y.L) (su : U.Short y.L)
    (p : T.Path U) (c : y.Pays T d U e) (share : T.Share o U)
    {x : A.E T.face} (hx : A.Clear T o d x) :
    A.read U e (A.via p.sub x) = 0 := by
  obtain ⟨z,hz,g⟩ := A.lift_full h _ hx
  rw [← (A.path h.toOk k p c).congr hz]
  exact A.cut_zero k le_top (A.share h.toLive k.toLive st su h.over p share z g)

/-- Critical pair, in cube notation. -/
theorem pair_on (h : y.Layer (T.on u) o d) (st : (T.on u).Short y.L)
    {p : Finset ℝ} (r : T.root ∈ p)
    {i j : ℝ} (hi : i ∉ p) (hj : j ∉ p) (hne : i ≠ j)
    (hs : s = insert i p) (ht : t = insert j p) (hu : u = insert i (insert j p))
    (oi : o i = 0) (oj : o j = 0)
    (ci : (T.w i).mass = y.b) (cj : (T.w j).mass = y.b) :
    A.Square T o d p s t u := by
  have mi : i ∈ (T.on u).leaves :=
    Shape.mem_leaves.mpr ⟨ne_of_mem_of_not_mem r hi |>.symm, hu.symm ▸ Finset.mem_insert_self ..⟩
  have mj : j ∈ (T.on u).leaves :=
    Shape.mem_leaves.mpr ⟨ne_of_mem_of_not_mem r hj |>.symm, hu.symm ▸ by simp⟩
  have g := A.pair h st mj mi hne.symm oj oi cj ci
  have eqs : (T.on u).face.erase j = s := by
    simp [hu, Finset.insert_comm i, hne.symm, hj, hs]
  have eqt : (T.on u).face.erase i = t := by simp [hu, ht, hne, hi]
  rw [eqs, eqt, show s.erase i = p by simp [hs, hi]] at g
  exact g

end Arena

end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
