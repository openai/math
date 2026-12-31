module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Push
public import Mathlib.Data.Matrix.Basic

/-!
# Pocket residue maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC

variable {R : Type} [Ring R]

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G : Fabric R D} {K L : Set D} {a d e f r : D} {i j : ℤ}

/-- Across slots, by the same increase, including at arbitrary offsets. -/
structure Hop (F : Fabric R D) (K L : Set D) (d e : D) : Prop where
  le : d ≤ e
  moves : ∀ t, F.To K (d+t) L (e+t)

namespace Hop

theorem basic (h : K ⊆ L) (de : d ≤ e) : F.Hop K L d e :=
  ⟨de,fun t => F.to_of h (add_le_add_left de t)⟩

theorem up (de : d ≤ e) : F.Hop K K d e := basic .rfl de

theorem cut (h : K ⊆ L) : F.Hop K L d d := basic h le_rfl

omit [IsOrderedAddMonoid D] in
theorem run (h : F.Hop K L d e) : F.To K d L e := by simpa using h.moves 0

theorem add (h : F.Hop K L d e) (t : D) : F.Hop K L (d+t) (e+t) :=
  ⟨add_le_add_left h.le t, fun s => by simpa [add_assoc] using h.moves (t+s)⟩

theorem shift (h : F.Hop K L d e) (r a : D) : F.Hop K L (d-r+a) (e-r+a) := by
  simpa [sub_eq_add_neg] using (h.add (-r)).add a

theorem widen {b} (h : F.Hop K L d e) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (ab : d-a ≤ e-b) :
    F.Hop (insert a K) (insert b L) d e := by
  refine ⟨h.le, fun t => ⟨F.mono (add_le_add_left h.le _),?_⟩⟩
  rw [F.den_insert a0, F.den_insert b0, add_sub_right_comm, add_sub_right_comm e t b]
  exact sup_le_sup (F.mono (add_le_add_left ab t)) (h.moves t).den

theorem ins (h : F.Hop K L d e) (a0 : 0 ≤ a) :
    F.Hop (insert a K) (insert a L) d e :=
  h.widen a0 a0 (sub_le_sub_right h.le _)

end Hop

namespace Op

abbrev layer (a : D) (K : Set D) : ({a} : Set D) ⊆ insert a K :=
  Set.singleton_subset_iff.mpr (Set.mem_insert ..)

omit [IsOrderedAddMonoid D] in
theorem bill (d a r : D) : d-r+a+r ≤ d+a := by rw [add_right_comm, sub_add_cancel]

/-- Feed polar parts on cut a through a wall operator, then take residue.
Used with the cut monic on K in G. -/
def pop (g : F.Op G {a} r) (K : Set D) (d : D) (i : ℤ) :
    (F.slot (insert a K) (d-r+a)).H (i-1) →ₗ[R] (G.slot K d).H i :=
  G.delta K (insert a K) d (d+a) (i-1) i ∘ₗ
    ((g.cut (layer a K)).map (bill d a r)).H (i-1)


theorem cut_hop {N : Set D} (g : F.Op G N r) (s : N ⊆ K) (t : N ⊆ L)
    {d e f k : D} (de : F.Hop K L d e) (fk : G.Hop K L f k)
    (df : d+r ≤ f) (ek : e+r ≤ k) (x) :
    ((g.cut t).map ek).f (de.run.map.f x) =
      fk.run.map.f (((g.cut s).map df).f x) := by
  have sq {F : Fabric R D} {d e} (h : F.Hop K L d e) (y : F.slot N d) :
      h.run.map.f ((F.res s d).f y) = (F.res t e).f ((F.up N h.le).f y) :=
    To.delta_sq (F.to_res s d) h.run (F.to_up N h.le) (F.to_res t e) _
  obtain ⟨x,rfl⟩ := F.res_surj s d x
  rw [g.cut_res_apply s, sq de, sq fk, g.cut_res_apply, g.map_up _ fk.le df]

variable (g : F.Op G {a} r)

theorem pop_hop (u : G.Monic K a) (v : G.Monic L a)
    (h : F.Hop K L d e) (k : G.Hop K L d e) (i) (x) :
    g.pop L e i ((((h.ins u.nonneg).shift r a).run.map).H (i-1) x) =
      k.run.map.H i (g.pop K d i x) := by
  unfold pop
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    square_H (g.cut_hop (layer a K) _ ((h.ins u.nonneg).shift r a) ((k.ins u.nonneg).add a) (bill d a r) _)]
  exact (u.pierce.add d).delta_to (by omega) (v.pierce.add e) k.run (k.add a).run _ _

theorem pop_delta {b : D} (de : d+b=e)
    (u : G.Monic K a) (v : G.Monic L a)
    (w : G.Pierce K L b) (z : G.Monic (insert a K) b)
    (z' : F.Monic (insert a K) b)
    (ij : i+1 = j) (x) :
    G.delta K L d e i j (g.pop L e i x) =
      - g.pop K d j (F.delta (insert a K) (insert a L)
        (d-r+a) (e-r+a) (i-1) (j-1) x) := by
  subst j
  unfold pop
  rw [add_sub_cancel_right]
  simp only [LinearMap.comp_apply]
  have ins : insert b (insert a K) = insert a L := by rw [Set.insert_comm, w.ins]
  have p : F.Pierce (insert a K) (insert a L) b := ⟨z',ins⟩
  have q : G.Pierce (insert a K) (insert a L) b := ⟨z,ins⟩
  have sh : d-r+a+b = e-r+a := by rw [add_right_comm, sub_add_eq_add_sub, de]
  have eq : d+a+b = e+a := by rw [add_right_comm, de]
  rw [g.cut_delta (layer a K) (p.row sh) (q.row eq) _ (bill e a r) (sub_add_cancel ..)]
  exact w.delta_anti u.pierce v.pierce q de rfl rfl (sub_add_cancel ..) rfl _

end Op

variable {b c : D}

/-- A quotient of cuts b/a acting on the given slot. -/
structure Ratio (F : Fabric R D) (K : Set D) (a b : D) : Prop where
  monic : F.Monic K a
  guard : F.Guard (insert a K) b

namespace Ratio

variable (p : F.Ratio K a b)

def op (p : F.Ratio K a b) : F.Op F K (b-a) := p.monic.relay p.guard

theorem relay : p.op.Relay b := p.monic.relay_ok p.guard

theorem inter (q : G.Ratio K a b) (g : F.Op G K r)
    {k : D} (df : d+r≤f) (ek : e+r≤k) (de : d+(b-a)≤e) (fk : f+(b-a)≤k)
    (x : F.slot K d) :
    (g.map ek).f ((p.op.map de).f x) =
      (q.op.map fk).f ((g.map df).f x) := by
  apply q.monic.inj_add k
  have ea : e ≤ e+a := le_add_of_nonneg_right p.monic.nonneg
  have ek' : e+a+r ≤ k+a := by rw [add_right_comm]; exact add_le_add_left ek a
  have de' : d+b ≤ e+a := sub_le_iff_le_add.mp (by rwa [add_sub_assoc])
  have fk' : f+b ≤ k+a := sub_le_iff_le_add.mp (by rwa [add_sub_assoc])
  rw [← g.map_up ea _ ek ek', p.relay.post_apply _ _ de', q.relay.post_apply _ _ fk']
  exact g.map_up _ _ _ _ _

theorem cut_eq (q : F.Ratio L a b) (h : K ⊆ L) : p.op.cut h = q.op :=
  q.monic.pay_inj p.relay.cost (by simp) ((p.relay.cut h).pay.trans q.relay.pay.symm)

include p in
theorem sub (h : K ⊆ L) (m : F.Monic L a) : F.Ratio L a b :=
  ⟨m, p.guard.nonneg, fun d => (p.guard.le d).trans
    (F.den_subset (Set.insert_subset_insert h) _)⟩

end Ratio
namespace Op

theorem stepbill (de : d+(b-a) ≤ e) (c r : D) :
    d-r+c+(b-a) ≤ e-r+c := by
  rw [add_right_comm, sub_add_eq_add_sub]
  exact add_le_add_left (sub_le_sub_right de r) _

theorem pop_ratio (g : F.Op G {c} r)
    (u : G.Monic K c)
    (p : F.Ratio (insert c K) a b) (q : G.Ratio K a b) (z : G.Monic (insert c K) a)
    (de : d+(b-a) ≤ e) (i) (x) :
    g.pop K e i ((p.op.map (stepbill de c r)).H (i-1) x) =
      (q.op.map de).H i (g.pop K d i x) := by
  unfold pop
  simp only [LinearMap.comp_apply]
  have ab : d+c+(b-a) ≤ e+c := by rw [add_right_comm]; exact add_le_add_left de c
  rw [q.op.map_delta (u.pierce.add _) (u.pierce.add _) _ ab (sub_add_cancel ..),
    q.cut_eq (q.sub (Set.subset_insert ..) z)]
  rw [square_H (p.inter _ _ (bill d c r) _ _ ab)]

end Op

namespace Op

variable {ι J : Type} [Fintype ι]

def mpop (g : Matrix J ι (F.Op G {a} r)) (K : Set D) (d : D) (i : ℤ) :
    (ι → (F.slot (insert a K) (d-r+a)).H (i-1)) →ₗ[R] (J → (G.slot K d).H i) :=
  LinearMap.pi fun j => ∑ k, (g j k).pop K d i ∘ₗ LinearMap.proj k

theorem mpop_apply (g : Matrix J ι (F.Op G {a} r)) (K d i x j) :
    mpop g K d i x j = ∑ k, (g j k).pop K d i (x k) := by
  simp [mpop, LinearMap.sum_apply]

variable (g : Matrix J ι (F.Op G {a} r))

theorem mpop_hop (u : G.Monic K a) (v : G.Monic L a)
    (h : F.Hop K L d e) (k : G.Hop K L d e) (i) (x) :
    mpop g L e i (fun n => (((h.ins u.nonneg).shift r a).run.map).H (i-1) (x n)) =
      fun m => k.run.map.H i (mpop g K d i x m) := by
  ext m
  rw [mpop_apply, mpop_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => pop_hop _ u v h k ..

theorem mpop_neg_delta (de : d+b=e)
    (u : G.Monic K a) (v : G.Monic L a)
    (w : G.Pierce K L b) (z : G.Monic (insert a K) b)
    (z' : F.Monic (insert a K) b)
    (ij : i+1 = j) (x) :
    mpop g K d j (fun n => - F.delta (insert a K) (insert a L)
      (d-r+a) (e-r+a) (i-1) (j-1) (x n)) =
      fun m => G.delta K L d e i j (mpop g L e i x m) := by
  ext m
  rw [mpop_apply, mpop_apply, map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [map_neg]
  exact (pop_delta _ de u v w z z' ij _).symm

theorem mpop_ratio
    (u : G.Monic K a)
    (p : F.Ratio (insert a K) b c) (q : G.Ratio K b c) (z : G.Monic (insert a K) b)
    (de : d+(c-b) ≤ e) (i) (x) :
    mpop g K e i (fun n => (p.op.map (stepbill de a r)).H (i-1) (x n)) =
      fun m => (q.op.map de).H i (mpop g K d i x m) := by
  ext m
  rw [mpop_apply, mpop_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => pop_ratio _ u p q z ..

end Op

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
