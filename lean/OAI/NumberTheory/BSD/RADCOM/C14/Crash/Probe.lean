module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Cluster
public import OAI.NumberTheory.ShaFiniteness.Thermal.Interface

/-!
# Thermal collision at a unit batch

Arrange a unit-variance batch with regular rows by repetition of
small independent copies. Round to a probe with admissible fresh
copies, using the cluster invariant. Then invoke packing.

Compare `OAI.NumberTheory.ShaFiniteness.Edge.{Stars,Cluster,Packing}`;
the setup of packing input is adapted from there.
-/

public section
noncomputable section
open Filter Topology
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Edge
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
universe u

variable {ι : Type} {L : Type u} [RankLat L] {T : Arena ι L}
variable {π : Equiv.Perm ℕ} {e : RIso L L} {A B : Set ℕ}
variable {c d : Load} {x y : F L} {p : Param} {η t : ℝ}
variable [Fintype ι] [Nonempty ι]

namespace Context
variable {g : T.Context p η}

/-- Variance attainable by a batch with regularity budget. -/
private def Affordable (g : T.Context p η) (V : ℝ) : Prop :=
  ∃ A c x, c.v = V ∧ g.Batch A c x ∧ ∀ l,
    Bnd 0 (T.row c x l) 1 (p.P*V) ∧ Bnd (T.row c x l) 0 1 (p.P*V)

private lemma free (g : T.Context p η) : g.Affordable 0 := by
  refine ⟨∅,0,0,Load.v_zero,g.zero_batch,fun l => ?_⟩
  rw [g.sound.row_zero,mul_zero,and_self]
  exact Bnd.self T.blk.normalized one_pos _

private lemma Affordable.add {V W} (hv : g.Affordable V) (hw : g.Affordable W) :
    g.Affordable (V+W) := by
  obtain ⟨A,c,x,hv,hx,h⟩ := hv
  obtain ⟨B,d,y,hw,hy,k⟩ := hw
  obtain ⟨π,hp,hd⟩ := swap_image hy.finite hx.finite.infinite_compl
  obtain ⟨e,he⟩ := g.sound.switch hp
  have dis := disjoint_compl_right.mono_right hd
  have hy' := hy.perm hp he
  refine ⟨_,_,_,?_,hx.add hy' dis,fun l => ?_⟩
  · rw [Load.v_add (hx.disj hy' dis),hv,Load.v_perm,hw]
  have u := (k l).1.run e
  have v := (k l).2.run e
  rw [run_zero,← he.row] at u v
  rw [hx.row_add hy' dis,mul_add,← zero_cadd (0 : F L)]
  exact ⟨(h l).1.indep_add u (zone_disj dis) (T.blk.on_zero _) (hx.row_on l)
      (T.blk.on_zero _) (hy'.row_on l),
    (h l).2.indep_add v (zone_disj dis) (hx.row_on l) (T.blk.on_zero _)
      (hy'.row_on l) (T.blk.on_zero _)⟩

private lemma Affordable.repeat_nat {V} (hv : g.Affordable V) (n : ℕ) :
    g.Affordable (n * V) := by
  induction n with
  | zero => simpa using g.free
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul]; exact ih.add hv

private lemma cheap (g : T.Context p η) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → g.Affordable (t^2) := by
  obtain ⟨A,c,x,hv,hx⟩ := g.exists_batch
  have h (l) : dist (T.row c x l) 0 ^ 2 < 2 * (1 * p.P) :=
    (hx.small hv l).trans (by linarith [p.P_pos])
  have u (l) := Bnd.eventually_of_capped (x := 0) (d := p.P) (by simp) (hx.row_cap l)
    T.blk.normalized (by rw [hx.row_len]; simp) zero_lt_one (by rw [dist_comm]; exact h l)
  have v (l) := Bnd.eventually_of_capped (hx.row_cap l) (by simp) T.blk.normalized
    (by rw [hx.row_len]; simp) zero_lt_one (h l)
  filter_upwards [eventually_all.mpr u,eventually_all.mpr v] with t ht kt pos
  refine ⟨_,_,_,by rw [Load.v_scale _ pos,hv,mul_one],hx.scale pos,fun l => ?_⟩
  rw [g.sound.scale_row pos,← dil_zero t]
  exact ⟨ht l pos.le, kt l pos.le⟩

lemma exists_regular (g : T.Context p η) :
    ∃ A c x, c.v = 1 ∧ g.Batch A c x ∧ ∀ l, Regular p (T.row c x l) := by
  have ht : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  obtain ⟨n,h,hn⟩ := ((ht.eventually g.cheap).and (eventually_gt_atTop 0)).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have k := (h (inv_pos.mpr (Real.sqrt_pos.mpr hn'))).repeat_nat n
  rw [inv_pow,Real.sq_sqrt hn'.le,mul_inv_cancel₀ hn'.ne'] at k
  obtain ⟨A,c,x,hv,hx,m⟩ := k
  simp only [mul_one] at m
  exact ⟨A,c,x,hv,hx,fun l => ⟨T.blk.normalized,hx.row_len l,(m l).1,(m l).2⟩⟩

lemma Batch.mesh_on (hx : g.Batch A c x) (l) :
    T.blk.On (zone A) (mesh p (T.row c x l)) :=
  mesh_cut _ _ _ CompleteSublattice.top_mem CompleteSublattice.bot_mem (hx.row_on l)

lemma Batch.mesh_radius (hx : g.Batch A c x) (hv : c.v = 1)
    (reg : ∀ l, Regular p (T.row c x l)) (i) :
    1 - 1 / p.P^1000 ≤ dist (mesh p (T.row c x none)) (mesh p (T.row c x (some i))) ^ 2 := by
  have h := dist_triangle4 (T.row c x none) (mesh p (T.row c x none))
    (mesh p (T.row c x (some i))) (T.row c x (some i))
  rw [dist_comm (mesh ..) (T.row c x (some i))] at h
  have k := (abs_le.mp (hx.radius hv i)).1
  have a : 8 * tol p ≤ 1 / p.P^1000 := by money
  have b : 8 * δ p ≤ 1 / p.P^1000 := by money
  have m := sq_nonneg (dist (mesh p (T.row c x none)) (mesh p (T.row c x (some i))) - 1)
  linarith only [h,k,a,b,m,(reg none).dist_mesh,(reg (some i)).dist_mesh]

lemma Batch.fresh (hx : g.Batch A c x) (hv : c.v = 1)
    (reg : ∀ l, Regular p (T.row c x l)) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 < w → g.Cluster A (w^2) (fun l => dil w (mesh p (T.row c x l))) := by
  have r (i) : dist (T.row c x none) (T.row c x (some i))^2 < 2 * (temp p / 2 * 10) := by
    have h := (abs_le.mp (hx.radius hv i)).2
    have k : 2 * tol p ≤ 1 := by money
    have u := pow_le_pow_left₀ dist_nonneg (show dist (T.row c x none) (T.row c x (some i)) ≤ 2
      by linarith) 2
    linarith [temp_half p]
  have k (i) := Bnd.eventually_of_capped (hx.row_cap none) (hx.row_cap (some i))
    T.blk.normalized (by simp only [hx.row_len]) (half_pos (temp_pos p)) (r i)
  filter_upwards [eventually_all.mpr k,eventually_all.mpr (fun l => (reg l).cost_mesh),
    ge_mem_nhds g.pos] with w low cost hw pos
  exact {
    nn := sq_nonneg w
    on l := (hx.mesh_on l).dil w
    cap _ := (mesh_cap p T.blk.normalized _).capped.dil w
    data := by
      refine ⟨_,_,_,Set.Subset.rfl,hx.scale pos,by rw [Load.v_scale _ pos,hv,mul_one],?_,?_⟩
      · intro i _
        rw [Load.scale_w _ pos]
        have hi : c.w i ≤ 1 := le_of_sq_le_sq (by simpa [hv] using c.w_sq i) zero_le_one
        exact (mul_le_of_le_one_right pos.le hi).trans hw
      simp only [g.sound.scale_row pos]
      exact ⟨(cost none pos.le).2, fun i => (cost (some i) pos.le).1, fun i => low i pos.le⟩
  }

/-- Collision on a stored unit batch, before rounding. -/
lemma collision [Thermal.Packing.{u}] (g : T.Context p η) :
    ∃ A c x i j, c.v = 1 ∧ g.Batch A c x ∧ i ≠ j ∧
      dist (T.endpoint c x i) (T.endpoint c x j) ≤ 2 / p.P^6 := by
  obtain ⟨A,c,x,hv,hx,reg⟩ := g.exists_regular
  obtain ⟨pool,hi,_,hd⟩ := infinite_parts Set.infinite_univ
  choose ρ hp ha using fun j => swap_image hx.finite (hi j)
  choose copy he using fun j => g.sound.switch (hp j)
  obtain ⟨ε,hε,fresh⟩ := Metric.eventually_nhds_iff.mp (hx.fresh hv reg)
  let slots (I : Set ℕ) := ⋃ j ∈ I, pool j
  have mono : Monotone slots := fun _ _ h => Set.biUnion_subset_biUnion_left h
  have sub {I} {j} (hj : j ∈ I) : ρ j '' A ⊆ slots I :=
    (ha j).trans (Set.subset_biUnion_of_mem hj)
  have disj {I J} (h : Disjoint I J) : Disjoint (slots I) (slots J) := by
    simp only [slots,Set.disjoint_iUnion_left]
    simp only [Set.disjoint_iUnion_right]
    exact fun _ hi _ hj => hd (h.ne_of_mem hi hj)
  let S : BlockSystem L := {
    total_eq := T.blk.total_eq
    lattice I := T.blk.lattice (zone (slots I))
    mono := T.blk.mono.comp (zone_mono.comp mono)
    indep h := T.blk.indep (zone_disj (disj h))
  }
  let X l := mesh p (T.row c x l)
  let inp : Thermal.Input p ι L := {
    S := S
    probe := X
    centered _ := mesh_len p T.blk.normalized _
    bounded _ := mesh_cap p T.blk.normalized _
    step _ := mesh_simple p _
    radius := hx.mesh_radius hv reg
    copy := copy
    copy_on j l := ((he j).on_zone (hx.mesh_on l)).mono (zone_mono (sub (Set.mem_singleton j)))
    adm V k Y := V ≤ p.P^2000 ∧ g.Cluster (slots (Set.Iio k)) V Y
    eta := ε / 2
    eta_pos := half_pos hε
    empty := ⟨pow_nonneg p.P_pos.le _, g.empty _⟩
    extend {V k Y j w} h hj pos hw hv := by
      have dis : Disjoint (Set.Iio k) ({j} : Set ℕ) := by simpa
      have lt : dist w 0 < ε := by rw [Real.dist_eq,sub_zero,abs_of_pos pos]; linarith
      have f := (fresh lt pos).perm (hp j) (he j)
      simp only [run_dil] at f
      exact ⟨hv, h.2.add f ((disj dis).mono_right (sub (Set.mem_singleton j)))
        (mono (Set.Iio_subset_Iio (by omega))) (sub (Nat.lt_succ_self j))⟩
    data h := ⟨h.2.nn,h.2.on,h.2.cap,h.2.witness h.1⟩
  }
  obtain ⟨i,j,hij,h⟩ := Thermal.Packing.collision inp g.card
  change dist (X (some i)) (X (some j)) ≤ _ at h
  refine ⟨A,c,x,i,j,hv,hx,hij,(dist_triangle4 _ (X (some i)) (X (some j)) _).trans
    ((add_le_add (add_le_add (reg (some i)).dist_mesh h)
      ((dist_comm ..).trans_le (reg (some j)).dist_mesh)).trans ?_)⟩
  have k : 2 * δ p ≤ 1 / p.P^6 := by money
  linear_combination k

end Context

end OAI.NumberTheory.BSD.RADCOM.C14.Crash.Arena
