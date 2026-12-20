module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.RigTasks
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Seed
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Unfreeze
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Arranging the permanent trial axes

Supplies permanent rigs from the finite engine and the unfreezing
theorem. Prescribes the pairwise disjoint draw schedule, the vertical
width at each step of unfreezing, and the compensating neutral object.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Trials

open HMat Filter

variable {A : HMat ℕ} {s : Finset ℕ}

public lemma volume_product (ha : A.DP s) :
    (A.restr s).detP = ∏ i ∈ s, A.diagonal i := by
  rw [ha.pd.restr.detP_eq, ha.diag.restr_eq, HMat.det_diag]
  calc
    _ = ∏ i : s, A.diagonal i :=
      Finset.prod_congr rfl fun i _ => abs_of_pos (ha.pos i.property)
    _ = _ := Finset.prod_attach ..

namespace Draw

variable (t : Draw)

lemma dp_vertical : t.vertical.DP {t.y} :=
  (DP.diagId _).rat_smul t.w.a_pos

lemma vertical_y : t.vertical.diagonal t.y = t.w.a := by
  rw [vertical, diagonal_rat_smul, diagonal_diagId, ite_eq_left (by simp)]
  simp

end Draw

private lemma ahead_aux {y : ℕ → Finset ℕ} {d : ℕ → Draw}
    (hr : Run (y 0) d) (ins : ∀ j, y (j+1) = insert (d j).y (y j))
    {j n : ℕ} (h : j ≤ n) :
    Disjoint (y j) (d n).supp := by
  induction j with
  | zero => exact hr.disjoint n
  | succ j ih =>
      rw [ins, Finset.disjoint_insert_left]
      have hj : j < n := h
      exact ⟨Finset.disjoint_left.mp (hr.pair hj.ne) (d j).y_supp, ih hj.le⟩

namespace Rig

public section

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
    {j : ℕ}

lemma axes_mono (j) : r.y j ⊆ r.y (j+1) := by
  rw [r.insert_axis]
  exact Finset.subset_insert ..

lemma ahead (j) : Disjoint (r.y j) (r.draw j).supp :=
  ahead_aux r.run r.insert_axis le_rfl

lemma y_fresh (j) : (r.draw j).y ∉ r.y j :=
  Finset.disjoint_right.mp (r.ahead j) (r.draw j).y_supp

lemma dp_grow (ha : A.DP (r.y j)) :
    (r.grow j A).DP (r.y (j+1)) := by
  rw [r.insert_axis, ← Finset.singleton_union]
  exact (r.draw j).dp_vertical.add_union ha

lemma diagonal_grow {i} (hi : i ∈ r.y j) (A : HMat ℕ) :
    (r.grow j A).diagonal i = A.diagonal i := by
  have hn : i ≠ (r.draw j).y := by rintro rfl; exact r.y_fresh j hi
  rw [grow, diagonal_add, (r.draw j).dp_vertical.on.diagonal_eq_zero (by simpa), zero_add]

lemma draw_at (ha : A.DP (r.y j)) :
    (r.draw j).At (r.y (j+1)) (r.grow j A) where
  y := by rw [r.insert_axis]; exact Finset.mem_insert_self ..
  extra := by
    rw [r.insert_axis, Finset.disjoint_insert_left]
    exact ⟨(r.draw j).y_avoid, (r.ahead j).mono_right (r.draw j).extra_supp⟩
  coord := by
    rw [grow, diagonal_add, ha.on.diagonal_eq_zero (r.y_fresh j), add_zero, Draw.vertical_y]
  dp := r.dp_grow ha

lemma grow_at {t : Draw} (ht : t.At (r.y j) A) (hd : Disjoint (r.draw j).supp t.supp) :
    t.At (r.y (j+1)) (r.grow j A) where
  y := r.axes_mono _ ht.y
  extra := by
    rw [r.insert_axis, Finset.disjoint_insert_left]
    exact ⟨fun h => Finset.disjoint_left.mp hd (r.draw j).y_supp (t.extra_supp h), ht.extra⟩
  coord := (r.diagonal_grow ht.y A).trans ht.coord
  dp := r.dp_grow ht.dp

lemma game (ha : A.DP (r.y j)) (B w) :
    (r.arena (j+1) (r.grow j A) B w).Game (Armed r.K) (r.draw j) :=
  ⟨r.armed _, r.draw_at ha⟩

lemma rho (ha : A.DP (r.y j)) :
    ((r.q j).rf A).ρ = ∏ i ∈ r.y j, A.diagonal i := by
  have h : (r.q j).Full (r.y j) 1 r.K := (r.armed j).full
  rw [PacketRF.rf, W.rho_rf, h.wall.rk ha.wallPD.valid, one_mul, volume_product ha]

lemma draw_injective : Function.Injective r.draw := by
  intro n m he
  by_contra h
  exact Finset.disjoint_left.mp (r.run.pair h) (r.draw n).y_supp (by rw [he]; exact Draw.y_supp _)

lemma repeat_width (j) (w : Width) : ∃ᶠ n in atTop, (r.draw (j+n)).w = w := by
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨m, hm, e⟩ := frequently_atTop.mp (r.run.repeat_width w) (j+N)
  exact ⟨m-j, by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩

/-- Extra trial against a fresh horizontal axis. -/
lemma has_extra (ha : A.DP (r.y 0)) {i k} (hi : i ∈ r.y 0) (hk : k % 8 = 0)
    (w : Width) (hw : A.diagonal i = w.a) :
    ∃ t : Draw, r.Extra A t ∧ t.y = i ∧ t.z = k ∧ t.w = w := by
  have hy := r.axes.mod i hi
  have fresh : k ∉ r.y 0 := by intro h; have := r.axes.mod k h; omega
  obtain ⟨t, fit, rfl, rfl, rfl, zs⟩ := exists_extra_draw hi fresh
    (ite_eq_left (by omega)) (ite_eq_left (by omega)) w
  refine ⟨t, ⟨⟨fit, hw, ha⟩, ?_⟩, rfl, rfl, rfl⟩
  intro j
  refine Finset.disjoint_left.mpr fun k h h' => ?_
  have := r.run.resid j k h
  rcases Finset.mem_insert.mp h' with rfl | h'
  · omega
  rcases Finset.mem_insert.mp h' with rfl | h'
  · omega
  have := zs k h'
  omega

end

public theorem supplyThm
    [BatchService] [C06.Transfer.Unfreeze] [PacketRF.VMarkSeed] : SupplyThm where
  supply {T} _ _ _ {W} _ _ _ {P} _ _ _ _ {Y K} h {s} hs := by
    -- Engine and schedule
    obtain ⟨o, ho⟩ := BatchService.engine P K (h.primes .E) h.good h.tagged
    obtain ⟨d, hd⟩ := exists_run s
    let y : ℕ → Finset ℕ := Nat.rec s fun j => insert (d j).y
    have ins (j) : y (j+1) = insert (d j).y (y j) := rfl
    have mono (j) : y j ⊆ y (j+1) := Finset.subset_insert ..
    have ne (j) : (y j).Nonempty := by
      cases j with
      | zero => exact hs.nonempty
      | succ j => exact Finset.insert_nonempty ..
    have axes (j) : ∀ i ∈ y j, color i = .E := by
      induction j with
      | zero =>
          intro i hi
          have := hs.mod i hi
          exact ite_eq_left (by omega)
      | succ j ih =>
          rw [ins, Finset.forall_mem_insert]
          exact ⟨(d j).ey, ih⟩
    have fresh (j) : y (j+1) \ y j = {(d j).y} := by
      have hj : (d j).y ∉ y j :=
        Finset.disjoint_right.mp (ahead_aux hd ins (le_refl j)) (d j).y_supp
      rw [ins]
      ext
      simp
      grind
    -- Apply unfreezing to the input packet supply
    have fit (j) :
        let t := y (j+1) \ y j
        let B := (d j).vertical
        (WallDom.rat t).Valid B ∧ B.PosDefOn t ∧ B.Diagonal ∧
          (B.restr t).detP * (ho.toExtern.bundle (d j)).rk = 1 := by
      rw [fresh]
      have hp := (d j).dp_vertical
      refine ⟨hp.wallPD.valid, hp.pd, hp.diag, ?_⟩
      rw [volume_product hp, Finset.prod_singleton, Draw.vertical_y, ← W.r_widen]
      change _ * W.r (o.x (d j)) = _
      rw [ho.rank, one_div, mul_inv_cancel₀ (Rat.cast_pos.mpr (d j).w.a_pos).ne']
    obtain ⟨q, m, wake, tower⟩ := C06.Transfer.Unfreeze.tower T
      (fun j => (d j).vertical) (fun j => ho.toExtern.bundle (d j)) (h.primes .E)
      mono fit fun j => h.supply _ (ne j) (axes j)

    exact ⟨{
      Y, K
      input := h
      o
      furnished := ho
      y
      draw := d
      run := hd
      axes := hs
      insert_axis := ins
      q, m
      marked j := (tower j).2.1
      armed j := ⟨(tower j).1.vmark_strong (tower j).2.1, axes j⟩
      wake
      iso j := (tower j).2.2.1
      intertwine j := (tower j).2.2.2
    }, rfl, rfl, rfl⟩

end Rig

end OAI.NumberTheory.BSD.RADCOM.Trials
