module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure.Rise

@[expose] public noncomputable section

/-!
# Frame system: assembly
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.PathMark.Crown.Figure

open Paint Plate CategoryTheory

variable {F : Type} [Field F] {a b m n : ℕ} {r d : ℤ}

namespace Frame

theorem plus (s : ℕ) (f : Arrow F a b) :
    frame ((VI.plus s).map f) =
      block (.std s b) (.std s a) (full F s) (frame f) := by
  apply Frame.ext
  change lin (VI.plusMat s f.mat) =
    (Shuffle.std s a).block _ (𝟙 _) (lin f.mat)
  apply (Shuffle.std s b).out
  · rw [Shuffle.block_fst, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : Fin (s + a) → F) => funext fun i => ?_)
    change ((VI.plusMat s f.mat).mulVec x) (i.castAdd b) = x (i.castAdd a)
    simp [VI.plusMat, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply]
  · rw [Shuffle.block_snd]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : Fin (s + a) → F) => funext fun i => ?_)
    change ((VI.plusMat s f.mat).mulVec x) (Fin.natAdd s i) =
      f.mat.mulVec (x ∘ Fin.natAdd s) i
    simp [VI.plusMat, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

end Frame

def sig (F : Type) [Field F] (s : ℕ) : Op (fan F) (fan F) (VI.plus s) where
  app := suspend s
  natural f x := by
    rw [pull_eq, pull_eq, Frame.plus]
    exact suspend_fetch ..

theorem pure_suspend (s : ℕ) {x : Vault F a} (hx : bi.Pure x r d) :
    bi.Pure (suspend s x) (r + s) d :=
  (pure_mix _ pure_pillar hx).change (add_comm ..) (zero_add _)

theorem sig_maps (s : ℕ) (v : VI F) :
    (action v).Maps (action ((VI.plus s).obj v)) (sig F s).app s where
  map_pure := pure_suspend _
  map_act := suspend_act _
  map_δ x := by
    change mix _ _ (δv x) = δv (mix _ (pillar F s) x)
    rw [leibniz, pure_pillar.sign_eq]
    simp

theorem erase_suspend (s : ℕ) {x : Vault F a} (hx : bi.Pure x n 0) (hm : mass x = 1) :
    erase (suspend s x) = dot (summit F (n + s)) :=
  erase_vertex ((pure_suspend s hx).change (Nat.cast_add ..).symm rfl)
    ((suspend_mass ..).trans hm)

theorem enter_mint (h : a + b = m) (y : Raw F b 0) :
    suspend a (mint y) = mint (rise h y) :=
  mix_mint ..

theorem cure_rise (h : a + b = m) (y : Raw F b 0) :
    cure (rise h y) = rise h (cure y) := by
  simp [rise, cure_blend]

theorem cycle_cure {x : Raw F n a} (h : δv (mint x) = 0) : bd (cure x) = 0 := by
  rw [δv_mint, ← map_zero (mint (F := F) (r := n) (b := a)), mint_inj] at h
  simpa [cure_bd] using h

variable [CharZero F]

theorem enter_qi :
    (ring F).QI ((bell F).fiber ⟨a⟩) (suspend a) a r := by
  intro y x d hy hx hx' hy'
  by_cases hr : r < 0
  · rw [pure_short hy (by simpa), pure_short hx (by omega)]
    exact ⟨0, 0, .zero, .zero, map_zero _, by simp⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = n := ⟨r.toNat, by omega⟩
  change δv x = suspend a y at hx'
  obtain ⟨y, ky, rfl⟩ := pure_rep hy
  obtain ⟨x, kx, rfl⟩ := pure_rep (hx.change (Nat.cast_add ..).symm rfl)
  rw [δv_mint, enter_mint (Nat.add_comm a n) y, mint_inj, cure_bd, cure_rise] at hx'
  obtain ⟨w, z, hw, hz, hw', hz'⟩ := rise_cone _ kx.cure ky.cure hx' (cycle_cure hy')
  refine ⟨mint w, mint z, pure_mint hw, (pure_mint hz).change (Nat.cast_add ..) rfl, ?_, ?_⟩
  · change δv _ = _
    rw [δv_mint, hw', mint_cure]
  · change suspend a (mint w) + δv (mint z) = mint x
    rw [enter_mint (Nat.add_comm a n) w, δv_mint z, hz', map_sub, mint_cure, add_sub_cancel]

theorem fill {x : Vault F a} (hx : bi.Pure x a d) (hx' : δv x = 0) (m : mass x = 0) :
    ∃ y, bi.Pure y a (d + 1) ∧ δv y = x := by
  obtain ⟨x, kx, rfl⟩ := pure_rep hx
  rw [mass_mint] at m
  obtain ⟨y, hy, hy'⟩ := full_fill kx.cure (cycle_cure hx') m
  exact ⟨_, pure_mint hy, by rw [δv_mint, hy', mint_cure]⟩

/-- The normalized cube frame system. -/
def carillon (F : Type) [Field F] [CharZero F] : Carillon F where
  toBelfry := bell F
  rk_eq _ := rfl
  width_zero := zero_width
  α := Token F 0
  A := ring F
  tip := tip
  action := action
  pull_act f x y := by
    change (fan F).pull f (act _ _) = act ((fan F).pull f x) y
    rw [pull_eq]
    exact fetch_act (Frame.frame f) x y
  enter v := suspend v.rank
  enter_maps v := sig_maps v.rank ⟨0⟩
  enter_qi _ _ := enter_qi
  bare_enter _ _ := erase_suspend _ pure_unit mass_unit
  σ := sig F
  σ_maps := sig_maps
  bare_σ s n := by
    let t : Token F n := ⟨summit F n, 𝟙 _⟩
    change erase (suspend s (dot t)) = dot (summit F (s + n))
    conv_rhs => rw [Nat.add_comm]
    exact erase_suspend s (bi.pure_dot t) ((mass_dot _).trans (_root_.ite_eq_left rfl))

end BSD.P6.PathMark.Crown.Figure

/-!
# Lift augmented diagrams of full width to frame chains

Vertical cubes give the frame system a strictly associative rank
algebra with central stabilization. The theorem `exists_carillon`
supplies such a frame system over any field of characteristic zero.
-/

namespace BSD.P6.PathMark.Crown

open Paint Plate

namespace Figure

variable {F : Type} [Field F] {a r : ℕ} {m k d : ℤ}

theorem mass_positive_degree {x : Vault F a} (hx : bi.Pure x r d) (hd : 0 < d) : mass x = 0 := by
  induction hx using Over.ind with
  | atom t h =>
    have e : (t.1.2.n : ℤ) = d := h.2
    rw [mass_dot, _root_.ite_eq_right (by omega)]
  | _ => simp_all

variable (u : Request F r m)

structure Good (f : Op u.T.toFan (fan F)) (i : u.T.Cell) : Prop where
  pure : bi.Pure (f.row i) r (u.T.deg i)
  aug : mass (f.row i) = u.t i
  chain : δv (f.row i) = f.app (u.T.δ.row i)

/-- Apply lower-degree data to the attaching cycle. -/
theorem boundary (f : Op u.T.toFan (fan F)) (i)
    (hf : ∀ j, u.T.deg j = u.T.deg i - 1 → Good u f j) :
    bi.Pure (f.app (u.T.δ.row i)) r (u.T.deg i - 1) ∧
    mass (f.app (u.T.δ.row i)) = 0 ∧
    δv (f.app (u.T.δ.row i)) = 0 := by
  refine ⟨f.on (K := fun t => (t.1 : ℤ) = r ∧ (t.2.n : ℤ) = u.T.deg i - 1)
    (u.T.deg_δ i) (fun j e => (hf j e).pure.change rfl e), ?_, ?_⟩
  · rw [← u.closed_t i]
    apply (u.T.deg_δ i).ind (p := fun x => mass (f.app x) = Free.lift u.t (u.T.bare x))
    · simp
    · intros; simp [*]
    · intros; simp [*]
    intro j e
    rw [f.app_dot, pull_eq]
    erw [mass_fetch, Fan.bare_dot, Free.lift_dot]
    exact (hf _ e).aug
  · refine Eq.trans (b := f.app (u.T.δ.app (u.T.δ.row i))) ?_
      (by rw [Operator.row, u.T.square, map_zero])
    apply (u.T.deg_δ i).ind (p := fun x => δv (f.app x) = f.app (u.T.δ.app x))
    · simp
    · intros; simp [*]
    · intros; simp [*]
    intro j e
    rw [f.app_dot, u.T.δ.app_dot, f.natural₀, pull_eq]
    exact (δv_fetch _ _).trans (congrArg (fetch _) (hf j.cell e).chain)

variable [CharZero F]

theorem lift_row (f : Op u.T.toFan (fan F)) (i)
    (hf : ∀ j, u.T.deg j = u.T.deg i - 1 → Good u f j) :
    ∃ y : Vault F (u.T.width i).rank, bi.Pure y r (u.T.deg i) ∧ mass y = u.t i ∧
      δv y = f.app (u.T.δ.row i) := by
  obtain ⟨hp, hm, hz⟩ := boundary u f i hf
  obtain ⟨y, hy, hy'⟩ := fill (hp.change (by rw [u.rank]) rfl) hz hm
  rw [sub_add_cancel] at hy
  by_cases e : u.T.deg i = 0
  · exact ⟨y + (u.t i - mass y) • pillar F _,
      (hy.add ((pure_pillar.change rfl e.symm).smul _)).change
        (congrArg _ (u.rank i)) rfl, by simp, by simp [hy']⟩
  · have h0 : u.t i = 0 := not_ne_iff.mp fun c => e (u.deg_t i c)
    exact ⟨y, hy.change (congrArg _ (u.rank i)) rfl,
      (mass_positive_degree hy ((u.degrees i).1.lt_of_ne (Ne.symm e))).trans h0.symm, hy'⟩

theorem through (k : ℕ) :
    ∃ f : Op u.T.toFan (fan F), ∀ i, u.T.deg i < k → Good u f i := by
  induction k with
  | zero =>
    exact ⟨Operator.ofRow fun _ => 0,
      fun i h => (h.not_ge (u.degrees i).1).elim⟩
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    have this (i) : ∃ y : (fan F).Val (u.T.width i),
        (u.T.deg i < k → y = f.row i) ∧
        (u.T.deg i < k.succ → bi.Pure y r (u.T.deg i) ∧ mass y = u.t i ∧
          δv y = f.app (u.T.δ.row i)) := by
      by_cases h : u.T.deg i < k
      · have g := hf i h
        exact ⟨f.row i, fun _ => rfl, fun _ => ⟨g.pure, g.aug, g.chain⟩⟩
      by_cases h' : u.T.deg i < k.succ
      · obtain ⟨y, hy⟩ := lift_row u f i (fun j e => hf j (by omega))
        exact ⟨y, fun l => absurd l h, fun _ => hy⟩
      · exact ⟨0, fun l => absurd l h, fun l => absurd l h'⟩
    choose row he hp using this
    let g : Op u.T.toFan (fan F) := Operator.ofRow row
    refine ⟨g, fun i h => ?_⟩
    have e (j) : g.row j = row j := Operator.ofRow_row ..
    obtain ⟨hy, hm, hy'⟩ := hp i h
    constructor <;> rw [e i]
    · exact hy
    · exact hm
    rw [hy']
    apply (u.T.deg_δ i).ind (p := fun x => f.app x = g.app x)
    · simp
    · intros; simp [*]
    · intros; simp [*]
    intro j d
    rw [f.app_dot, g.app_dot, e, he _ (by omega)]

theorem responds : (carillon F).Responds := by
  intro r m u
  obtain ⟨f, hf⟩ := through u ((2 * m - 2).toNat + 1)
  have h (i) : Good u f i := hf i (by have := u.degrees i; omega)
  refine ⟨⟨f, fun i => (h i).pure, fun i => (h i).chain, fun i => ?_⟩⟩
  exact (erase_coeff (h i).pure r).trans ((_root_.ite_eq_left rfl).trans (h i).aug)

end Figure

/-- A frame system admitting replies to all requests. -/
theorem exists_carillon (F : Type) [Field F] [CharZero F] :
    ∃ S : Carillon F, S.Responds :=
  ⟨Figure.carillon F, Figure.responds⟩

end BSD.P6.PathMark.Crown

end OAI.NumberTheory.BirchSwinnertonDyer
