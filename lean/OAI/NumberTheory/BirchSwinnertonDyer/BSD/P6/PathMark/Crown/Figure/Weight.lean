module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Belfry

@[expose] public noncomputable section

/-!
# Bigrading on normalized frames; block sum DG algebra
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure

open Paint Plate CategoryTheory

variable {F : Type} [Field F] {a b m n : ℕ} {r s d e : ℤ}

abbrev bi : Grade (Token F a) where
  rk t := t.1.1
  deg t := t.1.2.n

theorem pure_mint {x : Raw F n a} (hx : At d x) : bi.Pure (mint x) n d := by
  refine hx.ind ?_ ?_ ?_ ?_
  · rintro _ _ rfl
    rw [mint_dab]
    split
    · exact .atom ⟨rfl, rfl⟩
    · exact .zero
  · rw [map_zero]; exact .zero
  · intro _ _ u v; rw [map_add]; exact u.add v
  · intro _ _ u; rw [map_smul]; exact u.smul _

theorem pure_rep {x : Vault F a} (hx : bi.Pure x n d) :
    ∃ y : Raw F n a, At d y ∧ mint y = x := by
  induction hx using Over.ind with
  | atom t h =>
    obtain rfl : t.1.1 = n := Int.ofNat_inj.mp h.1
    obtain rfl : (t.1.2.n : ℤ) = d := h.2
    exact ⟨_, at_dab _, mint_unpack _⟩
  | zero => exact ⟨0, .zero, map_zero _⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨y, hy, rfl⟩ := ih
    obtain ⟨z, hz, rfl⟩ := jh
    exact ⟨_, hy.add hz, map_add ..⟩
  | smul _ _ _ ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    exact ⟨_, hy.smul _, map_smul ..⟩

theorem pure_short {x : Vault F a} (hx : bi.Pure x r d) (hr : r < a) : x = 0 :=
  hx.eq_zero (by
    rintro t ⟨rfl, -⟩
    exact hr.not_ge (Int.ofNat_le.mpr (VI.Hom.rank_le t.2)))

theorem pure_δv {x : Vault F a} (hx : bi.Pure x r d) :
    bi.Pure (δv x) r (d - 1) := by
  apply hx.map
  rintro t ⟨rfl, rfl⟩
  rw [← mint_unpack, δv_mint]
  exact pure_mint (at_dab _).bd

theorem pure_mix (i : Shuffle a b m) {x : Vault F a} {y : Vault F b}
    (hx : bi.Pure x r d) (hy : bi.Pure y s e) :
    bi.Pure (mix i x y) (r + s) (d + e) := by
  apply hx.map₂ hy
  rintro t ⟨rfl, rfl⟩ u ⟨rfl, rfl⟩
  rw [← mint_unpack, ← mint_unpack u, mix_mint rfl]
  exact (pure_mint (at_blend _ _ (at_dab _) (at_dab _))).change (Nat.cast_add ..) rfl

theorem leibniz (i : Shuffle a b m) (x : Vault F a) (y : Vault F b) :
    δv (mix i x y) =
    mix i (δv x) y + mix i (bi.sign x) (δv y) := by
  induction x using Free.ind with
  | atom t =>
    rw [bi.sign_dot, ← mint_unpack, map_smul, LinearMap.smul_apply]
    exact δv_mix _ (at_dab _) _
  | add _ _ u v =>
    simp [u, v]
    exact add_add_add_comm ..
  | _ => simp_all

theorem pure_pillar : bi.Pure (pillar F a) a 0 :=
  pure_mint (at_point _)

@[simp] theorem δv_pillar : δv (pillar F a) = 0 := by
  simp [pillar]

@[simp] theorem mass_pillar : mass (pillar F a) = 1 := by
  simp [pillar, mass_mint]

theorem pure_unit : bi.Pure (unit F n) n 0 :=
  pure_mint (at_point _)

@[simp] theorem mass_unit : mass (unit F n) = 1 := by
  simp [unit, mass_mint]

abbrev fan (F : Type) [Field F] : Fan F :=
  .of (fun t : Cell F => ⟨t.1⟩)

theorem pull_eq {a b : VI F} (f : a ⟶ b) :
    (fan F).pull f = fetch (Frame.frame f) := by
  rw [fetch, Frame.arrow_frame]
  rfl

abbrev erase : Vault F a →ₗ[ℚ] Free (Cell F) :=
  (fan F).bare (a := ⟨a⟩)

theorem erase_dot (t : Token F a) : erase (dot t) = dot t.1 :=
  Free.map_dot ..

theorem eq_summit (c : Cell F) (hc : (c.2.n : ℤ) = 0) :
    c = summit F c.1 := by
  obtain ⟨n, t⟩ := c
  rw [t.eq_vertex (Int.ofNat_inj.mp hc)]
  rfl

theorem zero_width (c : Cell F) (hc : c.1 = 0) : (c.2.n : ℤ) = 0 := by
  obtain ⟨_, t⟩ := c
  cases hc
  exact Int.ofNat_inj.mpr t.zero_rank

theorem erase_coeff {x : Vault F a} (hx : bi.Pure x r d) (k : ℕ) :
    erase x (summit F k) = if r = k then mass x else 0 := by
  classical
  induction hx using Over.ind with
  | atom t h =>
    obtain ⟨rfl, -⟩ := h
    rw [erase_dot, mass_dot]
    have : t.1 = summit F k ↔ t.1.1 = k ∧ t.1.2.n = 0 :=
      ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, by
        rintro ⟨rfl, h⟩
        exact eq_summit _ (by simp [h])⟩
    simp [dot, Finsupp.single_apply, this, ite_and]
  | _ => split <;> simp_all

theorem erase_vertex {x : Vault F a} (hx : bi.Pure x n 0) (hm : mass x = 1) :
    erase x = dot (summit F n) := by
  classical
  ext c
  by_cases e : summit F n = c
  · rw [← e, erase_coeff hx]; simp [hm, dot]
  · rw [dot, Finsupp.single_apply, _root_.ite_eq_right e]
    by_contra k
    obtain ⟨t, ht, ht'⟩ := of_coeff_ne k
    obtain rfl : t.1 = c := by
      by_contra h
      rw [erase_dot] at ht'
      simp [dot, h] at ht'
    obtain rfl : t.1.1 = n := Int.ofNat_inj.mp (hx _ ht).1
    exact e (eq_summit _ (hx _ ht).2).symm

abbrev diff (F : Type) [Field F] : Op (fan F) (fan F) where
  app := δv
  natural f x := by rw [pull_eq]; exact δv_fetch ..

theorem pure_row (c : Cell F) :
    bi.Pure ((diff F).row c) c.1 (c.2.n - 1 : ℤ) :=
  pure_δv (bi.pure_dot ⟨c, 𝟙 _⟩)

abbrev bell (F : Type) [Field F] : Belfry F where
  toFan := fan F
  deg c := c.2.n
  δ := diff F
  square := δv_δv
  deg_δ c i h := (pure_row c i h).2
  rk c := c.1
  rk_δ c i h := (pure_row c i h).1
  le_rk _ := le_rfl
  deg_nonneg c := Int.natCast_nonneg _
  vertex := summit F
  deg_vertex _ := rfl
  rk_vertex _ := rfl
  width_vertex _ := rfl
  eq_vertex := eq_summit
  vertex_δ c n := by
    refine (erase_coeff (pure_row c) n).trans ?_
    split
    · exact mass_δv _
    · rfl

abbrev ring (F : Type) [Field F] : Alg (Token F 0) where
  toD := (bell F).fiber ⟨0⟩
  mul := act
  u := unit F
  assoc := act_assoc
  δ_mul := leibniz _
  mul_pure := pure_mix _
  u_pure _ := pure_unit
  u_mul_u := unit_mul_unit
  mul_u_zero := act_zero_rank
  mul_u_comm x n := (unit_comm _ _).symm
  δ_u n := by change δv _ = _; simp [unit]

theorem tip : (ring F).Tip where
  rk_nonneg t := Int.natCast_nonneg _
  deg_nonneg t := Int.natCast_nonneg _
  deg_eq_zero h := zero_width _ (Int.ofNat_inj.mp h)
  span := by
    intro n x hx
    induction hx using Over.ind with
    | atom t h =>
      obtain rfl : t.1.1 = n := Int.ofNat_inj.mp h.1
      refine ⟨1, ?_⟩
      rw [one_smul]
      change dot t = unit _ _
      rw [unit, mint_point]
      congr 1
      exact Sigma.ext (eq_summit _ h.2) (heq_of_eq (Subsingleton.elim ..))
    | zero => exact ⟨0, (zero_smul ..).symm⟩
    | add _ _ _ _ u v =>
      obtain ⟨_, rfl⟩ := u
      obtain ⟨_, rfl⟩ := v
      exact ⟨_, (add_smul ..).symm⟩
    | smul _ _ _ u =>
      obtain ⟨_, rfl⟩ := u
      exact ⟨_, (mul_smul ..).symm⟩
  nonboundary := by
    intro n x _ h
    change δv x = unit F n at h
    apply_fun mass at h
    simp at h

abbrev action (v : VI F) : Action ((bell F).fiber v) (ring F) where
  act := act
  assoc := act_assoc
  act_u_zero := act_zero_rank
  act_pure := pure_mix _
  δ_act := leibniz _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Figure
