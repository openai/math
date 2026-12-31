module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools

/-!
# Vertical exactness at finite moduli

`BellTower.Tuned`: whenever reducing from km to m, kernel = m multiples = k-torsion.
At the coefficient level direct, transported through Cadre by vertical exactness.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Function

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {k m : ℕ}

public structure StrumRes (m : ℕ) (red : A → B) : Prop where
  surj : Surjective red
  ker : Exact (m • ·) red

public structure Strum (k m : ℕ) (red : A → B) : Prop extends StrumRes m red where
  tor : Exact (m • ·) (fun x : A => k • x)

omit [AddCommGroup A] in
private theorem square {C : Type} {f : C → A} {g : A → B}
    (h : Exact f g) :
    Exact (Prod.map f f) (Prod.map g g) := by
  rintro ⟨x, y⟩
  rw [Prod.ext_iff]
  change (_ ∧ _) ↔ ∃ _ : C × C, _
  simp [h x, h y]

public theorem StrumRes.pair {red : A → B} (h : StrumRes m red) :
    StrumRes m (Prod.map red red) :=
  ⟨h.surj.prodMap h.surj, square h.ker⟩

public theorem Strum.pair {red : A → B} (h : Strum k m red) :
    Strum k m (Prod.map red red) :=
  ⟨h.toStrumRes.pair, square h.tor⟩

private theorem strum_zmod (k m : ℕ) [NeZero k] :
    Strum k m (ZMod.castHom (dvd_mul_left m k) (ZMod m)) := by
  let f := ZMod.castHom (dvd_mul_left m k) (ZMod m)
  have ker : Exact (m • ·) f := by
    intro x
    constructor
    · obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rintro ⟨b, rfl⟩
      exact ⟨b, by beta_reduce; rw [Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]⟩
    · rintro ⟨y, rfl⟩
      rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine ⟨⟨ZMod.castHom_surjective _, ker⟩, fun x => ?_⟩
  rw [← ker]
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  beta_reduce
  rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul, mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne k)]

public structure BellTower.Tuned {E : Point} (T : BellTower E) : Prop where
  strum (k m : ℕ) [NeZero k] [NeZero m] : Strum k m (T.red (dvd_mul_left m k))

namespace Studio.Cadre

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {D : Cadre K} (d : ℕ →₀ Pole K)

private theorem strum (h : D.Vertical) {U V : Coef} {f : U →+ V}
    (s : Strum k m f) :
    Strum k m (D.xmap f d) := by
  have pres : Spools.PreservesSES (fun U => .of D.E.R (D.X U d)) (fun f => D.xmap f d) :=
    fun {_ _ _} f g a b c => h f g a b c d
  have comp {U V W : Coef} (g : V →+ W) (f : U →+ V) :
      D.xmap (g.comp f) d = (D.xmap g d).comp (D.xmap f d) :=
    LinearMap.ext fun x => Subtype.ext <| DFunLike.congr_fun (D.map_comp g f) x.val
  let mul (n : ℕ) := n • AddMonoidHom.id U
  have eq (n : ℕ) : ⇑(D.xmap (mul n) d) = fun x => n • x := by
    let a : (U →+ U) →+ (D.M U →ₗ[D.E.R] D.M U) := .mk' D.map D.map_add
    funext x
    apply Subtype.ext
    change a (n • _) x.val = _
    rw [map_nsmul, show a _ = _ from D.map_id U]; rfl
  refine ⟨⟨pres.surjective f s.surj, ?_⟩, ?_⟩
  · rw [← eq]
    exact pres.exact comp (mul m) f s.ker
  · rw [← eq, ← eq]
    exact pres.exact comp (mul m) (mul k) s.tor

public theorem Vertical.tuned_piano (h : D.Vertical) : (D.piano d).Tuned :=
  ⟨fun k m _ _ => strum d h (strum_zmod k m)⟩

public theorem Vertical.tuned_tower (h : D.Vertical) : (D.tower d).Tuned :=
  ⟨fun k m _ _ => strum d h (strum_zmod k m).pair⟩

end Studio.Cadre

namespace BellTower

variable {E : Point}

/-- Surjective systems of subsets have full lifts, by factorial chain. -/
public theorem ascend (T : BellTower E) (s : ∀ n [NeZero n], Set (T.V n))
    (red : ∀ {k n} [NeZero k] [NeZero n] (h : k ∣ n), T.red h '' s n = s k)
    {m : ℕ} [NeZero m] {x} (hx : x ∈ s m) :
    ∃ y : T.Full, T.proj m y = x ∧ ∀ n [NeZero n], T.proj n y ∈ s n := by
  let f (i : ℕ) := m * i.factorial
  have : ∀ i, NeZero (f i) := fun i => ⟨mul_ne_zero (NeZero.ne _) (Nat.factorial_pos i).ne'⟩
  have mono {i j} (h : i ≤ j) : f i ∣ f j :=
    mul_dvd_mul_left m (Nat.factorial_dvd_factorial h)
  have high (i) [NeZero i] : i ∣ f i :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (NeZero.pos i) le_rfl) m
  have lm : m ∣ f 0 := dvd_mul_right ..
  have step (i) (a : s (f i)) :
      ∃ b : s (f (i + 1)), T.red (mono (Nat.le_succ _)) b.val = a.val := by
    rcases a with ⟨a, h⟩
    rw [← red (mono (Nat.le_succ i))] at h
    exact ⟨⟨_, h.choose_spec.1⟩, h.choose_spec.2⟩
  rw [← red lm] at hx
  obtain ⟨x₀, h₀, e⟩ := hx
  let z : ∀ i, s (f i) := Nat.rec ⟨x₀, h₀⟩ (fun i a => (step i a).choose)
  have map {i j} (h : i ≤ j) : T.red (mono h) (z j).val = (z i).val := by
    induction j, h using Nat.le_induction with
    | base => rw [T.red_self]
    | succ j h ih =>
      have hs : T.red (mono (Nat.le_succ j)) (z (j + 1)).val = (z j).val :=
        (step j (z j)).choose_spec
      rw [← T.red_red (mono h) (mono (Nat.le_succ j)), hs, ih]
  let y : T.Full := T.assemble (fun n _ => T.red (high n) (z n).val)
    (by
      intro k n _ _ h
      rw [← map (Nat.le_of_dvd (NeZero.pos n) h), T.red_red, T.red_red])
  refine ⟨y, ?_, fun n _ => ?_⟩
  · unfold y
    rw [T.proj_assemble]
    rw [← T.red_red lm (mono (Nat.zero_le m)), map (Nat.zero_le m)]
    exact e
  · unfold y
    rw [T.proj_assemble]
    rw [← red (high n)]
    exact ⟨_, (z n).property, rfl⟩

namespace Tuned

variable {T : BellTower E} (u : T.Tuned)
include u

public lemma finite_res {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    StrumRes m (T.red h) := by
  obtain ⟨k, e⟩ := dvd_iff_exists_eq_mul_left.mp h
  subst n
  have : NeZero k := ⟨left_ne_zero_of_mul (NeZero.ne (k * m))⟩
  exact (u.strum k m).toStrumRes

private lemma cancel (k m : ℕ) [NeZero k] [NeZero m] {x y : T.V (k * m)}
    (h : k • x = k • y) :
    T.red (dvd_mul_left m k) x = T.red (dvd_mul_left m k) y := by
  rw [← sub_eq_zero, ← map_sub, (u.strum k m).ker, ← (u.strum k m).tor]
  beta_reduce
  rw [smul_sub, h, sub_self]

public lemma free (k : ℕ) [NeZero k] :
    Injective (fun x : T.Full => k • x) := by
  intro x y h
  apply T.ext
  intro m _
  rw [← T.red_proj (dvd_mul_left m k), ← T.red_proj (dvd_mul_left m k)]
  apply u.cancel
  beta_reduce at h
  rw [← map_nsmul, ← map_nsmul, h]

public lemma res (k : ℕ) [NeZero k] : StrumRes k (T.proj k) where
  surj x := by
    obtain ⟨y, e, -⟩ := T.ascend (fun _ _ => Set.univ)
      (fun h => Set.image_univ.trans (u.finite_res h).surj.range_eq) (Set.mem_univ x)
    exact ⟨y, e⟩
  ker x := by
    constructor
    · intro h
      have aux (m) [NeZero m] : ∃ z, k • z = T.proj (k * m) x := by
        apply ((u.finite_res (dvd_mul_right k m)).ker _).mp
        rwa [T.red_proj]
      choose z hz using aux
      -- Unique reduction to level m after dividing k at level k*m.
      let y : T.Full := T.assemble (fun m _ => T.red (dvd_mul_left m k) (z m))
        (by
          intro m n _ _ d
          rw [T.red_red, ← T.red_red (dvd_mul_left m k) (mul_dvd_mul_left k d)]
          apply u.cancel
          rw [← map_nsmul, hz, hz, T.red_proj])
      refine ⟨y, T.ext fun m _ => ?_⟩
      unfold y
      rw [map_nsmul, T.proj_assemble]
      rw [← map_nsmul, hz, T.red_proj]
    · rintro ⟨y, rfl⟩
      rw [← T.red_proj (dvd_mul_right k k), (u.strum k k).ker]
      exact ⟨_, (map_nsmul (T.proj _) _ _).symm⟩

end Tuned
end BellTower

end OAI.NumberTheory.Langlands.BlochKato.TP
