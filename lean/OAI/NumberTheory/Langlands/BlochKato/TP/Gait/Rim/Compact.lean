module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Compactness of mesh conditions

Existentials on Stone modules with conjunctions (also infinite),
tested under variable equivariant substitutions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Rim

open Studio Point

variable {E : Point}

section
variable {X Y : Type} [MulAction E.M X] [MulAction E.M Y]

private lemma ex {p : X → Y → Prop} (h : E.Compact {t : X × Y | p t.1 t.2}) :
    E.Compact {x | ∃ y, p x y} := by
  convert h.image (f := Prod.fst) (fun _ _ => rfl)
  ext x
  simp

private lemma met (sx : E.Stone X) {p q : X → Prop}
    (h : E.Compact {x | p x}) (k : E.Compact {x | q x}) :
    E.Compact {x | p x ∧ q x} :=
  sx.inter h k

private lemma every (sx : E.Stone X) {I : Sort*} {p : X → I → Prop}
    (h : ∀ i, E.Compact {x | p x i}) :
    E.Compact {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact sx.iInter h

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  (R : Rim K E) {J : Type} [Fintype J]
  (s : Signal K) (m q : ℕ)
  (c : Light.Comb K) (σ : J → J → c.I → ℤ)

structure Sound : Prop where
  stone (d) : E.Stone (R.wire d)
  lattice (d) : E.Compact (R.L d : Set (R.wire d))
  ball (d r) : E.Compact (R.ball d r)

variable {X : Type} [AddCommGroup X] [Module E.R X]
  (h : Sound R)

include h

private lemma seat (sx : E.Stone X) {d} (f : X →ₗ[E.R] R.wire d) :
    E.Compact {x | f x ∈ R.L d} :=
  sx.preimage (h.stone _) (E.equivar_linearMap f) (h.lattice _)

private lemma rest (sx : E.Stone X) {d} (f : X →ₗ[E.R] R.wire d) (r : ℝ) :
    E.Compact {x | f x ∈ R.ball d r} :=
  sx.preimage (h.stone _) (E.equivar_linearMap f) (h.ball _ _)

/-- Package one more witness. -/
private lemma busy (sx : E.Stone X) {d} {p : X → R.wire d → Prop}
    (k : E.Compact {t : X × R.wire d | p t.1 t.2}) :
    E.Compact {x | ∃ y ∈ R.L d, p x y} := by
  have s := sx.prod (h.stone d)
  exact ex (met s (seat R h s (.snd ..)) k)

local notation "a1" => LinearMap.fst E.R _ _
local notation "a2" => LinearMap.snd E.R _ _

private lemma compact_payroll (sx : E.Stone X) {v} (d e)
    (z : X →ₗ[E.R] R.wire v) :
    E.Compact {x | R.Payroll m v d e (z x)} := by
  have sy := sx.prod (h.stone v)
  have st := sy.prod (h.stone d)
  have su := st.prod (h.stone e)
  refine busy R h sx (busy R h sy (busy R h st ?_))
  let f : ((X × R.wire v) × R.wire d) × R.wire e →ₗ[E.R] R.wire v :=
    z ∘ₗ a1 ∘ₗ a1 ∘ₗ a1 -
      (R.rise d v ∘ₗ a2 ∘ₗ a1 + R.rise e v ∘ₗ a2 + m • (a2 ∘ₗ a1 ∘ₗ a1))
  convert! su.ker (h.stone _) f
  ext x
  rw [Set.mem_ofPred_eq, ← sub_eq_zero]
  rfl

private lemma compact_lands (sx : E.Stone X) (tests)
    (z : X →ₗ[E.R] R.wire s.v) :
    E.Compact {x | R.Lands s m tests (z x)} :=
  every sx fun _ => every sx fun _ => every sx fun _ => compact_payroll R m h sx _ _ z

omit [Fintype J] in
private lemma compact_tooth (sx : E.Stone X) (i j : J)
    (b : X →ₗ[E.R] R.wire s.b) (z : X →ₗ[E.R] R.wire s.v) :
    E.Compact {x | R.Tooth s m c σ i j (b x) (z x)} := by
  refine met sx (seat R h sx z) (every sx fun t => ?_)
  exact compact_lands R s m h sx _ (z - σ i j t • (R.rise s.b s.v ∘ₗ b))

private lemma compact_fastens (sx : E.Stone X) (i : J)
    (a : X →ₗ[E.R] R.wire s.a) (b : X →ₗ[E.R] J → R.wire s.b)
    (e : X →ₗ[E.R] R.wire s.v) :
    E.Compact {x | R.Fastens s m q c σ i (a x) (b x) (e x)} := by
  have sy := sx.prod (Stone.pi fun _ : J => h.stone s.v)
  have st := sy.prod (h.stone s.g)
  have su := st.prod (h.stone s.w)
  refine ex (met sy (every sy fun j => ?_) (busy R h sy (busy R h st ?_)))
  · exact compact_tooth R s m c σ h sy i j
      (LinearMap.proj j ∘ₗ b ∘ₗ a1) (LinearMap.proj j ∘ₗ a2)
  · let z : (J → R.wire s.v) →ₗ[E.R] R.wire s.v :=
      { toFun := fun t => ∑ j, t j
        map_add' := fun _ _ => Finset.sum_add_distrib
        map_smul' := by intros; simp [Finset.smul_sum] }
    exact compact_lands R s m h su _
      (q • (R.rise s.a s.v ∘ₗ a ∘ₗ a1 ∘ₗ a1 ∘ₗ a1) -
        z ∘ₗ a2 ∘ₗ a1 ∘ₗ a1 - R.rise s.g s.v ∘ₗ a2 ∘ₗ a1 -
        R.rise s.w s.v ∘ₗ a2 - e ∘ₗ a1 ∘ₗ a1 ∘ₗ a1)

private lemma compact_linked (sx : E.Stone X) (radius : ℝ)
    (a : X →ₗ[E.R] J → R.wire s.a) (b : X →ₗ[E.R] J → R.wire s.b) :
    E.Compact {x | R.Linked s m q c σ radius (a x) (b x)} := by
  have sy := sx.prod (h.stone s.v)
  refine every sx fun i => busy R h sx ?_
  refine met sy (rest R h sy a2 radius) ?_
  exact compact_fastens R s m q c σ h sy i (LinearMap.proj i ∘ₗ a ∘ₗ a1) (b ∘ₗ a1) a2

omit [Fintype J] in
private lemma compact_fits (sx : E.Stone X) (amp : ℕ) (tol : ℝ)
    {d} (y a : X →ₗ[E.R] J → R.wire d) :
    E.Compact {x | R.Fits amp tol (y x) (a x)} := by
  refine every sx fun j => met sx (seat R h sx (LinearMap.proj j ∘ₗ a)) ?_
  exact rest R h sx (amp • (LinearMap.proj j ∘ₗ y) - LinearMap.proj j ∘ₗ a) tol

theorem compact_mesh (amp : ℕ) (tol radius : ℝ) :
    E.Compact (R.Mesh s m q c σ amp tol radius) := by
  have sa := Stone.pi fun _ : J => h.stone s.a
  have sb := Stone.pi fun _ : J => h.stone s.b
  have t := ((sa.prod sb).prod sa).prod sb
  exact ex (ex (met t (compact_fits R h t amp tol (a1 ∘ₗ a1 ∘ₗ a1) (a2 ∘ₗ a1))
    (met t (compact_fits R h t amp tol (a2 ∘ₗ a1 ∘ₗ a1) a2)
      (compact_linked R s m q c σ h t radius (a2 ∘ₗ a1) a2))))

omit h

theorem sound {D : Cadre K} (P : ∀ u, ProLattice D.E (D.tower u).Full) (T : TanShift D.E) :
    (rim P T).Sound where
  stone _ := ProLattice.fiber_stone ..
  lattice d := (T.stone_copy (P d).stone).linear_range _
  ball _ _ := ProLattice.disk_compact ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Rim
