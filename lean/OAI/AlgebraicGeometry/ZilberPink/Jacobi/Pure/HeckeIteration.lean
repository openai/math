module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.Galois

/-!
# WeightCondition by Hecke iteration

At any algebraic point on the pure variety, we want to rule
out containment of the Galois image in certain rational
parabolics. Here is a criterion. Assume we can use a particular
rational Hecke transformation:
* it contracts on the subgroup in question;
* it enjoys a saturation property with respect to the level;
* trajectories cannot live in a fixed number field.

Then by a Hecke iteration argument we are done. The first two
conditions let us iterate without enlarging the number field past
a fixed stage.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure

open OAI.NumberTheory.Transcendence Groups PurePeriod OAI.NumberTheory.Transcendence.Curves.Paths AG Filter

variable {s : PureDomain} {D : Type} [Group D] [TopologicalSpace D]
variable (V : PeriodQuotient s) (i : s.H →* D) (K : Subgroup D)

def Saturates (t : s.H) : Prop :=
  ∀ g : V.Γ, i (t * deck V g * t⁻¹) ∈ K → t.val * g.val * t.val⁻¹ ∈ V.Γ

def Contracts (t : s.H) (P : Set D) : Prop :=
  ∃ U ∈ nhds (1 : D), ∀ a ∈ U ∩ P, ∀ n : ℕ, i t ^ n * a * (i t ^ n)⁻¹ ∈ K

variable [QForm V.X]

def HeckeEscape (t : s.H) : Prop :=
  ∀ {k} (M : Hull V k) (x : s.D) (b : Fieldlet),
    ¬ ∀ σ : GalC, Fixes σ b.E → ∀ n : ℕ, Takes σ
      ((loopMarking V M).mark (t.val ^ n • x))
      ((loopMarking V M).mark (t.val ^ n • x))

variable {V i K}
namespace Shell
variable (S : Shell V i K)

abbrev Follows (σ : GalC) (x y) := Takes σ (S.mark x) (S.mark y)

def β {σ : GalC} {x y} (h : S.Follows σ x y) : D := S.tr x y h.path

variable {σ : GalC} {x : s.D}

lemma shift_β (p : S.Follows σ x x) (g : V.Γ) (q : S.Follows σ x (g • x)) :
    S.β q = i (deck V g) * S.β p := by
  have e := ((vessel V S.M).mark_shift g x).symm
  rw [β, ← p.path_shift e, tr_trans,tr_shift _ g rfl,β]

variable [T2Space D] [IsTopologicalGroup D]
variable {t : s.H} (T : Knot V t) {b : Fieldlet} (N : Hull T.U b)

lemma hecke (f : T.F N S.M) {y}
    (p : Takes σ ((loopMarking T.U N).mark x) ((loopMarking T.U N).mark y)) :
    ∃ l : S.Follows σ x y, ∃ r : S.Follows σ (t.val • x) (t.val • y),
      S.β r = i t * S.β l * (i t)⁻¹ := by
  have L (z) := f.l.comm z
  have R (z) := f.r.comm z
  simp only [f.l_act,f.r_act] at L R
  refine ⟨p.send _ (L _) (L _),p.send _ (R _) (R _), ?_⟩
  have g := f.agree i S.full S.r S.continuous S.gap (LoopMarking.read _ _ _ p.path)
  rw [f.l.read_eq _ (f.l_act _) (f.l_act _) (L _) (L _),p.send_path,
    f.r.read_eq _ (f.r_act _) (f.r_act _) (R _) (R _),p.send_path] at g
  exact g

lemma step (f : T.F N S.M) (sat : Saturates V i K t) (hx : S.Follows σ x x)
    (h : Fixes σ b.E) (mem : i t * S.β hx * (i t)⁻¹ ∈ K) :
    ∃ p : S.Follows σ (t.val • x) (t.val • x), S.β p = i t * S.β hx * (i t)⁻¹ := by
  suffices p : Takes σ ((loopMarking T.U N).mark x) ((loopMarking T.U N).mark x) from
    (S.hecke T N f p).choose_spec
  obtain ⟨y,hy⟩ := N.takes_spot h (T.U.p x)
  obtain ⟨y,rfl⟩ := T.U.surj y
  obtain ⟨l,r,e⟩ := S.hecke T N f (x := x) (y := y) hy
  obtain ⟨g₀,hg₀,gy⟩ := (V.fiber x y).mp (S.M.spot_injective (hx.symm.trans l))
  let g : V.Γ := ⟨_,hg₀⟩
  change g • x = y at gy
  subst y
  rw [S.shift_β hx g] at e
  have tmem : i (t * deck V g * t⁻¹) ∈ K := by
    have hr : S.β r ∈ K := S.tr_mem _
    convert K.mul_mem hr (K.inv_mem mem) using 1
    rw [e,map_mul,map_mul,map_inv]
    group
  have gt := (T.sat _).mpr ⟨hg₀,sat g tmem⟩
  rwa [show T.U.p (g • x) = T.U.p x from proj_shift _ ⟨_,gt⟩ _] at hy

lemma iterate (f : T.F N S.M) (sat : Saturates V i K t) (hx : S.Follows σ x x)
    (h : Fixes σ b.E) (mem : ∀ n : ℕ, i t ^ n * S.β hx * (i t ^ n)⁻¹ ∈ K) (n : ℕ) :
    ∃ p : S.Follows σ (t.val ^ n • x) (t.val ^ n • x),
      S.β p = i t ^ n * S.β hx * (i t ^ n)⁻¹ := by
  induction n with
  | zero => rw [pow_zero,one_smul,pow_zero,inv_one,mul_one,one_mul]; exact ⟨hx,rfl⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    have e : i t ^ (n+1) * S.β hx * (i t ^ (n+1))⁻¹ = i t * S.β p * (i t)⁻¹ := by rw [hp]; group
    rw [e,pow_succ',mul_smul]
    exact S.step T N f sat p h (e ▸ mem _)

/-- WeightCondition criterion at every algebraic point. -/
theorem escape {P : Set D} (sat : Saturates V i K t) (c : Contracts i K t P)
    (f : HeckeEscape V t) (hx : QPt (V.p x)) (l : Fieldlet) :
    ∃ σ : GalC, Fixes σ l.E ∧ ∃ p : S.Follows σ x x, S.β p ∉ P := by
  by_contra! h
  obtain ⟨U,hU,c⟩ := c
  have nh : S.tr x x ⁻¹' U ∈ nhds 1 :=
    (S.continuous_tr ..).continuousAt.preimage_mem_nhds (by rwa [S.tr_one])
  obtain ⟨T⟩ := S.knots t
  obtain ⟨b,N,⟨a⟩⟩ := T.fork S.M
  obtain ⟨m,r,g,j⟩ := (show ∀ᶠ _ in _, _ from
    (S.M.takes_small hx nh).and ((eventually_ge_atTop b).and (eventually_ge_atTop l))).exists
  apply f S.M x m
  intro σ hσ n
  obtain ⟨p,hp⟩ := r _ hσ
  exact (S.iterate T N a sat p (Fieldlet.fix_down g hσ)
    (c _ ⟨hp,h _ (Fieldlet.fix_down j hσ) p⟩) n).choose

end Shell

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure
