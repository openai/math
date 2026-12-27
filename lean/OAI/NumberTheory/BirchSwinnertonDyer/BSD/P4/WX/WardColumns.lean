module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.Solid.FiScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.White

/-!
# Chamber action and column systems

The lifted Brume action on a chamber of thickness τ kills ξ^τ. On a slot imposing a leg
we have the action of Vapor for the leg.
Thus we can read the column and row matrices.
This is compatible with shortening, allowing the
formulation with just a Ward throughout.
-/

@[expose] public section
noncomputable section

/-!
## Action of rational jets at a chamber
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 P3 SharedCat Tray Leg.Card
open scoped ObjLinear

private lemma lift_algebra {p : Nat.Primes} {a b : ℝ} {τ : ℕ} {R : Type*}
    [Ring R] [Algebra ℚ_[p] R] (f : Brume p →+* R)
    (kill : f (Brume.xi p a b ^ τ) = 0)
    (comm : ∀ z : ℤ_[p], f (algebraMap _ _ z) = algebraMap ℚ_[p] R z) :
    ∃ g : Vapor p a b τ →ₐ[ℚ_[p]] R, ∀ z, g (Vapor.of p a b τ z) = f z := by
  let := Algebra.compHom R (algebraMap ℤ_[p] ℚ_[p])
  let : IsScalarTower ℤ_[p] ℚ_[p] R :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : Brume p →ₐ[ℤ_[p]] R := { f with commutes' := comm }
  exact ⟨Vapor.lift g kill, Vapor.lift_of _ _⟩

private lemma approx {p : Nat.Primes} (z : ℤ_[p]) {n : ℕ} {R : Type*} [CommRing R]
    [Algebra ℤ_[p] R] (h : (p : R) ^ n = 0) :
    algebraMap _ R z = z.appr n := by
  have d : (p : ℤ_[p]) ^ n ∣ z - z.appr n :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec n z)
  simpa only [map_pow, map_natCast, h, map_sub, zero_dvd_iff, sub_eq_zero] using
    map_dvd (algebraMap _ R) d

private lemma sense_scalar {R : Realization} [R.World]
    {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes}
    (S : Sense R p I) {ps : List (Cut (STw p I))} {x : I} (m : S.Moored ps x)
    (w) (z : ℤ_[p]) :
    (S.brume w m (algebraMap _ _ z) : S.slot w ps ⟶ _) = z.appr S.n • 𝟙 _ := by
  rw [S.brume_apply, AlgHom.commutes, approx z (n := S.n) (by ext; simp [WInt.p_pow_zero]),
    map_natCast, ← nsmul_one]
  rfl

variable {C : Context} {W : WX C}
variable {ps qs : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

namespace Chamber
variable (h : W.Chamber ps x a b τ) (p : Nat.Primes) (r : W.Rear)

private lemma exists_action :
    ∃ g : Vapor p a b τ →ₐ[ℚ_[p]] End (W.stageF p ps r.word),
      ∀ z, g (Vapor.of p a b τ z) = h.berth.brume p r z := by
  apply lift_algebra
  · exact (h.berth.trace_brume p r (Brume.xi p a b ^ τ)).eq (.zero ..)
      (fun i n => (probe% W p i n).sense.brume_xi_pow_zero _ (h.moored _) (h.killed _ _))
  · intro z
    exact (h.berth.core r).traceF_scalar z ((h.berth.trace_brume p r
      (algebraMap _ _ z)).congr (fun i n => sense_scalar (probe% W p i n).sense (h.moored _) _ z))

/-- Lifted Brume action extended to Vapor. -/
@[no_expose] def action : Vapor p a b τ →ₐ[ℚ_[p]] End (W.stageF p ps r.word) :=
  (h.exists_action p r).choose

lemma action_of (z) : h.action p r (Vapor.of p a b τ z) = h.berth.brume p r z :=
  (h.exists_action p r).choose_spec z

private lemma across {C' : Type*} [Category* C'] [Preadditive C'] [Linear ℚ_[p] C']
    {X Y : C'} (u : X ⟶ Y) (f : Vapor p a b τ →ₐ[ℚ_[p]] End X)
    (g : Vapor p a b τ →ₐ[ℚ_[p]] End Y)
    (s : ∀ z, f (Vapor.of p a b τ z) ≫ u = u ≫ g (Vapor.of p a b τ z)) (z) :
    f z ≫ u = u ≫ g z := by
  induction z using Vapor.induction_on with
  | brume => exact s _
  | div z e =>
    have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    rw [← map_natCast (algebraMap ℚ_[p] (Vapor p a b τ)), ← Algebra.smul_def,
      map_smul, map_smul] at e
    apply smul_right_injective _ nz
    dsimp only
    rw [← Linear.smul_comp, ← Linear.comp_smul]
    exact e

variable {a' b' : ℝ} {τ' : ℕ}

lemma res_action (k : W.Chamber qs x a' b' τ') (t : W.station.Restr ps qs)
    (s : Set.Ico a' b' ⊆ Set.Ico a b) (l : τ' ≤ τ) (z) :
    h.action p r z ≫ k.berth.reCore p r t =
      k.berth.reCore p r t ≫ k.action p r (Vapor.shorten s l z) := by
  refine across p _ (h.action p r) ((k.action p r).comp (Vapor.shorten s l)) ?_ z
  intro z
  rw [AlgHom.comp_apply, Vapor.shorten_of, action_of, action_of]
  exact (h.berth.res_brume p r k.berth t z).symm

lemma tighten (k : W.Chamber ps x a' b' τ')
    (s : Set.Ico a' b' ⊆ Set.Ico a b) (l : τ' ≤ τ) (z) :
    h.action p r z = k.action p r (Vapor.shorten s l z) := by
  have e : h.action p r = (k.action p r).comp (Vapor.shorten s l) := by
    apply Vapor.hom_ext
    intro z
    rw [AlgHom.comp_apply, Vapor.shorten_of, action_of, action_of]
  rw [e, AlgHom.comp_apply]

lemma trace_action (z) :
    (h.berth.core r).TraceF (h.berth.core r)
      (h.action p r (Vapor.of p a b τ z)) (h.berth.spray p r z) := by
  rw [action_of]
  exact h.berth.trace_brume p r z

variable {w v : Wrd W.I} {u : w.axes ⊆ {x}} {j : v.axes ⊆ {x}}

/-- Reading a lifted operation via Tints on probes. -/
lemma reads_tints {f g} {M : Matrix v.ι w.ι (Brume p)}
    (hf : (h.berth.body r w).TraceF (h.berth.body r v) (p := p) f g)
    (hg : ∀ i n, (probe% W p i n).sense.Tints x (g i n) (WW.rightMat w v (r.bg i) M)) :
    Reads (h.action p r) (h.berth.deck p r w u) (h.berth.deck p r v j)
      f (M.map (Vapor.of p a b τ)) := by
  constructor
  intro c d
  exact ((h.berth.trace_ι p r w u c).comp (hf.comp (h.berth.trace_π p r v j d))).eq
    (h.trace_action p r (M d c)) (fun i n => (hg i n).entry_right u j (h.moored _) c d)

lemma reads_solo {f g} {M : Matrix v.ι w.ι (Brume p)}
    (hf : (h.berth.body .solo w).TraceF (h.berth.body .solo v) (p := p) f g)
    (hg : ∀ i n, (probe% W p i n).sense.Tints x (g i n) M) :
    Reads (h.action p .solo) (h.berth.deck p .solo w u) (h.berth.deck p .solo v j)
      f (M.map (Vapor.of p a b τ)) :=
  h.reads_tints p .solo hf hg

/-- If there's a Brume representative for the column matrix,
then the column operation is traced by probe operations.
This also implies integrality at p. -/
lemma trace_puff {f M}
    (hf : Reads (h.action p r) (solo _) (h.berth.deck p r w u) f M)
    (z : w.ι → Brume p) (e : ∀ a₁, Vapor.of p a b τ (z a₁) = M a₁ ()) :
    (h.berth.core r).TraceF (h.berth.body r w) f
      (fun i n => (probe% W p i n).sense.puff w (r.bg i) u (h.moored _) z) := by
  have t k := (h.trace_action p r (z k)).comp (h.berth.trace_ι p r w u k)
  rw [hf.col]
  have t' k := (e k) ▸ t k
  exact Solid.TraceF.sum _ t'

lemma trace_waft {f M}
    (hf : Reads (h.action p r) (h.berth.deck p r w u) (solo _) f M)
    (z : w.ι → Brume p) (e : ∀ a₁, Vapor.of p a b τ (z a₁) = M () a₁) :
    (h.berth.body r w).TraceF (h.berth.core r) f
      (fun i n => (probe% W p i n).sense.waft w (r.bg i) u (h.moored _) z) := by
  have t k := (h.berth.trace_π p r w u k).comp (h.trace_action p r (z k))
  rw [hf.row]
  have t' k := (e k) ▸ t k
  exact Solid.TraceF.sum _ t'

end Chamber
end BSD.P4.WX

/-!
## De Rham columns at a guarded leg

Pass to a common chamber to see independence from its thickness and
interval.
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Tray Leg.Card Log Module
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I}
variable {a b a' b' c : ℝ} {τ τ' : ℕ}

namespace Chamber

variable (p : Nat.Primes)

lemma same_sample (r : W.Rear)
    (f : (a b : ℝ) → (τ : ℕ) → Vapor p a b τ)
    (hf : ∀ {a b a' b' τ τ'} (s : Set.Ico a' b' ⊆ Set.Ico a b) (l : τ' ≤ τ),
          Vapor.shorten s l (f a b τ) = f a' b' τ')
    (h : W.Chamber ps x a b τ) (k : W.Chamber ps x a' b' τ') :
    h.action p r (f a b τ) = k.action p r (f a' b' τ') := by
  let w := h.mono (min_le_left a a') (le_max_left b b') (le_max_left τ τ')
  have l := w.tighten p r h (Set.Ico_subset_Ico (min_le_left ..) (le_max_left ..))
    (le_max_left ..) (f _ _ _)
  have u := w.tighten p r k (Set.Ico_subset_Ico (min_le_right ..) (le_max_right ..))
    (le_max_right ..) (f _ _ _)
  rw [hf] at l u
  exact l.symm.trans u

variable (h : W.Chamber ps x a b τ) (k : W.Chamber ps x a' b' τ')
variable (r : W.Rear) (V : Primary)

lemma same_col (c) (v : V.dR p) (i j) :
    h.action p r (Vapor.col V a b τ c v i j) =
      k.action p r (Vapor.col V a' b' τ' c v i j) :=
  same_sample p r (fun a b τ => Vapor.col V a b τ c v i j)
    (fun s l => congrArg (fun M => M i j) (Vapor.shorten_col V c v s l)) h k

lemma same_row (c) (v : Dual ℚ_[p] (V.dR p)) (i j) :
    h.action p r (Vapor.row V a b τ c v i j) =
      k.action p r (Vapor.row V a' b' τ' c v i j) :=
  same_sample p r (fun a b τ => Vapor.row V a b τ c v i j)
    (fun s l => congrArg (fun M => M i j) (Vapor.shorten_row V c v s l)) h k

def ribbon (a b : ℝ) (τ : ℕ) :
    Leg.Card.Ribbon ℚ_[p] (V.dR p) (Vapor p a b τ) V.obj.ι where
  col v := Vapor.col V a b τ b v
  row v := Vapor.row V a b τ b v
  row_col _ _ := Vapor.row_col _ _ _ _ _ le_rfl
  sum := ⟨_, _, Module.finBasis ℚ_[p] (V.dR p), Vapor.sum_col_row _ _ _ le_rfl _⟩

abbrev pos (c : ℝ) :=
  h.berth.deck p r (.ins (.plus V) x c) (by simp)
abbrev neg (c : ℝ) :=
  h.berth.deck p r (.ins (.minus V) x c) (by simp)

end Chamber

namespace Ward

variable (d : W.Ward ps x c) (p : Nat.Primes) (r : W.Rear) (V : Primary)

private noncomputable opaque choice (d : W.Ward ps x c) :
    { z : ℝ × ℕ // W.Chamber ps x z.1 c z.2 } :=
  ⟨⟨d.chamber.choose, d.chamber.choose_spec.choose⟩, d.chamber.choose_spec.choose_spec⟩

/-- Positive system by reading matrices at a chosen chamber. -/
@[no_expose] def bow :
    Columns ℚ_[p] (V.dR p)
      (W.stageF p ps r.word) (W.stageF p ps (r.voice V x c)) :=
  let h := d.choice.prop
  (Chamber.ribbon p V _ _ _).columns (h.action p r) (h.pos p r V c)

/-- Negative system, indexed by the dual space. -/
@[no_expose] def arc :
    Columns ℚ_[p] (Dual ℚ_[p] (V.dR p))
      (W.stageF p ps r.word) (W.stageF p ps (r.actor (.ins (.minus V) x c))) :=
  let h := d.choice.prop
  (Chamber.ribbon p V _ _ _).dual.columns (h.action p r) (h.neg p r V c)

variable (k : W.Chamber ps x a b τ)

/-- Column of the system, in white coordinates at any chamber. -/
lemma bow_col (v : V.dR p) :
    Reads (k.action p r) (solo _) (k.pos p r V c)
      ((d.bow p r V).col v) (Vapor.col V a b τ c v) := by
  let h := d.choice.prop
  have t := (Chamber.ribbon p V _ _ _).reads_col (h.action p r) (h.pos p r V c) v
  exact ⟨fun i j => (t.atEntry i j).trans (h.same_col p k r V c v j i)⟩

lemma bow_row (l : Dual ℚ_[p] (V.dR p)) :
    Reads (k.action p r) (k.pos p r V c) (solo _)
      ((d.bow p r V).row l) (Vapor.row V a b τ c l) := by
  let h := d.choice.prop
  have t := (Chamber.ribbon p V _ _ _).reads_row (h.action p r) (h.pos p r V c) l
  exact ⟨fun i j => (t.atEntry i j).trans (h.same_row p k r V c l j i)⟩

lemma arc_col (l : Dual ℚ_[p] (V.dR p)) :
    Reads (k.action p r) (solo _) (k.neg p r V c)
      ((d.arc p r V).col l) (Vapor.row V a b τ c l).transpose := by
  let h := d.choice.prop
  have t := (Chamber.ribbon p V _ _ _).dual.reads_col (h.action p r) (h.neg p r V c) l
  exact ⟨fun i j => (t.atEntry i j).trans (h.same_row p k r V c l i j)⟩

lemma arc_row (v : V.dR p) :
    Reads (k.action p r) (k.neg p r V c) (solo _)
      ((d.arc p r V).row (Dual.eval ℚ_[p] _ v)) (Vapor.col V a b τ c v).transpose := by
  let h := d.choice.prop
  have t := (Chamber.ribbon p V _ _ _).dual.reads_row (h.action p r) (h.neg p r V c)
    (Dual.eval ℚ_[p] _ v)
  rw [Leg.Card.Ribbon.dual_row] at t
  exact ⟨fun i j => (t.atEntry i j).trans (h.same_col p k r V c v i j)⟩

end Ward
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
