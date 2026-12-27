module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
# Localizing lists at a place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

namespace Count

variable (F : Level)

/-- A projection to F, used to write localizations on the whole Qbar.
Only its value on F matters. -/
def toLevel : Qbar →ₗ[F] F := (Algebra.linearMap F Qbar).leftInverse

@[simp] theorem toLevel_coe (x : F) : toLevel F (x : Qbar) = x :=
  LinearMap.leftInverse_apply_of_inj (f := Algebra.linearMap F Qbar)
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective) x

theorem coe_toLevel {x : Qbar} (hx : x ∈ F.toIntermediateField) :
    (toLevel F x : Qbar) = x :=
  congrArg Subtype.val (toLevel_coe F ⟨x,hx⟩)

variable (v : Place F)

def localize : Qbar →ₗ[F] v.Completion :=
  (Algebra.linearMap F v.Completion).comp (toLevel F)

@[simp] theorem localize_coe (x : F) :
    localize F v (x : Qbar) = algebraMap F v.Completion x :=
  congrArg (algebraMap F v.Completion) (toLevel_coe F x)

theorem localize_mul {x : Qbar} (hx : x ∈ F.toIntermediateField) (y : Qbar) :
    localize F v (x*y) = localize F v x * localize F v y := by
  let a : F := ⟨x,hx⟩
  change localize F v (a • y) = localize F v (a : Qbar) * _
  rw [map_smul, localize_coe, Algebra.smul_def]

@[simp] theorem localize_one : localize F v 1 = 1 :=
  (localize_coe F v 1).trans (map_one _)

theorem norm_localize (a : AbsPlace) {x : Qbar} (hx : x ∈ F.toIntermediateField) :
    ‖localize F (a.res F) x‖ = a.abs x := by
  let b : F := ⟨x,hx⟩
  change ‖localize F (a.res F) (b : Qbar)‖ = a.abs (b : Qbar)
  rw [localize_coe, a.abs_coe b]

variable {I A B : ℕ → Type}

def localLists (x : Lists I A) : Lists I A v.Completion :=
  fun n i j => localize F v (x n i j)

def localMat (M : ∀ n, Matrix (I n) (A n) Qbar) :
    ∀ n, Matrix (I n) (A n) v.Completion :=
  fun n => (M n).map (localize F v)

theorem localLists_add (x y : Lists I A) :
    localLists F v (x+y) = localLists F v x + localLists F v y := by
  funext n i j; exact map_add _ _ _

theorem localLists_sub (x y : Lists I A) :
    localLists F v (x-y) = localLists F v x - localLists F v y := by
  funext n i j; exact map_sub _ _ _

theorem localLists_run [∀ n, Fintype (A n)]
    (M : ∀ n, Matrix (B n) (A n) Qbar) (x : Lists I A)
    (n : ℕ) (h : ∀ a b, M n a b ∈ F.toIntermediateField) :
    localLists F v (run M x) n = run (localMat F v M) (localLists F v x) n := by
  funext i j
  simp [run,Matrix.mulVec,dotProduct,localLists,localMat,localize_mul F v (h _ _)]

variable {σ : Scale} {F} {p : Pole}

theorem Bound.loc {x : ∀ n, I n → Qbar} (hx : Bound σ F p x) (v : Place F) :
    LocalBound σ (p.down F v) (fun n i => localize F v (x n i)) := by
  intro ε hε
  rw [Pole.down_eq]
  filter_upwards [hx.point (F.above v) ε hε, hx.mem] with n h hn i
  have : ‖localize F v (x n i)‖ = (F.above v).abs (x n i) := by
    have := norm_localize F (F.above v) (hn i)
    rw [Level.res_above] at this
    exact this
  exact this.trans_le (h i)

theorem BB.loc {x : Lists I A} (hx : BB σ F p x) (v : Place F) :
    LocalBB σ (p.down F v) (localLists F v x) :=
  Bound.loc hx v

theorem MatBound.loc {M : ∀ n, Matrix (I n) (A n) Qbar} (h : MatBound σ F p M) (v : Place F) :
    LocalMatBound σ (p.down F v) (localMat F v M) :=
  Bound.loc h v

end Count

namespace Pole.Valid

variable {F L : Level} {p q : Pole}

theorem mono (hp : p.Valid F) (h : F ≤ L) : p.Valid L :=
  ⟨hp.1,hp.2.mono h⟩

theorem zero : (0 : Pole).Valid F := ⟨fun _ => rfl, AtLevel.zero _⟩
theorem H : Pole.H.Valid F := ⟨isPin_H, atLevel_H _⟩

theorem place (F : Level) (v : Place F) : (Cell.place F v).pole.Valid F :=
  ⟨by simp, (Cell.place F v).atLevel⟩

theorem neg (hp : p.Valid F) : (-p).Valid F :=
  ⟨fun z => by simp [hp.1 z], hp.2.neg⟩

theorem smul (hp : p.Valid F) (r : ℝ) : (r • p).Valid F :=
  ⟨fun z => by simp [hp.1 z], hp.2.smul r⟩

theorem add (hp : p.Valid F) (hq : q.Valid F) : (p + q).Valid F :=
  ⟨fun z => by simp [hp.1 z,hq.1 z], hp.2.add hq.2⟩

theorem sub (hp : p.Valid F) (hq : q.Valid F) : (p - q).Valid F :=
  ⟨fun z => by simp [hp.1 z,hq.1 z], hp.2.sub hq.2⟩

theorem inf (hp : p.Valid F) (hq : q.Valid F) : (p ⊓ q).Valid F :=
  ⟨fun z => by simp [hp.1 z,hq.1 z], hp.2.inf hq.2⟩

theorem sup (hp : p.Valid F) (hq : q.Valid F) : (p ⊔ q).Valid F :=
  ⟨fun z => by simp [hp.1 z,hq.1 z], hp.2.sup hq.2⟩

theorem mul (hp : p.Valid F) (hq : q.Valid F) : (p * q).Valid F :=
  ⟨fun z => by simp [hp.1 z,hq.1 z], hp.2.mul hq.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Valid
