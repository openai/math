module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EnrollPeriod

/-!
# Period coordinates on marked relative cohomology
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

namespace BSD.P5.Raw
open Common Plate Sing CategoryTheory
open scoped Analytic Matrix

abbrev aℂ := algebraMap ℚ ℂ

variable {a : Shape}

def flag : Option a → (a → ℤ)
  | none => 0
  | some i => Pi.single i 1

variable (G : GroupQP ℚ) (M : OneMotive G.toGS a)

/-- Choice of boundary for the markings (and identity point). -/
structure Spindle extends Edge G.qp (fun i => M.points (flag i))

theorem spindle_exists : Nonempty (Spindle G M) := by
  obtain ⟨e⟩ := edge_exists G.qp (fun i => M.points (flag i))
  exact ⟨⟨e⟩⟩

namespace Spindle

variable {G M} (S : Spindle G M)

abbrev pin := S.mark aℂ

lemma start : S.j.hom.app aℂ (S.pin none) = (0 : G.pt aℂ) := by
  rw [pin, S.apply, flag, map_zero]
  exact map_zero (G.map aℂ rfl)

lemma finish (v : M.shape → ℤ) (i : Option a) (h : M.proj v = flag i) :
    S.j.hom.app aℂ (S.pin i) = G.expOver ℂ (M.perZ v) := by
  rw [pin, S.apply, OneMotive.exp_perZ, h]; rfl

def thread (v : M.shape → ℤ) (i : Option a) (h : M.proj v = flag i) :=
  needle (G.bc aℂ) (M.perZ v) S.start (S.finish v i h)

variable {R T : Type} [CommRing R] [CommRing T]

def stitch (v : M.shape → ℤ) (i : Option a) (h : M.proj v = flag i) :
    S.j.relB aℂ R →ₗ[R] R :=
  { evalRel (S.j.cont aℂ) _ _ (S.thread v i h) with
    map_smul' := evalRel_smul _ _ _ _ }

lemma stitch_add (u v w : M.shape → ℤ) (h : u + v = w) (i : Option a)
    (hu : M.proj u = flag none) (hv : M.proj v = flag i) (hw : M.proj w = flag i)
    (x : S.j.relB aℂ R) :
    S.stitch w i hw x = S.stitch u none hu x + S.stitch v i hv x := by
  have hp : S.thread w i hw = (S.thread u none hu).trans (S.thread v i hv) := by
    symm
    have hs : M.perZ u + M.perZ v = M.perZ w := by rw [← map_add, h]
    exact needle_trans (G.bc aℂ) _ _ _ hs S.start
      (S.finish u none hu) (S.finish v i hv) (S.finish w i hw)
  change evalRel _ _ _ (S.thread w i hw) x = _
  rw [hp]
  exact evalRel_trans _ _ (S.pin none) _ _ _ x

variable (G M) in
def label : M.shape → Option a :=
  Sum.elim (fun _ => none) some

variable (G M) in
lemma proj_single (j : M.shape) :
    M.proj (Pi.single j 1) = flag (label G M j) := by
  rcases j with j | j
  · exact M.proj_single_left (.inl j) 1
  · exact M.proj_single_right j 1

/-- The row of period pairings indexed by the Betti basis. -/
def dial : S.j.relB aℂ R →ₗ[R] M.shape → R :=
  LinearMap.pi (fun j => S.stitch _ _ (proj_single G M j))

lemma dial_coeff (e : R →+ T) (x : S.j.relB aℂ R) (j) :
    S.dial (bRelCoeff _ e x) j = e (S.dial x j) :=
  evalRel_coeff ..

private def loop (x : S.j.relB aℂ R) : (G.cofShape → ℤ) →ₗ[ℤ] R :=
  AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun v =>
    S.stitch (M.incl v) none rfl x) (fun u v =>
      S.stitch_add _ _ _ (map_add M.incl u v).symm none rfl rfl rfl x))

lemma stitch_column (x : S.j.relB aℂ R) (v : M.shape → ℤ) (j : M.shape)
    (h : M.proj v = flag (label G M j)) :
    S.stitch v _ h x = (fun k => (v k : R)) ⬝ᵥ S.dial x := by
  let d := Fintype.linearCombination ℤ (S.dial x)
  have ds (k) : d (Pi.single k 1) = S.stitch _ _ (proj_single G M k) x := by
    simp [d, dial, Fintype.linearCombination_apply, Pi.single_apply]
  have e : S.loop x = d.comp M.incl := by
    apply (Pi.basisFun ℤ _).ext
    intro i
    rcases i with i | i
    · rw [Pi.basisFun_apply, LinearMap.comp_apply, M.incl_single, ds]
      change S.stitch (M.incl _) none rfl x = _
      simp only [M.incl_single]
      rfl
    · exact Fin.elim0 i
  obtain ⟨u, hu⟩ := (M.exact_incl_proj (v - Pi.single j 1)).mp (by
    rw [map_sub, proj_single, h, sub_self])
  calc
    _ = S.loop x u + S.stitch _ _ (proj_single G M j) x :=
      S.stitch_add _ _ _ (eq_sub_iff_add_eq.mp hu) _ rfl _ _ _
    _ = d v := by rw [e, LinearMap.comp_apply, ← ds, ← map_add, hu, sub_add_cancel]
    _ = _ := by simp [d, Fintype.linearCombination_apply, dotProduct]

variable (b : ℚ →+* ℂ)

/-- Transfer across the unique embedding, for interfacing with realization theory. -/
def dialAt : S.j.relB b R →ₗ[R] M.shape → R :=
  (Subsingleton.elim aℂ b) ▸ S.dial

lemma dialAt_coeff (e : R →+ T) (x : S.j.relB b R) (j) :
    S.dialAt b (bRelCoeff _ e x) j = e (S.dialAt b x j) := by
  obtain rfl : b = aℂ := Subsingleton.elim ..
  exact S.dial_coeff e x j

end Spindle

end BSD.P5.Raw

end

/-!
## Period readout on a marked pair
-/

@[expose] public section

namespace BSD.P5.Raw
open Common Plate Sing CategoryTheory
open scoped Analytic Matrix

namespace Spindle

variable {G : GroupQP ℚ} {a : Shape} {M : OneMotive G.toGS a} (S : Spindle G M)

private lemma per_map_pair {C : Type*} [Category* C] {X Y : C}
    (j : Y ⟶ X) (F : C ⥤ StageCat) (y) :
    ((Dia.pair j).map F).globPer y =
      (F.obj Y).stage.perRel (F.obj X).stage (F.map j).smooth y := by
  unfold Dia.globPer
  rw [Theory.Route.ev_map_pair]
  rfl

lemma dial_period (b : ℚ →+* ℂ) (ℓ : G.Lie →ₗ[ℚ] ℚ) :
    ∃ x, ((Dia.pair S.j).eval (Alg ℚ)).H.Deg 1 x ∧
      S.dialAt b ((Dia.pair S.j).per b x) =
        fun j => G.lieDualOver ℂ ℓ (M.perCol j) := by
  obtain rfl : b = aℂ := Subsingleton.elim ..
  have hx := QP.cycle_enroll_pair (G.valid_ribbon ℓ) S.j (G.d_ribbon ℓ)
    (G.pull_ribbon ℓ S.dots S.j)
  refine ⟨_, (QP.deg_enroll_pair _ _ (G.deg_ribbon ℓ)).cl hx, ?_⟩
  rw [(QP.coRegisters_enroll_pair aℂ (G.valid_ribbon ℓ) S.j).per hx, per_map_pair]
  funext j
  rw [← one_smul ℤ (M.perCol j), ← OneMotive.perZ_single]
  exact evalRel_ensign _ (G.bc aℂ) (G.lieDualOver ℂ ℓ) _ _
    (G.slice_ribbon ℓ aℂ) rfl _ S.start (S.finish _ _ (proj_single G M j))

end Spindle

end BSD.P5.Raw

end

end OAI.NumberTheory.BirchSwinnertonDyer
