module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.PathValue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Arc

/-!
# Discrete holonomy and the left action
-/

@[expose] public noncomputable section

/-! ## Edge Maurer-Cartan cochains -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate
open CategoryTheory

namespace Bar.Reader
open Sing Shape Function
open scoped unitInterval
open _root_.Path.Homotopic.Quotient Path.Homotopic.Quotient

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y z : X}
  {R M N L : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]

lemma rCupWith_edge (p : M →+ N →+ L) (a : Raw X M) (b : Raw X N)
    {γ : I → X} (h : Continuous γ) :
    rCupWith _ p a b (edge h) =
      p (a (edge h)) (b (Sing.point (γ 1))) + p (a (Sing.point (γ 0))) (b (edge h)) := by
  let c : (space X).path.Cube 0 := ⟨fun _ ↦ γ, h.comp (continuous_apply 0)⟩
  have hp : P c.gen = edge h := P_gen c
  have hm (t) : mapCh (.eval t) c.gen = Sing.point (γ t) := mapCh_gen ..
  rw [rCupWith_apply, ← hp, Δ_P, Δ_point]
  simp [Serre.step, hm, c.deg_gen.odd]

/-- Prescribe any normalized values on singular edges.
See also the [additive version](../../Sing/PathValue.lean). -/
lemma exists_raw_edge (w : C(I,X) → M) (hw : ∀ x, w (.const I x) = 0) :
    ∃ a : Raw X M, (Raw X M).Deg 1 a ∧ ∀ p : C(I,X), a (edge p.continuous) = w p := by
  let v (n) (c : (space X).Cube n) : M :=
    w ⟨fun t ↦ c (fun _ ↦ t), (show Continuous _ from c.good).comp (by fun_prop)⟩
  refine ⟨DG.dual.cut 1 (chainLift v), DG.dual.cut_deg .., fun p ↦ ?_⟩
  rw [DG.dual.cut_apply, (deg_edge _).eq, edge, cube, chainLift_gen]
  · rfl
  · rintro ⟨i,hi⟩
    refine (congrArg w ?_).trans (hw (p 0))
    exact ContinuousMap.ext fun t ↦ hi (fun _ ↦ t) (fun _ ↦ 0)
      (fun j h ↦ False.elim (h (Subsingleton.elim ..)))

structure Gauge (X R : Type) [TopologicalSpace X] [Ring R] where
  hol {x y : X} : PathQ x y → R
  hol_refl (x : X) : hol (.refl x) = 1
  hol_trans {x y z : X} (p : PathQ x y) (r : PathQ y z) : hol (p.trans r) = hol p * hol r

namespace Gauge
variable (g : Gauge X R)

lemma hol_cast (p : PathQ x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    g.hol (p.cast hx hy) = g.hol p := by subst_vars; simp

lemma exists_form (J : AddSubgroup R)
    (h : ∀ (x y) (p : PathQ x y), g.hol p - 1 ∈ J) :
    ∃ a : Raw X J, (Raw X J).Deg 1 a ∧
      ∀ (x y) (p : Path x y), (a (edge p.continuous) : R) = g.hol (.mk p) - 1 := by
  let w (p : C(I,X)) : J :=
    ⟨g.hol (.mk (⟨p,rfl,rfl⟩ : Path (p 0) (p 1))) - 1, h ..⟩
  have hw x : w (.const I x) = 0 :=
    Subtype.ext (sub_eq_zero.mpr (g.hol_refl x))
  obtain ⟨a,ha,e⟩ := exists_raw_edge w hw
  refine ⟨a,ha, fun x y p ↦ ?_⟩
  refine (congrArg Subtype.val (e p.toContinuousMap)).trans ?_
  exact congrArg (· - 1) (g.hol_cast (.mk p) p.source p.target)

lemma exists_raw :
    ∃ a : Raw X R, (Raw X R).Deg 1 a ∧
      ∀ (x y) (p : Path x y), a (edge p.continuous) = g.hol (.mk p) - 1 := by
  obtain ⟨a,ha,e⟩ := g.exists_form ⊤ (fun _ _ _ ↦ trivial)
  let f := rCoeff (space X) (⊤ : AddSubgroup R).subtype
  exact ⟨f a, f.deg₀ ha, e⟩

def raw : Raw X R := g.exists_raw.choose

lemma deg_raw : (Raw X R).Deg 1 g.raw := g.exists_raw.choose_spec.1
lemma raw_edge (p : Path x y) : g.raw (edge p.continuous) = g.hol (.mk p) - 1 :=
  g.exists_raw.choose_spec.2 x y p

def A : Co X R := Sing.q X R g.raw

lemma deg_A : (Co X R).Deg 1 g.A := (Sing.q X R).deg₀ g.deg_raw

lemma A_mem (J : AddSubgroup R)
    (h : ∀ (x y) (p : PathQ x y), g.hol p - 1 ∈ J) :
    ∃ a, coeff X J.subtype a = g.A := by
  obtain ⟨a,ha,e⟩ := g.exists_form J h
  refine ⟨Sing.q X J a, ?_⟩
  rw [coeff_q, A]
  refine congrArg _ (raw_ext_path ((rCoeff ..).deg₀ ha) g.deg_raw ?_)
  intro x y p
  rw [raw_edge]
  exact e x y p

section Test
variable [SimplyConnectedSpace Y] {f : Y → X} (hf : Continuous f) (u : Y)

def shift (v : Y) : R := g.hol ((PathQ.some u v).push hf)

lemma shift_self : g.shift hf u u = 1 := by
  rw [shift, Subsingleton.elim (PathQ.some u u) (.refl u), PathQ.push_refl, hol_refl]

lemma shift_mul (v w : Y) : g.shift hf u v * g.shift hf v w = g.shift hf u w := by
  rw [shift,shift, ← hol_trans, ← PathQ.push_trans]
  exact congrArg (fun p : PathQ u w ↦ g.hol (p.push hf)) (Subsingleton.elim ..)

lemma conn :
    (Raw Y R).d (mkRaw₀ (g.shift hf u)) =
      rCupWith _ .mul (mkRaw₀ (g.shift hf u)) (rPull (space_map hf) R g.raw) := by
  have db := ((rCupWith _ .mul).deg (deg_mkRaw₀ (g.shift hf u))
      ((rPull (space_map hf) R).deg₀ g.deg_raw))
  refine raw_ext_path (deg_mkRaw₀ _).d db ?_
  intro v w p
  have hp : rPull (space_map hf) R g.raw (edge p.continuous) =
      g.shift hf v w - 1 := by
    change g.raw (push hf _) = _
    rw [push_edge, shift, Subsingleton.elim (PathQ.some v w) (.mk p)]
    exact g.raw_edge (p.map hf)
  rw [rCupWith_edge, (deg_mkRaw₀ _).dual_zero (deg_edge _) (by decide), hp]
  simp [mul_sub, shift_mul]

lemma shift_A :
    (Co Y R).d (co₀ (g.shift hf u)) =
      cupWith Y .mul (co₀ (g.shift hf u)) (Sing.pull hf R g.A) := by
  rw [← q_mkRaw₀, DG.Hom.d_apply₀, g.conn hf u, A, pull_q, cupWith_q]

lemma MC_pull :
    rPull (space_map hf) R
      ((Raw X R).d g.raw + rCupWith _ .mul g.raw g.raw) = 0 := by
  let u : Y := Classical.ofNonempty
  let U := mkRaw₀ (g.shift hf u)
  let V := mkRaw₀ (fun v ↦ g.shift hf v u)
  let G := rPull (space_map hf) R g.raw
  let μ := rCupWith (space Y) (.mul : R →+ R →+ R)
  have ass a b c : μ (μ a b) c = μ a (μ b c) :=
    rCupWith_assoc _ _ _ _ (fun _ _ _ ↦ mul_assoc ..) ..
  have inv : μ V U = rCnst (space Y) R 1 := by
    have d := μ.deg (deg_mkRaw₀ (fun v ↦ g.shift hf v u)) (deg_mkRaw₀ (g.shift hf u))
    refine raw_ext_point d (deg_rCnst _ 1) (fun v ↦ ?_)
    rw [rCnst_apply]
    have e : μ V U (Sing.point v) = V (Sing.point v) * U (Sing.point v) :=
      rCupWith_point ..
    rw [e, mkRaw₀_point, mkRaw₀_point, shift_mul, shift_self]
    simp [Sing.point, cube]
  have cancel (a) (ha : μ U a = 0) : a = 0 := by
    have := ass V U a
    rw [ha, map_zero, inv, rCupWith_rCnst_left] at this
    rw [show AddMonoidHom.mul 1 = .id R by ext; exact one_mul _] at this
    simpa using this
  have dU : (Raw Y R).d U = μ U G := g.conn hf u
  have odd : (Raw Y R).odd U = U := by simp [U, (deg_mkRaw₀ _).odd]
  apply cancel
  rw [map_add, rPull_rCupWith, ← DG.Hom.d_apply₀, map_add, add_comm]
  have := (Raw Y R).d_d U
  rw [dU, DG.Pair.d_apply, dU, ass, odd] at this
  exact this

end Test

lemma MC_raw : (Raw X R).d g.raw + rCupWith _ .mul g.raw g.raw = 0 := by
  refine raw_ext_cube (fun n c hc ↦ ?_)
  change _ = 0
  by_cases hn : n = 2
  · subst n
    have : ContractibleSpace (Box 2) :=
      (Homeomorph.piFinTwo (fun _ ↦ I)).contractibleSpace
    rw [show cube hc = push hc (cube continuous_id') from (push_cube _ _).symm]
    exact congrArg (fun a ↦ a (cube continuous_id')) (g.MC_pull hc)
  · have d := (rCupWith _ .mul).deg g.deg_raw g.deg_raw
    exact (g.deg_raw.d.add d).dual_zero (deg_cube hc) (by omega)

lemma MC : (Co X R).d g.A = -cupWith X .mul g.A g.A := by
  rw [A, DG.Hom.d_apply₀, cupWith_q, eq_neg_iff_add_eq_zero, ← map_add, MC_raw, map_zero]

end Gauge
end Bar.Reader
end BSD.Plate

/-! ## Bar cochains with coefficient action -/

namespace BSD.Plate
open CategoryTheory

namespace Bar.Reader
open Sing Dia Function

variable {X B B' : TopCat.{0}} {x y : X} {d : ℕ}
variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (S : Reader B X) {S' : Reader B' X} (d : ℕ)

abbrev ink (M : Type) [AddCommGroup M] := (S.W d).eval (Sing M)
abbrev dye (u : M →+ N) := (tCoeff u).eval (S.W d)

abbrev beat (p : M →+ N →+ P) :
    (Co B M).Pair (S.ink d N) (S.ink d P) :=
  (S.drum (tCupWith p)).eval (spans d).D

lemma beat_mul (a b : Co B R) (c) :
    S.beat d .mul (cupWith B .mul a b) c =
      S.beat d .mul a (S.beat d .mul b c) := by
  let t := S.drum (tCupWith (.mul : R →+ R →+ R))
  refine Drum.eval_assoc (cupWith B (.mul : R →+ R →+ R)) t t t (spans d).D (fun i x y z ↦ ?_) a b c
  let f := S.p ((spans d).D.X i)
  change cupWith _ .mul (Sing.pull f.hom.continuous R (cupWith B .mul x y)) z = _
  rw [pull_cupWith]
  exact cupWith_assoc _ _ _ _ (fun _ _ _ ↦ mul_assoc ..) ..

lemma beat_cnst (p : M →+ N →+ P) (a : M) (b) :
    S.beat d p (cnst B M a) b = S.dye d (p a) b := by
  refine Drum.eval_at_left _ ((tCoeff (p a)).pre S.read) _ _ (deg_cnst _ _) ?_ b
  intros i y
  let f := S.p ((spans d).D.X i)
  change cupWith _ p (Sing.pull f.hom.continuous M (cnst B M a)) y = _
  rw [pull_cnst]
  exact cupWith_cnst_left ..

lemma beat_coeff {M' N' P' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
    (p : M →+ N →+ P) (p' : M' →+ N' →+ P')
    (u : M →+ M') (v : N →+ N') (w : P →+ P')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) (a b) :
    S.dye d w (S.beat d p a b) =
      S.beat d p' (Sing.coeff B u a) (S.dye d v b) := by
  have sq : (S.drum (tCupWith p)).CommSq (S.drum (tCupWith p'))
      (Sing.coeff B u) ((tCoeff v).pre S.read) ((tCoeff w).pre S.read) := by
    intro i x y
    rw [drum_app, drum_app]
    rw [Sing.pull_eq, Sing.pull_eq]
    erw [pull_coeff (S.p i).hom.continuous u x]
    exact coeff_cupWith p p' u v w h _ y
  exact sq.eval (spans d).D a b

abbrev iInk (M : Type) [AddCommGroup M] : (S.ink d M).Hom (S.ink (d+1) M) :=
  (S.i d).eval (Sing M)

lemma beat_i (p : M →+ N →+ P) (a b) :
    S.iInk d P (S.beat d p a b) =
      S.beat (d+1) p a (S.iInk d N b) :=
  (S.drum (tCupWith p)).eval_natural (spans d).step.i a b

variable {S}
abbrev Link.wInk (L : S.Link S') (d : ℕ) (M : Type) [AddCommGroup M] :
    (S'.ink d M).Hom (S.ink d M) := (L.w d).eval (Sing M)

lemma Link.beat (L : S.Link S') (p : M →+ N →+ P) (a b) :
    L.wInk d P (S'.beat d p a b) =
      S.beat d p (Sing.pull L.b.hom.continuous M a) (L.wInk d N b) :=
  (L.drum_sq (tCupWith p)).eval (spans d).D a b

variable (S)

/-- Differential twisted on the left. -/
def accent (a : Co B R) : S.ink d R →+ S.ink d R :=
  (S.ink d R).d + S.beat d .mul a

lemma accent_eq (a : Co B R) (b) :
    S.accent d a b = (S.ink d R).d b + S.beat d .mul a b := rfl

lemma accent_deg {a : Co B R} (ha : (Co B R).Deg 1 a)
    {b} (hb : (S.ink d R).Deg 0 b) : (S.ink d R).Deg 1 (S.accent d a b) := by
  rw [accent_eq]
  have h := (S.beat d (.mul : R →+ R →+ R)).deg ha hb
  exact hb.d.add h

lemma accent_i (a : Co B R) (b) :
    S.accent (d+1) a (S.iInk d R b) = S.iInk d R (S.accent d a b) := by
  rw [accent_eq, accent_eq, map_add, beat_i, DG.Hom.d_apply₀]

lemma d_accent (g : Gauge B R) (b) :
    (S.ink d R).d (S.accent d g.A b) = -S.beat d .mul g.A (S.accent d g.A b) := by
  rw [accent_eq, map_add, DG.d_d, DG.Pair.d_apply, g.MC, g.deg_A.odd]
  simp [beat_mul]

lemma accent_link (L : S.Link S') (a : Co B' R) (b) :
    S.accent d (Sing.pull L.b.hom.continuous R a) (L.wInk d R b) =
      L.wInk d R (S'.accent d a b) := by
  rw [accent_eq, accent_eq, map_add, Link.beat, DG.Hom.d_apply₀]

/-- Gauge cancellation gives an ordinary cocycle. -/
lemma beat_cycle (a : Co B R) (b) (hb : S.accent d a b = 0)
    (u : Co B R) (du : (Co B R).Deg 0 u) (hu : (Co B R).d u = cupWith B .mul u a) :
    (S.ink d R).Cycle (S.beat d .mul u b) := by
  rw [DG.Cycle, DG.Pair.d_apply, du.odd, hu, beat_mul]
  rw [accent_eq] at hb
  simp [eq_neg_of_add_eq_zero_left hb]

variable {S} {d : ℕ}

def Low (J : AddSubgroup M) (b : S.ink d M) : Prop :=
  ∃ y, S.dye d J.subtype y = b

lemma Low.add {J : AddSubgroup M} {b c : S.ink d M}
    (hb : Low J b) (hc : Low J c) : Low J (b+c) := by
  obtain ⟨x,rfl⟩ := hb
  obtain ⟨y,rfl⟩ := hc
  exact ⟨x+y, map_add ..⟩

lemma Low.neg {J : AddSubgroup M} {b : S.ink d M} (h : Low J b) : Low J (-b) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨-x, map_neg ..⟩

lemma Low.beat {I J : AddSubgroup R} (K : AddSubgroup R)
    (h : ∀ x∈I, ∀ y∈J, x*y ∈ K)
    {a : Co B R} (ha : ∃ y, Sing.coeff B I.subtype y = a)
    {b : S.ink d R} (hb : Low J b) :
    Low (S := S) (d := d) K (S.beat d (.mul : R →+ R →+ R) a b) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  let p : I →+ J →+ K :=
    biHom (fun u v ↦ ⟨_, h u u.2 v v.2⟩)
      (fun _ _ _ ↦ Subtype.ext (add_mul ..))
      (fun _ _ _ ↦ Subtype.ext (mul_add ..))
  refine ⟨S.beat d p x y, ?_⟩
  rw [beat_coeff S d p (.mul : R →+ R →+ R) I.subtype J.subtype K.subtype (fun _ _ ↦ rfl)]

lemma Low.bot {b : S.ink d M} (h : Low ⊥ b) : b = 0 := by
  obtain ⟨x,rfl⟩ := h
  have e : (⊥ : AddSubgroup M).subtype = 0 := by
    ext x
    exact x.2
  rw [e]
  apply Dia.eval_ext
  intro i
  rw [dye, Theory.Hom.get_eval₀, tCoeff_app, Sing.coeff_zero]
  simp
  rfl

end Bar.Reader
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
