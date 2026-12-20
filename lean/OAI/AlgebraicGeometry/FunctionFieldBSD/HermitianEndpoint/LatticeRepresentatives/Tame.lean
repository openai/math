module

import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Theorem
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Fit
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.TwistRank
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.LatticeRepresentatives.Compare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Polar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.PanelCorner
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.VB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SubframeEuler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPull
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Frob
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.CurveTorsion
import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.Divisor.Surjections
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Uniform tame bounds
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

open ModSh

section
variable {X : Scheme.{0}} {k : Type} [Field k] [AlgebraicGeometry.IsIntegral X]
  (π : X ⟶ Sp k) [IsProjective π] (dim : Order.krullDim X ≤ 1)
  {ι : Type} [Nonempty ι] {b : ι → X} {A B : X.Mod}
attribute [local instance] IsProjective.isProper
include π dim

lemma Hit.regular (h : Hit b A B) (a : A.VB) (v : B.VB)
    {H : X.Line} {r : ℤ} (rA : A.Regular H r) :
    B.Regular H r := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have gen : Bijective (f (genericPoint X)) :=
    by
      have := (((v.fp _).eventually_bijective (a.fp.ft _) (f.homRegAt _) (hf i)).filter_mono (genericPoint_specializes _)).self_of_nhds
      exact this
  intro n ge q pq
  lift q to ℕ using pq.le
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from π]; infer_instance⟩
  have := π.noetherian_dom
  have := IsProjective.isQuasiProjective π
  have : Subsingleton ((A.twist (H^n)).H q) := rA n ge q pq
  have hp : 0 < q := by omega
  exact (OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.Divisor.surjective_top (IsQuasiProjective.commonAffine π) hp
    (by rw [Scheme.topologicalKrullDim_eq]; exact dim.trans (by exact_mod_cast hp))
    ((a.twist _).fp.ft _) (v.twist _).fp (f.twist _) gen).subsingleton

lemma Tracks.regular {n} (h : Tracks b A n B) (a : A.VB) (v : B.VB)
    {H : X.Line} {r : ℤ} (rA : A.Regular H r) :
    B.Regular H r := by
  obtain ⟨W, e, u⟩ := h
  apply u.regular π dim (e.vb a) v
  rw [← twist_one W]
  apply regular_of_iter e
  rwa [twist_one]

end

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} (R : P.Path)
variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

/-- A sampler bundle with slope budget and one-sided lower witness. -/
structure Cloud (P : Panel k d) (c : ℤ) (r y : ℕ) (V : (P.D 1).Mod) : Prop where
  vb : V.VBOfRank y
  small : ↑r * V.degree (P.πD 1) y ≤ y * c
  witness : ∃ M : (P.D 1).Line, M.degree (P.πD 1) = 0 ∧
    Tracks (P.pointD zero_lt_one) M.toMod y V

omit [Fact (ringChar k).Prime] in
lemma cloud_line {c r} (hc : 0 ≤ c) {M : (P.D 1).Line} (h : M.degree (P.πD 1) = 0) :
    Cloud P c r 1 M.toMod :=
  ⟨M.vbOfRank, by rw [degree_line, h]; omega, M, h, .refl _⟩

abbrev F (P : Panel k d) (a : ℕ) := (P.D 1).iterateFrobenius p ((P.πD 1).charP p) a

attribute [local instance] Panel.integral_D IsProjective.comp_isClosedImmersion

lemma cloud_regular (P : Panel k d) :
    ∃ v, ∀ {c r y V}, Cloud P c r y V → ∀ a, (V.pb (F P a)).Regular (P.HD 1) v := by
  have hd := P.surface.dim_D
  have : Nonempty (BFlag.Mark d) := ⟨.Y, ⟨0, by have := P.surface.two_le;omega⟩⟩
  obtain ⟨w, acy⟩ := LineBundle.exists_acyclic_of_degree hd.le (P.πD 1)
  have pos := (P.polarized_D 1).ample.degree_pos (P.πD 1) hd
  refine ⟨max 0 w, ?_⟩
  intro c r y V h a
  obtain ⟨M, m, tr⟩ := h.witness
  apply Tracks.regular (P.πD 1) hd.le ((tr.pb M.vb (F P a)
    (c:=P.pointD zero_lt_one) (fun _ ↦ rfl)).layer (pbLine ..)) (LineBundle.vb _) (h.vb.vb.pb _)
  intro n hn
  rw [←LineBundle.toMod_mul, F, Scheme.iterateFrobenius_lineMap]
  apply acy
  rw [LineBundle.degree_mul _ hd.le, LineBundle.degree_zpow _ hd.le,
    LineBundle.degree_pow _ hd.le, m, mul_zero, add_zero]
  exact le_trans (by omega : w ≤ n) (le_mul_of_one_le_right (by omega) (by omega))

variable [IsAlgClosed k] [Smooth (P.ι 1 ≫ P.π)]

lemma Cloud.deg {a y V c} (h : Cloud P c (p^a) y V) :
    (V.pb (F P a)).degree (P.πD 1) y ≤ y * c := by
  have d1 x : (P.πD 1).rdim x = 1 := by
    have := (P.πD 1).rdim_eq_dim x
    rw [Scheme.topologicalKrullDim_eq, P.surface.dim_D] at this
    exact_mod_cast this
  rw [F, h.vb.degree_frob (P.πD 1) d1 p, ← Nat.cast_pow]
  exact h.small

variable (P)
lemma cloud_fit (b c : ℤ) :
    ∃ C, 3 ≤ C ∧ ∀ {a y V}, Cloud P c (p^a) y V →
      ∀ {r} {E : (P.D 1).Mod}, E.VBOfRank r → E.HasBound (P.HD 1) b →
        P.Fit C (y*r) ((V.pb (F P a)).tensor E) := by
  have pol := P.polarized_D 1
  obtain ⟨v, hv⟩ := cloud_regular P
  obtain ⟨t, _, tensor⟩ := pol.regular_tensor
  obtain ⟨g, _, gen⟩ := pol.regular_generated
  let e := ((P.HD 1 ^ (b + g)).toMod).euler (P.πD 1)
  refine ⟨max 3 (max (v + b + t) (e + c)), le_max_left .., ?_⟩
  intro a y V h r E rk bound
  have w := h.vb.pb (F P a)
  have wr := w.tensor rk
  refine ⟨wr.fp, ?_,
    (tensor w.vb (hv h a) rk.fp.qc bound.regular).mono (by omega),
    fun _ ↦ (wr _).exists_basis⟩
  have gE := gen rk.dual.fp bound.regular_dual _ (le_refl (b + g))
  have le : E.euler (P.πD 1) ≤ r * e :=
    (gE.subframe rk).euler_le (P.πD 1) rk.vb (LineBundle.vb _) P.surface.dim_D.le
  rw [w.euler_tensor (P.πD 1) P.surface.dim_D.le rk]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left le (Int.natCast_nonneg y))
    (mul_le_mul_of_nonneg_left h.deg (Int.natCast_nonneg r))) ?_
  refine le_trans (b:=(e + c)*(y*r)) (le_of_eq (by ring)) ?_
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (show e + c ≤ max 3 (max (v + b + t) (e + c)) by omega)
    (by positivity)) ?_
  exact le_mul_of_one_le_right (by positivity) (by have := P.surface.two_le;omega)

variable {P R} {a j m : ℕ}

abbrev Return.payload (s : Return R j m a) (B : (R.Jet j).Mod) (V : (P.D 1).Mod) :=
  (V.pb s.div).tensor (B.pb ((R.jetF j).ι m))

def Return.payloadLine (s : Return R j m a) (B : (R.Jet j).Mod) (M : (P.D 1).Line) :
    (s.payload B M.toMod).Equiv (s.proxy B M) :=
  ((pbLine ..).tensor (.refl _)).trans (tensorTwist ..)

omit [IsAlgClosed k] [Smooth (P.ι 1 ≫ P.π)] in
lemma Return.tracks (s : Return R j m a) (hj : 0 < j) (hm : 0 < m)
    {B : (R.Jet j).Mod} (v : B.VB) {M : (P.D 1).Line} {V y}
    (h : Tracks (P.pointD zero_lt_one) M.toMod y V) :
    Tracks (R.pointD hj hm) (s.proxy B M) y (s.payload B V) := by
  have t := (h.pb M.vb _ (s.div_point hj hm)).tensor
      (.refl _) (M.vb.pb _) (v.pb ((R.jetF j).ι m))
  rw [mul_one] at t
  exact t.layer (s.payloadLine ..)

lemma tame (R : P.Path) (b c : ℤ) :
    ∃ C, 3 ≤ C ∧ ∀ {j m a} (hj : 0 < j) (hm : 0 < m)
      (s : Return R j m a) {y V}, Cloud P c (p^a) y V →
      ∀ {r} {B : (R.Jet j).Mod}, B.VBOfRank r →
      ∀ {L}, (P.ι 1).lineMap L = 1 →
        ((B.pb (R.closed hj)).twist L⁻¹).HasBound P.F.H b →
      ∀ {E}, (s.payload B V).Equiv E →
        Tame R hj hm C (y*r) E := by
  obtain ⟨t, _, pull⟩ := P.polarized_X.bound_pull (P.polarized_D 1)
  specialize @pull (P.ι 1) 1 (by decide) (by rw [zpow_one])
  simp only [one_mul] at pull
  obtain ⟨C, hC, fit⟩ := cloud_fit P (b + t) c
  refine ⟨C, hC, ?_⟩
  intro j m a hj hm s y V cl r B v L triv hb E e
  have vr := ((cl.vb.pb _).tensor (v.pb _)).of_equiv e
  refine ⟨vr, (vr.vb.pb _).powFlat_scalar ((P.F.hypD m).powFlat_scalar P.surface.x_regular), ?_⟩
  have h := (pull hb).of_equiv (pbTwist ..)
  rw [map_inv, triv, inv_one, twist_one] at h
  apply (fit cl ((v.pb _).pb _) h).equiv
  have c₁ := s.core_div hj hm
  have c₂ := core_ι R hj hm
  exact (((pbCongr V c₁.symm).trans (pbComp ..)).tensor
    ((pbComp ..).symm.trans ((pbCongr B c₂.symm).trans (pbComp ..)))).trans
    ((pbTensor ..).symm.trans ((e.pb _).trans (pbComp ..)))

variable (P)
open Filter

omit [Fact (ringChar k).Prime] in
lemma sampler :
    ∃ (N : ℕ) (c : ℤ), 0 ≤ c ∧ ∀ᶠ r : ℕ in atTop,
      ∀ {I : Type} [Finite I] (M : I → (P.D 1).Line),
        (∀ i, (M i).degree (P.πD 1) = 0) →
        ∃ V, Cloud P c r (r^N) V ∧
          ∀ i, Tracks (P.pointD zero_lt_one) (M i).toMod (r^N) V := by
  have : Nonempty (BFlag.Mark d) := ⟨.Y, ⟨0, by have := P.surface.two_le;omega⟩⟩
  have cl i : IsClosed {P.pointD zero_lt_one i} := by
    let f := P.split.σD zero_lt_one i
    have : f ≫ P.πD 1 = 𝟙 _ := by
      unfold f Panel.πD
      rw [←Category.assoc, P.split.σD_ι, P.split.σ_comp]
    have : IsClosedImmersion (f ≫ P.πD 1) := by rw [this];infer_instance
    have := IsClosedImmersion.of_comp f (P.πD 1)
    rw [show P.pointD zero_lt_one i = f (IsLocalRing.closedPoint k) from rfl]
    have equal : Set.image f ({IsLocalRing.closedPoint k} : Set (Sp k)) =
        {f (IsLocalRing.closedPoint k)} := Set.image_singleton
    exact equal ▸ f.isClosedEmbedding.isClosedMap _ isClosed_singleton
  obtain ⟨N, c, s⟩ := Sample.exists_sampler (P.πD 1) P.surface.dim_D _ cl
  refine ⟨N, max 0 c, le_max_left .., ?_⟩
  filter_upwards [s] with r hr
  intro I _ M h
  obtain ⟨V, v, dv, t⟩ := hr (fun i : Option I ↦ i.elim 1 M)
    (by rintro (_|i); exact LineBundle.degree_one _; exact h i)
  refine ⟨V, ⟨v, ?_, 1, LineBundle.degree_one _, t none⟩, fun i ↦ t (some i)⟩
  rw [dv, Nat.cast_pow]
  gcongr
  exact le_max_right ..

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
