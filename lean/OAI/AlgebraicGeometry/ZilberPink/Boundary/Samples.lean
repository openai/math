module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.FiberGraph
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Spread

/-!
# Sparse samples and algebraicity of frame functions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

lemma sparse_algebraic {X : Type} [Var X] [QForm X] :
    Sparse (fun (x : X) (z : ℂ) => IsAlgebraic (fld x) z) := by
  let S := {s : Set (X × ℂ) | ThinZ s ∧ Defined s}
  have hs : S.Countable := by
    apply countable_defined_zk.mono
    exact fun _ h => ⟨h.1.zk,h.2⟩
  refine ⟨S,hs,
    Subtype.val, fun s => s.prop.1, fun x z h => ?_⟩
  obtain ⟨s,k,d,m,f⟩ := spread_finite (orbitOver_finite h)
  exact ⟨⟨s,⟨k,f⟩,d⟩,m⟩

end OAI.AlgebraicGeometry.ZilberPink.AG

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

lemma R_sample (b v z) : T.R (T.sample b v z) = T.σ b := by
  rw [sample,T.Rπ,S.r_point]

namespace Frame

variable {T} [QForm T.Y] (F : T.Frame)

def dot (i : F.I) (x) := (x,F.g i x)

/-- Samples from purely rational translations; used only above O. -/
def samples (i : F.I) (y : T.Y) : Set (T.X × ℂ) :=
  {p | y ∈ F.O ∧ ∃ b, ∃ (w : n → ℚ) (r : ℚ),
    T.σ b = y ∧ F.dot i (T.sample b (fun a => w a) r) = p}

lemma sample_mem {b} (hb : T.σ b ∈ F.O) (v z) : T.sample b v z ∈ F.U := by
  rwa [U,mem_preimage,T.R_sample]

lemma sparse_samples (i) : Sparse (fun y p => p ∈ F.samples i y) := by
  refine ((sparse_thin T.crispS T.crispJ s).prod sparse_algebraic).mono ?_
  rintro _ _ ⟨hb,b,w,r,rfl,rfl⟩
  have hr := Nx_rat S w r
  constructor
  · exact ⟨b,_,rfl,rfl,S.thin_section (S.Nx_moves ..) hr b⟩
  · dsimp only [dot,sample]
    rw [F.gep i (F.sample_mem hb _ _)]
    exact F.good.algebraic i hb _ hr (S.lev_N ..)

lemma dot_mem (i) {b} (hb : T.σ b ∈ F.O) (v z) :
    F.dot i (T.sample b v z) ∈ zcl (F.samples i (T.σ b)) := by
  refine (DenseRange.piMap (fun _ : n => Rat.denseRange_cast)).induction_on v ?_ ?_
  · refine zc_zcl.isClosed.preimage (f := fun v => F.dot i (T.sample b v z))
      (continuous_iff_continuousAt.mpr (fun v => ?_))
    have hd : ContinuousAt (F.dot i) (T.sample b v z) :=
      continuousAt_id.prodMk (F.hol i (F.sample_mem hb _ _)).continuousAt
    have hv : Continuous (fun v => (b,v,z) : (n → ℝ) → _) := by fun_prop
    have hq : ContinuousAt (fun v => T.sample b v z) v :=
      (T.sample_cont.comp hv).continuousAt
    exact hd.comp (f := fun v => T.sample b v z) hq
  intro w
  let v : n → ℝ := fun a => w a
  let x := T.sample b v 0
  let h (t : Puncture) := F.dot i (T.scale t x)
  have sh (t : Puncture) (u : ℂ) (e : t.val = wind u) :
      h t = F.dot i (T.sample b v (T.k.val*u)) := by
    dsimp only [h,x]
    rw [e,T.sample_shift,add_zero]
  have mh : Morph h := by
    unfold h dot
    refine (T.orbit_morph x).prodMk ?_
    have e (t : Puncture) := F.wt_scale i (F.sample_mem hb v 0) (t := t) t.prop
    change Morph (fun t : Puncture => F.g i (T.scale t (T.sample b v 0)))
    simp_rw [e]
    fun_prop
  have cl : univ ⊆ h ⁻¹' zcl (F.samples i (T.σ b)) := by
    rw [← ratWind_dense]
    refine zcl_minimal ?_ (zc_zcl.preimage mh)
    rintro _ ⟨q,rfl⟩
    refine subset_zcl ⟨hb,b,w,T.k.val*q,rfl,?_⟩
    rw [sh (ratWind q) q rfl]
    simp only [Rat.cast_mul, Rat.cast_natCast, v]
  have hz (t : Puncture) : h t ∈ zcl (F.samples i (T.σ b)) := cl (mem_univ t)
  have hz' := hz ⟨_,wind_ne (z / T.k.val)⟩
  rw [sh _ (z / T.k.val) rfl,mul_div_cancel₀ _ (knz _)] at hz'
  exact hz'

/-- Algebraicity on the whole open. -/
lemma morph [Coning.Compactifications] (i) : Morph (fun x : F.U => F.g i x) := by
  refine morph_interpolate (F.sparse_samples i)
    (F.zo.openImm_val.smooth (DomainLaws.smooth T.crispJ s)) morph_val
    (T.morph.comp morph_val)
    (fun x => (F.hol i x.prop).comp regAt_subtype_val) ?_
  rintro ⟨x,hx⟩
  change UniqueAbove (zcl (F.samples i (T.R x))) x (F.g i x)
  constructor
  · obtain ⟨a,rfl⟩ := T.π_surj x
    obtain ⟨v,z,e⟩ := S.point_of a
    have h := F.dot_mem i (F.mem.mp hx) v z
    rw [sample,← e, ← T.Rπ] at h
    exact h
  · have cl : zcl (F.samples i (T.R x)) ⊆ {p | T.R p.1 = T.R x ∧ F.g i p.1 = p.2} := by
      refine zcl_minimal ?_ (F.fiber_graph hx i)
      rintro _ ⟨-,b,v,r,h,rfl⟩
      exact ⟨(T.R_sample ..).trans h,rfl⟩
    exact fun z hz => (cl hz).2.symm

end Frame
end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
