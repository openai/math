module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank

/-!
## From anchored lattices to tables

Integer variables have an anchor into a star. All lattice cuts by balls
are assumed exact stars in the anchor, and rounding holds to radius 1.
Allow arbitrary exact stars (no prior boundedness condition) mapped to
the real space on arbitrary rational grids.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Support
open Probe Probe.RAb Vol

variable {P : Probe.{0}}

structure Grid (X : P.up.RAb) (Y : Ban ℝ P.up) where
  a : Anchor X
  i : X ⟶ Y.obj
  exact_ball (r : ℝ) : a.Exact ((Y.ball r).preimage i)
  round : ⊤ ≤ Part.image ⊤ i + Y.ball 1

namespace Grid
variable {X X' : P.up.RAb} {Y Y' : Ban ℝ P.up} (g : Grid X Y)

/-- Lattice with mesh `1/n`. -/
def mesh (n : ℕ) : X ⟶ Y.obj := g.i ≫ Y.scalar (n : ℝ)⁻¹

@[simp] lemma mesh_one : g.mesh 1 = g.i := by simp [mesh, Scalars.one]

variable {n m : ℕ}

lemma mesh_mul (n) (hm : 0 < m) :
    g.mesh n = (m • 𝟙 _) ≫ g.mesh (n*m) := by
  rw [mesh, mesh, Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul]
  congr 1
  have e : (m:ℝ) * ((n*m:ℕ):ℝ)⁻¹ = (n:ℝ)⁻¹ := by
    rw [Nat.cast_mul, mul_inv_rev, mul_inv_cancel_left₀ (by positivity)]
  rw [← e, Scalars.mul, Scalars.natCast, Preadditive.comp_nsmul, Category.comp_id]

lemma cover (hn : 0 < n) :
    ⊤ ≤ Part.image ⊤ (g.mesh n) + Y.ball (n:ℝ)⁻¹ := by
  have := Y.scalar.isIso (isUnit_iff_ne_zero.mpr (by positivity : (n:ℝ)⁻¹ ≠ 0))
  have h := Part.image_mono (Y.scalar (n:ℝ)⁻¹) g.round
  rwa [Part.image_top, Part.image_add, ← Part.image_comp, Y.gauge.image_ball_scalar,
      Real.norm_of_nonneg (by positivity), mul_one] at h

lemma mesh_ball (hn : 0 < n) (r : ℝ) :
    g.a.Exact ((Y.ball r).preimage (g.mesh n)) := by
  have := Y.scalar.isIso (isUnit_iff_ne_zero.mpr (by positivity : (n:ℝ)⁻¹ ≠ 0))
  have e : (Y.ball ((n:ℝ) * r)).image (Y.scalar (n:ℝ)⁻¹) = Y.ball r := by
    rw [Y.gauge.image_ball_scalar, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel_left₀ (by positivity)]
  rw [← e, mesh, Part.preimage_comp, Part.preimage_image_of_mono]
  exact g.exact_ball _

def On (n : ℕ) (T : Y.obj.Part) : Prop :=
  ∃ A, g.a.Exact A ∧ T = A.image (g.mesh n)

def Good (T : Y.obj.Part) : Prop := ∃ n : ℕ, 0 < n ∧ g.On n T

variable {g} {S T : Y.obj.Part}

lemma On.good (h : g.On n T) (hn : 0 < n) : g.Good T := ⟨_,hn,h⟩

lemma On.mul (h : g.On n T) (hm : 0 < m) : g.On (n*m) T := by
  obtain ⟨A,h,rfl⟩ := h
  rw [g.mesh_mul n hm,Part.image_comp]
  exact ⟨_,h.image (g.a.lift_id.nsmul m),rfl⟩

lemma Good.add (h : g.Good S) (k : g.Good T) : g.Good (S + T) := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨m,hm,k⟩ := k
  obtain ⟨A,ha,rfl⟩ := h.mul hm
  obtain ⟨B,kb,rfl⟩ := (mul_comm m n ▸ k.mul hn : g.On (n*m) T)
  rw [← Part.image_add]
  exact ⟨_,mul_pos hn hm,_,ha.add kb,rfl⟩

lemma Good.close (h : g.Good T) (hn : 0 < n) (r : ℝ) :
    g.a.Trace ((T + Y.ball r).preimage (g.mesh n)) := by
  obtain ⟨m,hm,h⟩ := h
  obtain ⟨A,ha,rfl⟩ := (mul_comm m n ▸ h.mul hn : g.On (n*m) T)
  rw [g.mesh_mul n hm, Part.preimage_comp, Part.preimage_image_add]
  exact (ha.add (g.mesh_ball (mul_pos hn hm) r)).trace.preimage (g.a.lift_id.nsmul m)

lemma Good.near (h : g.Good S) (k : g.Good T) (r : ℝ) : g.Good (S ⊓ (T + Y.ball r)) := by
  obtain ⟨n,hn,A,h,rfl⟩ := h
  rw [← Part.image_inf_preimage]
  exact ⟨_,hn,_,h.inf (k.close hn r),rfl⟩

variable (g)

lemma round_mesh (hn : 0 < n) (T) :
    T ≤ (((T + Y.ball (n:ℝ)⁻¹).preimage (g.mesh n)).image (g.mesh n)) + Y.ball (n:ℝ)⁻¹ := by
  rw [Part.image_preimage]
  intro U x hx
  have hx' : (Part.image ⊤ (g.mesh n) + Y.ball (n:ℝ)⁻¹) x := g.cover hn trivial
  rw [Part.add_apply] at hx' ⊢
  refine hx'.mono ?_
  rintro V f ⟨a,b,ha,hb,e⟩
  refine ⟨a,b,⟨ha,?_⟩,hb,e⟩
  have h := Part.mem_neg hb
  rw [Balls.neg_ball] at h
  simpa only [← e,add_neg_cancel_right] using Part.mem_add (T.res f hx) h

lemma dense {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ T, g.Good T ∧ Y.ball R ≤ T + Y.ball r := by
  obtain ⟨n,hn⟩ := exists_nat_gt r⁻¹
  have hn' := (inv_pos.mpr hr).trans hn
  have hn'' : 0 < n := by exact_mod_cast hn'
  refine ⟨_,⟨_,hn'',_,g.mesh_ball hn'' (R + (n:ℝ)⁻¹),rfl⟩,
    (g.round_mesh hn'' _).trans (add_le_add ?_ (Y.gauge.ball_mono ((inv_lt_comm₀ hn' hr).mpr hn).le))⟩
  exact Part.image_mono _ (Part.preimage_mono _ (Y.gauge.add_ball hR.le (by positivity)))

lemma good_image (g' : Grid X' Y') (h : g.Good T)
    (f : X ⟶ X') (k : Y.obj ⟶ Y'.obj) (hf : g.a.Lift g'.a f)
    (hm : ∀ n, g.mesh n ≫ k = f ≫ g'.mesh n) : g'.Good (T.image k) := by
  obtain ⟨n,hn,A,hA,rfl⟩ := h
  rw [←Part.image_comp,hm,Part.image_comp]
  exact ⟨_,hn,_,hA.image hf,rfl⟩

def tables (lc : Y.gauge.IsLC) : Tables Y.gauge.toGauge where
  Good := g.Good
  zero := ⟨1,one_pos,_,g.a.exact_bot,(Part.image_bot _).symm⟩
  add _ _ := Good.add
  near _ _ := Good.near
  dense := g.dense
  lc := lc

theorem standard_trace (lc) {A} (h : g.a.Trace A) : (g.tables lc).Standard (A.image g.i) := by
  intro R r _ hr
  refine ⟨_, ?_, .of_le hr.le le_rfl, .of_le hr.le inf_le_left⟩
  rw [← Part.image_inf_preimage, inf_comm]
  exact ⟨1,one_pos,_,(g.exact_ball R).inf h,by rw [mesh_one]⟩

variable (I : Type) [Finite I]

def tuple : Grid (Tuple X I) (Y.pow I) where
  a := Anchor.tuple (fun _ ↦ g.a)
  i := piMap (fun _ ↦ g.i)
  exact_ball r := by
    rw [Ban.pi_ball_eq, Part.preimage_piMap]
    exact Anchor.exact_pi _ fun _ ↦ g.exact_ball _
  round := by
    rw [Ban.pi_ball_eq, ← Part.pi_top, ← Part.pi_top (X := fun _ : I ↦ X), Part.image_piMap, Part.pi_add_pi]
    exact Part.pi_mono fun _ ↦ g.round

lemma mesh_tuple (n) : (g.tuple I).mesh n = piMap (fun _ ↦ g.mesh n) := rfl

variable {I} {J : Type} [Finite J]

lemma lift_wiring (w : Wiring I J) :
    (Anchor.tuple (fun _ ↦ g.a)).Lift (Anchor.tuple (fun _ ↦ g.a)) (w.tuple X) := by
  apply Anchor.lift_tuple
  intro j
  rw [w.tuple_proj]
  match w j with
  | none => exact Anchor.lift_zero ..
  | some (false,i) => exact Anchor.lift_proj _ i
  | some (true,i) => exact (Anchor.lift_proj _ i).neg

lemma tuple_lc (I : Type) [Finite I] (hf : Y.Finite) : (Y.pow I).gauge.IsLC :=
  (Ban.finite_pi_iff.mpr fun _ ↦ hf).isLC

def kit (hf : Y.Finite) : Kit Y where
  atArity I _ := (g.tuple I).tables (tuple_lc _ hf)
  wiring w _ h := (g.tuple _).good_image (g.tuple _) h _ _ (g.lift_wiring w) (fun n ↦ by
    rw [mesh_tuple,mesh_tuple,w.tuple_nat])

/-- Projection to a coordinate. -/
lemma good_proj {U} (h : (g.tuple I).Good U) (j : I) : g.Good (U.image (proj _ j)) :=
  (g.tuple I).good_image g h (proj _ j) _ (Anchor.lift_proj _ j) fun n ↦ by
    rw [mesh_tuple]; rfl

end Grid
end BSD.P3.Support

end OAI.NumberTheory.BirchSwinnertonDyer
