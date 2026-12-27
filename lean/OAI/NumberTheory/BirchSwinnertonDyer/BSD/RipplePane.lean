module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Rim
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Calm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ripple.Coast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Curve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex

/-! # Uniformization supplies the square -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Ripple

open Function Common TruncPath Cord
open scoped TensorProduct


open Module Sing
open scoped Common.Analytic unitInterval

namespace Pane
variable (G : GS ℂ) [G.IsAV]

local notation "Y" => G.pt (RingHom.id ℂ)

private lemma rank (dim : G.dim = 1) : finrank ℤ G.lattice = 2 := by
  rw [G.finrank_lattice_av, dim, mul_one,Complex.finrank_real_complex]

lemma two (dim : G.dim = 1) : finrank ℚ ((Betti Y ℚ).slice 1) = 2 :=
  (G.finrank_slice_one _).trans (rank G dim)

private lemma frame (b : Basis (Fin 2) ℤ G.lattice) :
    ∃ d : Frame (Hull Y), traceOf (G.loopLattice (b 0)) = d.x ∧
      traceOf (G.loopLattice (b 1)) = d.y := by
  let g (i) := traceOf (G.loopLattice (b i))
  let f := LinearMap.smulRight (LinearMap.fst ℚ ℚ ℚ) (g 0) +
    LinearMap.smulRight (LinearMap.snd ℚ ℚ ℚ) (g 1)
  have two' : finrank ℚ ((Betti Y ℚ).slice 1) = 2 := by
    rw [G.finrank_slice_one,finrank_eq_card_basis b,Fintype.card_fin]
  have : FiniteDimensional ℚ ((Betti Y ℚ).slice 1) :=
    FiniteDimensional.of_finrank_pos (by rw [two'];decide)
  have hf : Injective f := by
    refine (injective_iff_map_eq_zero _).mpr fun x h => ?_
    have row (j : Fin 2) :
        x.1 * (if 0 = j then 1 else 0) + x.2 * (if 1 = j then 1 else 0) = 0 := by
      obtain ⟨a,k,e⟩ := G.exists_evalLattice
        ((Algebra.linearMap ℤ ℚ).comp (b.coord j))
      have v := DFunLike.congr_fun h ⟨a,k⟩
      change x.1 * evalLoop _ a + x.2 * evalLoop _ a = 0 at v
      rw [← GS.evalLattice_apply,← GS.evalLattice_apply] at v
      simpa [e,Basis.coord_apply,Finsupp.single_apply] using v
    exact Prod.ext (by simpa using row 0) (by simpa using row 1)
  have surj : Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Hull,Subspace.dual_finrank_eq,two'])).mp hf
  refine ⟨⟨(LinearEquiv.ofBijective f ⟨hf,surj⟩).symm⟩,?_,?_⟩
  · change g 0 = f (1,0)
    simp [f]
  · change g 1 = f (0,1)
    simp [f]

private lemma shift (b : G.lattice) (v) (p : Path v v)
    (hp : ∀ t : I, p t = v + G.exp ((t:ℝ) • b.val)) :
    traceOf (PathQ.mk p) = traceOf (G.loopLattice b) := by
  have := G.surjective_exp_complex.pathConnectedSpace G.continuous_exp
  let q := PathConnectedSpace.somePath v 0
  let f : C(Y,Y) := ⟨fun x => v + x, by fun_prop⟩
  let H : f.Homotopy (.id _) :=
    ⟨⟨fun a => q a.1 + a.2, by fun_prop⟩,
      (fun x => by change q 0 + x = v + x; rw [q.source]),
      (fun x => by change q 1 + x = x; rw [q.target,zero_add])⟩
  have e : v = f 0 := (add_zero v).symm
  have k : PathQ.mk p = ((G.loopLattice b).map f).cast e e := by
    apply congrArg PathQ.mk
    ext t
    change p t = v + G.exp (Path.segment 0 _ t)
    rw [hp,Path.segment_apply,AffineMap.lineMap_apply]
    simp
  rw [k, trace_cast,(around_homotopy _ H).trace]
  rfl

private lemma with_basis (b : Basis (Fin 2) ℤ G.lattice) : Nonempty (Tile Y) := by
  let x := (b 0).val
  let y := (b 1).val
  let L : ℝ × ℝ →ₗ[ℝ] G.Lie :=
    (LinearMap.fst ..).smulRight x + (LinearMap.snd ..).smulRight y
  obtain ⟨d,dx,dy⟩ := frame G b
  refine ⟨⟨d,G.exp.comp L.toAddMonoidHom,G.continuous_exp.comp L.continuous_of_finiteDimensional,
    ?_,?_,?_,?_,?_⟩⟩
  · intro s t h
    let z : G.lattice := ⟨L (s,t),h⟩
    let c := b.ofZLatticeBasis ℝ _
    have ez : z.val = s • c 0 + t • c 1 := by
      rw [Basis.ofZLatticeBasis_apply,Basis.ofZLatticeBasis_apply]; rfl
    refine ⟨⟨b.repr z 0,?_⟩,⟨b.repr z 1,?_⟩⟩ <;>
      rw [← Basis.ofZLatticeBasis_repr_apply,ez] <;> simp [c]
  · change G.exp (L (1,0)) = 0
    simpa [L] using (show G.exp x = 0 from (b 0).prop)
  · change G.exp (L (0,1)) = 0
    simpa [L] using (show G.exp y = 0 from (b 1).prop)
  · intro v p hp
    refine (shift G _ v p (fun t => ?_)).trans dx
    rw [hp]; change v + G.exp (L (_,0)) = _
    simp [L,x]
  · intro v p hp
    refine (shift G _ v p (fun t => ?_)).trans dy
    rw [hp]; change v + G.exp (L (0,_)) = _
    simp [L,y]

lemma tile (dim : G.dim = 1) : Nonempty (Tile Y) :=
  with_basis G (finBasisOfFinrankEq _ _ (rank G dim))

lemma stretch (n : ℕ) (f : C(Y,Y)) (hf : ∀ x, f x = n • x) {y : Y}
    (p : Arc y y) : traceOf (p.map f) = (n:ℚ) • traceOf p := by
  refine LinearMap.ext fun x => ?_
  rw [trace_map,LinearMap.smul_apply, ← map_smul]
  refine congrArg _ (Subtype.ext (G.evalLattice_ext (Subtype.property _)
    (Subtype.property _) (LinearMap.ext fun b => ?_)))
  change G.evalLattice ℚ (bPull _ _ x.val) b = G.evalLattice ℚ (_ • x.val) b
  rw [G.evalLattice_bPull b (n • b),map_nsmul, G.evalLattice_smul,
    LinearMap.smul_apply,Nat.cast_smul_eq_nsmul]
  intro
  rw [hf, ← map_nsmul,smul_comm]
  rfl

end Pane

end BSD.Plate.Ripple
namespace BSD.Plate.QP.Notches
open Ripple CategoryTheory
open Function Common TruncPath
open scoped Common.Analytic

variable {R : Type} [CommRing R] {X : QP R}
variable {I : Type} [Finite I] (N : Notches X I)

abbrev solo (s : I) : Notches X Unit where
  pins u := N.pins (u.map (fun _ => s))
  distinct a := (N.distinct a).comp (by intro u v; cases u <;> cases v <;> simp)
  dim := N.dim

abbrev drop (s : I) : N.gap Set.univ ⟶ (N.solo s).gap Set.univ :=
  (N.solo s).lift (N.into _) (fun x _ _ => N.apart x s (Set.mem_univ _))

end BSD.Plate.QP.Notches

namespace BSD.Common.EC
open Function CategoryTheory TruncPath
open Plate QP Ripple _root_.Topology Topology Filter
open scoped Common.Analytic

variable (E : EC ℚ)

abbrev pond := E.still (algebraMap ℚ Qbar)
abbrev window := E.block (algebraMap ℚ ℂ)
abbrev Wall := E.window.pt (.id ℂ)

lemma window_dim : E.window.dim = 1 :=
  (GS.dim_bc ..).trans E.calm.dim_eq_one

lemma layout : Nonempty (Tile E.Wall) := Pane.tile E.window E.window_dim

lemma pond_two (e) : Module.finrank ℚ (E.pond.hOne e) = 2 :=
  Pane.two E.window E.window_dim

variable {h : ℕ} (two : 2 ≤ h)
variable {I : Type} [Finite I] [Nonempty I] (N : Notches E.pond I)

abbrev cove (two : 2 ≤ h) (N : Notches E.pond I) : Strait h E.pond where
  two := two
  X := N.gap Set.univ
  curve := E.gap_curve _ N
  x := N.center _
  π := N.into _
  see e := N.into_inj e _


lemma bound (v) :
    Module.finrank ℚ ((E.cove two N).X.rudder v) ≤ Nat.card I + 1 := by
  change Module.finrank ℚ (Module.Dual ℚ _) ≤ _
  rw [Subspace.dual_finrank_eq]
  have b := N.bound (pointOf v) (E.still_proj _) Set.univ Set.univ_nonempty
  rw [E.pond_two,Set.ncard_univ] at b
  exact Nat.le_of_succ_le_succ (b.trans (by omega))

abbrev solo (s) : (E.cove two N).Route (E.cove two (N.solo s)) 1 :=
  (E.cove two N).route _ (N.drop s) rfl (by
    intro v p
    rw [one_smul]
    exact trace_through _ _ _ _ (fun _ => rfl) _)

abbrev stop (v : meshAlg.V) (s : I) : E.Wall := (N.pin s).sign (pointOf v)

variable (v : meshAlg.V)
local notation "C₀" => E.cove two N

private lemma emb : IsEmbedding ((C₀).view v) :=
  ((N.into _).hom.isOpenEmbedding_app _).isEmbedding

private lemma safe (x : E.Wall) (k : ∀ s, x ≠ E.stop N v s) :
    x ∈ Set.range ((C₀).view v) :=
  ⟨⟨x,(N.clear_field _ _).mpr (fun s _ => k s)⟩,rfl⟩

variable (T : Tile E.Wall)

lemma tiny (z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ p : (C₀).Loops v, T.Glow ((C₀).view v) z r p :=
  have : (C₀).X.space.IsAffineCurve := (C₀).curve
  have : PathConnectedSpace ((C₀).X.pt (pointOf v)) := curve_pathConnected (C₀).X.space _
  T.glow (E.emb two N v) _ (E.stop N v) (E.safe two N v) z

lemma flicker (z : E.Wall) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s (p : (C₀).Loops v),
      T.Glow ((C₀).view v) z r p →
      Corner T.d ((E.cove two (N.solo s)).view v)
        (((E.solo two N s).atV v).loop p) (z = E.stop N v s) := by
  refine eventually_all.mpr fun s => ?_
  let i := (E.cove two (N.solo s)).view v
  filter_upwards [T.corner (E.emb two (N.solo s) v) z (E.stop N v s)
    (fun _ k => E.safe two _ _ _ (fun _ => k))] with r k p hp
  have a := hp.map ((N.drop s).pt _).hom i 1 (fun _ => (one_smul ℕ _).symm)
  rw [one_smul,Nat.cast_one,one_mul] at a
  exact k _ (a.cast _)

@[instance_reducible]
def coast (two : 2 ≤ h) (N : Notches E.pond I) : Coast h E.pond I where
  main := E.cove two N
  solo s := E.cove two (N.solo s)
  fill s := E.solo two N s
  bound := E.bound two N
  one v s := by simpa using E.bound two (N.solo s) v
  meridians v := by
    obtain ⟨T⟩ := E.layout
    refine ⟨T.d,fun s => ?_⟩
    let z := E.stop N v s
    obtain ⟨_,⟨p,g⟩,k⟩ :=
      ((E.tiny two N v T z).and (E.flicker two N v T z)).exists
    refine ⟨p,fun t => ?_⟩
    have e : s=t ↔ z=E.stop N v t :=
      ⟨fun h => congrArg (E.stop N v) h,fun h => Option.some.inj (N.distinct _ h)⟩
    rw [e]
    exact k t p g

lemma flash (z : E.Wall) (s : Option I) (k : ∀ t, z=E.stop N v t ↔ s=some t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p : (C₀).Loops v,
      T.Glow ((C₀).view v) z r p → (E.coast two N).Lights (v:=v) T.d p s := by
  filter_upwards [E.flicker two N v T z] with r h p g t
  rw [← k]
  exact h t p g

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
