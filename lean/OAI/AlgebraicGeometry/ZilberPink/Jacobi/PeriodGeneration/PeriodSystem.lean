module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.SectorCover
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import OAI.AlgebraicGeometry.ZilberPink.Period.Presentation
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Period Geo Coefficients FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable {H : Hall} {i n : FI} {r : i → H.A}

abbrev box (r : i → H.A) : H.Pt → i → ℂ := fun x => x ∘ r

open _root_.AlgebraicGeometry Sp in
private lemma boxed (h : Algebra.adjoin H.E (range r) = ⊤) : Nonempty (Cover (box r)) := by
  refine cover (AG.hall_coord_imm _ _ h).isClosedEmbedding.isEmbedding ?_
  let m := Sp.map (algebraMap H.E H.A)
  let s := Sp.pt (algebraMap H.E ℂ)
  let e : H.Pt ≃ m.An s := Sol.ptEquiv _ _
  have b : box r = SA.Affine.coords m s r ∘ e := funext fun x => by
    change _ = x.pt.toRingHom ∘ r
    rw [Sol.toRingHom_pt]
    rfl
  rw [b, e.surjective.range_comp]
  refine SA.Affine.sa_range s ?_ (SA.sp_const s)
  rw [SA.Affine.Generate,show Sp.pre m = algebraMap H.E H.A from pre_map _]
  exact surj_aeval h

private lemma large {X : Type} {g : Growth X} {A : X → Matrix n n ℂ} (h : g.Mat A) :
    ∀ᶠ k : ℕ in atTop, ∀ x, ‖A x‖ ≤ g.base x ^ k := by
  have each (a b) : ∀ᶠ k : ℕ in atTop, ∀ x, ‖A x a b‖ ≤ g.base x ^ k := by
    obtain ⟨k,hk⟩ := h a b
    exact (eventually_ge_atTop k).mono
      (fun _ he x => (hk x).trans (pow_le_pow_right₀ (g.one x) he))
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (each a))] with k hk x
  exact (Matrix.norm_le_iff (pow_nonneg (g.nonneg x) _)).mpr (fun a b => hk a b x)

private lemma grow (h : Algebra.adjoin H.E (range r) = ⊤)
    {P : H.Mark → GL n ℂ} (hp : Moderate P) (c : Cover (box r)) :
    ∀ᶠ k : ℕ in atTop, ∀ j, ∀ x ∈ c.U j,
      max ‖(P (c.lift j x)).val‖ ‖(P (c.lift j x))⁻¹.val‖ ≤ (2 + ‖x‖)^k := by
  have := c.fin
  refine eventually_all.mpr fun j => ?_
  let g : Growth (c.U j) := ⟨fun x => 2 + ‖x.val‖,fun x => by simp⟩
  let f := (c.U j).domRestrict (c.lift j)
  have := SASpace.subtype ((c.sa j).mono (subset_univ _))
  have good (a : H.A) : SA univ (fun x => H.eval (f x) a) ∧ g.Bound (fun x => H.eval (f x) a) := by
    have : a ∈ Algebra.adjoin H.E (range r) := h.symm ▸ trivial
    induction this using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨k,rfl⟩ := ha
      have e (x : c.U j) : H.eval (f x) (r k) = x.val k :=
        congrFun (c.section_lift _ _ x.property) k
      simp_rw [e]
      refine ⟨SA.self.val.app k,1, fun x => ?_⟩
      rw [pow_one]
      exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (by norm_num))
    | algebraMap b =>
      have e (x : c.U j) : H.eval (f x) (algebraMap H.E H.A b) =
          algebraMap H.E ℂ b := (H.loc _).commutes b
      simp_rw [e]
      exact ⟨SA.const (SA.algebraic_map _ _),Growth.const _⟩
    | add _ _ _ _ u v => simp_rw [map_add]; exact ⟨u.1.add v.1, u.2.add v.2⟩
    | mul _ _ _ _ u v => simp_rw [map_mul]; exact ⟨u.1.mul v.1, u.2.mul v.2⟩
  obtain ⟨fw,bw⟩ := hp f (continuousOn_iff_continuous_domRestrict.mp (c.continuousOn j))
    (fun a => (good a).1) g (fun a => (good a).2)
  filter_upwards [large fw, large bw] with k u v x hx
  exact max_le (u ⟨x,hx⟩) (v ⟨x,hx⟩)

private lemma scale (d : n → ℤ) : ∀ᶠ k in atTop, InScale k d := by
  obtain ⟨k,hk⟩ := inScale_some d
  filter_upwards [eventually_ge_atTop k] with k' h j
  have := hk j
  omega

structure Box (i : FI) (V : Panel 2 H n) where
  coord : i → H.A
  weight : n → ℤ
  grade : n → ℤ
  ω : Form i n
  c : Cover (box coord)
  bud : ℕ

abbrev Box.X {V : Panel 2 H n} (b : Box i V) : AffineSystem i :=
  ⟨H,b.coord,n,V,b.weight,b.grade,b.ω,b.c.patch,b.c.U,b.c.lift,b.bud⟩

lemma wrap (V : Panel 2 H n) (hv : V.Sound) (hp : Moderate V.P)
    (four : LevelFour V.toArithmeticSystem) (w d : n → ℤ)
    (W : ∀ s p, (V.fiber s).W p = std (-w) (-p))
    (F : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) :
    ∃ i, ∃ b : Box i V, b.X.Good := by
  classical
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
  let r : (FI.of t) → H.A := Subtype.val
  have h : Algebra.adjoin H.E (range r) = ⊤ := by rw [show range r = t from Subtype.range_val, ht]
  obtain ⟨c⟩ := boxed h
  obtain ⟨k,wk,dk,y⟩ := ((scale w).and ((scale d).and (grow h hp c))).exists
  obtain ⟨ω,cf,g,a⟩ := exists_form h hv F
  exact ⟨_,⟨r,w,d,ω,c,k⟩,h,four,W,F,wk,dk,hv,cf,g,a,c.fin,c.cover,c.sa,c.isOpen,
    c.preconnected,c.section_lift,c.continuousOn,y⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
