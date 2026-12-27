module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Branch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Rotate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Fr.FrLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component

/-!
# Testing with a cover

Given a finite model of a cover of a square, we formulate a criterion
on its generic fiber, implying that the special graph lifts.
Then coincidence congruence if the line bundle test passes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch BSD.Plate

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar

section
variable {R : Type} [CommRing R] {C D E : QP R}
variable {σ : R →+* R}

def crossMap (s : Step C.space σ) (d : D ⟶ C) :
    D.prod (D.bc σ) ⟶ C.prod C :=
  d.prod (d.bc σ ≫ ⟨s.hom⟩)

/-- Generic criterion for lifting the graph. -/
def Tie (s : Step C.space σ) (d : D ⟶ C) (e : E ⟶ C.prod C) : Prop :=
  ∃ p : D.prod (D.bc σ) ⟶ E, p ≫ e = crossMap s d ∧
    ∀ x y, d.hom.app (.id R) x = d.hom.app _ y →
      p.hom.app (.id R) (x,spin σ x) = p.hom.app (.id R) (y,spin σ y)

end

variable {f : Fr} {C D E : QP f.R}
variable {s : Step C.space f.σR} {d : D ⟶ C} {e : E ⟶ C.prod C}

def graphMap (s : Step C.space f.σR) :
    C.bc f.red ⟶ (C.prod C).bc f.red :=
  QP.prodLift (𝟙 (C.bc f.red)) (⟨iceMap s⟩ : C.bc f.red ⟶ C.bc f.red)

lemma has_point {X : QP K} (h : ConnectedSpace X.space.scheme.left) :
    Nonempty (X.space.pt (.id K)) :=
  DenseRange.nonempty dense_support

lemma conn_prod {X Y : QP K} (a : ConnectedSpace X.space.scheme.left)
    (b : ConnectedSpace Y.space.scheme.left) :
    ConnectedSpace (X.prod Y).space.scheme.left := by
  have := QP.prop_prodFst (X := X) @GeometricallyConnected
    (Y.space.geomConnected_of_rat (has_point b).some)
  let p := (QP.prodFst X Y).hom.scheme.left
  exact GeometricallyConnected.connectedSpace p p.isOpenMap

private lemma surjective
    (c : ConnectedSpace (C.bc f.gen).space.scheme.left)
    (g : ConnectedSpace (D.bc f.gen).space.scheme.left)
    (d : D ⟶ C) [Etale d.hom.scheme.left] [IsFinite d.hom.scheme.left] :
    Surjective d.hom.scheme.left := by
  have := integral_model C.space K c
  have := integral_model D.space K g
  let p := d.hom.scheme.left
  have : IsClopen (Set.range p) :=
    ⟨p.isClosedMap.isClosed_range,p.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (this.eq_univ (Set.range_nonempty _))⟩

private lemma extend_tie (g : ConnectedSpace (D.bc f.gen).space.scheme.left)
    [IsFinite e.hom.scheme.left]
    (t : Tie (s.bc _ _ f.gen_σR) (d.bc f.gen) (e.bc f.gen)) :
    Tie s d e := by
  let A := D.prod (D.bc f.σR)
  have h : ConnectedSpace (A.bc f.gen).space.scheme.left :=
    conn_prod g (Y := (D.bc f.σR).bc f.gen) (twist_connected g)
  obtain ⟨u,w,r⟩ := t
  let m : A.bc f.gen ⟶ (D.bc f.gen).prod ((D.bc f.gen).bc f.σ) :=
    QP.prodLift (QP.prodFst (D.bc f.gen) ((D.bc f.σR).bc f.gen))
      (QP.prodSnd (D.bc f.gen) ((D.bc f.σR).bc f.gen) ≫ ⟨(rotate D.space f.gen_σR).hom⟩)
  have q : m ≫ crossMap (s.bc _ _ f.gen_σR) (d.bc f.gen) = (crossMap s d).bc f.gen := by
    refine QP.hom_ext (Sch.hom_ext fun a x => Prod.ext rfl ?_)
    have eq := Category.assoc (rotate D.space f.gen_σR).hom ((d.hom.bc f.gen).bc f.σ)
      (s.bc _ _ f.gen_σR).hom
    rw [rotate_nat, Category.assoc, rotate_step] at eq
    exact congr(($(eq.symm)).app a x.2)
  have q' : (m ≫ u) ≫ e.bc f.gen = _ := (Category.assoc ..).trans
    ((congrArg (m ≫ ·) w).trans q)
  obtain ⟨p,eq,b⟩ := finite_generic (approximation f) h (crossMap s d).hom e.hom
    (m.hom ≫ u.hom) (congrArg QP.Hom.hom q')
  let lift x := D.space.map f.gen (f := .id _) rfl x
  have z (x : D.space.pt (.id _)) :
      E.space.map f.gen rfl (p.app (.id _) (x,spin f.σR x)) =
        u.hom.app (.id _) (lift x,spin (X := D.space.bc f.gen) f.σ (lift x)) := by
    rw [← p.naturality]
    let y := A.space.map f.gen (f := .id _) rfl (x,spin f.σR x)
    exact congr(($b).app (.id K) y).trans
      (congrArg (u.hom.app _) (Prod.ext rfl (rotate_spin f.gen_σR x)))
  refine ⟨⟨p⟩,QP.hom_ext eq,fun x y hy => E.space.map_injective_sep f.gen_injective rfl ?_⟩
  change E.space.map _ _ (p.app _ _) = _
  rw [z,z]
  exact r _ _ ((d.hom.naturality f.gen rfl _).trans
    ((congrArg _ hy).trans (d.hom.naturality f.gen rfl _).symm))

private lemma desc_ac {k : Type} [Field k] [IsAlgClosed k] {X Y Z B : QP k}
    (d : X ⟶ Y) [Surjective d.hom.scheme.left] [Smooth d.hom.scheme.left]
    (p : X ⟶ Z) (e : Z ⟶ B) (j : Y ⟶ B) (w : p ≫ e = d ≫ j)
    (h : ∀ x y, d.hom.app (.id k) x = d.hom.app _ y →
      p.hom.app (.id k) x = p.hom.app _ y) :
    ∃ m : Y ⟶ Z, m ≫ e = j := by
  have ep : FpqcEpi d.hom := fpqcEpi_smooth d.hom
  let A := fiberProd d.hom d.hom
  have := MorphismProperty.of_isPullback (fiberSquare d.hom d.hom).scheme
    (P := @Smooth) inferInstance
  have : Smooth A.scheme.hom := by
    rw [← Over.w (fiberSnd d.hom d.hom).scheme]
    infer_instance
  have := SmoothIntegral.reduced A.scheme.hom
  have t : fiberFst d.hom d.hom ≫ p.hom = fiberSnd d.hom d.hom ≫ p.hom :=
    hom_ext_ac fun x => h _ _ x.property
  obtain ⟨u,g⟩ := ep.desc p.hom (fun a x y z => congr(($t).app a ⟨(x,y),z⟩))
  have := ep.epi
  exact ⟨⟨u⟩,QP.hom_ext ((cancel_epi d.hom).mp
    (by rw [QP.comp_hom, ← Category.assoc,g]; exact congrArg QP.Hom.hom w))⟩

theorem graph_lift (c : ConnectedSpace (C.bc f.gen).space.scheme.left)
    (g : ConnectedSpace (D.bc f.gen).space.scheme.left)
    [Etale d.hom.scheme.left] [IsFinite d.hom.scheme.left]
    [IsFinite e.hom.scheme.left]
    (t : Tie (s.bc _ _ f.gen_σR) (d.bc f.gen) (e.bc f.gen)) :
    ∃ m : C.bc f.red ⟶ E.bc f.red, m ≫ e.bc f.red = graphMap s := by
  obtain ⟨u,w,r⟩ := extend_tie g t
  have := d.prop_bc @Surjective (surjective c g d) f.red
  have := d.prop_bc @Etale inferInstance f.red
  let m : D.bc f.red ⟶ (D.prod (D.bc f.σR)).bc f.red :=
    QP.prodLift (𝟙 (D.bc f.red)) (⟨frost D.space⟩ : _ ⟶ (D.bc f.σR).bc f.red)
  let p := m ≫ u.bc f.red
  have eq x : p.hom.app (.id _) (D.space.map f.red (f := .id _) rfl x) =
      E.space.map f.red rfl (u.hom.app (.id _) (x,spin f.σR x)) := by
    rw [← u.hom.naturality]
    change u.hom.app f.red (m.hom.app (.id _) _) = _
    apply congrArg (u.hom.app f.red)
    exact Prod.ext rfl (frost_spin x)
  refine desc_ac (d.bc f.red) p _ _ ?_ ?_
  · rw [Category.assoc]
    change m ≫ (u ≫ e).bc _ = _
    rw [w]
    exact QP.hom_ext (hom_ext fun a x => Prod.ext rfl congr(($(frost_d s d.hom)).app a x))
  · intro x y h
    obtain ⟨x,rfl⟩ := f.red_surjective D.space (a := .id _) rfl x
    obtain ⟨y,hy,rfl⟩ := (f.red_bijOn d.hom rfl (d.hom.app (.id _) x)).surjOn
      (a := y) (h.symm.trans (d.hom.naturality _ _ _))
    rw [eq,eq,r _ _ (Eq.symm hy)]

section Decor

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S} {C : QP R}

/-- Chosen sections and cuts. Regularity follows at once from codimension one. -/
structure Decor (s : Step C.space σ) where
  point : C.space.pt (.id R)
  diag : Cut (C.prod C).space
  fst : Cut C.space
  snd : Cut C.space
  diag_cut : Cut.CutBy diag.single C.diagonal.hom
  fst_cut : Cut.CutBy fst.single (mark C point).hom
  snd_cut : Cut.CutBy snd.single (mark C (s.run point)).hom

namespace Decor

lemma exists_dec (s : Step C.space σ) (dim : C.Dim 1) (x : C.space.pt (.id R)) :
    Nonempty (Decor s) := by
  obtain ⟨D,_,hD⟩ := zero_cut (C.diagonal_codim dim)
  obtain ⟨P,_,hP⟩ := zero_cut (mark_codim dim x)
  obtain ⟨Q,_,hQ⟩ := zero_cut (mark_codim dim (s.run x))
  exact ⟨x,D,P,Q,hD,hP,hQ⟩

variable {s : Step C.space σ} (d : Decor s)

def line (a b : ℕ) : LineBundle (C.prod C).space :=
  d.diag.L * (d.fst.L.pull (C.prodFst C).hom)^a * (d.snd.L.pull (C.prodSnd C).hom)^b

def bc (a : R →+* S) (τ : S →+* S) (h : a.comp σ = τ.comp a) :
    Decor (C := C.bc a) (s.bc a τ h) where
  point := C.space.map a rfl d.point
  diag := d.diag.bc a
  fst := d.fst.bc a
  snd := d.snd.bc a
  diag_cut := d.diag_cut.bc _
  fst_cut := by rw [← mark_bc]; exact d.fst_cut.bc _
  snd_cut := by rw [s.run_bc_map, ← mark_bc]; exact d.snd_cut.bc _

lemma fixedCut (F : C.space ⟶ C.space) {a : R →+* S} (y : C.space.pt a) :
    d.diag.Zero (a := a) (y,F.app a y) ↔ F.app a y = y := by
  have h : d.diag.Zero (a := a) (y,F.app a y) ↔
      (y,F.app a y) ∈ Set.range (C.diagonal.hom.app a) := by
    rw [d.diag_cut.range]
    exact ⟨fun x _ => x, fun x => x ()⟩
  exact h.trans ⟨fun ⟨_,e⟩ => (congrArg Prod.snd e).symm.trans (congrArg Prod.fst e),
    fun e => ⟨y,Prod.ext rfl e.symm⟩⟩

end Decor
end Decor

lemma decor_exists (conn : ConnectedSpace (C.bc f.gen).space.scheme.left)
    (proper : C.Proj) (dim : C.Dim 1) (s : Step C.space f.σR) :
    Nonempty (Decor s) := by
  obtain ⟨x,-⟩ := (f.gen_bijective C.space (a := .id _) rfl).2 (has_point conn).some
  exact Decor.exists_dec s dim x

/-- Fixed points in the special fiber. -/
abbrev Cold {X : Sch f.R} (s : Step X f.σR) :=
  {x // (s.bc _ _ f.red_σR).run x = x}

namespace Decor

variable (p : Decor s) {m a b : ℕ}

lemma congr_graph (proper : C.Proj) (dim : C.Dim 1)
    (r : Radical m (((p.line a b).bc f.red).pull (graphMap s).hom)) :
    Finite (Cold s) ∧
      (Nat.card (Cold s) : ZMod m) + a + b * f.q = 0 := by
  let t := p.bc _ _ f.red_σR
  have hD : FixedCut (t.diag.pull (graphMap s).hom) (iceMap s) :=
    ⟨t.fixedCut _⟩
  have hP : AtPoint t.fst t.point :=
    ⟨mark_zero _ t.fst_cut⟩
  have hQ : AtPoint t.snd ((iceMap s).app (.id _) t.point) := by
    rw [ice_run]
    exact ⟨mark_zero _ t.snd_cut⟩
  have := proper.bc f.red
  have := dim.bc f.red
  unfold Cold
  rw [← show (iceMap s).app (.id _) = (s.bc _ _ f.red_σR).run from funext (ice_run s)]
  exact (ice_coincidence s).mod hD hP hQ r.power

/-- If the testing line rooted after pullback on generic fiber of E. -/
lemma congr_test (proper : C.Proj) (dim : C.Dim 1)
    (conn : ConnectedSpace (C.bc f.gen).space.scheme.left)
    (g : ConnectedSpace (D.bc f.gen).space.scheme.left)
    (h : ConnectedSpace (E.bc f.gen).space.scheme.left)
    [Etale d.hom.scheme.left] [IsFinite d.hom.scheme.left]
    [IsFinite e.hom.scheme.left]
    (t : Tie (s.bc _ _ f.gen_σR) (d.bc f.gen) (e.bc f.gen))
    (pos : 0 < m)
    (r : Radical m (((p.bc _ _ f.gen_σR).line a b).pull (e.bc f.gen).hom)) :
    Finite (Cold s) ∧ (Nat.card (Cold s) : ZMod m) + a + b * f.q = 0 := by
  obtain ⟨N,-⟩ := Radical.extend (approximation f) h pos
    (L := (p.line a b).pull e.hom) r
  obtain ⟨w,z⟩ := graph_lift conn g t
  apply p.congr_graph proper dim
  rw [← z]
  exact (N.bc f.red).pull w.hom

end Decor


variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma congr_limit (z : ℤ_[ℓ]) (unit : ∀ n, IsUnit (f.q : ZMod (ℓ^n)))
    (h : ∀ (n : ℕ), 0 < n →
      ∀ (r : ZMod (ℓ^n)), (f.q : ZMod (ℓ^n)) * r = 1 →
      ∀ (a b : ℕ), (a : ZMod (ℓ^n)) = -1 →
        (b : ZMod (ℓ^n)) = r - PadicInt.toZModPow n z →
        Finite (Cold s) ∧ (Nat.card (Cold s) : ZMod (ℓ^n)) + a + b * f.q = 0) :
    Finite (Cold s) ∧
      (f.q : ℚ_[ℓ]) * algebraMap ℤ_[ℓ] ℚ_[ℓ] z = Nat.card (Cold s) := by
  have step (n : ℕ) (hn : 0 < n) :
      Finite (Cold s) ∧ PadicInt.toZModPow n ((f.q : ℤ_[ℓ]) * z) =
        PadicInt.toZModPow n (Nat.card (Cold s)) := by
    obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp (unit n)
    obtain ⟨fin,e⟩ := h n hn r hr _ _ (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at e
    refine ⟨fin,?_⟩
    rw [map_mul,map_natCast,map_natCast]
    linear_combination hr - e
  have eq : (f.q : ℤ_[ℓ]) * z = Nat.card (Cold s) := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · have : Subsingleton (ZMod (ℓ^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    · exact (step n hn).2
  exact ⟨(step 1 Nat.one_pos).1,by
    simpa only [map_mul,map_natCast] using congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]) eq⟩

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
