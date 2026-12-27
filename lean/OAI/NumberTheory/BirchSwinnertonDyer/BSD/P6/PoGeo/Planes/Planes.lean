module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Coordinates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesProperties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Planes

open Common Plate CategoryTheory AlgebraicGeometry MvPolynomial

variable {n : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-! Fermat interpolation planes. -/

def duplicate (neg : Bool) (x : Fin (n+1) → R) : Fin (n+n+1) → R :=
  Fin.cons (x 0) (Fin.append (fun i => x i.succ) (fun i =>
    if neg then -x i.succ else x i.succ))

@[simp] theorem dup_zero (neg : Bool) (x : Fin (n+1) → R) :
    duplicate neg x 0 = x 0 := rfl

@[simp] theorem dup_left (neg : Bool) (x : Fin (n+1) → R) (i : Fin n) :
    duplicate neg x (Fin.castAdd n i).succ = x i.succ := by simp [duplicate]

theorem dup_right (neg : Bool) (x : Fin (n+1) → R) (i : Fin n) :
    duplicate neg x (Fin.natAdd n i).succ = if neg then -x i.succ else x i.succ := by
  simp [duplicate, -Fin.natAdd_eq_addNat]

theorem dup_map (neg : Bool) (x : Fin (n+1) → R) (f : R →+* S) :
    duplicate neg (fun i => f (x i)) = fun j => f (duplicate neg x j) := by
  funext j
  refine Fin.cases ?_ (Fin.addCases (fun i => ?_) (fun i => ?_)) j <;>
    cases neg <;> simp [dup_right, -Fin.natAdd_eq_addNat]

theorem dup_smul (neg : Bool) (x : Fin (n+1) → R) (a : R) :
    duplicate neg (a • x) = a • duplicate neg x := by
  funext j
  refine Fin.cases ?_ (Fin.addCases (fun i => ?_) (fun i => ?_)) j <;>
    cases neg <;> simp [dup_right, -Fin.natAdd_eq_addNat]

theorem dup_span (neg : Bool) {x : Fin (n+1) → R} (hx : Ideal.span (Set.range x) = ⊤) :
    Ideal.span (Set.range (duplicate neg x)) = ⊤ := by
  refine top_unique (hx ▸ Ideal.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  induction i using Fin.cases with
  | zero => exact ⟨0, rfl⟩
  | succ i => exact ⟨_,dup_left neg x i⟩

theorem of_dup_eq {e e' : Bool} {x x' : Fin (n+1) → R}
    (h : duplicate e x = duplicate e' x') : x = x' := by
  funext i
  induction i using Fin.cases with
  | zero => exact congrFun h 0
  | succ i => simpa using congrFun h (Fin.castAdd n i).succ

theorem fermat_duplicate (e : Bool) (x : Fin (n+1) → R) :
    (x 0 ^ (n+n+1)) ^ 2 = eval (duplicate e x) (fermat (n+n) R).Q := by
  rw [fermat_Q,map_sum,Fin.sum_univ_succ,Fin.sum_univ_add,← Finset.sum_add_distrib]
  simp only [map_mul,map_pow,eval_C,eval_X,dup_zero,dup_left,dup_right]
  rw [Finset.sum_eq_zero]
  · simp [fermatSign,branchDegree,pow_add,pow_two]
  intro i _
  rw [fermatSign,_root_.ite_eq_left,fermatSign,_root_.ite_eq_right]
  · have even : Even (branchDegree (n+n)) := ⟨_,rfl⟩
    cases e <;> simp [even.neg_pow]
  · simp; omega
  · simp; omega

theorem scale {x x' : Fin (n+1) → R} {a : PS.Point (Fin (n+1)) R}
    (hx : a.Coords x) (hx' : a.Coords x') : ∃ u : Rˣ, (u : R) • x = x' := by
  refine ⟨(hx'.frame.ratio hx.frame)⁻¹, ?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul,← hx.frame_coord, ← hx'.frame_coord,
    ← LineMod.Frame.coord_smul, LineMod.Frame.ratio_smul]

theorem scale_coords {x : Fin (n+1) → R} {a : PS.Point (Fin (n+1)) R}
    (hx : a.Coords x) (u : Rˣ) : a.Coords ((u : R) • x) := by
  refine ⟨(u⁻¹ • hx.frame).coord,?_⟩
  intro i
  change (u⁻¹ • hx.frame).coord (a.coord i) = (u : R) * x i
  simp [LineMod.Frame.coord_smul]

abbrev Lawn (R : Type) [CommRing R] (n : ℕ) := QP.ps R (Fin (n+1))

theorem dim (R : Type) [CommRing R] (n : ℕ) : (Lawn R n).Dim n := by
  simpa using QP.ps_dim R (Fin (n+1))

theorem proj (R : Type) [CommRing R] (n : ℕ) : (Lawn R n).Proj := QP.ps_proj ..

variable {p : Specimen (n+n) R} (h : p.Good) (hp : p = fermat (n+n) R)

include hp in
theorem exists_map (e : Bool) :
    ∃ l : Lawn R n ⟶ h.Y, ∀ {S : Type} [CommRing S] {f : R →+* S}
      {a : (Lawn R n).space.pt f} {x : Fin (n+1) → S}, a.Coords x →
        (l.hom.app f a).Coords (duplicate e x) (x 0 ^ (n+n+1)) := by
  have make {S : Type} [CommRing S] {f : R →+* S}
      {a : (Lawn R n).space.pt f} {x : Fin (n+1) → S}
      (hx : a.Coords x) :
      ∃ z : p.Y.pt f, z.Coords (duplicate e x) (x 0 ^ (n+n+1)) :=
    Specimen.YPoint.exists_coords _ _ _ (dup_span _ hx.span)
      (by rw [hp,bc_fermat,fermat_duplicate])
  let G : Sch.PartialGraph (Lawn R n).space p.Y := {
    rel := fun _ a z => ∃ x, a.Coords x ∧ z.Coords (duplicate e x) (x 0 ^ (n+n+1))
    uniq := by
      rintro S _ f a z z' ⟨x,hx,hz⟩ ⟨x',hx',hz'⟩
      obtain ⟨u,rfl⟩ := scale hx hx'
      rw [dup_smul,Pi.smul_apply,smul_eq_mul,mul_pow] at hz'
      exact (hz.scale u).unique hz'
    map := by
      rintro S T _ _ f g i w a z ⟨x,hx,hz⟩
      refine ⟨_, hx.map i, ?_⟩
      rw [dup_map, ← map_pow]
      exact hz.map_Y i w
    cover := by
      intro S _ f a
      obtain ⟨T,_,i,hi,⟨b,v⟩,hb⟩ := Sch.fpqcEpi_smooth (canopyH n R).framesProj a
      change b = _ at hb
      subst b
      have ca := ((Lawn R n).space.map i rfl a).coords_frame v
      obtain ⟨z,hz⟩ := make (f := i.comp f) ca
      exact ⟨_,_,i,hi,z,_,ca,hz⟩ }
  refine ⟨⟨G.hom⟩, ?_⟩
  intro S _ f a x hx
  obtain ⟨z,hz⟩ := make hx
  have he := G.hom_app (x := a) (y := z) ⟨x,hx,hz⟩
  exact he.symm ▸ hz

def plane (hp : p = fermat (n+n) R) (e : Bool) : Lawn R n ⟶ h.Y := (exists_map h hp e).choose

variable {f : R →+* S} {a a' : (Lawn R n).space.pt f}

theorem plane_coords (e : Bool) {x : Fin (n+1) → S} (hx : a.Coords x) :
    ((plane h hp e).hom.app f a).Coords (duplicate e x) (x 0 ^ (n+n+1)) :=
  (exists_map h hp e).choose_spec hx

theorem same_local [IsLocalRing S] {e e' : Bool}
    (he : ((plane h hp e).hom.app f a).base =
      ((plane h hp e').hom.app f a').base) :
    a = a' ∧ ∃ x, a.Coords x ∧ duplicate e x = duplicate e' x := by
  obtain ⟨i, hi⟩ := a.exists_inChart
  obtain ⟨j, hj⟩ := a'.exists_inChart
  generalize hx : hi.normed = x
  generalize hx' : hj.normed = x'
  have cx : a.Coords x := hx ▸ hi.coords
  have cx' : a'.Coords x' := hx' ▸ hj.coords
  obtain ⟨u,hu⟩ := scale (he ▸ (plane_coords h hp e cx).base)
    (plane_coords h hp e' cx').base
  rw [← dup_smul] at hu
  obtain rfl := of_dup_eq hu
  exact ⟨(scale_coords cx u).unique cx', _,scale_coords cx u, hu⟩

theorem plane_closed (e : Bool) : IsClosedImmersion (plane h hp e).hom.scheme.left := by
  rw [IsClosedImmersion.iff_isProper_and_mono,Sch.mono_scheme_iff,Sch.mono_iff_app]
  refine ⟨(proj R n).proper _, ?_⟩
  intro S _ f a a' he
  apply Sch.pt_ext_local
  intro T _ _ i
  exact (same_local h hp (e := e) (e' := e)
    (by rw [(plane h hp e).hom.naturality,(plane h hp e).hom.naturality,he])).1

def axis (n : ℕ) (R : Type) [CommRing R] : Fin (n+1) → R := Fin.cons 1 0

theorem axis_span : Ideal.span (Set.range (axis n R)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨0, rfl⟩

theorem dup_axis (e : Bool) : duplicate e (axis n R) = axis (n+n) R := by
  funext j
  refine Fin.cases rfl (Fin.addCases (fun i => ?_) (fun i => ?_)) j
  · rw [dup_left]
    simp [axis]
  · rw [dup_right]
    simp [axis]

def tip (R : Type) [CommRing R] (n : ℕ) : QP.trivial R ⟶ Lawn R n :=
  ⟨{ app := fun _ _ => PS.Point.mkPts _ axis_span
     naturality := by
       intro S T _ _ f g i w _
       apply (PS.Point.coords_mkPts _ _).unique
       have m : (fun j => i (axis n S j)) = axis n T := by
         funext j
         induction j using Fin.cases <;> simp [axis]
       exact m ▸ (PS.Point.coords_mkPts _ axis_span).map i }⟩

theorem tip_coords : ((tip R n).hom.app f ()).Coords (axis n S) :=
  PS.Point.coords_mkPts _ axis_span

theorem plane_tip (e : Bool) :
    ((plane h hp e).hom.app f ((tip R n).hom.app f ())).Coords (axis (n+n) S) 1 := by
  have q := plane_coords h hp e (tip_coords (f := f))
  rw [dup_axis,show axis n S 0 = 1 from rfl,one_pow] at q
  exact q

theorem tip_closed (R : Type) [CommRing R] (n : ℕ) :
    IsClosedImmersion (tip R n).hom.scheme.left := by
  rw [IsClosedImmersion.iff_isProper_and_mono,Sch.mono_scheme_iff,Sch.mono_iff_app]
  exact ⟨(QP.trivial_proj R).proper _, fun _ _ _ _ => rfl⟩

variable (h2 : IsUnit (2:R))
include h2

theorem crossing_local [IsLocalRing S]
    (he : ((plane h hp false).hom.app f a).base =
      ((plane h hp true).hom.app f a').base) :
    (tip R n).hom.app f () = a ∧ (tip R n).hom.app f () = a' := by
  obtain ⟨rfl,x,cx,hx⟩ := same_local h hp he
  have hw : IsUnit (2:S) := by simpa [map_ofNat] using h2.map f
  have tail (i : Fin n) : x i.succ = 0 := by
    have t := congrFun hx (Fin.natAdd n i).succ
    rw [dup_right,dup_right] at t
    apply hw.mul_left_cancel
    rw [two_mul, mul_zero]
    exact eq_neg_iff_add_eq_zero.mp t
  have h0 : IsUnit (x 0) := by
    obtain ⟨i,hi⟩ := a.exists_inChart
    rw [cx.inChart_iff] at hi
    induction i using Fin.cases with
    | zero => exact hi
    | succ i => exact (hi.ne_zero (tail _)).elim
  rw [and_self]
  apply (scale_coords tip_coords h0.unit).unique
  have eq : (↑h0.unit : S) • axis n S = x := by
    funext j
    induction j using Fin.cases <;> simp [axis,tail]
  rwa [eq]

theorem pullback : QP.PB (tip R n) (tip R n) (plane h hp false) (plane h hp true) where
  w := by
    apply Sch.hom_ext
    intro S _ f _
    exact (plane_tip h hp false).unique (plane_tip h hp true)
  ext _ _ := rfl
  lift {S} _ {f} a b he := by
    refine ⟨(), ?_, ?_⟩ <;> apply Sch.pt_ext_local <;>
      intro T _ _ i <;> rw [← (tip R n).hom.naturality] <;>
      have this := crossing_local h hp h2
        (a := (Lawn R n).space.map i rfl a)
        (a' := (Lawn R n).space.map i rfl b)
        (by rw [(plane h hp false).hom.naturality,(plane h hp true).hom.naturality,he])
    · exact this.1
    · exact this.2

theorem disjoint [IsLocalRing S] :
    (plane h hp false).hom.app f a ≠ h.deck.hom.app f ((plane h hp true).hom.app f a') := by
  intro he
  obtain ⟨e,e'⟩ := crossing_local h hp h2 (a := a) (a' := a') (by rw [he]; rfl)
  subst a; subst a'
  have wh := plane_tip (f := f) h hp false
  rw [he] at wh
  have neq : IsUnit (2:S) := by simpa [map_ofNat] using h2.map f
  apply neq.ne_zero
  rw [show (2:S) = 1 + 1 by ring,← eq_neg_iff_add_eq_zero]
  exact wh.w_unique (plane_tip h hp true).turn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Planes
