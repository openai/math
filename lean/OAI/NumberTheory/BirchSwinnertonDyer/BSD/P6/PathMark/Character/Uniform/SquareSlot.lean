module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LogSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Uniform.Uniform
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BundleIso

/-!
Square GL slant evaluation as a detector:
block sums, second Adams operation (via splitting), and polynomial homotopy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open Dia VRep BSDSpec.RegImage Slat

namespace Uniform

variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {G H : Type} [Group G] [Group H] {r s d : ℕ}
variable (α : Action G R r)

def op : Obit (QP.spec a ha) G :=
  ⟨(rank a ha α).chi,fun f => (rank a ha α).chi_nat f⟩

def peek : Cycle G d →ₗ[ℚ] M (of (QP.spec a ha)) M.point :=
  (op a ha α).slant

theorem peek_roll (B : Bank G) (z : B.dia.Ink d) :
    peek a ha α (B.roll z) = (rank a ha α).stitch z B.coda :=
  (op a ha α).slant_roll B z


theorem peek_boundary (x : Cycle G d) (hx : x.val ∈ Boundary G d) :
    peek a ha α x = 0 := (op a ha α).slant_boundary x hx

theorem peek_push (f : H →* G) (x : Cycle H d) :
    peek a ha α (pushCycle d f x) = peek a ha (α.comp f) x :=
  (op a ha (α.comp f)).slant_push (op a ha α) f
    (fun D => (rank a ha α).chi_pre f.toFunctor D) x

theorem peek_deg (x : Cycle G d) : (peek a ha α x).KDeg d := by
  induction x using Bank.unroll with
  | roll => rw [peek_roll]; exact Rank.stitch_deg ..
  | smul _ _ h => rw [map_smul]; exact h.smul _

theorem peek_one (hd : 0 < d) (x : Cycle G d) :
    peek a ha (1 : Action G R r) x = 0 := by
  induction x using Bank.unroll with
  | roll B z =>
    let t := rank_freeFin (still (Discrete Unit) (QP.spec a ha)) r
    let K := (Functor.const (SingleObj G)).obj (Discrete.mk ())
    rw [peek_roll,(rank a ha 1).stitch_iso z B.coda (t.pre K)
      (trivial a ha (1 : Action G R r) (fun _ => rfl))]
    exact t.stitch_constant z B.coda (by omega)
  | smul _ _ h => rw [map_smul,h,smul_zero]

theorem peek_block (β : Action G R s) (γ : Action G R (r+s))
    (h : ∀ g, γ g = SquareGL.block R r s (α g, β g)) (x : Cycle G d) :
    peek a ha γ x = peek a ha α x + peek a ha β x := by
  induction x using Bank.unroll with
  | roll B z =>
    obtain ⟨e⟩ := block a ha α β γ finSumFinEquiv
      (fun g i j => by
        rw [h,SquareGL.block_val]
        simp [Mat.block])
    rw [peek_roll,peek_roll,peek_roll, (rank a ha γ).stitch_iso z B.coda
      ((rank a ha α).prod (rank a ha β)) e]
    exact (rank a ha α).stitch_prod z B.coda (rank a ha β)
  | smul _ _ t => rw [map_smul,map_smul,map_smul,t,smul_add]

theorem peek_twice (γ : Action G R (r+r))
    (h : ∀ g, γ g = SquareGL.twice R r (α g)) (x : Cycle G d) :
    peek a ha γ x = (2 : ℚ) • peek a ha α x := by
  rw [peek_block a ha α α γ (fun g => h g),two_smul ℚ]

theorem peek_alone (hd : 0 < d) (γ : Action G R (r+s))
    (h : ∀ g, γ g = SquareGL.block R r s (α g,1)) (x : Cycle G d) :
    peek a ha γ x = peek a ha α x := by
  rw [peek_block a ha α 1 γ (fun g => h g),peek_one a ha hd,add_zero]

theorem peek_primitive (B : Bank G) (z : B.dia.Ink d)
    (hz : (B.roll z).val ∈ Primitive G d)
    {m : ℕ} (hm : 0 < m) :
    ((m-1).factorial : ℚ) • (peek a ha α (B.roll z)).wt m =
    -(z.pin (QP.spec a ha) ≫ᵐ ((rank a ha α).cAsk B.dia).wt m ≫ᵐ
      B.coda.outro (still _ (QP.spec a ha))) := by
  rw [peek_roll]
  exact Obit.primitive (rank a ha α)
    (trivial a ha (α.comp (1 : G →* G)) (fun _ => map_one α)) B z hz hm

open BSD.Common.Sch

theorem peek_change {S : Type} [CommRing S] (b : ℚ →+* S) (hb : b.Smooth)
    (f : R →+* S) (w : f.comp a = b)
    (β : Action G S r) (h : ∀ g, β g = SquareGL.map f r (α g))
    (x : Cycle G d) :
    peek b hb β x = M.of ⟨specMap f w⟩ ≫ᵐ peek a ha α x := by
  induction x using Bank.unroll with
  | roll B z =>
    let u : QP.spec b hb ⟶ QP.spec a ha := ⟨specMap f w⟩
    let e := change a ha α b hb f w β (fun g => by rw [h]; rfl)
    rw [peek_roll,peek_roll,(rank b hb β).stitch_iso z B.coda
      ((rank a ha α).pull ((Functor.const _).map u)) e,
      (rank a ha α).stitch_pull z B.coda u]
  | smul _ _ k => rw [map_smul,map_smul,k,M.comp_smul]

section

variable {A : Type} [CommRing A] (f : A →+* R) (o : Operations A)

private theorem wedge_map (r : ℕ) :
    Wing.Offers (bundle a ha (SquareGL.map f r))
      (bundle a ha ((SquareGL.map f _).comp (o.wedge r))) := by
  refine wedge a ha _ _ (wedgeEquiv r).symm fun g i j => ?_
  simp only [MonoidHom.comp_apply,SquareGL.map_val,Matrix.map_apply]
  simpa using congrArg f (o.wedge_entry g ((wedgeEquiv r).symm i) ((wedgeEquiv r).symm j))

private theorem tensor_map (r : ℕ) :
    let V := bundle a ha (SquareGL.map f r)
    Nonempty (bundle a ha ((SquareGL.map f _).comp (o.tensor r)) ≅ V.tensor V) := by
  refine tensor a ha (SquareGL.map f r) _ finProdFinEquiv.symm fun g i j => ?_
  simp only [MonoidHom.comp_apply,SquareGL.map_val,Matrix.map_apply]
  simpa only [Equiv.apply_symm_apply,map_mul] using
    congrArg f (o.tensor_entry g (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))

private theorem wing_map (D : Dia (SingleObj (SquareGL A r))) (m : ℕ) :
    ((rank a ha ((SquareGL.map f _).comp (o.tensor r))).chi D).wt m -
      (2 : ℚ) • ((rank a ha ((SquareGL.map f _).comp (o.wedge r))).chi D).wt m =
      (2 : ℚ)^m • ((rank a ha (SquareGL.map f r)).chi D).wt m := by
  let b := rank a ha (SquareGL.map f r)
  rw [(rank a ha ((SquareGL.map f _).comp (o.tensor r))).chi_iso (b.tensor b)
    (tensor_map a ha f o r).some]
  exact Wing.adams b _ rfl (wedge_map a ha f o r) D m

theorem peek_adams (x : Cycle (SquareGL A r) d) (m : ℕ) :
    (peek a ha (SquareGL.map f _) (pushCycle d (o.tensor r) x)).wt m -
      (2 : ℚ) • (peek a ha (SquareGL.map f _) (pushCycle d (o.wedge r) x)).wt m =
    (2 : ℚ)^m • (peek a ha (SquareGL.map f r) x).wt m := by
  rw [peek_push,peek_push]
  induction x using Bank.unroll with
  | smul c _ h =>
    simp only [map_smul,M.wt_smul]
    rw [smul_comm (2:ℚ) c, ← smul_sub,h,smul_comm c]
  | roll B z =>
    have l := (z.pure_pin (QP.spec a ha)).weight
    have k := (B.coda.pure_outro (still _ (QP.spec a ha))).weight
    simp only [peek_roll,Rank.stitch,l.wt_comp₀,k.wt_pre₀]
    rw [← M.comp_smul, ← M.smul_comp, ← M.comp_sub, ← M.sub_comp,
      wing_map,M.smul_comp,M.comp_smul]

theorem peek_pad (hd : 0 < d) (h : r ≤ s) (x : Cycle (SquareGL A r) d) :
    peek a ha (SquareGL.map f _) (pushCycle d (o.pad h) x) =
      peek a ha (SquareGL.map f r) x := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [peek_push]
  refine peek_alone a ha _ hd _ (fun g => ?_) x
  rw [o.pad_eq,MonoidHom.comp_apply,SquareGL.map_pad,SquareGL.pad_add]

theorem peek_double (x : Cycle (SquareGL A r) d) :
    peek a ha (SquareGL.map f _) (pushCycle d (SquareGL.twice A r) x) =
      (2 : ℚ) • peek a ha (SquareGL.map f r) x := by
  rw [peek_push]
  exact peek_twice a ha _ _ (fun g => SquareGL.map_block f (g,g)) x

/-- Weight slot of the character, as detector for the projection theorem. -/
def detector (hd : 0 < d) (m : ℕ) (k : RationalK A d) :
    Detector k m (M (of (QP.spec a ha)) M.point) where
  eval r := (M.wtL m).comp (peek a ha (SquareGL.map f r))
  boundary z hz := by rw [LinearMap.comp_apply,peek_boundary _ _ _ z hz,map_zero]
  pad h z := by rw [LinearMap.comp_apply,LinearMap.comp_apply,peek_pad a ha f _ hd]
  double z := by rw [LinearMap.comp_apply,LinearMap.comp_apply,peek_double,map_smul]
  adams z _ := peek_adams a ha f _ z m

end

/-! ### Polynomial homotopy -/

open BSD.Common Polynomial

private abbrev poly := (C (R := R)).comp a

include ha in
private theorem polyOk : (poly a).Smooth :=
  ha.comp (show (algebraMap R R[X]).Smooth from RingHom.smooth_algebraMap.mpr
    {})

private abbrev line := QP.spec (poly a) (polyOk a ha)

private abbrev forget : line a ha ⟶ QP.spec a ha := ⟨specMap C rfl⟩

private abbrev tuple : line a ha ⟶ (QP.spec a ha).prod (QP.affine ℚ (Fin 1)) :=
  ⟨prodLift (forget a ha).hom ((affineSpace ℚ (Fin 1)).ofPt (fun _ => X))⟩

private theorem tuple_iso : IsIso (tuple a ha) := by
  rw [QP.isIso_iff,Sch.isIso_iff_app]
  intro S _ f
  constructor
  · intro x y h
    refine Subtype.ext (ringHom_ext ?_ ?_)
    · intro r
      exact congrArg (fun p => p.1.val r) h
    · exact congrArg (fun p => p.2 0) h
  · rintro ⟨x,v⟩
    have e : (eval₂RingHom x.val (v 0)).comp C = x.val := by ext; simp
    refine ⟨⟨eval₂RingHom x.val (v 0),Subsingleton.elim _ _⟩,Prod.ext (Subtype.ext e) ?_⟩
    funext i
    change eval₂RingHom x.val (v 0) X = v i
    simp [Subsingleton.elim i 0]

private theorem forget_iso : (M.of (forget a ha)).IsIso := by
  change (M.of (tuple a ha ≫ QP.prodFst _ _)).IsIso
  rw [M.of_comp]
  refine M.IsIso.comp ?_ ?_
  · let := tuple_iso a ha
    refine ⟨M.of (inv (tuple a ha)),?_,?_⟩
    · rw [← M.of_comp,IsIso.hom_inv_id,M.of_id]
    · rw [← M.of_comp,IsIso.inv_hom_id,M.of_id]
  · exact (M.iso_of_iff _).mpr ((QP.locallyProd_fst _ _).bijective_affine archQ ℚ)

private abbrev entry (t : R) : QP.spec a ha ⟶ line a ha :=
  ⟨specMap (evalRingHom t) (Subsingleton.elim _ _)⟩

private theorem entry_forget (t : R) :
    entry a ha t ≫ forget a ha = 𝟙 _ := by
  refine QP.hom_ext (Sch.hom_ext (fun _ x => Subtype.ext <| RingHom.ext fun r => ?_))
  change x.val (evalRingHom t (C r)) = _
  exact congrArg _ (by simp : evalRingHom t (C r) = r)

private theorem entry_const (t u : R) :
    M.of (entry a ha t) = M.of (entry a ha u) :=
  (forget_iso a ha).mono (by rw [← M.of_comp,entry_forget,← M.of_comp,entry_forget])

theorem peek_homotopy (φ : Action G R[X] r) (t u : R) (x : Cycle G d) :
    peek a ha ((SquareGL.map (evalRingHom t) r).comp φ) x =
      peek a ha ((SquareGL.map (evalRingHom u) r).comp φ) x := by
  have e (v : R) : peek a ha ((SquareGL.map (evalRingHom v) r).comp φ) x =
      M.of (entry a ha v) ≫ᵐ peek (poly a) (polyOk a ha) φ x :=
    peek_change (poly a) (polyOk a ha) φ a ha _ _ _ (fun _ => rfl) x
  rw [e t,e u,entry_const a ha t u]

end Uniform
end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
