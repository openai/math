module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.PDComm

public noncomputable section

/-!
# Poincaré pairing

Our primary convention: compact class first.
Here: definitions, basic compatibilities.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation

open Sing Function _root_.Topology Topology Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Stage X} {B : Stage Y}
  {M N : Type} [AddCommGroup M] [AddCommGroup N] {R : Type} [CommRing R]
variable {L : Type} [AddCommGroup L]

variable (o : A.Orientation) (p : B.Orientation) {n : ℕ} {f : X → Y}

private noncomputable opaque pdStore (u : M →+ N →+ L) :
    { b : CompactBetti X M →+ Betti X N →+ L //
        ∀ x y, b x y = o.trace L ((kRightWith _ u).H x y) } :=
  ⟨{ toFun := fun a => (o.trace L).comp ((kRightWith _ u).H a)
     map_add' := by intros; ext; simp
     map_zero' := by ext; simp }, fun _ _ => rfl⟩

/-- Pairing using any biadditive coefficient map. -/
def pdWith (u : M →+ N →+ L) :
    CompactBetti X M →+ Betti X N →+ L :=
  (pdStore o u).val

@[expose] section

theorem pdWith_eq (u : M →+ N →+ L) (a : CompactBetti X M) (b : Betti X N) :
    o.pdWith u a b = o.trace L ((kRightWith _ u).H a b) :=
  (pdStore o u).property a b

theorem pdWith_zero (h : ∀ x, A.dim x = n) (u : M →+ N →+ L)
    {i j : ℤ} {a b} (ha : (CompactBetti X M).Deg i a) (hb : (Betti X N).Deg j b)
    (hne : i+j ≠ n) :
    o.pdWith u a b = 0 := by
  rw [pdWith_eq]
  exact o.trace_zero h ((kRightWith _ u).H.deg ha hb) hne

theorem pdWith_parts (h : ∀ x, A.dim x = n) (u : M →+ N →+ L)
    {i j : ℤ} (e : i+j = n) (a : CompactBetti X M) (b : Betti X N) :
    o.pdWith u ((CompactBetti X M).part i a) b =
      o.pdWith u a ((Betti X N).part j b) := by
  induction a using DG.induction with
  | add _ _ e e' => simp [e,e']
  | deg k a ha =>
    rcases eq_or_ne i k with rfl|ne
    · rw [ha.eq]
      induction b using DG.induction with
      | add _ _ e e' => simp only [map_add]; rw [← e, ← e']
      | deg l b hb =>
        rcases eq_or_ne j l with rfl|ne
        · rw [hb.eq]
        · rw [hb.eq_zero ne, map_zero, o.pdWith_zero h u ha hb (by omega)]
    · rw [ha.eq_zero ne, map_zero, AddMonoidHom.zero_apply,
        o.pdWith_zero h u ha (DG.deg_part ..) (by omega)]

theorem trace_left_even (h : ∀ x, A.dim x = n) (he : Even n)
    (u : M →+ N →+ L) (a : Betti X M) (b : CompactBetti X N) :
    o.trace L ((kLeftWith _ u).H a b) =
      o.pdWith u.flip b ((Betti X M).odd a) := by
  induction a using DG.induction with
  | add _ _ e e' => simp [e,e']
  | deg i a ha =>
    induction b using DG.induction with
    | add _ _ e e' => simp [e,e']
    | deg j b hb =>
      rw [kLeftWith_comm u ha hb, map_tw, ← pdWith_eq]
      rw [ha.odd, map_tw]
      by_cases e : j+i = n
      · rw [show i*j = i*(n:ℤ) - i*i by rw [← e, mul_add, add_sub_cancel_right],
          tw_sub_apply, tw_even _ ((show Even (n:ℤ) by exact_mod_cast he).mul_left _), tw_self]
      · rw [o.pdWith_zero h _ hb ha e, tw_zero, tw_zero]

theorem pdWith_coeff {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']
    (u : M →+ N →+ L) (u' : M' →+ N' →+ L')
    (v : M →+ M') (w : N →+ N') (t : L →+ L')
    (he : ∀ x y, t (u x y) = u' (v x) (w y))
    (a : CompactBetti X M) (b : Betti X N) :
    t (o.pdWith u a b) = o.pdWith u' ((kCoeff _ v).H a) (bCoeff X w b) := by
  rw [pdWith_eq, ← trace_kCoeff, kCoeff_kRightWith_H u u' v w t he, pdWith_eq]

theorem pdWith_push (h : ∀ y, B.dim y = n) (hf : IsOpenEmbedding f)
    (hs : o.Preserves p f)
    (u : M →+ N →+ L) (a : CompactBetti X M) (b : Betti Y N) :
    p.pdWith u (bCompactPush hf M a) b =
      o.pdWith u a (bPull hf.continuous N b) := by
  have := B.metrizableSpace
  rw [pdWith_eq, ← bCompactPush_kRightWith, o.trace_push p h hf hs, pdWith_eq]

theorem pdWith_bCnst (u : M →+ N →+ L) (a : CompactBetti X M) (t : N) :
    o.pdWith u a (bCnst X N t) = u (o.trace M a) t := by
  rw [pdWith_eq, kRightWith_bCnst, trace_kCoeff]; rfl

theorem pdWith_compactFull [CompactSpace X]
    (u : M →+ N →+ L) (a : Betti X M) (b : Betti X N) :
    o.pdWith u ((compactFull X M).H a) b = o.classic L (bCupWith X u a b) := by
  rw [pdWith_eq, ← classic_kι, kι_kRightWith_H, kι_kFull_H]

/-- Poincaré pairing with ring and module coefficients. -/
def pdOver (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    CompactBetti X R →ₗ[R] Betti X M →ₗ[R] M :=
  LinearMap.mk₂ R (fun a b => o.pdWith .smul a b) (by simp)
    (by intros; rw [pdWith_eq, (kRightWith_smul_bilinear _ R M).H.smul_left,
      trace_smul, pdWith_eq])
    (by simp)
    (by intros; rw [pdWith_eq, (kRightWith_smul_bilinear _ R M).H.smul_right,
      trace_smul, pdWith_eq])

/-- Poincaré pairing. -/
abbrev pd (R : Type) [CommRing R] :
    CompactBetti X R →ₗ[R] Betti X R →ₗ[R] R :=
  o.pdOver R R

theorem pdOver_eq [Module R M] (a : CompactBetti X R) (b : Betti X M) :
    o.pdOver R M a b = o.trace M ((kRightWith _ .smul).H a b) :=
  o.pdWith_eq (.smul : R →+ M →+ M) a b

theorem pd_eq (a : CompactBetti X R) (b : Betti X R) :
    o.pd R a b = o.trace R ((kRight _ R).H a b) :=
  pdOver_eq ..

theorem pairAt_pd (h : ∀ x, A.dim x = n) (R : Type) [CommRing R] :
    PairAt (n:ℤ) (o.pd R) :=
  fun _ _ _ _ ha hb e => o.pdWith_zero h (.mul : R →+ R →+ R) ha hb e

theorem pd_push (h : ∀ y, B.dim y = n) (hf : IsOpenEmbedding f)
    (hs : o.Preserves p f)
    (a : CompactBetti X R) (b : Betti Y R) :
    p.pd R (bCompactPush hf R a) b = o.pd R a (bPull hf.continuous R b) :=
  o.pdWith_push p h hf hs (.mul : R →+ R →+ R) a b

theorem pd_coeff {S : Type} [CommRing S] (f : R →+* S)
    (a : CompactBetti X R) (b : Betti X R) :
    f (o.pd R a b) =
      o.pd S ((kCoeff _ f.toAddMonoidHom).H a) (bCoeff X f.toAddMonoidHom b) :=
  o.pdWith_coeff (.mul : R →+ R →+ R) (.mul : S →+ S →+ S)
    f.toAddMonoidHom f.toAddMonoidHom f.toAddMonoidHom
    (fun x y => map_mul f x y) a b

theorem pd_compactFull [CompactSpace X] (a b : Betti X R) :
    o.pd R ((compactFull X R).H a) b = o.classic R (bCup X R a b) :=
  o.pdWith_compactFull (.mul : R →+ R →+ R) a b

theorem trace_left_even_mul (h : ∀ x, A.dim x = n) (he : Even n)
    (a : Betti X R) (b : CompactBetti X R) :
    o.trace R ((kLeft _ R).H a b) =
      o.pd R b ((Betti X R).odd a) := by
  rw [kLeft, o.trace_left_even h he]
  have e : (AddMonoidHom.mul (R := R)).flip = .mul := by ext x y; exact mul_comm _ _
  rw [e]
  rfl

theorem pdOver_coeff [Module R M] [Module R N]
    (f : M →+ N) (h : ∀ (r : R) m, f (r • m) = r • f m)
    (a : CompactBetti X R) (b : Betti X M) :
    f (o.pdOver R M a b) = o.pdOver R N a (bCoeff X f b) := by
  have e := o.pdWith_coeff (.smul : R →+ M →+ M) (.smul : R →+ N →+ N)
    (.id R) f f h a b
  rw [kCoeff_id] at e
  simp at e
  exact e

theorem pdOver_int_coeff (f : M →+ N)
    (a : CompactBetti X ℤ) (b : Betti X M) :
    f (o.pdOver ℤ M a b) = o.pdOver ℤ N a (bCoeff X f b) :=
  o.pdOver_coeff f (fun _ _ => map_zsmul ..) a b

theorem pdOver_parts [Module R M] (h : ∀ x, A.dim x = n)
    {i j : ℤ} (e : i+j = n) (a : CompactBetti X R) (b : Betti X M) :
    o.pdOver R M ((CompactBetti X R).part i a) b =
      o.pdOver R M a ((Betti X M).part j b) :=
  o.pdWith_parts h (.smul : R →+ M →+ M) e a b

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation
