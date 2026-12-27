module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible

/-!
# Volume controls

Ledger coefficient operations, concert compatibility, and torsion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {a a' : Spokes} {M : FAb}

open scoped FastRoll

namespace Band
variable (S : Band b p M)

def op : End M →* S.B.Op where
  toFun f :=
    ⟨fun P x => S.turnBox P x f,fun _ _ => Folio.Sends.res_nat ..⟩
  map_one' := Ledger.Op.ext (fun P x => by
    change (P.page x).map (S.turn (𝟙 _)) = 𝟙 _
    rw [S.turn_id,Folio.map_id])
  map_mul' f g := Ledger.Op.ext (fun P x => by
    change (P.page x).map (S.turn (g.hom ≫ f.hom)) = S.turnBox _ _ g ≫ S.turnBox _ _ f
    rw [S.turn_comp,Folio.map_comp])

lemma overture_op (hr : b.Room D) (P : Runs b.I p) (f : End M) :
    S.overture hr P ≫ (S.op f).finish.app _ _ =
      D.W.map f.hom ≫ S.overture hr P := by
  apply S.B.finish_ext
  intro n
  rw [Category.assoc,Ledger.Op.finish_π,overture_π_assoc,Category.assoc,overture_π]
  exact S.hammer_coeff hr _ f

abbrev coeff (p : Nat.Primes) (D : Sheet C) (a : Spokes) (f : End M) :=
  ((D.coeff a f).localMap (v p)).mapJ ((D.coeff_fits a f (v p)).refl 0)

lemma concert_op (h : b.Covers D a) (f : End M) :
    S.concert h ≫ coeff p D a f =
      (S.op f).finish.app _ _ ≫ S.concert h := by
  apply (tune p D a M).jet_ext
  intro l
  obtain ⟨_,k⟩ := (S.eventually_cue h ⊤ l).exists
  rw [Category.assoc,coeff,
    P4.Wide.Band.Hom.mapJ_π _ _ ((D.coeff_fits a f (v p)).refl l),
    S.concert_π_assoc h k,S.ticket_coeff,Category.assoc,S.concert_π h k,
    Ledger.Op.finish_π_assoc]
  rfl

private lemma torsion : Nat.card M.obj • 𝟙 S.X = 0 := by
  let L : (M.obj ⟶ M.obj) →+ (S.X ⟶ S.X) :=
    AddMonoidHom.mk' S.turn S.turn_add
  have hm : Nat.card M.obj • 𝟙 M.obj = 0 := by
    ext x
    exact Common.KilledBy.card _ _
  rw [← show L (𝟙 _) = 𝟙 _ from S.turn_id, ← map_nsmul,hm,map_zero]

lemma torsion_box (P x) : Nat.card M.obj • 𝟙 (S.B.obj P x) = 0 := by
  have h : Nat.card M.obj • 𝟙 (QSlot S.X P.pins) = 0 := by
    rw [← cancel_epi (QSlot.π S.X P.pins),Preadditive.comp_nsmul,Category.comp_id,comp_zero]
    nth_rw 1 [← Category.id_comp (QSlot.π S.X P.pins)]
    rw [← Preadditive.nsmul_comp,S.torsion,zero_comp]
  have t := NatTrans.congr_app h x
  rw [NatTrans.app_nsmul,NatTrans.id_app,NatTrans.app_zero] at t
  have s := congrArg (sections _ _).map t
  rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,Functor.map_zero] at s
  exact s

lemma torsion_roll (τ P x) : Nat.card M.obj • 𝟙 ((S.B.roll τ).obj P x) = 0 := by
  have ft (d) : Nat.card M.obj • 𝟙 (S.B.finish.obj P d) = 0 := by
    apply S.B.finish_ext
    intro n
    rw [Preadditive.nsmul_comp,Category.id_comp,← Category.comp_id (S.B.π P d n),
      ← Preadditive.comp_nsmul,S.torsion_box,comp_zero,zero_comp]
  apply S.B.roll_ext
  intro n
  rw [Preadditive.comp_nsmul,Category.comp_id,← Category.id_comp (S.B.ι τ P x n),
    ← Preadditive.nsmul_comp,ft,zero_comp,comp_zero]

private lemma bezout {n m : ℕ} (e : n.Coprime m) {Z : Curr C} (h : m • 𝟙 Z = 0) :
    IsIso (n • 𝟙 Z) := by
  obtain ⟨u,v,r⟩ := e.isCoprime
  have eq := congrArg (fun k : ℤ => k • 𝟙 Z) r
  simp only [add_smul,mul_smul,natCast_zsmul,h,smul_zero,add_zero,one_smul] at eq
  refine ⟨u • 𝟙 Z, ?_, ?_⟩
  · rw [Preadditive.comp_zsmul,Category.comp_id]; exact eq
  · rw [Preadditive.zsmul_comp,Category.id_comp]; exact eq

lemma away {ℓ : Nat.Primes} (hne : p ≠ ℓ) (hm : Common.Admissible {ℓ} M.obj) (P x) :
    IsIso (p.1 • 𝟙 ((S.B.roll True).obj P x)) :=
  bezout (hm.coprime (by simpa)) (S.torsion_roll ..)

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
