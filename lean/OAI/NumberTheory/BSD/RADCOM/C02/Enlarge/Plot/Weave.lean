module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Page

/-!
# Tensor by weaving

The assignments when tensoring decompose into classes according to
where the positions from each of the layouts go. This gives the wire
routing a product display to the full page.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ
open Exp
variable [Copies F] {D : τ → Slots}
variable {X Y Z U : Exp.frame F D}
local notation "𝓔" => Exp.frame F D

namespace Bands

variable {L M T : Layout τ}

def bendRight (a : Hom T (L ++ₗ M)) (x : Hom L L × Hom M M) :
    Hom T (L ++ₗ M) :=
  a.trans (x.1.append x.2)

def band (a : Hom T (L ++ₗ M)) := Set.range (bendRight a)

lemma bend_inj (a : Hom T (L ++ₗ M)) :
    Function.Injective (bendRight a) := by
  intro x y h
  have e (k : (L ++ₗ M).idx) := congrArg (fun z => z.e (a.e.symm k)) h
  apply Prod.ext
  · exact Hom.ext _ _ fun i => by simpa [bendRight] using e (.inl i)
  · exact Hom.ext _ _ fun j => by simpa [bendRight] using e (.inr j)

lemma self (a : Hom T (L ++ₗ M)) : a ∈ band a := by
  refine ⟨(.refl _, .refl _), ?_⟩
  simp [bendRight]

lemma sub (a : Hom T (L ++ₗ M)) (x) :
    band (bendRight a x) ⊆ band a := by
  rintro _ ⟨y,rfl⟩
  refine ⟨(x.1.trans y.1,x.2.trans y.2), ?_⟩
  apply Hom.ext; intro i; simp [bendRight]

lemma eq (a : Hom T (L ++ₗ M)) (x) :
    band (bendRight a x) = band a := by
  have e : bendRight (bendRight a x) (x.1.symm,x.2.symm) = a := by
    apply Hom.ext; intro i; simp [bendRight]
  exact Set.Subset.antisymm (sub a x) (by
    simpa only [e] using sub (bendRight a x) (x.1.symm,x.2.symm))

abbrev Index (L M T : Layout τ) :=
  Set.range (@band _ L M T)

def rep (i : Index L M T) : Hom T (L ++ₗ M) :=
  i.2.choose

lemma rep_spec (i : Index L M T) : band (rep i) = i.1 :=
  i.2.choose_spec

lemma bij :
    Function.Bijective (fun p : Index L M T × (Hom L L × Hom M M) =>
      bendRight (rep p.1) p.2) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    change bendRight (rep i) x = bendRight (rep j) y at h
    have e := congrArg band h
    rw [eq, eq, rep_spec, rep_spec] at e
    obtain rfl := Subtype.ext e
    obtain rfl := bend_inj _ h
    rfl
  · intro a
    let i : Index L M T := ⟨band a, a,rfl⟩
    have m : a ∈ band (rep i) := (rep_spec i).symm ▸ (show a ∈ i.1 from self a)
    obtain ⟨x,h⟩ := m
    exact ⟨(i,x), h⟩

def blend (c : Hom (L ++ₗ M) T) :
    (Index L M T × Hom L L × Hom M M) ≃ Hom T T :=
  let z : Hom T (L ++ₗ M) ≃ Hom T T := {
    toFun h := h.trans c
    invFun h := h.trans c.symm
    left_inv h := by simp [Hom.trans_assoc]
    right_inv h := by simp [Hom.trans_assoc]
  }
  (Equiv.ofBijective _ bij).trans z

end Bands

open Bands

abbrev weaveSlots (X Y : 𝓔) : Slots :=
  let s := Index X.lay Y.lay (X ▣ Y).lay
  let h := (chart X Y).symm
  have : Nonempty s := ⟨⟨band h, h,rfl⟩⟩
  let : Fintype s := (Set.finite_range _).fintype
  Slots.of s

def weaveLayout (X Y : 𝓔) (i : weaveSlots X Y) :
    Hom (X.lay ++ₗ Y.lay) (X ▣ Y).lay :=
  (rep i).symm

section

def bandsSide (A : Type) (B : Type 1) (C : Type) :
    A × B × C ≃ B × A × C :=
  (Equiv.prodAssoc ..).symm.trans <|
    ((Equiv.prodComm ..).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc ..)

/-- Weave keys. -/
def weaveKey (X Y : 𝓔) (ω : F.Ω) :
    weaveSlots X Y × Key X X.lay ω × Key Y Y.lay ω ≃
      Key (X ▣ Y) (X ▣ Y).lay ω :=
  ((Equiv.refl _).prodCongr (Equiv.prodProdProdComm ..)).trans <|
    (bandsSide ..).trans <| F.pack.prodCongr (blend (chart X Y))

variable {ω : F.Ω}

lemma weaveKey_eq (i : weaveSlots X Y)
    (k : Key X X.lay ω) (l : Key Y Y.lay ω) :
    weaveKey X Y ω (i,k,l) =
      turn ((𝓔).id (X ▣ Y)) (weaveLayout X Y i) (Key.zip k l) := by
  rw [turn_id]; rfl

def toPair (X Y : 𝓔) (ω : F.Ω) :
    weaveSlots X Y × Key X X.lay ω × Key Y Y.lay ω ≃
      F.L (F.copy (weaveSlots X Y) ▣ X.spine ▣ Y.spine) ω :=
  ((F.write _ ω).prodCongr
    (((X.index ω).prodCongr (Y.index ω)).trans F.pack)).trans F.pack

variable [Full F]

def weaveRow (X Y : 𝓔) :
    (F.copy (weaveSlots X Y) ▣ X.spine ▣ Y.spine) ⟶ᵍ (X ▣ Y).spine :=
  realize _ _ fun ω =>
    (toPair X Y ω).symm.trans ((weaveKey X Y ω).trans ((X ▣ Y).index ω))

lemma weaveRow_eval (i : weaveSlots X Y)
    (k : Key X X.lay ω) (l : Key Y Y.lay ω) :
    F.eval (weaveRow X Y) ω
        (F.pack (F.write (weaveSlots X Y) ω i, F.pack (X.index ω k, Y.index ω l))) =
      (X ▣ Y).index ω (weaveKey X Y ω (i,k,l)) := by
  change F.eval (weaveRow X Y) ω (toPair X Y ω (i,k,l)) = _
  rw [weaveRow, eval_realize, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]

end

variable [Full F] {ω : F.Ω}

abbrev stageRow (X Y : 𝓔) : F := X.spine ▣ Y.spine
abbrev stage (X Y : 𝓔) : 𝓡 := core D (stageRow X Y) (X ▣ Y).lay

def weavePort (X Y : 𝓔) (i : weaveSlots X Y) : (face X ▣ face Y) ⟶ᵍ stage X Y :=
  (fit X)⁻¹ᵍ ⊠ᵍ (fit Y)⁻¹ᵍ ≫ᵍ coreZip D _ _ _ _ ≫ᵍ
    coreGate D (F.id _) (weaveLayout X Y i)

def weaveEnd (X Y : 𝓔) : (weaveSlots X Y ▤ stage X Y) ⟶ᵍ face (X ▣ Y) :=
  (coreArray D (weaveSlots X Y) (stageRow X Y) (X ▣ Y).lay)⁻¹ᵍ ≫ᵍ
    coreGate D (weaveRow X Y) (.refl _) ≫ᵍ fit (X ▣ Y)

abbrev weave (X Y : 𝓔) : Wire (face X ▣ face Y) (face (X ▣ Y)) :=
  ⟨weaveSlots X Y, (stage X Y).1, weavePort X Y, (weaveEnd X Y).1⟩

lemma weave_lay (X Y : 𝓔) (i : weaveSlots X Y) :
    (weave X Y).lay i = weaveLayout X Y i := by
  have e (L : Layout τ) : (Hom.refl L).symm = Hom.refl L := rfl
  simp [e, Wire.lay, weave, weavePort, fit, coreZip, coreGate]

lemma weave_gate (X Y : 𝓔) : (weave X Y).gate = weaveEnd X Y := rfl

lemma weavePort_eval (i : weaveSlots X Y)
    (k : Key X X.lay ω) (l : Key Y Y.lay ω) (w : Words D X.lay) (v : Words D Y.lay) :
    F.eval (weavePort X Y i).1 ω (F.pack (line k w, line l v)) =
      stem D (F.pack (X.index ω k, Y.index ω l))
        (carry D (weaveLayout X Y i) (pack X.lay Y.lay _ (w,v))) := by
  erw [weavePort, seq_fst, seq_fst, par_fst, inv_fst, inv_fst, Frame.eval_seq,
    Frame.eval_par, fit_inv_line, fit_inv_line, Frame.eval_seq, coreZip_eval,
    coreGate_eval, Frame.eval_id]

lemma weaveEnd_eval (i : weaveSlots X Y)
    (k : Key X X.lay ω) (l : Key Y Y.lay ω) (w : Words D (X ▣ Y).lay) :
    F.eval (weaveEnd X Y).1 ω
      (F.pack (F.write (weaveSlots X Y) ω i,
        stem D (F.pack (X.index ω k, Y.index ω l)) w)) =
      line (weaveKey X Y ω (i,k,l)) w := by
  rw [weaveEnd, seq_fst, seq_fst, inv_fst, Frame.eval_seq,
    F.eval_inv_of _ (coreArray_eval ..), Frame.eval_seq,
    coreGate_eval, weaveRow_eval, fit_line]
  rfl

lemma weave_send (i : weaveSlots X Y)
    (k : Key X X.lay ω) (l : Key Y Y.lay ω) (w : Words D X.lay) (v : Words D Y.lay) :
    (weave X Y).send i (F.pack (line k w, line l v)) =
      line (weaveKey X Y ω (i,k,l))
        (carry D (weaveLayout X Y i) (pack X.lay Y.lay _ (w,v))) := by
  dsimp only [Wire.send, weave]
  rw [weavePort_eval, weaveEnd_eval]

lemma routes_weave (X Y : 𝓔) :
    Routes ((page X).zip (page Y)) (page (X ▣ Y)) ((𝓔).id _) (weave X Y) := by
  intro i ω; erw [F.forall_pack]
  intro r s
  obtain ⟨k,w,rfl⟩ := lines_surj r
  obtain ⟨l,v,rfl⟩ := lines_surj s
  rw [weave_lay, Plot.zip_read, weave_send, page_read, page_read, page_read, weaveKey_eq]
  exact along_turn ((𝓔).id _) _ (Key.zip k l) _


open Web

lemma weave_recipe {W : Web 𝓡} [LooseData W]
    (x : W (face X)) (y : W (face Y)) :
    (fit (X ▣ Y))⁻¹ᵍ ▷ᵍ (weave X Y).run (x ⊗ᵍ y) =
      coreGate D (weaveRow X Y) (.refl _) ▷ᵍ
        ruffle (weaveSlots X Y) (weaveLayout X Y)
          (coreZip D _ _ _ _ ▷ᵍ ((fit X)⁻¹ᵍ ▷ᵍ x ⊗ᵍ (fit Y)⁻¹ᵍ ▷ᵍ y)) := by
  rw [Wire.run, weave_gate, weaveEnd, act_seq, act_seq, inv_act]
  simp [weave, weavePort, ruffle, coreStack]

open C02
variable {σ : Type 1} {S : Signals F} {r : σ → Meter S τ}

lemma Grove.weave_apex (p : Grove r D) (X Y : 𝓔) (a : σ) :
    (weave X Y).run (p.apex X a ⊗ᵍ p.apex Y a) = p.apex (X ▣ Y) a := by
  apply ((r a).W.act_isometry (fit (X ▣ Y))⁻¹ᵍ).injective
  rw [weave_recipe, p.apex_inv, p.apex_inv, p.apex_inv, p.zip_hat,
    ten_zero, p.ruffle_hat, Blocks.stack_const, ten_zero, p.gate_hat, act_zero]

lemma array_travel {W : Web 𝓡} [Lat W] [Loose W] (X Y : 𝓔) (I : Slots)
    (z : W ((I ▤ face X) ▣ face Y)) :
    Travel ((page ((𝓔).copy I ▣ X)).zip (page Y))
      (page ((𝓔).copy I ▣ X ▣ Y))
      ((𝓔).assoc ..) z (((weave X Y).lift I).run (arrayAssoc I _ _ ▷ᵍ z)) := by
  rw [page_array, page_array]
  exact ((Fits.arrayAssoc I _ _).travel z).post (((routes_weave X Y).array_id I).travel _)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
