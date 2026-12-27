module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Shot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeNTors

/-!
# Semiabelian tracks: slicing curves with connected division pullbacks
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Interp

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance] Site.j_open

variable {I : Type} {S : Scene I} {W : Site}

open BSD.P2

variable {G : GS ℚ}

abbrev ΩG (G : GS ℚ) := G.bc (algebraMap ℚ Ω)

/-- Curves along which we build bridges in G. -/
structure Track (G : GS ℚ) (W : Site) where
  f : W.U ⟶ (G.bc (algebraMap ℚ Ω)).space
  connected (n : ℕ+) :
    ConnectedSpace (Sch.fiberProd f (((n : ℕ)) • 𝟙 (ΩG G)).space).scheme.left


namespace Track

open Sch

variable (f g : W.U ⟶ (ΩG G).space) (n : ℕ+)
variable {A B : Type} [CommRing A] [CommRing B]

local instance pt_space {R A : Type} [CommRing R] [CommRing A] (H : GS R) (a : R →+* A) :
    AddCommGroup (H.space.pt a) :=
  inferInstanceAs (AddCommGroup (H.pt a))

abbrev cover : Sch Ω :=
  fiberProd f (((n : ℕ)) • 𝟙 (ΩG G)).space

lemma rel {a : Ω →+* A} (x : (cover f n).pt a) :
    (n : ℕ) • x.1.2 = f.app _ x.1.1 := x.2.symm

abbrev konst (x : (ΩG G).pts Ω) (a : Ω →+* A) : (ΩG G).pt a :=
  (ΩG G).map a rfl x

lemma map_konst {a : Ω →+* A} {b : Ω →+* B} (i : A →+* B) (h : i.comp a = b)
    (x : (ΩG G).pts Ω) :
    (ΩG G).map i h (konst x a) = konst x b := by
  subst b
  exact (ΩG G).space.map_map _ _ _ _ _

def shift (x : (ΩG G).pts Ω) : W.U ⟶ (ΩG G).space where
  app a u := f.app _ u + konst x a
  naturality i h u := by
    change f.app _ _ + _ = (ΩG G).map _ _ (_ + _)
    rw [map_add,map_konst]
    exact congrArg (· + _) (f.naturality i h u)

structure Rot (x : (ΩG G).pts Ω) : Prop where
  eq {D : Type} [CommRing D] {a : Ω →+* D} (u : W.U.pt a) :
    g.app _ u = f.app _ u + (n : ℕ) • konst x a

variable {f g n} {x : (ΩG G).pts Ω}

def Rot.hom (h : Rot f g n x) : cover f n ⟶ cover g n where
  app a z := ⟨⟨z.1.1,z.1.2 + konst x a⟩,by
    change g.app _ _ = (n : ℕ) • (_ + _)
    rw [h.eq,smul_add,rel]⟩
  naturality i hi z := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change _ + konst x _ = (ΩG G).map _ _ (_ + _)
    rw [map_add,map_konst]; rfl

lemma Rot.iso (h : Rot f g n x) : IsIso h.hom.scheme.left := by
  have neg {D : Type} [CommRing D] (a : Ω →+* D) : konst (-x) a = -konst x a :=
    map_neg ((ΩG G).map a rfl) x
  let k : Rot g f n (-x) :=
    ⟨fun u => by rw [h.eq, neg, smul_neg, add_neg_cancel_right]⟩
  apply (isIso_scheme_iff _).mpr
  refine ⟨k.hom,hom_ext fun _ z => Subtype.ext (Prod.ext rfl ?_),
    hom_ext fun _ z => Subtype.ext (Prod.ext rfl ?_)⟩
  · change _ + konst x _ + konst (-x) _ = z.1.2
    rw [neg]
    simp
  · change _ + konst (-x) _ + konst x _ = z.1.2
    rw [neg]
    simp

variable (f n)

abbrev deckGrp (G : GS ℚ) (n : ℕ+) :=
  Multiplicative (ntors ((G.bc (algebraMap ℚ Ω)).pts Ω) n)

lemma deckRot (x : deckGrp G n) : Rot f f n x.toAdd.val := by
  refine ⟨fun u => ?_⟩
  erw [konst, ← map_nsmul, ntors.smul_val, map_zero, add_zero]

abbrev proj : cover f n ⟶ W.U := fiberFst _ _

lemma konst_self (x : (ΩG G).pts Ω) :
    konst x (algebraMap Ω Ω) = x := (ΩG G).space.map_id x

def deck : Interp.Deck (proj f n) (deckGrp G n) where
  act x := (deckRot f n x).hom
  «over» _ := rfl
  one := hom_ext fun a z => Subtype.ext (Prod.ext rfl (by
    change _ + konst (0 : (ΩG G).pts Ω) _ = z.1.2
    have hz : konst (0 : (ΩG G).pts Ω) a = 0 := map_zero ((ΩG G).map a rfl)
    rw [hz, add_zero]))
  mul x y := hom_ext fun _ z => Subtype.ext (Prod.ext rfl (by
    change z.1.2 + konst (x.toAdd.val + y.toAdd.val) _ =
      z.1.2 + konst y.toAdd.val _ + konst x.toAdd.val _
    unfold konst
    rw [map_add,add_assoc,add_comm ((ΩG G).map _ _ _)]))
  transitive y z e := by
    change y.1.1 = z.1.1 at e
    let x : deckGrp G n := .ofAdd ⟨z.1.2 - y.1.2, by
      change (n : ℕ) • (z.1.2 - y.1.2) = 0
      rw [smul_sub,rel,rel,e,sub_self]⟩
    refine ⟨x,Subtype.ext (Prod.ext e ?_),fun w h => ?_⟩
    · change y.1.2 + konst (z.1.2 - y.1.2) _ = _
      rw [konst_self, add_sub_cancel]
    · have q : y.1.2 + konst w.toAdd.val (algebraMap Ω Ω) = z.1.2 :=
        congrArg (fun u => u.1.2) h
      rw [konst_self] at q
      exact Multiplicative.toAdd.injective (Subtype.ext (eq_sub_iff_add_eq'.mpr q))


variable {n}

def down {m : ℕ+} (h : (m : ℕ) ∣ n) : cover f n ⟶ cover f m where
  app _ z := ⟨⟨z.1.1, ((n : ℕ) / (m : ℕ)) • z.1.2⟩,by
    change _ = (m : ℕ) • (((n : ℕ) / (m : ℕ)) • z.1.2)
    rw [← mul_smul,Nat.mul_div_cancel' h,rel]⟩
  naturality i hi z := Subtype.ext (Prod.ext rfl
    (map_nsmul ((ΩG G).map i hi) _ z.1.2).symm)

variable [G.IsSplitSemiAV] (t : Track G W)

@[instance_reducible]
def sys : System W where
  Y := cover t.f
  map := proj t.f
  connected := t.connected
  down := down t.f
  down_map _ := rfl
  finite n := by
    apply MorphismProperty.of_isPullback (P := @IsFinite)
      (fiberSquare _ _).scheme.flip
    apply GS.NatHom.IsFiniteIsogeny.finite
    apply GS.NatHom.IsFiniteIsogeny.of_ker_pt (.id Ω) _ le_rfl
    exact (ΩG G).finite_ntors _ _
  etale n := by
    apply MorphismProperty.of_isPullback (P := @Etale)
      (fiberSquare _ _).scheme.flip
    exact (ΩG G).nsmul_etale _ (isUnit_iff_ne_zero.mpr (by exact_mod_cast n.pos.ne'))

def translate (x : (ΩG G).pts Ω) : Track G W where
  f := shift t.f x
  connected n := by
    obtain ⟨y,rfl⟩ := (ΩG G).surjective_nsmul (algebraMap Ω Ω) (n : ℕ) x
    have h : Rot t.f (shift t.f ((n : ℕ) • y)) n y :=

      ⟨fun u => congrArg (_ + ·) (map_nsmul ((ΩG G).map _ _) _ _)⟩
    have := t.connected n
    have := h.iso
    exact h.hom.scheme.left.surjective.connectedSpace h.hom.scheme.left.continuous

def weight (G : GS ℚ) : ℕ :=
  Module.finrank ℤ G.betti

lemma solvable : t.sys.IsSolvableCover (weight G) := by
  let σ : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  intro n
  refine ⟨deckGrp G n, inferInstance, ?_, inferInstance, ?_, ⟨deck t.f n⟩⟩
  · have : Finite (ntors ((G.bc (algebraMap ℚ Ω)).pts Ω) n) := (ΩG G).finite_ntors _ _
    exact Finite.of_equiv _ Multiplicative.ofAdd
  · apply dvd_of_eq
    have h := G.bijective_ntors_map σ.toRingHom
      (show σ.toRingHom.comp (algebraMap ℚ Ω) = algebraMap ℚ ℂ from Subsingleton.elim ..)
      (n : ℕ)
    exact (Nat.card_congr (Multiplicative.toAdd.trans (Equiv.ofBijective _ h))).trans
      ((G.bc (algebraMap ℚ ℂ)).card_ntors_complex n.pos.ne')


variable {T : Tower} (L : Along T t.sys)

def division : Division T G where
  f := L.target ≫ t.f
  lift n _ _ _ o y h := L.lift n o ⟨⟨L.target.app _ o,y⟩,h.symm⟩ rfl
  natural n _ _ _ _ _ _ i hi o y h h' := by
    rw [L.map_lift]
    congr 1
    exact Subtype.ext (Prod.ext (L.target.naturality i hi o) rfl)
  proj n _ _ _ o y h := L.p_lift n o _ _
  inj n o y y' h h' e := by
    have v := (L.lift_bijective n o).1 (a₁ := ⟨⟨⟨_,y⟩,h.symm⟩,rfl⟩)
      (a₂ := ⟨⟨⟨_,y'⟩,h'.symm⟩,rfl⟩) (Subtype.ext e)
    exact congrArg (fun z => z.1.1.2) v
  surj n o x hx := by
    obtain ⟨⟨⟨⟨u,y⟩,e⟩,hu⟩,w⟩ := (L.lift_bijective n o).2 ⟨x,hx⟩
    change u = _ at hu
    subst u
    exact ⟨y,e.symm,congrArg Subtype.val w⟩
  down h o y h₁ h₂ := L.down_lift h _ _ _

lemma divPoint {U : DivTable T} (a : U.Index n) :
    (t.division L).divPoint a = (L.label a).1.2 := by
  have h : L.label a =
      ⟨⟨_,(t.division L).divPoint a⟩, ((t.division L).divPoint_spec a).symm⟩ :=
    (L.label_eq_iff a _ rfl).mpr ((t.division L).lift_divPoint a)
  rw [h]


def bridge {B : Blades} (L : Along B.T t.sys)
    {δ : G.pts Ω} {x z : W.U.pts Ω}
    (ha : B.Anchors (L.target.onPts Ω) x z)
    (hx : t.f.onPts Ω x = 0) (hz : t.f.onPts Ω z = δ) : GBridge G δ where
  B := B
  div := t.division L
  anchors :=
    ⟨fun a i h => (congrArg _ (ha.first a i h)).trans hx,
     fun j => (congrArg _ (ha.last j)).trans hz⟩

lemma exists_track (v : (ΩG G).Lie) (y : G.pts Ω) :
    ∃ W, ∃ t : Track G W, ∃ p : W.U.pts (DualNumber Ω),
      t.f.onPts _ p = v.val ∧ t.f.onPts Ω (W.U.map (DualNum.proj Ω) rfl p) = 0 ∧
      ∃ z, t.f.onPts Ω z = y := by
  obtain ⟨W,f,p,z,hp,hz,c⟩ := exists_slice (ΩG G) y v
  exact ⟨W,⟨f,c⟩,p,hp,(f.naturality _ _ p).trans
    ((congrArg _ hp).trans v.reduce_eq_zero),z,hz⟩

lemma fixed (δ : G.pts Ω) : Nonempty (GBridge G δ) := by
  obtain ⟨W,t,p,_,hx,z,hz⟩ := exists_track 0 δ
  obtain ⟨B,L,ha⟩ := fixed_blades (W.U.map (DualNum.proj Ω) rfl p) z (splits t.solvable)
  exact ⟨t.bridge L ha hx hz⟩

end Track
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
