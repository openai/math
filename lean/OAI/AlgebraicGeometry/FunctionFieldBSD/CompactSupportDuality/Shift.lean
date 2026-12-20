module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Steps

/-! # Frobenius on frames

We also construct, from F/V adjunction, a shift on frames in the twisted
biextension from (x,y) to (FVx,y), p-linear on ink. This will enter two
steps, fixing respectively y and x.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {U : X.UVE} {B : Biext X Y} (P : Pulse p B U)

variable {R S : Type} [CommRing R] [CommRing S] {s : G p →+* R} {t : G p →+* S}
variable [IsLocalRing R] [IsLocalRing S]

variable (c : Cart (baseFr p) X' X) (d : Cart (baseFr p) Y' Y)

omit [IsLocalRing R] in
lemma ink_fro (h : (p : R) = 0) (a : Ink R) :
    Ink.map (fro p h) a = p • a :=
  Ink.val_injective (by rw [Ink.val_map, fro_apply]; rfl)

local instance (h : (p : R) = 0) : IsLocalHom (fro p h) :=
  ⟨fun x => by
    rw [fro_apply]
    exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp⟩

lemma tr_fro {Z : Scheme.{0}} (L : Z.Line) (h : (p : R) = 0)
    (φ : R →+* S) (x : Z.pt R) :
    tr L φ (x.map (fro p h)) = p • tr L φ x := by
  have e := congrArg (fun ψ => tr L ψ x) (fro_comp p h φ).symm
  simpa [tr_comp, ink_fro] using e


lemma gap_fro (L : Paper X Y) (φ : R →+* S) (x : X.atPt s) (y : Y.atPt s) :
    gap L φ (X.mapPt _ (fro_eq s) x) (Y.mapPt _ (fro_eq s) y) =
      p • gap L φ x y := by
  rw [gap,gap,mapPt,mapPt,← map_pairPt,val_map,tr_fro]

variable (B)

lemma fro_l (x x' : X.atPt s) (y : Y.atPt s) :
    B.l (X.mapPt _ (fro_eq s) x) (X.mapPt _ (fro_eq s) x') (Y.mapPt _ (fro_eq s) y) =
      p • B.l x x' y := by
  rw [mapPt,mapPt,BiDraft.local_l,ink_fro]

lemma fro_r (x : X.atPt s) (y y' : Y.atPt s) :
    B.r (X.mapPt _ (fro_eq s) x) (Y.mapPt _ (fro_eq s) y) (Y.mapPt _ (fro_eq s) y') =
      p • B.r x y y' := by
  rw [mapPt,mapPt,BiDraft.local_r,ink_fro]

lemma gap_fr (φ : R →+* S) (x : X.atPt s) (y : Y.atPt s) :
    gap (B.base c d).L φ (c.fr.pt _ x) (d.fr.pt _ y) = p • gap B.L φ x y := by
  rw [Biext.base_L, gap_carry _ _ _ (twist_eq s),lower_fr,lower_fr,gap_fro]

lemma fr_r (x : X.atPt s) (y y' : Y.atPt s) :
    (B.base c d).r (c.fr.pt _ x) (d.fr.pt _ y) (d.fr.pt _ y') = p • B.r x y y' := by
  rw [Biext.base_r _ _ _ (twist_eq s),lower_fr,lower_fr,lower_fr,fro_r]


variable {B}

variable {c d} (σ : SBend (B.base c d) B c.versch d.fr)

def shift (x : X'.atPt s) (y : Y'.atPt s) (a : Ink R) : Ink R :=
  σ.val (X'.mapPt _ (fro_eq s) x) (d.pt (twist_eq s) y) + p • a

private lemma shift_alg {M : Type} [AddCommGroup M] (n : ℕ) (l k x y a b : M) :
    l - n • k + x + y + n • (k + a + b) =
      l + (x + n • a) + (y + n • b) := by simp only [smul_add]; abel

lemma shift_left (x x' : X'.atPt s) (y : Y'.atPt s) (a a' : Ink R) :
    shift σ (x + x') y ((B.base c d).l x x' y + a + a') =
      (B.base c d).l (c.fr.pt _ (c.versch.pt _ x)) (c.fr.pt _ (c.versch.pt _ x')) y +
        shift σ x y a + shift σ x' y a' := by
  rw [shift,shift,shift,map_add,σ.left, lower_after,fro_l]
  conv_rhs =>
    rw [Biext.base_l _ _ _ (twist_eq s),lower_fr,lower_fr,
        ← Hom.pt_mapPt,← Hom.pt_mapPt]
  exact shift_alg ..

lemma shift_right (x : X'.atPt s) (y y' : Y'.atPt s) (a a' : Ink R) :
    shift σ x (y + y') ((B.base c d).r x y y' + a + a') =
      (B.base c d).r (c.fr.pt _ (c.versch.pt _ x)) y y' +
        shift σ x y a + shift σ x y' a' := by
  rw [shift,shift,shift,map_add,σ.right, lower_after,lower_after,fro_r]
  conv_rhs => rw [Biext.base_r _ _ _ (twist_eq s),lower_fr, ← Hom.pt_mapPt]
  exact shift_alg ..

lemma shift_zero_left (y : Y'.atPt s) (a : Ink R) :
    shift σ (0 : X'.atPt s) y a = p • a := by simp [shift]

lemma shift_zero_right (x : X'.atPt s) (a : Ink R) :
    shift σ x (0 : Y'.atPt s) a = p • a := by simp [shift]

omit [IsLocalRing R] [IsLocalRing S] in
lemma move_fro (φ : R →+* S) (e : φ.comp s = t) (x : X.atPt s) :
    X.mapPt _ (fro_eq t) (X.mapPt φ e x) =
      X.mapPt φ (twist_move φ e) (X.mapPt _ (fro_eq s) x) := by
  rw [mapPt_mapPt,mapPt_mapPt,mapPt_congr _ (fro_comp p (char_of s) φ)]


lemma shift_move (φ : R →+* S) (e : φ.comp s = t)
    (x : X'.atPt s) (y : Y'.atPt s) (a : Ink R) :
    shift σ (X'.mapPt φ e x) (Y'.mapPt φ e y) (gap (B.base c d).L φ x y + Ink.map φ a) =
      gap (B.base c d).L φ (c.fr.pt _ (c.versch.pt _ x)) y +
        Ink.map φ (shift σ x y a) := by
  rw [shift,shift,move_fro,lower_move]
  conv_rhs =>
    rw [Biext.base_L,gap_carry _ _ _ (twist_eq s),lower_fr, ← Hom.pt_mapPt,
        map_add,map_nsmul]
  rw [mapPt_eq X' φ,mapPt_eq Y φ,σ.move, lower_after,gap_fro,smul_add]
  abel

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
