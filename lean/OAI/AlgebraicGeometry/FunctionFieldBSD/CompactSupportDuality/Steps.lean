module

import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.High
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Column
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.PulseSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.RestrictedSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.ASSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Vtil

/-! # Coefficients for the wild steps

With B a biextension on X × Y and U a universal vector extension of X,
a Pulse supplies a basis of Lie(Y) dual to the vector subgroup in U, say
of size n. Using it, we can put the Frobenius Cartier sequence on Y in
duality with the Verschiebung Cartier (AS) sequence on X.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable {p : ℕ} [Fact p.Prime] {X Y X' Y' : AGp (Sp (G p))}
  {U : X.UVE} {B : Biext X Y} (P : Pulse p B U)

variable {R S : Type} [CommRing R] [CommRing S] {s : G p →+* R} {t : G p →+* S}


lemma base_char : (p : G p) = 0 := (seed_id p).char
lemma base_char' : (p : Γ(Sp (G p), ⊤)) = 0 :=
  fro_char (Scheme.ΓSpecIso (.of (G p))).inv.hom base_char

abbrev baseFr (p : ℕ) [Fact p.Prime] :=
  (Sp (G p)).iterateFrobenius p base_char' 1

lemma char_of (s : G p →+* R) : (p : R) = 0 :=
  fro_char s base_char

def twist (s : G p →+* R) : G p →+* R :=
  (fro p (char_of s)).comp s

lemma fro_eq (s : G p →+* R) : (fro p (char_of s)).comp s = twist s := rfl

lemma twist_eq (s : G p →+* R) :
    (baseFr p).pt (Sp.pt s) = Sp.pt (twist s) :=
  (Scheme.iterateFrobenius_pt' _ p base_char' 1 (char_of s) _).trans (Sp.pt_map ..)

lemma twist_move (φ : R →+* S) (e : φ.comp s = t) :
    φ.comp (twist s) = twist t := by
  subst t
  exact (fro_over p φ (fro_eq s)).symm


variable (c : Cart (baseFr p) X' X) (d : Cart (baseFr p) Y' Y)

lemma lower_move (φ : R →+* S) (e : φ.comp s = t) (x : X'.atPt s) :
    c.pt (twist_eq t) (X'.mapPt φ e x) =
      X.mapPt φ (twist_move φ e) (c.pt (twist_eq s) x) :=
  c.pt_map ..

lemma lower_fr (x : X.atPt s) :
    c.pt (twist_eq s) (c.fr.pt _ x) = X.mapPt _ (fro_eq s) x :=
  c.fr_pt ..

lemma lower_after (x : X'.atPt s) :
    c.fr.pt _ (c.pt (twist_eq s) x) = X'.mapPt _ (fro_eq s) x := by
  apply (c.pt (twist_eq _)).injective
  rw [lower_fr, lower_move]


/-! ## V-step -/

variable (U)

def vup (s : G p →+* R) : X'.atPt s →+ U.E.atPt s :=
  (U.vtil p _ (fro_eq s)).comp (c.pt (twist_eq s)).toAddMonoidHom

lemma vup_def (x : X'.atPt s) :
    vup U c s x = U.vtil p _ (fro_eq s) (c.pt (twist_eq s) x) := rfl

lemma vup_move (φ : R →+* S) (e : φ.comp s = t) (x : X'.atPt s) :
    vup U c t (X'.mapPt φ e x) =
      U.E.mapPt φ e (vup U c s x) := by
  rw [vup_def, vup_def, lower_move, U.vtil_natural p _ (fro_eq s)]

lemma vup_proj (x : X'.atPt s) :
    U.p.pt _ (vup U c s x) = c.versch.pt _ x := by
  rw [vup_def, U.p_vtil, HomOver.versch_here, c.versch_pt (twist_eq s)]

lemma vup_injective [Crystal.AS] :
    Injective (vup U c s) :=
  (Crystal.AS.vtil_injective U _ _ (fro_eq s)).comp (c.pt _).injective


lemma exact_vup [Crystal.AS] :
    Exact (vup U c s) (U.pc p (char_of s) s) := by
  intro x
  refine (Crystal.AS.exact_pc U _ _ (fro_eq s) x).trans ?_
  exact (c.pt (twist_eq s)).surjective.exists

def vector : Law (column p U.n) (plain U.E) :=
  Law.make { act := fun _ => U.i _, move := fun _ _ φ e x => (U.mapPt_i φ e x).symm }

def vLift : Law (plain X') (plain U.E) :=
  Law.make { act := fun _ => vup U c _, move := fun _ _ => vup_move U c }

def pcLaw : Law (plain U.E) (column p U.n) :=
  Law.make {
    act h := U.pc p h.char _
    move h _ := U.pc_natural p h.char }

lemma short_pc [Crystal.AS] : Law.Short (vLift U c) (pcLaw U) :=
  fun h => ⟨vup_injective U c, exact_vup U c, Crystal.AS.pc_surjective _ _ h.char _⟩

lemma short_vector : Law.Short (vector U) (.raw U.p) :=
  fun _ => ⟨U.inj _, U.exact _, U.surj _⟩

lemma vLift_compact (i : ℤ) :
    HCmap c.versch i = ((Law.raw U.p).compact i).comp ((vLift U c).compact i) := by
  rw [← Law.compact_comp]
  exact (Law.compact_joint _ (.raw c.versch) (fun _ x => vup_proj U c x) i).symm


/-! ## F-step -/

variable {U}

def u (h : Seed s) : Y'.atPt s →+ Fin U.n → R :=
  (h.dlog P.basis (fro_eq s)).comp (d.pt (twist_eq s)).toAddMonoidHom

lemma u_def (h : Seed s) (y : Y'.atPt s) :
    u P d h y = h.dlog P.basis (fro_eq s) (d.pt (twist_eq s) y) := rfl

lemma u_move (h : Seed s) (k : Seed t)
    (φ : R →+* S) (e : φ.comp s = t) (y : Y'.atPt s) :
    u P d k (Y'.mapPt φ e y) = φ ∘ u P d h y := by
  rw [u_def,u_def,lower_move,h.dlog_map k _ (fro_eq s) φ (seed_move φ e)]

def uLaw : Law (plain Y') (column p U.n) :=
  Law.make { act := u P d, move := u_move P d }

def J (Y : AGp (Sp (G p))) (s : G p →+* R) :
    Y.TanAt (twist s) →ₗ[R] Y.TanAt s :=
  (HomOver.versch Y _ _ (fro_eq s)).tanPt

lemma J_move (φ : R →+* S) (e : φ.comp s = t) (v : Y.TanAt (twist s)) :
    J Y t (Y.tanMapPt φ (twist_move φ e) v) = Y.tanMapPt φ e (J Y s v) := by
  rw [J, J, ← HomOver.tan_tanMapPt _ φ (twist_move φ e), HomOver.versch_bc]


def cLaw : Law (column p U.n) (column p U.n) :=
  Law.make {
    act {_} _ _ {s} h := h.C P.basis (J Y s)
    move h k φ e := h.C_map k _ _ _ φ (seed_move φ e) e (twist_move φ e) (J_move φ e) }

lemma J_cross [RestrictedV] (dual : DualPair Y X B.flip.pic) (h : Seed s) :
    h.Cross (fro_eq s) (J Y s) :=
  have := laurent_pid (ZMod p)
  RestrictedV.rpower_fro dual p base_char _ (fro_eq s)

lemma exact_u [Syn.Cartier] (h : Seed s) :
    Exact (d.fr.pt _) (u P d h) := by
  intro y
  rw [u_def]
  refine (Syn.Cartier.exact_dlog h P.basis (fro_eq s) _).trans ?_
  exact exists_congr fun x => (by rw [← lower_fr d, AddEquiv.apply_eq_iff_eq])

lemma four_u [Syn.Cartier] [RestrictedV] (dual : DualPair Y X B.flip.pic) :
    Law.Four (.raw d.fr) (uLaw P d) (cLaw P) := by
  have := dual.left.smooth
  intro R _ _ s h
  refine ⟨?_, exact_u P d h, ?_, Syn.Cartier.surjective h P.basis (J Y s)⟩
  · intro x y e
    exact Syn.Cartier.injective h (fro_eq s)
      ((lower_fr d x).symm.trans ((congrArg _ e).trans (lower_fr d y)))
  · intro v
    exact (Syn.Cartier.exact_C h P.basis (fro_eq s) (J Y s) (J_cross dual h) v).trans
      (d.pt (twist_eq s)).surjective.exists


/-! ## Global points -/

omit [Fact p.Prime] in
lemma move_rat (φ : R →+* S) (h : φ.comp s = t) (x : X.ratPt) :
    X.mapPt φ h (X.ratMap _ x) = X.ratMap _ x :=
  map_ratMap ..

lemma u_rat (h : Seed s) (x : Y'.ratPt) :
    u P d h (Y'.ratMap _ x) = s ∘ u P d (seed_id p) x := by
  rw [ratMap_sp]; exact u_move P d _ _ s (RingHom.comp_id s) x

variable (U)

def basePC : U.E.ratPt →+ Fin U.n → G p :=
  U.pc p base_char (.id _)

lemma pc_rat (s : G p →+* R) (x : U.E.ratPt) :
    U.pc p (char_of s) s (U.E.ratMap _ x) = s ∘ basePC U x := by
  rw [ratMap_sp]; exact U.pc_natural p base_char s (RingHom.comp_id s) x

omit [Fact p.Prime] in
lemma i_rat (s : G p →+* R) (z : Fin U.n → G p) :
    U.i (Sp.pt s) (s ∘ z) = U.E.ratMap _ (U.i _ z) := by
  rw [ratMap_sp]; exact (U.mapPt_i s (RingHom.comp_id s) z).symm

lemma vup_rat (s : G p →+* R) (x : X'.ratPt) :
    vup U c s (X'.ratMap _ x) = U.E.ratMap _ (vup U c (.id _) x) := by
  rw [ratMap_sp,ratMap_sp]; exact vup_move U c s (RingHom.comp_id s) x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
