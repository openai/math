module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Note
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteUnique
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.NoteTick
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.PC

/-!
# Frobenius adjunction on notes and formula for pc
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp DualNumber

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {X Y X' Y' : AGp (Sp k)}
  {s t : k →+* R} {s' t' : k →+* S}

variable {p : ℕ} [Fact p.Prime] {q : (p : Γ(Sp k, ⊤)) = 0}
  {h : (p : R) = 0} (f : (fro p h).comp s = t)
  {h' : (p : S) = 0} (f' : (fro p h').comp s' = t')
  (c : Cart ((Sp k).iterateFrobenius p q 1) X' X)
  (d : Cart ((Sp k).iterateFrobenius p q 1) Y' Y)

namespace LieNote

open PulseAux

variable {B : Biext X Y} {U : X.UVE} (n : LieNote B U)
  (σ : SBend B (B.base c d) c.fr d.versch)

section
variable [IsLocalRing R] [IsLocalRing S]

/-- Difference of two notes via adjunction. -/
private def delta (e : U.E.atPt s) : Y.TanAt t →ₗ[R] R :=
  n.val ((U.mapOver U (.fr X p h f)).here e) -
    (n.val e).comp (HomOver.versch Y p h f).tanPt -
    (σ.tick (U.p.pt _ e)).comp (d.tanPt (gix q f)).symm.toLinearMap

omit [IsLocalRing R] [IsLocalRing S] in
lemma Vmove
    (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t') (v : Y.TanAt t) :
    (HomOver.versch Y p h' f').tanPt (Y.tanMapPt φ ht v) =
      Y.tanMapPt φ hs ((HomOver.versch Y p h f).tanPt v) := by
  rw [← HomOver.tan_tanMapPt _ φ ht hs, HomOver.versch_bc]

private lemma delta_move
    (φ : R →+* S) (hs : φ.comp s = s') (ht : φ.comp t = t')
    (e : U.E.atPt s) (v : Y.TanAt t) :
    delta f' c d n σ (U.E.mapPt φ hs e) (Y.tanMapPt φ ht v) =
      φ (delta f c d n σ e v) := by
  obtain ⟨v,rfl⟩ := (d.tanPt (gix q f)).surjective v
  have M : (d.tanPt (gix q f')).symm (Y.tanMapPt φ ht (d.tanPt (gix q f) v)) =
      Y'.tanMapPt φ hs v := (LinearEquiv.symm_apply_eq _).mpr
        (d.tan_tanMap _ _ φ (spu hs) (spu ht) v).symm
  have E := (U.mapOver U (.fr X p h f)).mapPt_here φ hs ht e
  rw [← U.mapOver_bc, HomOver.fr_bc] at E
  simp only [delta, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← E, n.move, U.p_mapOver_here, Vmove f f' φ hs ht, n.move, M, Hom.pt_mapPt, σ.move_tick,
      cart_versch_tan f, LinearEquiv.symm_apply_apply]
  have H (x : X.atPt s) :
      c.pt (gix q f) (c.fr.pt _ x) = (HomOver.fr X p h f).here x := c.fr_pt (gix q f) _
  rw [show (B.base c d).L = carry B.L c d from rfl,
      gap_carry _ _ _ (thick_pt (gix q f)), ← c.liftDual_pt (gix q f), H, d.pt_tan,
      map_sub, map_sub]
  abel

private lemma delta_affine (e : U.E.atPt s) (r : R) (w : Fin U.n → R) (v : Y.TanAt t) :
    delta f c d n σ (e + U.i _ (r • w)) v =
      delta f c d n σ e v + r * delta f c d n σ (U.i _ w) v := by
  simp [delta, n.add_vec, n.vec, smul_dotProduct]
  ring

private def deltaF (i : Fin U.n) : NoteUnique.LocalScalar U.E where
  val {_ _ _ s} e :=
    delta (h := char_at q s) rfl c d n σ e (n.basis.basis _ i)
  zero := by intros; simp [delta]
  move {R S _ _ _ _ s s'} φ hs e := by
    have ht := tmap (h := char_at q s) (h' := char_at q s') rfl rfl hs
    rw [← delta_move rfl rfl c d n σ φ hs ht e]
    congr 1
    exact (n.basis.tanMap_basis _ _ _).symm

private lemma delta_zero [IsLocallyNoetherian (Sp k)] (e : U.E.atPt s) :
    delta f c d n σ e = 0 := by
  apply (n.basis.basis t).ext
  intro i
  subst t
  exact NoteUnique.uv_zero U (deltaF c d n σ i)
    (fun z r v => delta_affine _ _ _ _ _ z r v _) e

end

def pair (w : Fin U.n → R) (v : Y.TanAt s) : R :=
  w ⬝ᵥ n.basis.coord s v

lemma move_pair (φ : R →+* S) (hs : φ.comp s = s')
    (w : Fin U.n → R) (v : Y.TanAt s) :
    φ (n.pair w v) = n.pair (φ ∘ w) (Y.tanMapPt φ hs v) := by
  rw [pair, pair, RingHom.map_dotProduct, tanMapPt, n.basis.coord_tanMap]

variable [IsLocallyNoetherian (Sp k)]
include σ

private lemma pc_vec_local [IsLocalRing R] (w : Fin U.n → R) (v : Y.TanAt t) :
    n.pair (U.pc p h s (U.i _ w)) v =
      n.pair (fro p h ∘ w) v - n.pair w ((HomOver.versch Y p h f).tanPt v) := by
  rw [U.pc_i p h f, pair, pair, pair, sub_dotProduct]
  congr 1
  have E := DFunLike.congr_fun (delta_zero f c d n σ (U.i _ w)) v
  simpa [delta, n.vec, sub_eq_zero] using E

lemma pc_vec (w : Fin U.n → R) (v : Y.TanAt t) :
    n.pair (U.pc p h s (U.i _ w)) v =
      n.pair (fro p h ∘ w) v - n.pair w ((HomOver.versch Y p h f).tanPt v) := by
  apply NoteUnique.local_ext
  intro S _ _ φ
  have e := fro_over p φ f
  have M : φ ∘ (fro p h ∘ w) = fro p (fro_char φ h) ∘ (φ ∘ w) :=
    funext fun i => DFunLike.congr_fun (fro_comp p h φ).symm (w i)
  rw [map_sub, n.move_pair φ rfl, n.move_pair φ rfl, n.move_pair φ rfl,
      ← Vmove f e φ rfl rfl, M, ← U.pc_natural p h φ rfl, U.mapPt_i]
  exact pc_vec_local e c d n σ (φ ∘ w) _

end LieNote

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
