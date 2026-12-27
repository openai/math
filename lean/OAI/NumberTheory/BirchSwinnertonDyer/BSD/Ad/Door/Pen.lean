module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Cert

/-!
# Written shears

As label permutations, including compatibility of marks.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Common.TruncPath H.Row

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
  (b : Batch B t a) (T : Tile)

@[expose] def writes : Pennon b →+ (T.mail b.I →+ T.mail b.I) :=
  let u : Matrix b.I b.I ℤ_[2] →+ (T.mail b.I →+ T.mail b.I) :=
    ⟨⟨_,send_zero _⟩,send_add _⟩
  u.comp (Int.castRingHom ℤ_[2]).mapMatrix.toAddMonoidHom

lemma write_eq (f : Pennon b) : writeShear T f = shear (writes b T f) := rfl

lemma write_zero : writeShear T (0 : Pennon b) = 1 := by
  rw [write_eq,map_zero]
  ext x : 1
  simp

lemma write_add (f g : Pennon b) :
    writeShear T (f+g) = writeShear T f * writeShear T g := by
  rw [write_eq,map_add,write_eq,write_eq]
  ext x : 1
  simp [sub_add_eq_sub_sub_swap]

lemma writes_one : writes b T 1 = AddMonoidHom.id _ := by
  change send T.B.width ((Int.castRingHom ℤ_[2]).mapMatrix 1) = _
  rw [map_one,send_one]

lemma writes_range (n : ℕ+) (h : (((n:ℕ):ℤ_[2]).valuation) ≤ T.l * T.m)
    (y : T.mail b.I) :
    (2^(T.l*T.m):ℕ) • y ∈ (writes b T ((n:ℕ) • 1)).range := by
  have hn : ((n:ℕ):ℤ_[2]) ≠ 0 := by exact_mod_cast n.ne_zero
  have hd : ((n:ℕ):ℤ_[2]) ∣ 2^(T.l*T.m) := by
    nth_rw 1 [PadicInt.unitCoeff_spec hn]
    simpa using pow_dvd_pow (2:ℤ_[2]) h
  let j := T.l*T.m
  have hd' : ((n:ℕ):ZMod (2^T.B.width)) ∣ ((2^j:ℕ):ZMod (2^T.B.width)) := by
    simpa [map_ofNat] using map_dvd (PadicInt.toZModPow T.B.width) hd
  obtain ⟨x,hx⟩ := hd'
  rw [map_nsmul,writes_one]
  refine ⟨x • y, ?_⟩
  change (n:ℕ) • x • y = _
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2^T.B.width)), ← mul_smul,← hx,Nat.cast_smul_eq_nsmul]

@[expose] def solos : Equiv.Perm (T.mail b.I) →* Equiv.Perm (T.mail b.I × T.mail b.I) :=
  ⟨⟨solo,rfl⟩,fun _ _ => rfl⟩

private lemma move_pen {g : Matrix b.I b.I ℤ_[2]} (hg : IsUnit g) {f f' : Pennon b}
    (e : g * f.map (Int.castRingHom ℤ_[2]) = f'.map (Int.castRingHom ℤ_[2])) :
    solo (stamp T.B.width g hg).toEquiv * writeShear T f *
      (solo (stamp T.B.width g hg).toEquiv)⁻¹ = writeShear T f' := by
  ext x : 1
  exact Prod.ext (Equiv.apply_symm_apply _ _)
    (by change x.2 - send _ _ (send _ g x.1) = x.2 - send _ _ x.1
        rw [← AddMonoidHom.comp_apply, ← send_mul,e])

lemma write_deck (γ f) :
    writeShear T (b.M γ * f) =
      solo (deck b T γ) * writeShear T f * (solo (deck b T γ))⁻¹ :=
  (move_pen b T ((Group.isUnit γ).map (monodromy b)) (Matrix.map_mul ..).symm).symm

variable {b T}
namespace Lab.Ray

variable {W : Lab b T} (r : W.Ray)

lemma tag_loop (γ) :
    r.tag (deskLoop b γ) = deck b T γ *
      stampHom T.B.width b.auxGal r.g * (deck b T γ)⁻¹ := by
  rw [tag, ← W.rig.walk, ← W.rig.aux, ← map_inv, ← map_mul, ← map_mul]
  congr 1; funext j
  simp only [deskLoop, Function.comp_apply, toll, Stock.toll]
  have hc : Charter r.g.1 (signet r.g.1) := charter_signet _
  rw [W.S.bell_smul (g:=r.g) _ _ hc (by rw [Post.coord_aux,map_one]),
    W.S.bell_aux (g:=r.g) a hc]
  rfl

lemma commute_write (γ) {f : Pennon b}
    (hf : b.auxGal r.g * f.map (Int.castRingHom ℤ_[2]) =
      f.map (Int.castRingHom ℤ_[2])) :
    Commute (solo (r.tag (deskLoop b γ))) (writeShear T (b.M γ * f)) := by
  change Commute (solos b T _) _
  rw [write_deck,r.tag_loop,map_mul,map_mul,map_inv]
  apply Commute.conj
  apply mul_inv_eq_iff_eq_mul.mp
  exact move_pen b T ((Group.isUnit r.g).map _) hf

end Lab.Ray

/-- Analytic certificate for a shear at a deck-shifted auxiliary desk. -/
lemma write_cert (j) (σ : ℝ) (γ) {f : Pennon b} {C : ℝ} (hf : Nib b C f) :
    Cert b T j σ C true (γ • aux b) (γ • aux b)
      (T.sticker j (writeShear T (b.M γ * f))).mat 3 := by
  rw [write_deck,T.sticker_mul,T.sticker_mul]
  have h : Cert b T j σ C true (γ • aux b) (γ⁻¹ • γ • aux b)
      (T.sticker j ((solo (deck b T γ))⁻¹)).mat 1 := by
    rw [show (solo (deck b T γ))⁻¹ = solo (deck b T γ⁻¹) by rw [map_inv]; rfl]
    exact .deck (γ • aux b) γ⁻¹
  rw [inv_smul_smul] at h
  exact h.trans ((Cert.shear rfl f hf).trans (.deck _ γ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
