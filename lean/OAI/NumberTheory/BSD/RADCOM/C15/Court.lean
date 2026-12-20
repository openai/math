module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Killing
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignWidth
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignAPI
public import OAI.NumberTheory.BSD.RADCOM.LitMult.BracketTests
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API

/-!
# Local kernel transfer kit

At a good prime and duration, working on a frame and width. Uses
packaged keys to control widths. This lets us apply bracket tests
on any sum of apart courts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult

@[ext] structure Court (a : ℕ) where
  fr : Frame a
  shape : HMat ℕ

variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a}
variable {A B C : Court a} {E : Curve}

abbrev Post.court (p : Post a) (Q : HMat ℕ) : Court a := ⟨p.fr,Q⟩

namespace Court

instance : AddCommSemigroup (Court a) where
  add A B := ⟨A.fr ⊔ B.fr, A.shape + B.shape⟩
  add_assoc _ _ _ := Court.ext (sup_assoc ..) (add_assoc ..)
  add_comm _ _ := Court.ext (sup_comm ..) (add_comm ..)

abbrev OK (A : Court a) : Prop := A.fr.OK A.shape
abbrev Apart (A B : Court a) : Prop := A.fr.Apart B.fr

structure Allows (A : Court a) (k : Key E) : Prop where
  fits : A.fr.Fits A.shape k.d
  adm : Adm k.d k.m

variable {k l : Key E}

lemma Allows.ok (h : A.Allows k) : A.OK := h.fits.ok

lemma Allows.mul (h : A.Allows k) (g : B.Allows l) (ab : A.Apart B) :
    (A+B).Allows (k*l) := ⟨h.fits.add g.fits ab, h.adm.mul g.adm⟩

lemma Allows.left (h : A.Allows k) (ab : A.Apart B) (g : B.OK) :
    (A+B).Allows k := ⟨h.fits.add_right g ab, h.adm⟩

lemma Allows.right (h : B.Allows k) (ab : A.Apart B) (g : A.OK) :
    (A+B).Allows k := add_comm B A ▸ h.left ab.symm g

lemma OK.plus (g : A.OK) (h : B.OK) (ab : A.Apart B) : (A+B).OK :=
  g.add h ab

lemma Apart.plus (ab : A.Apart B) (ac : A.Apart C) (bc : B.Apart C) : (A+B).Apart C :=
  ab.sup_left ac bc

lemma Apart.plus' (ab : A.Apart B) (ac : A.Apart C) (bc : B.Apart C) : A.Apart (B+C) :=
  ab.sup_right ac bc

end Court

/-- The local parameters common to a test. -/
structure Session (M : Mix T W a) where
  q : Nat.Primes
  h : ℝ
  good : T.E.Good q
  pos : 0 < h
  small : h ≤ 0.0001 * logPrime q

namespace Session
variable [W.Zonal] (s : Session M)
  {k l : Key T.E} {X : W.C.Back.Cut}

abbrev v := W.place s.q
abbrev obj (A : Court a) := s.v.bred s.h (M.obj A.fr A.shape)
abbrev top (A : Court a) := (s.obj A).full
abbrev arr (A : Court a) (k : Key T.E) :=
  M.redShort s.v s.h A.fr A.shape k.d k.m

def ker (A : Court a) (k : Key T.E) := (s.arr A k).ker

/-- A well-typed test kills X. -/
structure Dies (A : Court a) (X : W.C.Back.Cut) (k : Key T.E) : Prop where
  allows : A.Allows k
  le : X ≤ s.ker A k

lemma Dies.mono {s : Session M} {Y : W.C.Back.Cut}
    (h : s.Dies A Y k) (hX : X ≤ Y) : s.Dies A X k :=
  ⟨h.allows, hX.trans h.le⟩

section
variable [BackAPI] [M.Transfer] {ks : List (Key T.E)}

lemma shootZone {Z : Zone (some s.q)} (g : A.Allows k)
    (test : ∀ v ∈ Z, Key.AgainstAt v s.h ks k)
    (hits : Key.All (s.Dies A X) ks) :
    (W.bpjt Z (s.obj A)).map X ≤ s.ker A k :=
  M.kill_zone s.good s.pos.le g.fits g.adm
    (fun i => (hits.get i).allows.fits) (fun i => (hits.get i).allows.adm)
    (fun _ h => test _ h _ g.fits.mark.sub.allowed)
    (fun i => (hits.get i).le)

lemma shoot (g : A.Allows k)
    (test : ∀ v : Abs (some s.q), Key.AgainstAt v s.h ks k)
    (hX : X ≤ s.top A) (hits : Key.All (s.Dies A X) ks) :
    X ≤ s.ker A k :=
  M.kill_at s.good s.pos.le g.fits g.adm
    (fun i => (hits.get i).allows.fits) (fun i => (hits.get i).allows.adm)
    (fun v => test v _ g.fits.mark.sub.allowed) hX
    (fun i => (hits.get i).le)
end

variable [BackAPI]

lemma src_arr (A) (k) : (s.arr A k).src = s.obj A :=
  M.src_redShort ..

lemma ker_le (A) (k) : s.ker A k ≤ s.top A := by
  rw [top, ← s.src_arr A k]
  exact Arr.ker_le_full _

variable [M.Action]

lemma dies_bar (g : A.Allows k) {U : W.G.Back.Cut}
    (le : U ≤ (M.short A.fr A.shape k.d k.m).ker) :
    s.Dies A (s.v.bar s.h (M.obj A.fr A.shape) U) k :=
  ⟨g, M.bar_le_ker_redShort s.q s.pos.le g.fits g.adm le⟩

variable [M.Laws]

lemma ker_left (g : A.Allows k) (ab : A.Apart B) (hb : B.OK) :
    s.ker (A+B) k = s.ker A k ⊛ s.top B :=
  (congrArg Arr.ker (M.redShort_left s.q s.pos.le ab g.fits hb g.adm)).trans
    (Arr.ker_rmul_full ..)

lemma ker_right (g : B.Allows k) (ab : A.Apart B) (ha : A.OK) :
    s.ker (A+B) k = s.top A ⊛ s.ker B k :=
  (congrArg Arr.ker (M.redShort_right s.q s.pos.le ab ha g.fits g.adm)).trans
    (Arr.ker_full_rmul ..)

lemma Dies.left {s : Session M} (g : s.Dies A X k) (ab : A.Apart B) (hb : B.OK) :
    s.Dies (A+B) (X ⊛ s.top B) k :=
  ⟨g.allows.left ab hb, by
    rw [s.ker_left g.allows ab hb]
    exact Cut.rmul_mono g.le le_rfl⟩

lemma Dies.right {s : Session M} (g : s.Dies B X k) (ab : A.Apart B) (ha : A.OK) :
    s.Dies (A+B) (s.top A ⊛ X) k :=
  ⟨g.allows.right ab ha, by
    rw [s.ker_right g.allows ab ha]
    exact Cut.rmul_mono le_rfl g.le⟩

lemma ker_tensor (g : A.Allows k) (h : B.Allows l) (ab : A.Apart B) :
    s.ker (A+B) (k*l) =
      ((s.obj A).id * s.arr B l).comap (s.ker A k ⊛ (s.arr B l).tgt.full) := by
  have e : s.arr (A+B) (k*l) = s.arr A k * s.arr B l :=
    M.redShort_tensor s.q s.pos.le ab g.fits h.fits g.adm h.adm
  rw [ker, e, Arr.mul_eq_comp, Arr.ker_comp (by simp), Arr.ker_rmul_full, s.src_arr]
  rfl

structure Twins (A : Court a) (f : Bool → Key T.E) : Prop where
  allows : ∀ i, A.Allows (f i)
  joint : s.ker A (f false) ⊓ s.ker A (f true) = ⊥

lemma Twins.erase {s : Session M} {f}
    (g : s.Twins A f) (h : B.Allows l) (ab : A.Apart B) :
    s.ker (A+B) (f false * l) ⊓ s.ker (A+B) (f true * l) =
      s.top A ⊛ s.ker B l := by
  rw [s.ker_tensor (g.allows _) h ab, s.ker_tensor (g.allows _) h ab,
    ← Arr.comap_inf, ← Cut.inf_rmul (s.ker_le ..) (s.ker_le ..) le_rfl,
    g.joint, Cut.bot_rmul]
  exact Arr.ker_full_rmul ..

lemma Twins.erase₂ {s : Session M} {f f'}
    (g : s.Twins A f) (g' : s.Twins B f') (h : C.Allows l)
    (ab : A.Apart B) (ac : A.Apart C) (bc : B.Apart C)
    (hits : ∀ i j, X ≤ s.ker (A+(B+C)) (f i * (f' j * l))) :
    X ≤ s.top A ⊛ (s.top B ⊛ s.ker C l) := by
  have e (j) : X ≤ s.top A ⊛ s.ker (B+C) (f' j * l) :=
    (le_inf (hits false j) (hits true j)).trans
      (g.erase ((g'.allows j).mul h bc) (ab.plus' ac bc)).le
  rw [← g'.erase h bc, Cut.rmul_inf le_rfl (s.ker_le ..) (s.ker_le ..)]
  exact le_inf (e false) (e true)

omit [M.Action] in
lemma obj_plus [Coh.BackLocal] (ha : A.OK) (hb : B.OK) (ab : A.Apart B) :
    s.obj (A+B) = s.obj A * s.obj B :=
  (congrArg (s.v.bred s.h) (M.obj_add ab ha hb)).trans (s.v.bred_mul s.pos.le ..)

end Session

section Brackets

variable [Arithmetic] {p q : Post a} {d : Coord} {P Q : HMat ℕ} {w t e : ℚ}

lemma Post.sound (p : Post a) (d : Coord) (E : Curve) : d.Sound E p.z :=
  ⟨d.standard_baseWidth _, d.nice_pencil E p.color_z⟩

private lemma adm_bracket (p q : Post a) (d : Coord) (E : Curve)
    (u : ℕ) (he : 0 ≤ e) :
    Adm (d.brWidth p.z q.z u e) (d.bracket E p.z q.z u e) := by
  rw [d.brWidth_eq]
  have x := p.sound d E
  have y := q.sound d E
  have z := y.standard.nsmul u
  have h := ((x.nice false).mul ((y.nice true).pow u)).sub
    ((x.nice true).mul ((y.nice false).pow u))
  rw [← E.wLine_nsmul y.standard u, ← E.wLine_add z] at h
  exact (good_bake (x.standard.add z) h he).adm

namespace Post.OK

lemma allows_ell (h : p.OK P w) (he : 0 ≤ e) (hw : d.deg * e < w) (α) :
    (p.court P).Allows (d.ellKey E p.z α e) :=
  ⟨h.fits_coord hw, d.adm_ell E p.color_z _ he⟩

lemma allows_br (h : p.OK P w) (g : q.OK Q t) (pq : p.Apart q)
    {u : ℕ} (he : 0 ≤ e) (hw : d.deg * e < w) (ht : d.deg * (e*u) < t) :
    (p.court P + q.court Q).Allows (d.brKey E p.z q.z u e) :=
  ⟨(h.fits_coord hw).add (g.fits_coord ht) pq.fr, adm_bracket p q d E u he⟩

lemma allows_self (h : p.OK P w) {u : ℕ} (he : 0 ≤ e)
    (hw : d.deg * (e*(1+u)) < w) :
    (p.court P).Allows (d.brKey E p.z p.z u e) := by
  refine ⟨?_, adm_bracket p p d E u he⟩
  change p.fr.Fits P (d.brWidth ..)
  rw [d.brWidth_self]
  exact h.fits_coord hw

omit [Arithmetic] in
lemma room (d : Coord) (he : 0 ≤ e) (hw : 3*e < w) : (d.deg : ℚ) * e < w :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast d.le_three) he).trans_lt hw

lemma allows_ratio (h : p.OK P w) {u : ℕ} (g : q.OK Q (u * w))
    (pq : p.Apart q) (d : Coord) (he : 0 ≤ e) (hw : 3*e < w) :
    (p.court P + q.court Q).Allows (d.brKey E p.z q.z u e) := by
  refine h.allows_br g pq he (room d he hw) ?_
  rw [mul_comm e, mul_left_comm]
  exact mul_lt_mul_of_pos_left (room d he hw) (pos_of_mul_pos_left g.pos h.pos.le)

end Post.OK

variable [W.Zonal] [M.Alignment]

lemma Session.twins (s : Session M) (h : p.OK P w) (d : Coord)
    (he : 0 ≤ e) (hw : 6*e < w) :
    s.Twins (p.court P) (fun b => d.ellKey T.E p.z (basic b) e) :=
  ⟨fun _ => h.allows_ell he (Post.OK.room d he (by linarith)) _,
    M.redTest_inf_ker s.good s.pos.le h he he
      (Post.OK.room d (by positivity) (by linarith))⟩

end Brackets

abbrev Post.deck (p : Post a) (c n : ℚ) := p.court (n • p.ray c)

lemma Post.deck_ok (p : Post a) (c : ℚ) {n} (h : 0 < n) :
    (p.deck c n).OK := (p.ok_ray c h).ok

lemma Post.Apart.deck {p q : Post a} (h : p.Apart q) (c m n : ℚ) :
    (p.deck c m).Apart (q.deck c n) := h.fr

end OAI.NumberTheory.BSD.RADCOM.Mix
