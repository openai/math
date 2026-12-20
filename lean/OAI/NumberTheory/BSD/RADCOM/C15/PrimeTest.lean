module
public import OAI.NumberTheory.BSD.RADCOM.C15.Court
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Goal
public import OAI.NumberTheory.BSD.RADCOM.Mix.Register
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Comparison and alignment imply a prime-field test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult Coh OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {W : Coh} [W.Zonal] {a : ℕ} {M : Mix T W a}

namespace Session
variable (s : Session M)

abbrev phi (d : Coord) (n : ℚ) (z : Post a) :=
  d.brKey T.E z.z z.z s.q.val (n/20)

abbrev bar (C : Court a) := s.v.bar s.h (M.obj C.fr C.shape)

/-- A positive fraction of this cut is killed locally by the
prime-field test. -/
def Catch (d : Coord) (n : ℚ) (z : Post a) (P : HMat ℕ) (U : W.G.Back.Cut) : Prop :=
  0.0001 * (len U * s.h) ≤
    W.bmass (s.bar (z.court P) U ⊓ s.ker (z.court P) (s.phi d n z))

lemma normal : s.v.Normal := ⟨W.extended _, W.place_weight _⟩

variable [BackAPI]

lemma bar_le (C) (U) : s.bar C U ≤ s.top C := s.v.bar_le ..

variable [BackLocal]

/-- Kernel fraction transfer from X to U. -/
private lemma mass {A B : W.C.Ob} {X U : W.G.Back.Cut}
    (x : W.BHost A X) (u : W.BHost B U) (pos : 0 < len X)
    {L K : W.C.Back.Cut}
    (k : K ≤ (s.v.bred s.h B).full)
    (hit : 0.0001 * W.bmass (s.v.bar s.h A X) ≤ W.bmass (s.v.bar s.h A X ⊓ L))
    (go : (s.v.bar s.h A X ⊓ L) ⊛ s.v.bar s.h B U ≤ (s.v.bred s.h A).full ⊛ K) :
    0.0001 * (len U * s.h) ≤ W.bmass (s.v.bar s.h B U ⊓ K) := by
  have h := s.pos.le
  have e := s.normal.toExtended
  have ax := s.v.bar_le s.h A X
  have bu := s.v.bar_le s.h B U
  rw [s.normal.bmass_bar h x] at hit
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = 0.0001 * (s.h * len X) * len U := by ring
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_right hit (Cut.len_nonneg _)) ?_
      rw [← e.bmass_rmul_bar h x.bundle (inf_le_left.trans ax) u,
        ← e.bmass_bar_rmul h x u.bundle (inf_le_left.trans bu)]
      refine (s.v.strict_bred h (A*B)).mono_le ?_ ?_
      · rw [s.v.bred_mul h]
        exact Cut.rmul_le_full ax (inf_le_left.trans bu)
      · have g := le_inf (Cut.rmul_mono inf_le_left le_rfl) go
        rwa [Cut.rmul_inf_rmul ax bu le_rfl k, inf_of_le_left ax] at g

variable [M.Laws]

lemma commute {A B : Court a} (ha : A.OK) (hb : B.OK) (ab : A.Apart B) {X Y}
    (x : X ≤ s.top A) (y : Y ≤ s.top B) :
    X ⊛ Y = Y ⊛ X :=
  (s.v.apart_bred s.pos.le (M.apart ab ha hb)).rmul_comm x y

variable [M.Action] [M.Alignment] [Arithmetic]

private lemma dies_align {z x : Post a} {P Q : HMat ℕ} {w n : ℚ} {U X}
    (d : Coord) (hz : z.OK P w) (hx : x.OK Q n) (wide : n ≤ w)
    (a : M.Align z x P Q U X (n / 100000)) :
    s.Dies (x.court Q + z.court P)
      (s.bar (x.court Q) X ⊛ s.bar (z.court P) U)
      (d.brKey T.E z.z x.z 1 (n / 100000)) := by
  have zu : W.BHost (M.obj z.fr P) U := ⟨M.bundle hz.ok,a.le⟩
  have xx : W.BHost (M.obj x.fr Q) X := ⟨M.bundle hx.ok,a.right⟩
  have hn := hx.pos
  have he : 0 ≤ n / 100000 := by positivity
  have ex := Post.OK.room d he (by linarith : 3*_ < n)
  have ez := ex.trans_le wide
  have xz : (x.court Q).Apart (z.court P) := a.apart.symm.fr
  rw [add_comm,s.commute hx.ok hz.ok xz (s.bar_le ..) (s.bar_le ..)]
  change s.Dies _ (s.v.bar s.h (M.obj z.fr P) U ⊛ s.v.bar s.h (M.obj x.fr Q) X) _
  rw [← s.normal.toExtended.bar_mul s.pos.le zu xx,
    ← M.obj_add a.apart.fr hz.ok hx.ok]
  exact s.dies_bar (hz.allows_br hx a.apart he ez (by simpa)) (a.bracket hz hx he ez ex)

omit [W.Zonal] [BackAPI] [BackLocal] [M.Laws] [M.Action] [M.Alignment] [Arithmetic] in
lemma scale {n : ℚ} (h : 0 ≤ n) : n ≤ s.q.val * n :=
  le_mul_of_one_le_left h (by exact_mod_cast s.q.prop.one_lt.le)

omit [W.Zonal] [BackAPI] [BackLocal] [M.Laws] [M.Action] [M.Alignment] in
lemma allows_phi {n w : ℚ} {z : Post a} {P} (d : Coord)
    (np : 0 < n) (hz : z.OK P w) (wide : s.q.val * n ≤ w) :
    (z.court P).Allows (s.phi d n z) :=
  hz.allows_self (by positivity) (Post.OK.room d (by positivity)
    (by linarith only [np, s.scale np.le, wide]))

variable [M.Transfer]

private lemma triple {n w : ℚ} {z x y : Post a} {P Q R : HMat ℕ} {U X Y}
    (d : Coord) (hn : 1 ≤ n) (hz : z.OK P w) (hx : x.OK Q n)
    (hy : y.OK R (s.q.val * n)) (wide : s.q.val * n ≤ w) (xy : x.Apart y)
    (low : M.Align z x P Q U X (n / 100000))
    (high : M.Align z y P R U Y (s.q.val * n / 100000)) :
    let A := x.court Q
    let B := y.court R
    let C := z.court P
    let k := d.brKey T.E x.z y.z s.q.val (0.03*n)
    (s.bar A X ⊛ s.bar B Y ⊓ s.ker (A+B) k) ⊛ s.bar C U ≤
      (s.obj A * s.obj B).full ⊛ s.ker C (s.phi d n z) := by
  intro A B C k
  let D := (s.bar A X ⊛ s.bar B Y ⊓ s.ker (A+B) k) ⊛ s.bar C U
  have ab : A.Apart B := xy.fr
  have ac : A.Apart C := low.apart.symm.fr
  have bc : B.Apart C := high.apart.symm.fr
  have a := s.bar_le A X
  have b := s.bar_le B Y
  have c := s.bar_le C U
  have np := hx.pos
  have mp := hy.pos

  have key : s.Dies (A+(B+C)) D k := by
    have h : s.Dies (A+B) (s.ker (A+B) k) k :=
      ⟨hx.allows_ratio hy xy d (by positivity) (by linarith only [np]), le_rfl⟩
    rw [← add_assoc]
    exact (h.left (ab.plus ac bc) hz.ok).mono (Cut.rmul_mono inf_le_right c)
  have rect : D ≤ s.bar A X ⊛ (s.bar B Y ⊛ s.bar C U) := by
    rw [← Cut.rmul_assoc a b c]
    exact Cut.rmul_mono inf_le_left le_rfl
  have rect' := rect
  rw [s.commute hy.ok hz.ok bc b c, ← Cut.rmul_assoc a c b] at rect'
  have lo := ((s.dies_align d hz hx ((s.scale np.le).trans wide) low).left
    (ac.plus ab bc.symm) hy.ok).mono (rect'.trans (Cut.rmul_mono le_rfl b))
  rw [add_assoc, add_comm C B] at lo
  have hi := ((s.dies_align d hz hy wide high).right
    (ab.plus' ac bc) hx.ok).mono (rect.trans (Cut.rmul_mono a le_rfl))

  have f := s.twins hx d (e := n/20) (by positivity) (by linarith only [np])
  have g := s.twins hy d (e := s.q.val * n/20) (by positivity) (by linarith only [mp])
  have p := s.allows_phi d np hz wide
  rw [← Ob.full_rmul_full, Cut.rmul_assoc le_rfl le_rfl (s.ker_le ..)]
  refine f.erase₂ g p ab ac bc fun i j => ?_
  exact s.shoot ((f.allows i).mul ((g.allows j).mul p bc) (ab.plus' ac bc))
    (fun _ => Coord.against_prime (x.sound d _) (y.sound d _) (z.sound d _) hn s.small i j)
    (key.le.trans (s.ker_le ..)) (.cons key (.cons lo (.single hi)))

end Session

omit [W.Zonal] in
lemma Admissible.len_pos [M.Energy]
    {v R c x n X} (hx : M.Admissible v R c x n X) :
    0 < len X :=
  (mul_pos (by norm_num : 0 < (1:ℝ)/10^41)
    (M.rank_pos (x.ok_ray c hx.pos).ok)).trans_le hx.rank

/-- Prime-field test. The third cut need not be regular or positive;
only alignment and widths are used. -/
lemma Session.catch_of_align
    [BackAPI] [BackLocal] [M.Laws] [M.Action] [M.Alignment] [M.Transfer]
    [Arithmetic] [M.Energy]
    (s : Session M) {d : Coord} {n w : ℚ} {z x y : Post a} {P : HMat ℕ} {U X Y v R c}
    (hn : 1 ≤ n) (xy : x.Apart y)
    (ax : M.Admissible v R c x n X)
    (ay : M.Admissible v R c y (s.q.val * n) Y)
    (hit : M.Hit c x y n s.q s.h X Y d)
    (hz : z.OK P w) (wide : s.q.val * n ≤ w)
    (low : M.Align z x P (n • x.ray c) U X (n / 100000))
    (high : M.Align z y P ((s.q.val * n) • y.ray c) U Y (s.q.val * n / 100000)) :
    s.Catch d n z P U := by
  have u : W.BHost (M.obj z.fr P) U := ⟨M.bundle hz.ok,low.le⟩
  have pos : 0 < len (X*Y) := by
    rw [Cut.len_mul ax.le ay.le]
    exact mul_pos ax.len_pos ay.len_pos
  refine s.mass (ax.toRegular.mul ay.toRegular).toBHost u pos
    (L := M.cmpCut s.v s.h c x y n d s.q.val) (s.ker_le ..) ?_ ?_
  · rw [s.normal.toExtended.bar_mul s.pos.le ax.toBHost ay.toBHost]
    exact hit
  · rw [s.normal.toExtended.bar_mul s.pos.le ax.toBHost ay.toBHost, s.v.bred_mul s.pos.le]
    exact s.triple d hn hz (x.ok_ray c ax.pos) (y.ok_ray c ay.pos) wide xy low high

end OAI.NumberTheory.BSD.RADCOM.Mix
