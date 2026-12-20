module
public import OAI.NumberTheory.BSD.RADCOM.C15.AlignBasics
import OAI.NumberTheory.BSD.RADCOM.LitMult.PencilEval
import OAI.NumberTheory.BSD.RADCOM.LitMult.AlignmentTests
import OAI.NumberTheory.BSD.RADCOM.Mix.Killing
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-! Aligned cuts force pencil labels. -/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet LitMult

namespace LitMult.Coord
variable [Arithmetic] (d : Coord) (E : Curve) {i j : ℕ} {e : ℚ}

omit [Arithmetic] in
private lemma width_base (i j) (e : ℚ) :
    d.brWidth i j 1 e = e • (d.baseWidth i + d.baseWidth j) := by
  rw [d.brWidth_eq, one_smul]

lemma adm_br_one (hi : color i = .E) (hj : color j = .E) (he : 0 ≤ e) :
    Adm (d.brWidth i j 1 e) (d.bracket E i j 1 e) := by
  rw [bracket_one, width_base]
  have h := d.nice_pencil E hi
  have k := d.nice_pencil E hj
  have a := ((h false).mul (k true)).sub ((h true).mul (k false))
  rw [← E.wLine_add (d.standard_baseWidth j)] at a
  exact (good_bake ((d.standard_baseWidth i).add (d.standard_baseWidth j)) a he).adm

/-- Triangle propagation, losing a factor 2 in the depth. -/
lemma img_triangle {A : HMat ℕ} (hi : color i = .E) (hj : color j = .E)
    (he : 0 ≤ e) (h : (A - (d.width i (2*e) + d.width j (2*e))).Allowed)
    (x : Option KB) (b : Bool) :
    ImgLE A (d.width i (2*e) + d.width j (2*e))
      (d.ell E i (basic b) (2*e) * d.ell E j x (2*e))
      ![d.width i e, d.brWidth i j 1 e]
      ![d.ell E i x e, d.bracket E i j 1 e] := by
  apply ImgLE.of_eval h
  filter_upwards [eventually_k he, eventually_k (by positivity : 0 ≤ 2*e)] with D hd hd'
  intro S _ u hc hk
  obtain ⟨p,hp⟩ := hc.pair ⟨d.standard_baseWidth i, d.nice_pencil E hi⟩
  obtain ⟨q,hq⟩ := hc.pair ⟨d.standard_baseWidth j, d.nice_pencil E hj⟩
  obtain ⟨c,hx⟩ := hc.column x
  have k1 : Killed u D (d.ellKey E i x e) := fun _ => hk 0
  have k2 : Killed u D (d.brKey E i j 1 e) := fun _ => hk 1
  refine ((hp.eval_pencil b hd').mul (hq.eval_ell hx hd')).eq_of ?_
  rw [← mul_pow, mul_left_comm, mul_pow]
  apply mul_eq_zero_of_right
  apply brkt.chain (hp.brkt_zero_of_killed hx hd k1) (k2 (hp.eval_br_one hq hd))
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_add, hd, hd', two_mul, add_mul]

end LitMult.Coord


private lemma mul_ker {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.Ranked]
    [C.ProductLength] {f g : C.Arr} {U V : C.Cut}
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    U * V ≤ (f * g).ker ↔ U ≤ f.ker ∨ V ≤ g.ker := by
  have h : U * V ≤ (f*g).src.full := by rw [Arr.src_mul]; exact Cut.mul_le_full hu hv
  rw [← Arr.map_eq_bot_iff h, Arr.map_mul_cut hu hv, ← Cut.len_eq_zero,
    ProductLength.len_mul (Arr.map_le_full _ _) (Arr.map_le_full _ _),
    mul_eq_zero, Cut.len_eq_zero, Cut.len_eq_zero, Arr.map_eq_bot_iff hu, Arr.map_eq_bot_iff hv]

namespace Mix
variable {T : Tower} {W : Coh} {a : ℕ} {M : Mix T W a}
variable {p q : Post a} {A B : HMat ℕ} {w w' e : ℚ}

lemma Post.Apart.fits_br (ha : p.Apart q) (h : p.OK A w) (k : q.OK B w')
    {d : Coord} (hw : d.deg*e < w) (hw' : d.deg*e < w') :
    (p.fr ⊔ q.fr).Fits (A+B) (d.brWidth p.z q.z 1 e) := by
  rw [d.brWidth_one]
  exact (h.fits_coord hw).add (k.fits_coord hw') ha.fr

variable [W.Zonal] [BackAPI] [Arithmetic] [SingleWall] [M.Transfer]
variable {U V : W.G.Back.Cut} {d : Coord}

lemma proof_bracket (ha : M.Align p q A B U V e)
    (h : p.OK A w) (k : q.OK B w') (he : 0 ≤ e)
    (hw : d.deg*e < w) (hw' : d.deg*e < w') :
    U * V ≤ (M.short (p.fr ⊔ q.fr) (A+B) (d.brWidth p.z q.z 1 e)
      (d.bracket T.E p.z q.z 1 e)).ker := by
  have l : 2*e ≤ d.deg*e :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast d.two_le) he
  exact ha.kill.trans (M.wall_ker_le ha.apart.row_diff ⟨_,ha.apart.diff_one⟩ .zero he
    (ha.apart.fits_diff h k he (l.trans_lt hw) (l.trans_lt hw'))
    (ha.apart.fits_br h k hw hw')
    (d.adm_br_one T.E p.color_z q.color_z he)
    (d.kill_wall_bracket p.color_z q.color_z he))


variable [M.Laws] [M.Action] [Pencil]

omit [M.Laws] in
lemma shallow_force (ha : M.Align p q A B U V e) (hn : U ≠ ⊥)
    {x} (hk : U ≤ (M.test p A d x e).ker)
    (h : p.OK A w) (k : q.OK B w') (he : 0 ≤ e)
    (hw : 10*e < w) (hw' : 10*e < w') :
    V ≤ (M.test q B d x (2*e)).ker := by
  obtain ⟨b,hb⟩ : ∃ b, x ≠ basic b := by cases x; exact ⟨true,by simp⟩; exact ⟨false,by simp⟩
  have l := mul_le_mul_of_nonneg_right (by exact_mod_cast d.le_three : (d.deg:ℚ) ≤ 3) he
  have a : d.deg*e < w := by linarith
  have a' : d.deg*e < w' := by linarith
  have he2 : 0 ≤ 2*e := by positivity
  have f := h.fits_coord (by linarith : d.deg * (2*e) < w)
  have f' := k.fits_coord (by linarith : d.deg * (2*e) < w')
  have g := d.adm_ell T.E p.color_z (basic b) he2
  have g' := d.adm_ell T.E q.color_z x he2
  have or : U ≤ (M.test p A d (basic b) (2*e)).ker ∨ V ≤ (M.test q B d x (2*e)).ker := by
    unfold test
    rw [← mul_ker (by simpa using ha.le) (by simpa using ha.right),
      ← M.short_tensor ha.apart.fr f f' g g']
    have both := f.add f' ha.apart.fr
    have alone := d.adm_ell T.E p.color_z x he
    refine le_trans ?_ (M.inf_ker_le both (g.mul g')
      ((h.fits_coord a).add_right k.ok ha.apart.fr) alone
      (ha.apart.fits_br h k a a') (d.adm_br_one T.E p.color_z q.color_z he)
      (d.img_triangle T.E p.color_z q.color_z he both.mark.sub.allowed x b))
    refine le_inf ?_ (proof_bracket ha h k he a a')
    rw [M.short_left ha.apart.fr (h.fits_coord a) k.ok alone]
    exact (mul_ker (by simpa using ha.le) ha.right).mpr (.inl hk)
  refine or.resolve_left fun h' => hn ?_
  have j := le_inf hk h'
  rwa [M.proof_test_pair h he he2 (by linarith) hb, le_bot_iff] at j

lemma deep_force (ha : M.Align p q A B U V e) (hn : U ≠ ⊥)
    {x r} (hk : U ≤ (M.test p A d x r).ker)
    (h : p.OK A w) (k : q.OK B w') (he : 0 < e) (hr : 0 ≤ r)
    (hw : 10*e + d.deg*r < w) (hw' : 10*e < w') :
    V ≤ (M.test q B d x (2*e)).ker := by
  have l := mul_le_mul_of_nonneg_right (by exact_mod_cast d.le_three : (d.deg:ℚ) ≤ 3) he.le
  obtain ⟨n,hl⟩ := exists_nat_gt (r/e)
  rw [div_lt_iff₀ he] at hl
  induction n generalizing r U A w with
  | zero => exact (not_lt.mpr hr (by simpa using hl)).elim
  | succ n ih =>
    have h10 : 10*e < w := (le_add_of_nonneg_right (by positivity)).trans_lt hw
    have fit : d.deg * e < w := by linarith
    by_cases hu : U ≤ (M.test p A d x e).ker
    · exact shallow_force ha hn hu h k he.le h10 hw'
    have hre : e < r := lt_of_not_ge fun hh => hu (hk.trans (M.ker_test_mono x h hr hh fit))
    obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le hre.le
    have ha' : M.Align p q (A - d.width p.z e) B ((M.test p A d x e).map U) V e :=
      proof_short ha h k he.le (mul_nonneg (Nat.cast_nonneg d.deg) he.le)
        (by linarith) (by linarith) (d.adm_ell T.E p.color_z x he.le)
    have le : U ≤ (M.test p A d x e).src.full := by simpa [test] using ha.le
    rw [M.test_add x h he.le hs (by linarith), Arr.ker_comp (by simp [test])] at hk
    apply ih ha' (mt (Arr.map_eq_bot_iff le).mp hu)
      ((Arr.map_le_iff_le_comap le).mpr hk) (h.sub_coord fit) hs (by linarith)
    push_cast at hl
    linarith

end Mix

open Mix

public theorem alignAPI [BackAPI] [Arithmetic] [SingleWall] [Pencil] :
    AlignAPI where
  alignment M := {
    test_inf_ker := M.proof_test_pair
    redTest_inf_ker := M.proof_red_pair
    bpacket_le_test := fun h hr hw => M.proof_bpacket h hr hw
    align_short := fun ha h k he hr hw hw' hm => proof_short ha h k he hr hw hw' hm
    align_force := fun ha hn hk => deep_force ha hn hk
    align_symm := proof_symm
    align_bracket := proof_bracket
  }

end OAI.NumberTheory.BSD.RADCOM
