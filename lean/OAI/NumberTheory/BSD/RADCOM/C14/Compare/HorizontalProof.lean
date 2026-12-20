module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Match
public import OAI.NumberTheory.BSD.RADCOM.C15.Court
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Sector
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction

/-!
# Two paired grids imply comparison bracket test
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Coh Mix LitMult Filter

section
variable {T : Tower} {W : Coh} [W.Zonal] {a : ℕ}
  {M : Mix T W a} [M.Action] [M.Alignment]
  [BackAPI] [Arithmetic]
  (s : Session M) (c : ℚ) (d : Coord)
  {x y z : Post a} {n : ℚ}

/-- Column annihilation of a scaled wing packet. -/
private lemma column_dies (hn : 0 < n) (x : Post a) (g : T.E.dyadic)
    {t : ℝ} (ht : t ≤ 0.002) :
    s.Dies (x.deck c n) (((M.wing c x n).bar s.v s.h).pkt g t)
      (d.ellKey T.E x.z (d.label g.val) (0.002 * n)) := by
  have he : 0 ≤ 0.002 * n := by positivity
  have h := Post.OK.room d he (by linarith : 3 * _ < n)
  have ok := x.ok_ray c hn
  refine s.dies_bar (ok.allows_ell he h _) ?_
  refine le_trans (M.dualPacket_mono _ _ _ _ ?_) (M.bpacket_le_test ok he h)
  push_cast
  exact mul_le_mul_of_nonneg_right ht (by positivity)

variable [M.Laws] [M.Transfer] [BackLocal]

private lemma grid_dies (xy : x.Apart y) (hn : 1 ≤ n) {u : ℕ}
    (hu : u = 1 ∨ u = s.q.val)
    {R : Pairing T.E.dyadic s.q} (match_ : R.Match u) :
    s.Dies (x.deck c n + y.deck c (u*n))
      (R.test s.h (M.wing c x n) (M.wing c y (u*n)))
      (d.brKey T.E x.z y.z u (0.01*n)) := by
  let A := x.deck c n
  let B := y.deck c (u*n)
  let key := d.brKey T.E x.z y.z u (0.01*n)
  have np := zero_lt_one.trans_le hn
  have up : 0 < u := hu.elim (by omega) (fun e => e.symm ▸ s.q.prop.pos)
  have un : 0 < (u:ℚ)*n := by positivity
  have ab : A.Apart B := xy.fr
  have ha : A.OK := x.deck_ok c np
  have hb : B.OK := y.deck_ok c un
  have hb' : s.v.Local (s.obj B).front := by
    rw [Session.obj,s.v.front_bred]
    exact s.v.local_red s.pos.le _
  have good : (A+B).Allows key :=
    (x.ok_ray c np).allows_ratio (y.ok_ray c un) xy d (by positivity) (by linarith)
  refine ⟨good, Finset.sup_le ?_⟩
  rintro ⟨g,Z⟩ h
  obtain ⟨hg,hZ⟩ := Finset.mem_product.mp h
  let X := ((M.wing c x n).bar s.v s.h).pkt (R.g g Z) σ
  let Y := ((M.wing c y (u*n)).bar s.v s.h).pkt g 0.002
  change X ⊛ (W.bpjt Z (s.obj B)).map Y ≤ s.ker (A+B) key
  have low := column_dies s c d np x (R.g g Z) (t := σ) (by norm_num [σ, τ])
  have high := column_dies s c d un y g le_rfl
  have xle : X ≤ s.top A := low.le.trans (s.ker_le ..)
  have yle : Y ≤ s.top B := high.le.trans (s.ker_le ..)
  rw [← W.bpjt_rmul_right hb' Z xle yle, ← s.obj_plus ha hb ab]
  exact s.shootZone good
    (fun v hv => Coord.against_rect (x.sound d _) (y.sound d _) hn hu s.small
      (match_ g hg Z hZ v hv d))
    (.cons ((low.left ab hb).mono (Cut.rmul_mono le_rfl yle))
      (.single ((high.right ab ha).mono (Cut.rmul_mono xle le_rfl))))

private lemma lit_test (xy : x.Apart y) (zx : z.Apart x) (zy : z.Apart y)
    (hn : 1 ≤ n) {R : Pairing T.E.dyadic s.q} (high : R.Match s.q.val)
    (low : (Pairing.plain s.q R.labels).Match 1) :
    LitTest M c x y z n s.q s.h R d := by
  let m : ℚ := s.q.val*n
  let A := x.deck c n
  let B := y.deck c m
  let G := z.deck c n
  let key := d.brKey T.E x.z y.z s.q.val (0.03*n)
  let L := (Pairing.plain s.q R.labels).test s.h (M.wing c z n) (M.wing c x n)
  let H := R.test s.h (M.wing c z n) (M.wing c y m)
  let X := L ⊛ s.top B ⊓ H ⊛ s.top A
  have np := zero_lt_one.trans_le hn
  have mp : 0 < m := mul_pos (by exact_mod_cast s.q.prop.pos) np
  have ab : A.Apart B := xy.fr
  have ga : G.Apart A := zx.fr
  have gb : G.Apart B := zy.fr
  have gab := ga.plus' gb ab
  have ha : A.OK := x.deck_ok c np
  have hb : B.OK := y.deck_ok c mp
  constructor
  · change s.ker (A+B) key ≤ (s.obj A * s.obj B).full
    rw [← s.obj_plus ha hb ab]
    exact s.ker_le ..
  change X ≤ s.top G ⊛ s.ker (A+B) key
  have gl : s.Dies (G+A) L (d.brKey T.E z.z x.z 1 (0.01*n)) := by
    have h := grid_dies s c d zx hn (.inl rfl) low
    rwa [Nat.cast_one,one_mul] at h
  have gh : s.Dies (G+B) H (d.brKey T.E z.z y.z s.q.val (0.01*n)) :=
    grid_dies s c d zy hn (.inr rfl) high
  have xl := (gl.left (ga.plus gb ab) hb).mono (show X ≤ _ from inf_le_left)
  have xh := (gh.left (gb.plus ga ab.symm) ha).mono (show X ≤ _ from inf_le_right)
  rw [add_assoc] at xl
  rw [add_assoc,add_comm B] at xh

  let f := fun i => d.ellKey T.E z.z (basic i) (0.03*n)
  have he : 0 ≤ 0.03*n := by positivity
  have twins : s.Twins G f := s.twins (z.ok_ray c np) d he (by linarith)
  have good : (A+B).Allows key :=
    (x.ok_ray c np).allows_ratio (y.ok_ray c mp) xy d he (by linarith)
  have hit (i) : X ≤ s.ker (G+(A+B)) (f i * key) :=
    s.shoot ((twins.allows i).mul good gab)
      (fun _ => Coord.against_surrogate (x.sound d _) (y.sound d _) (z.sound d _) np.le s.small i)
      (xl.le.trans (s.ker_le ..)) (.cons xl (.single xh))
  exact (le_inf (hit false) (hit true)).trans (twins.erase good gab).le

private lemma horizontal : Horizontal M := by
  intro c x y z xy zx zy n hn ρ pos le
  filter_upwards [T.E.eventually_good, pairing T.E] with q good h
  obtain ⟨R,hR,high,low⟩ := h
  let s : Session M := ⟨q, _, good, mul_pos pos (logPrime_pos _),
    mul_le_mul_of_nonneg_right le (logPrime_pos _).le⟩
  exact ⟨R,hR,fun d => lit_test s c d xy zx zy hn high low⟩

end

public theorem provideHorizontal [BackAPI] [BackLocal] [AlignAPI] [Arithmetic] :
    HorizontalThm where
  horizontal := by
    intro _ _ _ _ _ _ _ _ _ _ _ M _ _ _ _ _
    exact horizontal

end OAI.NumberTheory.BSD.RADCOM.Compare
