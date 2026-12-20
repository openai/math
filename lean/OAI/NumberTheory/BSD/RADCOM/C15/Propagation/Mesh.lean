module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.C14.Returns
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketAPI
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagLattice
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut
import OAI.NumberTheory.BSD.RADCOM.Mix.Register
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open OAI.NumberTheory.HeckeWeil.AR Sheet OAI.NumberTheory.ShaFiniteness LitMult

namespace Market

def δ : ℚ := 1 / 10^130

lemma δ_pos : 0 < δ := by unfold δ; positivity

def β : ℝ := 1 / 10^40

lemma β_pos : 0 < β := by unfold β; positivity

end Market

variable {T : Tower} {W : Coh} {a : ℕ}

structure Market (M : Mix T W a) where
  v : W.Place
  weight : v.weight = 1
  ext : v.Extended
  R : ℝ
  pos : 0 < R
  cost : wallCost T.E ≤ R * Market.δ
  c : ℚ
  r : Post a
  b : ℚ
  X : W.G.Back.Cut
  entry : M.Return v R c r b X

namespace Market
variable {M : Mix T W a} (S : Market M)

lemma b_pos : 0 < S.b := S.entry.pos

/-- Uniform mesh bound. -/
def η : ℝ := returnPrecision * min 1 (S.b:ℝ)
lemma η_pos : 0 < S.η :=
  mul_pos returnPrecision_pos (lt_min zero_lt_one (by exact_mod_cast S.b_pos))

variable (p : Post a)

abbrev form (w : ℚ) := w • p.ray S.c
abbrev aob (w : ℚ) := M.host S.c p w
abbrev xob (w : ℚ) := W.η.ob (S.aob p w)
abbrev cup (w : ℚ) := M.hpacket p.fr (S.form p w) p.z 0

variable {w : ℚ}

lemma ok (h : 0 < w) : p.OK (S.form p w) w := p.ok_ray S.c h

lemma neutral [M.Energy] (h : 0 < w) : W.Neutral (S.aob p w) := by
  rw [Coh.Neutral, ← p.energy_ray S.c h]
  exact M.semi (S.ok p h).ok

variable [W.Zonal]

/-- Mesh scoring properties used later. -/
structure Mesh (w : ℚ) (z : (S.xob p w).Flag) : Prop where
  rf : W.RFlag (S.aob p w) z
  cap : InCap 0 (S.R*w) z
  price : len z ≤ S.R * (w:ℝ)^2 / 2
  cell {t : ℝ} : 0 < t → t ≤ S.R*w →
    ∃ i : ℚ, 0 ≤ i ∧ i ≤ w ∧
      t ≤ S.R*i ∧ S.R*i ≤ t + S.R * min S.η (returnPrecision * w) ∧
      z.atCut t = S.cup p w i

/-- The price flag. -/
def grid (w : ℚ) : (S.xob p w).Flag :=
  Classical.epsilon (S.Mesh p w)

variable [PacketAPI] [T.Laws] [M.Laws] [M.Action] [M.Energy] [M.Transfer]

lemma rank (h : 0 < w) : W.r (S.aob p w) = w :=
  M.packets.rank_post (S.ok p h)

lemma reg_cup (h : 0 < w) (i : ℝ) : W.Reg (S.aob p w) (S.cup p w i) :=
  M.packets.reg_packet (S.ok p h).ok p.row

lemma regular_origin (h : 0 < w) (i : ℝ) : W.Regular (S.aob p w) (M.origin S.c p w i) :=
  M.packets.regular_dualPacket (S.ok p h).ok p.row

variable [BackAPI]

lemma len_cup (h : 0 < w) {i : ℝ} (h₀ : 0 ≤ i) (h₁ : i ≤ w) :
    len (S.cup p w i) = w-i := by
  have e : len ((S.xob p w).perp (S.cup p w i)) = i :=
    M.packets.len_bpacket (S.ok p h) h₀ h₁
  rw [Ob.len_perp (S.reg_cup p h i).le,
    show (S.xob p w).rk = w from S.rank p h] at e
  linarith

lemma cup_zero (h : 0 < w) : S.cup p w 0 = (S.xob p w).full :=
  eq_of_len_eq (S.reg_cup p h 0).le (by
    rw [S.len_cup p h le_rfl (by positivity), sub_zero, Ob.len_full]
    exact (S.rank p h).symm)

lemma cup_end (h : 0 < w) : S.cup p w w = ⊥ := by
  rw [← Cut.len_eq_zero, S.len_cup p h (by positivity) le_rfl, sub_self]

omit [PacketAPI] [BackAPI] in
private lemma partition {ε : ℝ} (hε : 0 < ε) (h : 0 < w) :
    ∃ (n : ℕ) (d : Fin (n+1) → ℚ), StrictMono d ∧ d 0 = 0 ∧ d (.last n) = w ∧
      ∀ i : Fin n, (d i.succ:ℝ) ≤ d i.castSucc + ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (w/ε)
  have n0 : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hn' : 0 < (n:ℚ) := by exact_mod_cast n0
  refine ⟨n, fun i => i.val * (w/n), ?_, by simp, mul_div_cancel₀ _ hn'.ne', ?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by positivity)
  · intro i
    simp only [Fin.val_succ, Fin.val_castSucc]
    push_cast
    rw [add_mul, one_mul, add_le_add_iff_left, div_le_iff₀ n0, mul_comm ε]
    exact ((div_lt_iff₀ hε).mp hn).le

lemma mesh (hw : 0 < w) : S.Mesh p w (S.grid p w) := by
  apply Classical.epsilon_spec
  obtain ⟨n,d,hd,d₀,dₙ,step⟩ :=
    partition (lt_min S.η_pos (mul_pos returnPrecision_pos (show 0 < (w:ℝ) by exact_mod_cast hw))) hw
  let g : Levels :=
    ⟨n, fun i => S.R * d i, fun _ _ l =>
      mul_lt_mul_of_pos_left (by exact_mod_cast hd l) S.pos⟩
  have lo : g.lo = 0 := by change S.R * d 0 = _; simp [d₀]
  have hi : g.hi = S.R*w := by change S.R * d (.last n) = _; rw [dₙ]
  let f : Fin n → Obj (S.xob p w).Flag := fun i =>
    ⟨S.cup p w (d i.succ), (S.reg_cup p hw _).le⟩
  have anti : Antitone f := fun i j h =>
    M.packet_anti _ _ _ _ (by exact_mod_cast hd.monotone (Fin.succ_le_succ_iff.mpr h))
  let x := g.flag f
  have hx := g.supports_flag f
  have hx' (i : Fin n) : cut x (g i.succ) = f i := g.cut_flag anti i
  have l i : 0 ≤ d i := d₀ ▸ hd.monotone (Fin.zero_le i)
  have u i : d i ≤ w := (hd.monotone (Fin.le_last i)).trans_eq dₙ
  refine ⟨x, ⟨(S.neutral p hw).bundle, rfl, hx.simple, ?_⟩,
    by rw [← lo, ← hi]; exact hx.cap, ?_, ?_⟩
  · intro t
    apply hx.cases_cut (P := fun U : Obj (S.xob p w).Flag => W.Reg (S.aob p w) U.val) (t := t)
    · change W.Reg _ (S.xob p w).full
      exact (S.cup_zero p hw) ▸ S.reg_cup p hw 0
    · change W.Reg _ ⊥
      exact (S.cup_end p hw) ▸ S.reg_cup p hw w
    · intro i; rw [hx' i]; exact S.reg_cup p hw _
  · rw [hx.len_eq, lo, zero_mul, zero_add]
    refine le_trans (Finset.sum_le_sum (g := fun i : Fin g.n =>
      S.R * ((w:ℝ) - d i.castSucc)^2 / 2 - S.R * ((w:ℝ) - d i.succ)^2 / 2) ?_) ?_
    · intro i _
      rw [hx' i]
      change (S.R * d i.succ - S.R * d i.castSucc) * len (S.cup p w (d i.succ)) ≤ _
      rw [S.len_cup p hw (by exact_mod_cast l _) (by exact_mod_cast u _)]
      linear_combination mul_nonneg S.pos.le (sq_nonneg ((d i.succ:ℝ) - d i.castSucc)) / 2
    · change (∑ i : Fin n, _) ≤ _
      rw [sum_steps (fun j => S.R * ((w:ℝ) - d j)^2 / 2), d₀, dₙ]
      simp
  · intro t hp hle
    obtain ⟨i,L,U⟩ := g.exists_Ioc (lo ▸ hp) (hi ▸ hle)
    refine ⟨_, l i.succ, u i.succ, U, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left (step i) S.pos.le).trans ?_
      rw [mul_add]
      exact add_le_add_left L.le _
    · exact congrArg Subtype.val ((hx.gap i L U).trans (hx' i))

variable {t : ℝ}

lemma cell_lo (hw : 0 < w) (ht : t ≤ 0) : (S.grid p w).atCut t = (S.xob p w).full :=
  congrArg Subtype.val (top_unique
    (le_trans (anchor_le_iff.mp (S.mesh p hw).cap.1).ge (antitone_cut _ ht)))

lemma cell_hi (hw : 0 < w) (ht : S.R*w < t) : (S.grid p w).atCut t = ⊥ :=
  congrArg Subtype.val (le_anchor_iff.mp (S.mesh p hw).cap.2 _ ht)

/-- A tensor generator comes from a nonzero mesh packet. -/
lemma cell_gen (hw : 0 < w) (ht : (S.grid p w).atCut t ≠ ⊥) :
    ∃ i : ℚ, 0 ≤ i ∧ i < w ∧ t ≤ S.R*i ∧ (S.grid p w).atCut t = S.cup p w i := by
  rcases le_or_gt t 0 with l|l
  · refine ⟨0,le_rfl,hw,by simpa,?_⟩
    rw [S.cell_lo p hw l, Rat.cast_zero, S.cup_zero p hw]
  obtain ⟨i,l,u,dep,_,e⟩ :=
    (S.mesh p hw).cell l (le_of_not_gt (fun h => ht (S.cell_hi p hw h)))
  refine ⟨i,l,lt_of_le_of_ne u ?_,dep,e⟩
  rintro rfl
  exact ht (e.trans (S.cup_end p hw))

/-- Packet not much deeper than the threshold. -/
lemma cell_test (hw : 0 < w) (ht : 0 < t) :
    ∃ i : ℚ, 0 ≤ i ∧ i ≤ w ∧ S.R*i ≤ t + S.R*S.η ∧ (S.grid p w).atCut t = S.cup p w i := by
  rcases lt_or_ge (S.R*w) t with l|l
  · exact ⟨_,hw.le,le_rfl, l.le.trans (le_add_of_nonneg_right (mul_pos S.pos S.η_pos).le),
      (S.cell_hi p hw l).trans (S.cup_end p hw).symm⟩
  obtain ⟨i,l,u,_,dep,e⟩ := (S.mesh p hw).cell ht l
  exact ⟨i,l,u,dep.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (min_le_left ..) S.pos.le) _),e⟩

/-- Two-score flag charging h off depth-i packet. -/
def binary (w : ℚ) (h i : ℝ) : (S.xob p w).Flag :=
  dil h (indic ⟨S.cup p w i, M.packet_le ..⟩)

variable {h i : ℝ}

omit [PacketAPI] [T.Laws] [M.Laws] [M.Action] [M.Energy] [M.Transfer] [BackAPI] in
lemma binary_atCut (hh : 0 < h) :
    (S.binary p w h i).atCut t =
      if t ≤ 0 then (S.xob p w).full else if t ≤ h then S.cup p w i else ⊥ := by
  simp only [binary, atCut_dil hh, atCut_indic, div_le_iff₀ hh, zero_mul, one_mul]

lemma binary_le (hw : 0 < w) (hh : 0 < h) (ht : h ≤ S.R*w)
    (hi : h + S.R * (returnPrecision*w) ≤ S.R*i) :
    S.binary p w h i ≤ S.grid p w := by
  apply le_iff_atCut.mpr
  intro t
  rw [S.binary_atCut p hh]
  split_ifs with l u
  · exact (S.cell_lo p hw l).ge
  · obtain ⟨j,_,_,_,dep,e⟩ := (S.mesh p hw).cell (not_le.mp l) (u.trans ht)
    rw [e]
    exact M.packet_anti _ _ _ _
      ((mul_le_mul_iff_right₀ S.pos).mp
        (dep.trans ((add_le_add u (mul_le_mul_of_nonneg_left (min_le_right ..) S.pos.le)).trans hi)))
  · exact bot_le

lemma le_binary (hw : 0 < w) (hi : 0 ≤ i) :
    S.grid p w ≤ shift (S.binary p w (S.R*w) i) (S.R*i) := by
  apply le_iff_atCut.mpr
  intro t
  rcases lt_or_ge (S.R*w) t with h|h
  · rw [S.cell_hi p hw h]
    exact bot_le
  have nn := mul_nonneg S.pos.le hi
  rw [atCut_shift, S.binary_atCut p (mul_pos S.pos (by positivity)),
    ite_eq_left (show t - S.R*i ≤ S.R*w from (sub_le_self t nn).trans h)]
  split_ifs with l
  · exact F.atCut_le ..
  · have lt : S.R*i < t := not_le.mp (mt sub_nonpos.mpr l)
    obtain ⟨j,_,_,dep,_,e⟩ := (S.mesh p hw).cell (nn.trans_lt lt) h
    rw [e]
    exact M.packet_anti _ _ _ _ ((mul_le_mul_iff_right₀ S.pos).mp (lt.le.trans dep))

end Market
end OAI.NumberTheory.BSD.RADCOM.Mix
