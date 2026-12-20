module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Detect
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank

/-!
# Concluding two-pair vanishing by growth

An ex-pencil rank grows quadratically on two step directions together,
with leading coefficient equal to the mixed difference for those steps.
Our O(n) bound at special dominating widths rules this term out.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SecondDiff
open HMat Sheet

lemma leading_nonpos {a b c r : ℝ}
    (h : ∀ n : ℕ, r < n → a * n^2 ≤ b * n + c) : a ≤ 0 := by
  by_contra! ha
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max r 1) ((b + |c|) / a))
  obtain ⟨⟨hr,h1⟩,hl⟩ := (max_lt_iff.trans (and_congr_left' max_lt_iff)).mp hn
  have hc : c ≤ |c| * n :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1.le)
  have hp := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hl) (zero_lt_one.trans h1)
  linarith [h n hr]

variable {T : Tower} [T.Laws] {C : Sheet} [C.Length] {F : Pen T C}

def rk (F : Pen T C) (u : HMat ℕ) := (F.obj u).rk

lemma line (hf : F.Ex) {u d : HMat ℕ} (hu : u ∈ F.dom)
    (hd : d.Step) (hs : d.On F.supp) (n : ℕ) :
    u + n • d ∈ F.dom ∧
    rk F (u + n • d) = rk F u + n * (rk F (u+d) - rk F u) := by
  suffices u + n • d ∈ F.dom ∧
      rk F (u + n • d) = rk F u + n * (rk F (u+d) - rk F u) ∧
      rk F (u + n • d + d) - rk F (u + n • d) = rk F (u+d) - rk F u
    from ⟨this.1, this.2.1⟩
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, Nat.cast_succ]
    obtain ⟨hm, h₁, h₂⟩ := ih
    have ha : rk F (u + n • d) + rk F (u + n • d + d + d) =
        2 * rk F (u + n • d + d) :=
      hf.rank_affine F.isLocal_loc hm hs hd
    exact ⟨hf.add_step hm hs hd, by linarith, by linarith⟩

lemma mixed (hf : F.Ex) {u d e : HMat ℕ} (hu : u ∈ F.dom)
    (hd : d.Step) (he : e.Step) (hs : d.On F.supp) (ht : e.On F.supp)
    {r α β : ℝ} (hbound : ∀ n : ℕ, r < n → u + n • d + n • e ∈ F.dom →
      rk F (u + n • d + n • e) ≤ α * n + β) :
    rk F (u+d+e) - rk F (u+d) - rk F (u+e) + rk F u = 0 := by
  let a := rk F (u+d+e) - rk F (u+d) - rk F (u+e) + rk F u
  let b := rk F (u+d) + rk F (u+e) - 2 * rk F u
  have poly (n : ℕ) : u + n • d + n • e ∈ F.dom ∧
      rk F (u + n • d + n • e) = a * n^2 + b * n + rk F u := by
    obtain ⟨hm,h₁⟩ := line hf hu hd hs n
    obtain ⟨hm',h₂⟩ := line hf hm he ht n
    refine ⟨hm', ?_⟩
    rw [h₂, h₁, add_right_comm u _ e,
      (line hf (hf.add_step hu ht he) hd hs n).2, add_right_comm u e d]
    unfold a b; ring
  change a = 0
  apply le_antisymm
  · apply leading_nonpos (r := r) (b := α-b) (c := β-rk F u)
    intro n hn
    linarith [hbound n hn (poly n).1, (poly n).2]
  · rw [← neg_nonpos]
    apply leading_nonpos (r := r) (b := b) (c := rk F u)
    intro n _
    have h : 0 ≤ rk F (u + n • d + n • e) := Ob.rk_nonneg _
    linarith [(poly n).2]

variable {y z : Finset ℕ}

lemma mixed_of_growth [Pen.Steps]
    (hf : F.Ex) {u : HMat ℕ} (hu : u ∈ F.dom)
    (p : Pair y) (q : Pair z) (hsupp : F.supp = y ∪ z)
    (hg : ∀ b, 0 < b → ∃ k : ℚ, ∃ M : ℝ, ∀ n, 0 < n → k < n →
      rk F (p.D b n + q.D b n) ≤ M * n)
    {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    let d := r • p.row.sq
    let e := s • q.row.sq
    rk F (u+d+e) - rk F (u+d) - rk F (u+e) + rk F u = 0 := by
  intro d e
  have pd (b n) (hb : 0 < b) (hn : 0 < n) : (p.D b n + q.D b n).PD F.supp :=
    hsupp.symm ▸ (p.wall hb hn).toPD.add_union (q.wall hb hn).toPD
  obtain ⟨b,hb,hbu⟩ := (pd 1 1 zero_lt_one zero_lt_one).exists_le_rat_smul (hf.width hu).on
  rw [smul_add, ← p.D_diag, ← q.D_diag] at hbu
  obtain ⟨k,M,hM⟩ := hg b hb
  let t : ℚ := r+s+1
  refine mixed hf hu (p.step.rat_smul hr.le) (q.step.rat_smul hs.le)
    (hsupp.symm ▸ (p.width.on.mono Finset.subset_union_left).rat_smul _)
    (hsupp.symm ▸ (q.width.on.mono Finset.subset_union_right).rat_smul _)
    (r := k) (α := M*t) (β := M*b) ?_
  intro n hn hm
  have ht : 1 ≤ t := by unfold t; linarith
  have hn' : 0 < b + n*t := by have : 0 < t := zero_lt_one.trans_le ht; positivity
  have hk : k < b + n*t := by
    have : k < n := by exact_mod_cast hn
    exact this.trans ((le_mul_of_one_le_right (by positivity) ht).trans_lt
      (lt_add_of_pos_left _ hb))
  have hle : u + n • d + n • e ≤ p.D b (b + n*t) + q.D b (b + n*t) := by
    rw [p.D_add, q.D_add, add_add_add_comm,
      mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,
      ← add_assoc]
    have hrt : r ≤ t := by unfold t; linarith
    have hst : s ≤ t := by unfold t; linarith
    exact add_le_add (add_le_add hbu
      (nsmul_le_nsmul_right (smul_le_smul_of_nonneg_right hrt p.row.sq_nonneg) _))
      (nsmul_le_nsmul_right (smul_le_smul_of_nonneg_right hst q.row.sq_nonneg) _)
  have hm' := hf.upper hm (pd _ _ hb hn').toWidth hle
  refine le_trans (show rk F _ ≤ rk F (p.D b _ + q.D b _) from
    hf.toSeparated.rank_mono F.isLocal_loc hm hm' hle) ((hM _ hn' hk).trans_eq ?_)
  push_cast
  ring

open Cones

/-- Input from the pencil-cut package. -/
private lemma slotFacts [VMark.JointTheory] [VMark.PECTheory] :
  ∀ {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] [W.Scaled] {Ps : GoodSet} [W.RRegular Ps]
    {h : Color} {v : VMark T h W Ps}
    {m : Pairing (h.curve T.E).dyadic} {B : Box} {e : Event}
    {y z : Finset ℕ} {c K : ℝ},
    v.Strong y c K →
    (∀ p ∈ Ps, T.E.Good p) → VMark.Room h y z →
    m.Valid y z → m.Signed → e.Valid B m.s →
    ∀ w, SlotFacts v y z B w m e ∧ (v.eventQ z B w m e).Ex := by
  intro T _ _ _ W _ _ _ Ps _ h v m B e y z c K hv good room valid signed he w
  have events := (hv.toValid.pec good room).events valid signed
  have j := hv.toValid.toActions.jointLaw room.disjoint
  have mY {A : HMat ℕ} (ha : A.PD y) : A ∈ (v.vertical B w).dom :=
    hv.toValid.toActions.pd.mem ha
  have mZ {C : HMat ℕ} (hc : C.PD z) : C ∈ (W.marker T z).dom := hc.mem
  have p := (j.slot_product B w).pushT W.η
  exact ⟨⟨(j.slot_pd B w).lex.pushT W.η,
    fun ha hc => p.mem (mY ha) (mZ hc),
    fun ha hc => p.obj (mY ha) (mZ hc),
    fun ha hc ha' hc' => p.map (mY ha) (mY ha') (mZ hc) (mZ hc'),
    (events.pec he w).lex,
    fun ha hc => events.dp he ha hc w⟩,
    (events.quotient he w).ex⟩

theorem twoPair
    [Pen.Steps] [LoomTheory] [PairedThm.{0,1}]
    [LitMult.Arithmetic] [Tower.BaseMultAPI] [Coh.MarkerAPI] [Coh.HJetAPI]
    [JetLaw] [PacketRF.Pricing] [VMark.JointTheory] [VMark.PECTheory] :
    VMark.TwoPair := by
  constructor
  intro T _ _ _ W _ _ _ Ps _ h v m B e y z c K hv good room valid signed he
    i j hi hj ne color_eq tagi tagj D hD a ha r s hr hs w
  have hi' := binds_mem he hi
  have hj' := binds_mem he hj
  let p : Pair y := ⟨i, j, a, valid.left hi', valid.left hj', ne, color_eq, ha⟩
  have hi'' := valid.right _ hi'
  have hj'' := valid.right _ hj'
  let q : Pair z := ⟨m.j i, m.j j, a, hi'', hj'', valid.inj.ne hi' hj' ne,
    (room.color hi'').trans (room.color hj'').symm, ha⟩
  have track : Tracks B m e p q := ⟨he,hi,hj,hi',hj',tagi,tagj,rfl,rfl,rfl⟩
  obtain ⟨f₀,f₁⟩ := slotFacts hv good room valid signed he w
  have hY := hv.toValid.y_eq
  have hu : D ∈ (v.eventQ z B w m e).dom := by
    change D ∈ e.tail (v.y ∪ z) B m
    rwa [hY]
  have hsupp : (v.eventQ z B w m e).supp = y ∪ z := congrArg (· ∪ z) hY
  exact mixed_of_growth f₁ hu p q hsupp
    (fun _ hb => growth hv good room valid signed f₀ track hb) hr hs

end OAI.NumberTheory.BSD.RADCOM.SecondDiff
