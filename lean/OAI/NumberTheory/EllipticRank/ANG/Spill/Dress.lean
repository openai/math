module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Seat
public import OAI.NumberTheory.EllipticRank.ANG.Paint.Fresh
public import OAI.NumberTheory.EllipticRank.ANG.Shaded
public import OAI.NumberTheory.RankCircuits.DeskTheory.Traffic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}

namespace Split
variable (s : Split k f)

private lemma crisp_pair (est : Estate E.kit)
    {x : E.Ω → ℤ} {n : ℕ} {name : E.lex.Name n (s.kind m)}
    (p : (s.key n name).pad = s.pad (modSignal m x))
    {c : E.lex.Chart} (j : Spot.key (s.key n name) ∈ c) :
    Crisp E.a s.l c.gallery (s.minus m x ∘ c.emb) ∧
    Crisp E.a s.r c.gallery (s.plus m x ∘ c.emb) := by
  let l := sectorReady E.C E.a s.l (ZMod m)
  let r := sectorReady E.C E.a s.r (ZMod m)
  have pair : (E.kit.desk (l.prod r)).Carries id c.gallery (s.pad (modSignal m x) ∘ c.emb) := by
    rw [← p]
    exact spot_carries est.traffic j
  let z := fun a : ZMod m => (a.val : ℤ)
  exact ⟨(crisp_fresh est E.a s.l z).carry
      (((est.traffic.inlet l (l.prod r) Reel.inlet_left).trans (pair.comp Prod.fst)).comp z),
    (crisp_fresh est E.a s.r z).carry
      (((est.traffic.inlet r (l.prod r) (f := Prod.snd)
        ⟨Prod.snd, Prod.snd_surjective, rfl, fun _ => ⟨_,add_comm _ _⟩⟩).trans (pair.comp Prod.snd)).comp z)⟩

private lemma one (est : Estate E.kit)
    {x : E.Ω → ℤ} {w L H : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hh : 2 ≤ H) (max : w * H^3 ≤ Real.exp L)
    (b : fits x w) (t : Typed k x)
    (g : τ.Good X) (live : τ.Live X x) :
    ∃ y z, Typed s.l y ∧ Typed s.r z ∧ fits y (w * H^3) ∧
      τ.Live X y ∧ τ.Live X (x-y-z) ∧
      τ.H X (x-y-z) ≤ spillage L H * (E.D / E.Z) ∧
      ∀ᶠ c in E.lex.charts, Crisp E.a s.l c.gallery (y ∘ c.emb) ∧
        Crisp E.a s.r c.gallery (z ∘ c.emb) := by
  have dp := div_pos E.D_pos E.Z_pos
  by_cases n : ∀ u v, x u = x v
  · refine ⟨0,0,.zero,.zero,fun u => by simpa using (show 0 ≤ w * H^3 by positivity),
      live_const (fun _ _ => rfl),?_⟩
    rw [sub_zero, sub_zero,g.H_zero n]
    exact ⟨live, by unfold spillage; positivity, .of_forall fun _ => ⟨Crisp.zero,Crisp.zero⟩⟩
  have bw : 1 ≤ w := by
    by_contra! he
    apply n
    have e (u) : |x u| < 1 := by exact_mod_cast (b u).trans_lt he
    intro u v
    have := abs_lt.mp (e u)
    have := abs_lt.mp (e v)
    omega
  let q := ⌈w*H^2⌉₊
  have lo : w*H^2 ≤ q := Nat.le_ceil _
  have hi : (q : ℝ) ≤ w*H^3 := calc
    _ ≤ w*H^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by
      have e : 1 ≤ w*H^2 := one_le_mul_of_one_le_of_one_le bw (one_le_pow₀ (by linarith))
      nlinarith only [hh,e]
  obtain ⟨q,lo,hi⟩ : ∃ q : ℕ, w*H^2 ≤ q ∧ (q:ℝ) ≤ w*H^3 := ⟨q,lo,hi⟩
  have qp : 0 < (q : ℝ) := (by positivity : 0 < w*H^2).trans_le lo
  have : NeZero q := ⟨by exact_mod_cast qp.ne'⟩
  have p : Typed k (modSignal q x) := t.map _
  rcases s.cases p with ⟨e,_⟩ | ⟨d,N,_,pad,m⟩
  · exact (n (fun u v => b.mod_eq ((show 2*w < w*H^2 by nlinarith only [bw, show 2 < H^2 by nlinarith only [hh]]).trans_le lo) u v (e u v))).elim
  have a := (live.map _).split (s.enabled p)
  have l : τ.Live X (s.minus q x) := a.map (fun z => (z.1.val : ℤ))
  have r : τ.Live X (s.plus q x) := a.map (fun z => (z.2.val : ℤ))
  have j : τ.Live X (s.spill q x) := (live.map₂ l (·-·)).map₂ r (·-·)
  refine ⟨s.minus q x, s.plus q x, s.minus_typed t, s.plus_typed t, (onPaper_fits _).mono hi,
    l,j,(s.spill_fee hh (b.mono ((le_div_iff₀ (by positivity)).mpr lo)) t g j).trans ?_,
    m.mono fun _ => s.crisp_pair est pad⟩
  have fee := (Real.log_le_iff_le_exp qp).mpr (hi.trans max)
  unfold spillage
  gcongr

lemma dress (est : Estate E.kit)
    [Finite A] {T : SKU E.K A} {x : E.Ω → A → ℤ} {w L H : ℝ}
    (hw : 0 ≤ w) (hl : 0 ≤ L) (hh : 2 ≤ H)
    (max : ∀ i, w*H^3 * Real.exp (T.width i) ≤ Real.exp L)
    (b : Fits T w x) (t : Typed k x)
    (g : τ.Good X) (live : τ.Live X x) :
    ∃ y z : E.Ω → A → ℤ, Typed s.l y ∧ Typed s.r z ∧ Fits T (w * H^3) y ∧
      τ.Live X y ∧ τ.Live X (x-y-z) ∧
      τ.H X (x-y-z) ≤ Nat.card A * (spillage L H * (E.D / E.Z)) ∧
      ∀ᶠ c in E.lex.charts, ∀ i,
        Crisp E.a s.l c.gallery (fun u => y (c.emb u) i) ∧
        Crisp E.a s.r c.gallery (fun u => z (c.emb u) i) := by
  let := Fintype.ofFinite A
  choose y z a d f l j p e using fun i => s.one est
    (mul_nonneg hw (Real.exp_pos (T.width i)).le) hl hh
    (by rw [mul_right_comm]; exact max i) (fun u => b u i)
    (t.map (· i)) g (live.map (· i))
  refine ⟨fun u i => y i u, fun u i => z i u, .pi a, .pi d, fun u i => ?_,
    Trace.Live.pi l, Trace.Live.pi j, (g.H_pi j).trans ?_, eventually_all.mpr e⟩
  · rw [mul_right_comm]; exact f i u
  refine (Finset.sum_le_sum (fun i _ => p i)).trans ?_
  simp [Nat.card_eq_fintype_card]

end Split
end OAI.NumberTheory.EllipticRank.ANG
