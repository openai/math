module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot.Postcard
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Season
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bench.Cost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Score

/-! # First-axis cruise -/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot

open First Search Bench Pave _root_.Filter

variable {o : OrdFrame} {T : PlaceTower} {F : GField} {M : Machine o T}
    {m : o.Axes} {W : o.Width} {g n : ℕ} (P : Plot M F m W g n)
    (p : Cfg g n) {S : Type} [CompleteLattice S] [Ranked S]
    (H : Score P.L → Score S) (h : S → EReal)

local notation "w" => W.w * (F.d : ℝ)
local notation "b" => P.b 1

public structure Season : Prop extends seed : (P.b 1).Season p w where
  plot : P.Valid
  motor : M.Motor p.Λ H h
  budget : IsBudget h
  cost : P.Budget p

@[expose] public def tray := Bench.tray ((b).root p w)
@[expose] public def next (X) := Bench.tray ((b).moved p w X)

public lemma range (c d s r) : (P.simplex c d s r).InRange 0 1 := Pavement.simplex_inRange ..

variable {P p H h}

public lemma sites_marked (l) : (b).Marked ((b).sites l) := fun _ => ⟨_,rfl⟩

private lemma exists_sites (l : Labels g n) {s} (hs : (b).Marked s) : ∃ l', (b).sites l' = s := by
  choose j hj using hs
  refine ⟨Fin.cases (l 0) j, ?_⟩
  funext i; simpa [Bench.sites] using hj i

namespace Season

variable (t : P.Season p H h)
include t

public lemma width : 0 < W.w :=
  pos_of_mul_pos_left t.wpos (Nat.cast_nonneg _)

private lemma root : (P.tray p).OK p 0 where
  shape _ _ := t.shape ..
  close _ _ := proxy _ _ ((t.shape ..).range)
  depends l l' hd := by rw [funext (fun i => hd i (Nat.zero_le _))]; exact ⟨rfl,rfl⟩

private lemma moved (X) : (P.next p X).OK p 1 where
  shape _ _ := t.shape ..
  close _ _ := proxy _ _ ((t.shape ..).range)
  depends l l' hd := by
    have hs : (b).sites l = (b).sites l' :=
      funext fun i => congrArg _ (hd i.succ (Nat.succ_le_succ (Nat.zero_le _)))
    have hh : (b).moved p w X l = (b).moved p w X l' := by
      funext k
      rw [Bench.moved,Bench.moved,hs]
    exact ⟨hh,hh⟩

public lemma file (X s) (hs : (b).Marked s) (k) :
    Budgeted H h p.Λ ((b).spike p w X s k)
      (p.m * (W.w * Real.exp X) * (1 + tolerance n)) :=
  Bench.budget t.motor (t.shape ..) (mul_nonneg t.width.le (Real.exp_pos _).le) (t.cost X s hs k)

public lemma moves (c) {d} (hd : d.Good w) (s) {r} (hr : 0 ≤ r) :
    ∃ M, Moves H h g n M (P.simplex c d s r) :=
  (moves_eventually t.motor (P.range ..) (t.plot.priced c d hd s r hr)).exists

variable [PNT.Chebotarev]

private lemma reserve (l k) :
    ReservePitch H h p W.w (1*p.δ) (1 / N n) (fun X => (P.next p X).spike l k) := by
  let s := (b).sites l
  let d := blanket n w 0
  let f := P.simplex 1 d s 0
  have hd : d.Good w := t.blanket_good 0
  have hp : Search.Pitch _ _ _ _ _ := t.plot.postcard t.motor t.budget 1 hd s le_rfl
  refine ⟨{f}, _, _, ?_, ?_, ?_, hp.massPitch _, ?_⟩
  · rw [Finset.card_singleton]; exact T_pos ..
  · intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact ⟨P.range .., t.moves 1 hd s le_rfl⟩
  · rw [div_mul_eq_mul_div, mul_comm d.h]
    change _ ≤ d.ℓ * d.h / _
    rw [t.blanket_area]
    refine (le_div_iff₀ (by exact_mod_cast F.d_pos)).mpr ?_
    exact (mul_right_comm ..).le
  filter_upwards [eventually_ge_atTop 2] with X hx
  refine ⟨Grid.Cogrid.of_pair ((P.next p X).spike l k) f ?_, ?_, ?_⟩
  · rintro (_ | ⟨z,hz⟩)
    · exact Or.inl rfl
    exact Or.inr (Finset.mem_singleton.mp hz)
  · intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact (t.blanket_unpaid hx k s s).trans_le t.t.le
  · rw [one_mul]
    rintro y ⟨hy,hy'⟩ z ⟨s', _, rfl⟩
    exact ⟨P.range .., t.blanket_paid X k s
      (Tiny.engulf hy hy'.le (t.blanket_age (X+y))) s'⟩

public theorem cruise : Cruise H h p W.w 1 (1 / N n) (P.tray p) (P.next p) where
  ok := t.root
  cheap l _ := cheap_some t.motor ((t.root.shape ..).range) ⟨_, t.cost _ _ (sites_marked l) _⟩
  new := .of_forall t.moved
  budget := .of_forall fun _ l k => t.file _ _ (sites_marked l) k
  reserve := t.reserve
  spike l k := by
    let d := window p w (base g n (l 0)) k
    have hp : Search.Pitch _ _ _ _ _ := t.plot.postcard t.motor t.budget 1 (show d.Good w from t.marker _)
      ((b).sites l) (slope_ok t.meter_pos)
    have he : W.w * p.y0 / 1 = d.h / F.d := by
      rw [div_one, eq_div_iff (by exact_mod_cast F.d_pos.ne')]
      exact mul_right_comm ..
    rw [he]
    refine ⟨_,hp, .of_forall (fun X j y hy f hf => ?_)⟩
    obtain ⟨s, hs, rfl⟩ := hf
    obtain ⟨l',rfl⟩ := exists_sites l (hs rfl (sites_marked l))
    rw [one_mul, Set.mem_Ico, scanRight, scanLeft, ← mul_add] at hy
    exact ⟨l',j,t.near _ _ _ _ hy.1 hy.2.le⟩

end Season
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Plot
