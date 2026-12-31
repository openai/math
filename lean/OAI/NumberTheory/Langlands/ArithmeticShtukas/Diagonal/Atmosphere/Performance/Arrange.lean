module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.MDS
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Clear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Common
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Assemble an orchestra from performances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)
  (σ : SpoolData K) (ch : P.Charted)

private def orchestra (π : Performance P w) (σ : SpoolData K) (ch : P.Charted) :
    Orchestra σ G H where
  D := P.D
  ob := P.ob
  active := P.A
  stored := P.stored
  cost := π.cost
  ink := P.ink.map
  ho := P.ho.map
  col p :=
    let c := (ch.column p).some
    c.b ≫ₐ c.e

variable [G.Sound] [H.Sound] {σ} (size : ∀ X, σ.mass X = G.rank X)

include size

private theorem laws (hw : w.Clear t) : (π.orchestra σ ch).Laws t where
  proper := {
    moved m := π.cost_move hw m
    handle r hr := by
      obtain ⟨X,h,f,hf⟩ := P.exists_handle r hr
      exact ⟨X, (size X).trans h, f, hf⟩
  }
  inj := P.inj
  map := P.ink.map_map
  seq := P.ink.map_seq
  add := P.ink.map_add
  wr := P.wr
  move := P.move
  integral f := ⟨_, P.spec f⟩
  horizontal := P.horiz
  wide := P.fill
  period ha hab he := by
    obtain ⟨f,h,_⟩ := π.calibrated_pair π ch hw.calibrated ha hab he
    exact ⟨f,h⟩

section

variable {B' : Cloud} {F' : TFun K B'.N} {w' : Weather G H B' F'}
  (π' : Performance P w') (cal : w.Vouched w')

private def voice : (π.orchestra σ ch).motif.Voice B' F' where
  play := π'.play
  mass X := (π'.mass X).trans (size X).symm
  cost f d := (π.common π' ch cal f d).symm
  map := π'.map
  seq := π'.seq
  add := π'.add
  wr := π'.wr

private theorem sings :
    (π.orchestra σ ch).Sings w' (π.voice ch size π' cal) where
  graph := π'.graph
  col p d := by
    let c := (ch.column p).some
    change (π'.eval d (c.b ≫ₐ c.e)).range = _
    rw [eval_seq, (split_epic (π'.eval_split d c.split)).range_seq, π'.column c]

end

private theorem strong (hw : w.Clear t) (mds : π.MDS) :
    (π.voice ch size π hw.calibrated).Strong where
  split {X Y} f := by
    change P.arr X Y at f
    obtain ⟨r⟩ := ch.row (P.ink.map f).ker
    refine ⟨_, r.d, r.c, ?_, ?_, ?_⟩
    · have hr : G.rank r.U = (len G.C).rk (P.ink.map f) := by
        apply add_left_cancel (a := (len G.C).sb (P.ink.map f).ker)
        rw [r.len_ker, Length.ker_add_rk, G.len_eq]
      rw [size, size, hr, ← G.len_eq]
      exact (len G.C).rk_le_tgt _
    · change π.play r.c ≫ₐ π.play r.d = _
      rw [← seq, r.split, aid_play]
    · change π.play r.d ≫ₐ π.play r.c ≫ₐ π.play f = π.play f
      rw [← seq, ← seq, r.project f le_rfl]
  period {X Y} f d hd ε he := by
    change P.arr X Y at f
    obtain ⟨p,q,h,i,j,k⟩ := π.period hw ch f d hd ε he
    rw [size]
    refine ⟨p, π.play q, h, i, j, ?_⟩
    change π.play f ≫ₐ π.play p = π.play q ≫ₐ π.play f
    rw [← seq, ← seq, k]
  sub := mds.sub
  quot := mds.quot

include ch in
theorem arrange (hw : w.Clear t) (mds : π.MDS)
    (many : ∀ {B' : Cloud} {F' : TFun K B'.N} {w' : Weather G H B' F'},
      w'.Laws t → Nonempty (Performance P w')) :
    ∃ O : Orchestra σ G H, O.Arranged t w := by
  refine ⟨_, π.laws ch size hw, ⟨_, π.sings ch size π hw.calibrated,
    π.strong ch size hw mds⟩, ?_⟩
  intro B' F' w' h cal
  obtain ⟨π'⟩ := many h
  exact ⟨_, π.sings ch size π' cal⟩

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
