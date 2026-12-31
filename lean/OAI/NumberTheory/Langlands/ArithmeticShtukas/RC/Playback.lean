module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Scanner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Thread
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Ash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.PathCost
public import OAI.NumberTheory.Langlands.Law.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Fit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Cue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Ash.Spread
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.StripEdge
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Cokernel gains

Measures rank on the quotient after transport, and asymptotic rank through a scanner.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {C D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]
    {X Y Z A : C}

@[expose] def room (F : AF C D) (x : Mor X A) (y : Mor Y A) :=
  len D (co (F.map (bip.desc x y)))

@[expose] def bonus (F : AF C D) (x : Mor X A) (y : Mor Y A) (z : Mor Z A) :=
  room F x y - room F (bip.desc x y) z

section

variable {U V W B H K : D} {x : Mor U B} {y : Mor V B} {q : Mor B H}

theorem Present.room_eq (h : Present (bip.desc x y) q) :
    room (AF.id D) x y = len D H :=
  (len D).iso h.iso

theorem Present.bonus_eq (h : Present (bip.desc x y) q)
    {z : Mor W B} {r : Mor K H} {s : Mor W K} (hs : s.Epic)
    (e : z ≫ₐ q = s ≫ₐ r) :
    bonus (AF.id D) x y z = (len D).rk r := by
  rw [bonus,h.room_eq,(h.adjoin (present r) hs e).room_eq,len_co]
  exact sub_sub_cancel ..

end

namespace Loom.Edge

variable {L : Loom D E} {F : AF C D}
    {x : Mor X A} {y : Mor Y A} {z : Mor Z A}
    {U V W B : E} {u : Mor U B} {v : Mor V B} {w : Mor W B}
    {a : L.Tag (F A) B}
    {b : L.Tag (F X) U} {c : L.Tag (F Y) V} {d : L.Tag (F Z) W}

private theorem desc_pair (h : Edge b a (F.map x) u) (k : Edge c a (F.map y) v) :
    ∃ t, Edge t a (F.map (bip.desc x y)) (bip.desc u v) := by
  have e : F.map (bip.desc x y) =
      (F.bipIso _ _).hom ≫ₐ bip.desc (F.map x) (F.map y) := by
    simp [bip.desc,Mor.seq_add]
  rw [e, ← Mor.aid_seq (bip.desc u v)]
  exact ⟨_, (retag_inv _ (F.bipIso _ _).symm (.refl _)).seq (h.desc k)⟩

theorem room_eq (h : Edge b a (F.map x) u) (k : Edge c a (F.map y) v) :
    room F x y = room (AF.id E) u v := by
  obtain ⟨_,t⟩ := desc_pair h k
  rw [room,room,len_co,len_co,t.rk,a.len_eq]
  rfl


theorem bonus_eq (h : Edge b a (F.map x) u) (k : Edge c a (F.map y) v)
    (l : Edge d a (F.map z) w) :
    bonus F x y z = bonus (AF.id E) u v w := by
  obtain ⟨_,t⟩ := desc_pair h k
  rw [bonus,bonus,h.room_eq k,t.room_eq l]

end Loom.Edge

open ArithmeticIntersections Arith Filter Topology

namespace Scanner

variable {R : Arith} [R.NeutralTensor] (S : Scanner R)
    {U V W B : R.C} {H K : Ash R}
    {x : Mor U B} {y : Mor V B} {q : Mor B (ashInc R H)}

theorem room_limit (h : Present (bip.desc x y) q) :
    Tendsto (fun n => room (S.q n) x y) atTop (𝓝 (len _ H)) :=
  S.limit _ h.iso

theorem bonus_limit (h : Present (bip.desc x y) q)
    {z : Mor W B} {r : Mor K H} {s : Mor W (ashInc R K)} (hs : s.Epic)
    (e : z ≫ₐ q = s ≫ₐ (ashInc R).map r) :
    Tendsto (fun n => bonus (S.q n) x y z) atTop (𝓝 ((len _).rk r)) := by
  have c := (present r).map ash_exact.rightExact
  have t := (S.room_limit h).sub (S.room_limit (h.adjoin c hs e))
  rw [len_co,sub_sub_cancel] at t
  exact t

end Scanner
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

end
end

/-!
# Compiled probes
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

open Law Loom

variable {N I D : Ac.{0}} [Tensor N] [Tensor I]

structure Dial (i : TFun N I) (U V : N) (ι : Type) where
  Y : N
  p : ι → Path i U V Y Y

namespace Dial

variable {i : TFun N I} {U V : N} {ι : Type} {w : N → D} (d : Dial i U V ι)

@[expose] def fmt (P : Program i U V w) : Fmt D ι :=
  ⟨w d.Y,w d.Y,fun j => P.eval (d.p j)⟩

variable [Fintype ι]

@[expose] def row (P : Program i U V w) {X : D} (f : ι → Mor X (w d.Y)) :=
  ∑ j, f j ≫ₐ P.eval (d.p j)

variable {E C : Ac.{0}}

theorem pair (P : Program i U V w) (S : BiAF C D E) (p : Fmt C ι) :
    p.pair S (d.fmt P) =
      d.row (P.post (S.left p.tgt)) (fun j => (S.right (w d.Y)).map (p.arr j)) := by
  dsimp only [Fmt.pair,row,fmt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Program.post_eval]
  change _ = S.map _ _ ≫ₐ S.map _ _
  rw [← BiAF.map_seq,Mor.seq_aid,Mor.aid_seq]

variable {P : Program i U V w} {X : D} {d} {f : ι → Mor X (w d.Y)}

theorem row_map (F : AF D E) :
    F.map (d.row P f) = d.row (P.post F) (fun j => F.map (f j)) := by
  simp [row,Program.post_eval]

theorem comm {v : N → D} {Q : Program i U V v} {Z : D}
    {g : ι → Mor Z (v d.Y)} {s : Mor X Z}
    (t : ∀ X, Mor (w X) (v X))
    (act : ∀ {Y Y'} (a : Mor (i Y) (i Y')), P.act a ≫ₐ t Y' = t Y ≫ₐ Q.act a)
    (gate : P.gate ≫ₐ t V = t U ≫ₐ Q.gate)
    (e : ∀ j, f j ≫ₐ t d.Y = s ≫ₐ g j) :
    d.row P f ≫ₐ t d.Y = s ≫ₐ d.row Q g := by
  rw [row,row,Mor.sum_seq,Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Mor.seq_assoc,P.intertwine Q t act gate,← Mor.seq_assoc,e,Mor.seq_assoc]

theorem through {v : N → E} {Q : Program i U V v} {Z : E} (F : AF E D)
    {g : ι → Mor Z (v d.Y)} {s : Mor X (F Z)}
    (t : ∀ X, Mor (w X) (F (v X)))
    (act : ∀ {Y Y'} (a : Mor (i Y) (i Y')), P.act a ≫ₐ t Y' = t Y ≫ₐ F.map (Q.act a))
    (gate : P.gate ≫ₐ t V = t U ≫ₐ F.map Q.gate)
    (e : ∀ j, f j ≫ₐ t d.Y = s ≫ₐ F.map (g j)) :
    d.row P f ≫ₐ t d.Y = s ≫ₐ F.map (d.row Q g) := by
  rw [row_map]
  exact comm t act gate e

theorem edge [Abel E] [Measured E] [Abel C] [Measured C] {L : Loom E C}
    {v : N → C} {Q : Program i U V v} {Z : C} (F : AF D E)
    {g : ι → Mor Z (v d.Y)} {s : L.Tag (F X) Z}
    (t : ∀ X, L.Tag (F (w X)) (v X))
    (act : ∀ {Y Y'} (a : Mor (i Y) (i Y')),
      Edge (t Y) (t Y') (F.map (P.act a)) (Q.act a))
    (gate : Edge (t U) (t V) (F.map P.gate) Q.gate)
    (e : ∀ j, Edge s (t d.Y) (F.map (f j)) (g j)) :
    Edge s (t d.Y) (F.map (d.row P f)) (d.row Q g) := by
  rw [row_map]
  exact Edge.sum _ (fun j => (e j).seq (eval_edge t act gate (d.p j)))

variable (d)

@[expose] def cost := ∑ j, (d.p j).cost

theorem row_dist [Abel D] [Measured D] {Q : Program i U V w} {ε : ℝ}
    (h : Cheap P Q ε) :
    |(len D).rk (d.row P f) - (len D).rk (d.row Q f)| ≤ d.cost * ε :=
  (rk_diff ..).trans (h.row d.p f)

end Dial
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

end
end

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

open Filter Topology

namespace Cue

variable (q : Cue c i U V)

@[expose] def play {z : Ash R}
    (g : Mor (pad z (c.coh U)) (pad z (c.coh V))) (Y : R.C) :=
  q.run (Ash.addL Y z) (Ash.spread Y g)

end Cue

variable {ι : Type} [Fintype ι]

namespace Ash

@[expose] def line (z : Ash R) {X Y : R.C} (f : Mor X Y) : Mor (addL X z) (addL Y z) :=
  f ▷ₐ ashInc R z

@[expose] def verse (z : Ash R) (v : R.C) {X Y : R.C} (f : Mor X Y) :=
  (padBy v).map (line z f)

end Ash

@[expose] def Dial.play (d : Dial i U V ι) (q : Cue c i U V) {z : Ash R}
    (g : Mor (pad z (c.coh U)) (pad z (c.coh V))) (p : Fmt R.C ι) :=
  d.row (q.play g p.tgt) (fun j => Ash.verse z (c.coh d.Y) (p.arr j))

namespace Flame

variable [Abel M] [Measured M] {k : Kit c q.g} {ψ : AF k.p.J R.N}
    (f : Flame k ψ)

/-- The visible layer under a scanner; presents a rendition on ashes,
and at a fixed scanner time presents a simulated response. -/
@[expose] def top (Y : R.C) :
    Program i U V (fun X => f.comb.sheet Y ⊗ₒ c.coh X) where
  act a := f.comb.sheet Y ◁ₐ q.coh a
  gate := f.comb.strut Y

@[expose] def row (d : Dial i U V ι) (p : Fmt R.C ι) :=
  d.row (f.top p.tgt) (fun j => f.comb.sheet.map (p.arr j) ▷ₐ c.coh d.Y)

@[expose] def capacity (S : Scanner R) (n : ℕ) (Y : R.C) :=
  room (S.q n) (f.comb.base Y) (f.comb.flap Y)

@[expose] def reading (S : Scanner R) (n : ℕ) (d : Dial i U V ι) (p : Fmt R.C ι) :=
  bonus (S.q n) (f.comb.base p.tgt ▷ₐ c.coh d.Y) (f.comb.flap p.tgt ▷ₐ c.coh d.Y) (f.row d p)

namespace Fueled
variable [Abel N] [Measured N] {f} {δ : ℝ}
    (h : f.Fueled δ) (S : Scanner R)

abbrev lower (Y v : R.C) :
    Mor (f.comb.sheet Y ⊗ₒ v) (ashInc R (pad (Ash.addL Y h.ash) v)) :=
  f.comb.drop Y ▷ₐ v

private theorem act {v v' : R.C} (a : Mor v v') (Y : R.C) :
    f.comb.sheet Y ◁ₐ a ≫ₐ h.lower Y v' =
      h.lower Y v ≫ₐ (Y ⊗ₒ f.comb.Z) ◁ₐ a := by
  change _ ≫ₐ f.comb.drop Y ▷ₐ v' = f.comb.drop Y ▷ₐ v ≫ₐ _
  strings


private theorem letter {X Y : R.C} (a : Mor X Y) (v : R.C) :
    f.comb.sheet.map a ▷ₐ v ≫ₐ h.lower Y v =
      h.lower X v ≫ₐ (ashInc R).map (Ash.verse h.ash v a) := by
  have w := congrArg (tRight v).map (f.comb.drop_nat a)
  rw [AF.map_seq,AF.map_seq] at w
  exact w

theorem meets (d : Dial i U V ι) (p : Fmt R.C ι) :
    f.row d p ≫ₐ h.lower p.tgt (c.coh d.Y) =
      h.lower p.src (c.coh d.Y) ≫ₐ (ashInc R).map (d.play q h.gate p) :=
  Dial.through (ashInc R) (fun v => h.lower p.tgt (c.coh v))
    (fun a => h.act (q.coh a) p.tgt)
    (h.pass.strut_drop p.tgt)
    (fun j => h.letter (p.arr j) _)

theorem capacity_limit (Y : R.C) :
    Tendsto (fun n => f.capacity S n Y) atTop (𝓝 (len _ (Ash.addL Y h.ash))) :=
  S.room_limit (f.comb.sheet_present Y)

theorem reading_limit (d : Dial i U V ι) (p : Fmt R.C ι) :
    Tendsto (fun n => f.reading S n d p) atTop (𝓝 ((len _).rk (d.play q h.gate p))) :=
  S.bonus_limit (q := h.lower p.tgt (c.coh d.Y)) (s := h.lower p.src (c.coh d.Y))
    (f.comb.sheet_at ..) (f.comb.sheet_at ..).epic (h.meets d p)

end Fueled
end Flame
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
