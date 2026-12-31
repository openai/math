module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Accent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Keys.Keyboard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tile

/-! Setup for the two pairing estimates. Low and high reference scores
are external to the active register. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} [Fintype ι] {k : Keys t ι}
  {E U : B.R.Bundle}

structure Trio (k : Keys t ι) (E U : B.R.Bundle) where
  b : ℝ
  z : ℝ
  pen : ℝ
  ppen : 0 ≤ pen
  jump : ℝ
  u : ι → Score (E.tensor U).Cut
  lo : ι → Score E.Cut
  hi : ι → Score E.Cut
  live : Alive U
  range : k.Range (E.tensor U) u b z
  low : k.Range E lo b z
  high : k.Range E hi b z
  floor i a : ambL E U ((lo i).ge a) ≤ (u i).ge (a+pen)
  roof i a : (u i).ge a ≤ ambL E U ((hi i).ge a)
  span i : hi i = (lo i).addConst jump
  mark : U.Cut
  alt : ι → U.Cut
  frac : ℝ
  fee : ℝ
  order : ι → ℝ

omit [Fintype ι] in
lemma Keys.Range.cyl {f : ι → Score E.Cut} {b z}
    (h : k.Range E f b z) (n : Alive U) :
    k.Range (E.tensor U) (fun i => (f i).cyl U.gen) b z where
  alive := ⟨h.alive.neutral.tensor n.neutral,
    (ext_rank E U).symm ▸ mul_pos h.alive.pos n.pos⟩
  free i a := by
    rw [Score.ge_cyl,Sb.cyl,← Sb.tensor_top]
    exact clear_rect (h.free i _) n.neutral.isRankSub_clear.top_mem
  ties r := by rw [h.ties r]
  pos := h.pos
  spread i := (h.spread i).mapScore _

@[implicit_reducible]
def external (t : Cable B L) (e : Alive E) (x : E.Cut) (r : ℝ) :
    (t.amp e).Accent where
  tape w := ambR (t.T w) E x
  slot I w := ambR (t.S I w) E x
  fraction := r

namespace Trio
variable (r : Trio k E U)

abbrev t' := t.amp r.range.alive
abbrev acc := t.external r.range.alive (ambR E U r.mark) r.frac
abbrev main := k.music r.range.alive r.u r.b
abbrev light := k.music r.range.alive (fun i => (r.lo i).cyl U.gen) r.b
abbrev heavy := k.music r.range.alive (fun i => (r.hi i).cyl U.gen) r.b

abbrev loud (I a) := slotNote r.main I a
abbrev dry (I a) := r.acc.dry r.main r.pen a I 0
abbrev lift (I a) := slotNote r.heavy I a

def bonus (i) (x : U.Cut) := r.u i + (Score.ind (ambR E U x)).scale r.pen

structure Fitting : Prop where
  accent : r.acc.Rules r.main
  portion i : Part U (r.alt i) r.frac
  share i a :
    rk ((r.u i).ge a ⊓ ambR E U (r.alt i)) = r.frac * rk ((r.u i).ge a)
  keeps (I i a) {p q} : p ≤ q →
    Holds (ambL (t.S I 0) (E.tensor U) p) (ambL _ _ q)
      (r.loud I a) (ambR _ _ (ambR E U (r.alt i))) r.frac
  price i : (r.bonus i r.mark).d1 (r.bonus i (r.alt i)) ≤ (E.tensor U).rank * r.fee

omit [Fintype ι] in
lemma louder (I a) : r.loud I a ≤ r.lift I a := by
  have s := r.range.pass (r.high.cyl r.live) _ (E.tensor U).integral_aid
    (fun i a => by rw [Mor.aid_push]; exact r.roof ..)
  have p := s.slot I a
  rw [tMap_aid,Mor.aid_push] at p
  exact p

lemma factor (I a) : ∃ x, r.lift I a = (sock (t.S I 0) E U).L x := by
  have h := r.high.widen (r.high.cyl r.live) (Socket.plain E U) r.live.neutral
    (fun _ _ => (Mor.aid_push _).symm)
  exact ⟨_,h.slot I a⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
