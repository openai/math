module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Task
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Bound
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Glow
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Read
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

namespace Bench.Valid

variable [EvalTheory] {T : Tower} {W : Coh} [W.Strict] [W.C.Linear KB] {J : Type}
    {v : W.Place} {ω : v.Ev} {d : ℝ} {Y : Tests T W.C} {c : Widths}
variable {F : Bench T W.C J} (h : F.Valid d ω)
    {k N : ℕ} (hc : Above 1 c)
    (hy : c F.x.y = N) (hw : c F.x.w = k) (u : Fin N ↪ J)
include h

section
include hc hy

lemma selective (m) : Selective (h.wire.src.obj c) (fun i => h.wire.f m (u i) c) := by
  let z := h.a.wire * h.b.wire * h.c.wire
  have sel := h.left.selective hc m.bleft hy u
  exact (sel.tensor (fun i => (((h.right.wire Tile.bright).hom m (u i)).on hc).src)).tensor
    (fun i => ((z.hom m (u i)).on hc).src)

include hw
variable [EvalFlatTheory] [Infinite J]

lemma component (hd : 0 < d) (m j) :
    ω.len.arr (h.wire.f m j c) = (F.glow ω m c / k) / N := by
  change ω.len.arr ((F.L.signal j m.left c * F.R.signal j m.right c) *
    (F.A.read j c * F.B.read j c * F.C'.read j c)) = _
  have st := h.right.signal_tgt hc m.bright j
  have atgt := h.left.act_tgt hc m.bleft
  have both := flat_tgt_mul (h.left.signal_tgt hc m.bleft j) st
  have withA := flat_tgt_mul both (h.a.read_tgt hc j)
  rw [← mul_assoc, ← mul_assoc _ (F.A.read j c),
    h.c.rank hc hd j (flat_tgt_mul withA (h.b.read_tgt hc j)),
    h.b.rank hc hd j withA, h.a.rank hc hd j both,
    h.left.rank hc m.bleft hy j st,
    rank_swap _ _ _ atgt.killed.isLocal,
    h.right.rank hc m.bright hw j atgt,
    ← rank_swap _ _ _ atgt.killed.isLocal]
  rfl

lemma rank [T.Laws] [Pen.Laws] [W.C.Compatible KB]
    (hd : 0 < d) (m) :
    ω.len.arr (h.wire.joint u m c) = F.glow ω m c / k := by
  have hn : (N : ℝ) ≠ 0 := by
    exact_mod_cast (hy ▸ ((hc.mono zero_le_one) F.x.y).ne' : (N : ℚ) ≠ 0)
  rw [Wire.joint, (h.selective hc hy u m).rank _
    (fun i => (h.wire.hom m (u i)).on hc)
    (ω.local_full ((h.sound hd.le).src.all hc).killed.isLocal)]
  simp [h.component hc hy hw hd]
  rw [mul_comm, div_mul_cancel₀ _ hn]

end

variable [EvalFlatTheory] [Infinite J] [T.Laws] [Pen.Laws] [W.C.Compatible KB]
    (e : Engine d ω Y) {s : Fin 4 → ℍ} {a p : ℤ}
include e

open Topology

lemma bounded {r b R t}
    (hr : 0 < r) (hR : 0 < R)
    (fits : ∀ z, (∀ j, dist (z j) (s j) < r) → Fits a p z R)
    (hb : 1 ≤ b) (base : Above b c)
    (Q : Quotes h.wire d ω Y F.x a p b c) (ht : 0 < t)
    (yn : step c F.x.y t F.x.y = N) (wn : step c F.x.y t F.x.w = k) :
    F.glow ω (coarse s r) (step c F.x.y t) / k ≤ ω.len.obj (h.wire.src.obj c) := by
  let sites : Fin N ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  obtain ⟨C,bound⟩ := Wire.bound e h.axes (h.sound e.pos.le) (fun g => h.mutes g)
    Q hb base hR fits ht sites
  have lim : Tendsto (fun ε : ℝ => C * ε^2) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).pow 2).const_mul C

  apply sub_nonpos.mp
  apply ge_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT hr] with ε hε
  obtain ⟨_,⟨m⟩⟩ := Mesh.refine s hr hε.1 hε.2
  have wide := (base.mono hb).step F.x.y ht.le
  have le := div_le_div_of_nonneg_right (h.glow_mesh wide m) (Nat.cast_nonneg (α := ℝ) k)
  refine (sub_le_sub le le_rfl).trans ?_
  simpa only [h.rank wide yn wn sites e.pos, ← Finset.sum_div] using bound hε.1 m

omit h e [EvalTheory] [EvalFlatTheory] [Pen.Laws] in
private lemma large (k : ℕ) (hk : 0 < (k : ℝ)) {g : ℝ} (hg : 0 < g) (z : ℝ) :
    ∃ N : ℕ, (k : ℚ) < N ∧ z < (N / (k : ℝ)) * g / k := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (k : ℝ) (z * k / g * k))
  rw [max_lt_iff] at hN
  exact ⟨N, by exact_mod_cast hN.1,
    (lt_div_iff₀ hk).mpr ((div_lt_iff₀ hg).mp ((lt_div_iff₀ hk).mpr hN.2))⟩

theorem test
    (links : F.Links d ω Y a p)
    (left : F.L.Visible ω F.x.y (s 0) (s 1))
    (right : F.R.Visible ω F.x.w (s 2) (s 3))
    (hs : s 0 ≠ 0) (hT : s 3 ≠ 0) :
    gap a p s = 0 := by
  by_contra hg
  obtain ⟨r,hr,R,hR,fits⟩ := neighborhood_fits hs hT hg
  obtain ⟨b,quotes,hb⟩ := ((h.quotes e links).and (eventually_ge_atTop 1)).exists
  obtain ⟨k,hk⟩ := exists_nat_gt b
  let c : Widths := fun _ => k
  have base : Above b c := fun _ => hk
  have hc := base.mono (zero_le_one.trans hb)
  have pk : (0 : ℚ) < k := hc F.x.y
  have pos := h.glow_pos e left right hr hc
  obtain ⟨N,hn,big⟩ := large k (by exact_mod_cast pk) pos (ω.len.obj (h.wire.src.obj c))
  let t : ℚ := N - c F.x.y
  have ht : 0 < t := sub_pos.mpr hn
  have yn : step c F.x.y t F.x.y = N := by simp [t]
  have wn : step c F.x.y t F.x.w = k := step_of_ne _ h.yw.symm _
  have le := h.bounded e hr hR fits hb base (quotes c base) ht yn wn
  rw [(h.scales e _).1.step hc (pk.trans hn)] at le
  simp only [c, Rat.cast_natCast] at le
  exact big.not_ge le

end Bench.Valid

public theorem benchTheory [EvalTheory] [EvalFlatTheory] [Pen.Laws] :
    BenchTheory where
  test := by
    intro T₀ _ W _ _ _ v ω d Y J _ F e h a p links s S t T left right hs hT
    exact h.test (s := ![s,S,t,T]) e links left right hs hT

end OAI.NumberTheory.BSD.RADCOM.Braid
