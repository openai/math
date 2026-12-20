module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral.Clamp
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestPD
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Transparency

Apply interval transparency to tight slices of charts.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open Energy OAI.NumberTheory.HeckeWeil.AR Sheet Set

variable {C : Sheet} [C.Length] {S : Shell C}
variable {A B F : S.F} {r t : ℝ}

section
variable {c : Chart S ℝ} (law : c.Law)
include law

private theorem unlat {k l u x : (S.η A).Lat}
    (h : Best ((c.lat A).restrict (· ∈ Icc l u)) k r t x) :
    Best ((c.D A).restrict (· ∈ Icc (l : C.Cut) u)) k r t x where
  reg := h.reg
  max {w} hw := h.max (w := ⟨w, law.le hw.1⟩) hw
  greatest {w} hw he := h.greatest (w := ⟨w, law.le hw.1⟩) hw he

variable {s : C.Slice} (hs : c.Sliced A s F)
include hs

private theorem prize_pull (K : C.Cut) (r t : ℝ) {x} (hx : c.Reg F x) :
    prize (c.D A) (s.pull K) r t (s.pull x) = prize (c.D F) K r t x +
      ((c.D A).score t s.lo + r * len s.lo) := by
  have le : x ≤ s.obj.full := hs.obj.symm ▸ law.le hx
  unfold prize Deg.score
  have hd := hs.deg_pull law hx
  unfold Chart.deg at hd
  rw [hd, ← hs.valid.pull_inf,
    hs.valid.len_pull le, hs.valid.len_pull (inf_le_right.trans le)]
  ring


private theorem push {K x}
    (h : Best ((c.D A).restrict (· ∈ Icc s.lo s.hi)) (s.pull K) r t x) :
    Best (c.D F) K r t (s.push x) := by
  have hx := hs.push law h.reg.1
  have ex := hs.valid.pull_push h.reg.2.1 h.reg.2.2
  have hp := prize_pull law hs K r t hx
  rw [ex] at hp
  have reg {w} (hw : c.Reg F w) :
      ((c.D A).restrict (· ∈ Icc s.lo s.hi)).Reg (s.pull w) :=
    ⟨hs.pull law hw, s.lo_le_pull w, s.pull_le_hi w⟩
  refine ⟨hx, ?_, ?_⟩
  · intro w hw
    have e := h.max (reg hw)
    change prize (c.D A) _ _ _ _ ≤ prize (c.D A) _ _ _ _ at e
    rwa [hp, prize_pull law hs K r t hw, add_le_add_iff_right] at e
  · intro w hw ge
    have le := hs.obj.symm ▸ law.le hw
    rw [← hs.valid.pull_le_pull_iff le, ex]
    apply h.greatest (reg hw)
    change prize (c.D A) _ _ _ _ ≤ prize (c.D A) _ _ _ _
    rwa [hp, prize_pull law hs K r t hw, add_le_add_iff_right]

end

variable [C.Ab] [C.Complete] {b : Blocks} {v : Dims b}
variable {c : Chart S (Form v)} {q : S.Shapes} {X X' Y : Form v}

private theorem common
    (h : Setup c q)
    (hx : 0 ≤ X) (hx' : 0 ≤ X') (hy : 0 ≤ Y)
    (pd : (X + Y).PD) (pd' : (X' + Y).PD)
    (agree : ∀ D : Form v, D ≤ 0 → Y.dot D = 0 → X.dot D = X'.dot D)
    {f g : C.Arr} (ha : Neutral c A)
    (hf : (c.test 1).Tight B A f) (m : f.Mono)
    (hg : (c.test 1).Tight B F g) (e : g.Epi)
    (bz : (c.test Y).d B = 0) (fz : (c.test Y).d F = 0)
    {K} (hk : c.Reg F K) (kz : (c.test Y).deg F K = 0)
    (hr : 0 ≤ r) (t : ℝ) :
    ∃ U, Best ((c.test X).D F) K r t U ∧ Best ((c.test X').D F) K r t U ∧
      (c.test Y).deg F U = 0 := by
  let s : C.Slice := ⟨S.η A, S.η B, S.η F, f,g⟩
  have sl Z : (c.test Z).Sliced A s F :=
    ⟨⟨hf.on, hg.on, m, e⟩, B, h.law.tight_of_pd Form.pd_one hf Z,
      h.law.tight_of_pd Form.pd_one hg Z⟩
  have law := h.law.test hy
  have rl := (sl Y).lo law
  have ru := (sl Y).hi law
  have rk := (sl Y).pull law hk
  have zu : (c.test Y).deg A s.hi = 0 :=
    ((h.law.tight_of_pd Form.pd_one hf Y).deg_im_mono law m).trans bz
  have zl : (c.test Y).deg A s.lo = 0 :=
    (sub_eq_zero.mp (((sl Y).d_eq law).symm.trans fz)).symm.trans zu
  have zk := (sl Y).deg_pull law hk
  rw [zl, kz, add_zero] at zk
  obtain ⟨x,hx₁,hx₂,hz⟩ := Clamp.common
    (lo := ⟨s.lo, law.le rl⟩) (hi := ⟨s.hi, law.le ru⟩)
    (K := ⟨s.pull K, law.le rk⟩)
    ha.ei (fun _ => ha.nonpos) ha.total hx hy pd
    s.lo_le_hi rl ru rk zl zu zk hr hx' pd' agree t
  have ux := unlat (h.law.test hx) hx₁
  have ux' := unlat (h.law.test hx') hx₂
  refine ⟨s.push x, push (h.law.test hx) (sl X) ux, push (h.law.test hx') (sl X') ux', ?_⟩
  rw [(sl Y).deg_push law ux.reg.1 ux.reg.2.1 ux.reg.2.2, zl, sub_zero]
  exact hz

public theorem transparency : TransparencyTheorem where
  common h _ _ _ hx hx' hy pd pd' agree _ _ _ _ _ ha hf m hg e bz fz _ hk kz _ hr t :=
    common h hx hx' hy pd pd' agree ha hf m hg e bz fz hk kz hr t

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
