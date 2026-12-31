module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Relay
import OAI.NumberTheory.Langlands.BlochKato.SR.Relay.RelayPulse
import OAI.NumberTheory.Langlands.BlochKato.SR.MintPay
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower
import OAI.Analysis.Langlands.Age.Score.Kernel

/-!
# From relay to exchange

Apply mint budget. Fees are at true station points in each mint;
these still lift deck station points, so beams still detect bounds
on the resulting payments.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Relay

open Analysis.Langlands

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Spectrum ι} {D : Deck} {L : Layer R D}
variable {A : Relay R D} {w : D.X → R.M.Space}
variable (W : A.Walk w) (H : A.Light L)

section

variable (j k : Station D) (vert : Bool)

private def fee (F g : Age R.G) (m : A.Edit) (X : A.Sample → ℝ) (r : A.Sample) :=
  (A.up j r.1).fee (A.up k r.1) vert F g (A.stage m r.1) (fun ω => X ⟨r.1,ω⟩) r.2

private theorem read_fee {s : Slot L} {t : Ticket s} {c : ℝ} {m X}
    (ht : Witness W H (c • s.f) t m X) (F : Age R.G) (i : s.Place) :
    (H.b i).m.Read (fee j k vert F (c • s.f) m X) (t.fee j k vert F c i) := by
  let b := H.b i
  have hp := b.here (W.p j)
  have hq := b.here (W.q j)
  have hz := b.here (W.z j)
  have hz' := b.here (W.z k)
  have dp := b.normal.read_of_tendsto (hp.half hz)
  have dq := b.normal.read_of_tendsto (hq.half hz)
  have s' := ht.stamp i
  have e := s'.gamma hz
  have u := (b.loc Age.continuous_u).const_mul j.b
  have test :
      b.m.Read (fun r => (A.up j r.1).test vert (c • s.f) (A.stage m r.1) r.2)
        (t.test j vert i) := by
    have r := (((s'.gamma hp).sub e).sub dp).const_mul j.a
    cases vert
    · exact r.add (u.scale (((s'.gamma hq).sub e).sub dq))
    · exact r.add (u.scale (((s'.eta_sq (ht.inks i) hq).div_const 2).sub dq))
  have bar := ((b.normal.pin j.a).add u).const_mul (j.a * Age.H F + j.b * Age.V F)
  have term := test.add (bar.scale ((s'.eta_sq (ht.inks i) hz).div_const 2))
  have plus := ((b.loc (R.M.continuous_r (F - c • s.f))).const_mul 2).scale (s'.gamma hz')
  have minus := (b.loc (R.M.continuous_r F)).scale e
  exact term.add ((((ht.read i).add plus).sub minus).const_mul (j.a * j.b))

private theorem overhead {s : Slot L} {t : Ticket s} {c : ℝ} {m X}
    (hc : 0 < c) (ht : Witness W H (c • s.f) t m X) {F : Age R.G} {B C : ℝ}
    (h : ∀ i, t.fee j k vert F c i ≤ B + C * Age.u i.z) :
    let g := c • s.f
    Lower A.U (fun d => B * Age.H g + C * Age.V g - A.collect g (fee j k vert F g m X) d) 0 := by
  intro g
  have p : Lower A.U (A.collect g (fun r =>
      B + C * Age.u (A.label r) - fee j k vert F g m X r)) 0 := by
    refine H.detect s hc fun i => ⟨_, ?_, sub_nonneg.mpr (h i)⟩
    exact (((H.b i).normal.read B).add (((H.b i).loc Age.continuous_u).read.const_mul C)).sub
      (read_fee W H j k vert ht F i)
  refine p.congr (.of_forall fun d => ?_)
  dsimp only
  rw [← (A.law d).toKeeps.pay_affine]
  unfold collect label
  gather_meter

private theorem budget
    {J : Type} [Fintype J] [Nonempty J] (s : J → Slot L) {c : ℝ}
    (t : ∀ i, Ticket (s i)) (F : Age R.G) (B C : ℝ)
    (hc : 0 < c) (hF : F = ∑ i, c • (s i).f)
    (hd : ∀ i j, i ≠ j → ∀ z, (s i).f z = 0 ∨ (s j).f z = 0)
    (ht : ∀ i, valid W H c (t i))
    (h : ∀ i p, (t i).fee j k vert F c p ≤ B + C * Age.u p.z) :
    j.a * j.b * ((∑ i, (t i).prize) - R.fare w F j.z) ≤
      j.a * j.b * (j.S + (Fintype.card J - 1) * k.S) +
      (if vert then j.vgap else 0) +
      B * Age.H F + C * Age.V F := by
  let g := fun i => c • (s i).f
  have hg (i) : Paper R.M (g i) := paper _ hc
  have dg (i j) (hij : i ≠ j) (z) : g i z = 0 ∨ g j z = 0 := by
    rcases hd i j hij z with p|p
    · exact .inl (by simp [g, p])
    · exact .inr (by simp [g, p])
  choose m X ht using ht
  choose r hr hp using fun i => (ht i).claim

  have S := ((W.S j).add ((W.S k).const_mul ((Fintype.card J : ℝ)-1))).const_mul (j.a*j.b)
  have G :
      Tendsto (fun d => if vert then (A.up j d).vgap else 0) A.U
        (𝓝 (if vert then j.vgap else 0)) := by
    split
    · exact W.vgap j
    · exact tendsto_const_nhds
  have rhs := (((S.add G).add_const (B * Age.H F)).add_const (C * Age.V F))
  have net := ((Lower.sum (s:=Finset.univ) (fun i _ => hp i)).sub
    (W.fare_z F j)).const_mul (mul_pos j.ha j.hb).le
  have over := Lower.sum (s:=Finset.univ) fun i _ => overhead W H j k vert hc (ht i) (h i)
  rw [Finset.sum_const_zero] at over
  have lhs := net.add over
  rw [add_zero] at lhs
  refine lhs.le rhs ?_
  have he : ∀ᶠ d in A.U, ∀ i, (A.B d).Earn (g i) (A.stage (m i) d) (r i d) :=
    eventually_all.mpr hr
  filter_upwards [he] with d h'
  have hmg : ∑ i, W.shift (c • (s i).f) d = W.shift F d := by
    rw [hF, map_sum, Finset.sum_apply]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hmg,
    ← Finset.mul_sum, ← map_sum, ← hF]
  have b :
      j.a * j.b * ((∑ i, (r i d + A.collect (g i) (X i) d)) - (A.B d).fare F (A.up j d).z) ≤
      j.a * j.b * ((A.up j d).S + (Fintype.card J - 1) * (A.up k d).S) +
        (if vert then (A.up j d).vgap else 0) +
        ∑ i, A.collect (g i) (fee j k vert F (g i) (m i) (X i)) d :=
    (A.law d).budget (A.up j d) (A.up k d) vert R.valid.toSound hg dg h'
      (fun i ω => X i ⟨d,ω⟩) hF
  rw [Finset.sum_add_distrib] at b
  unfold g at b
  linear_combination b

end

include W H

/-- Exchange through a walking, illuminated relay. -/
theorem exchange : Nonempty (Exchange L w) := by
  exact ⟨{
    full := H.full
    valid := valid W H
    budget := budget W H
    solar := fun s => solar W H s
    splice := splice W H
    pulse := pulse W H
    pay := fun s => pay W H s
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.SR.Relay
