module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Tune
import OAI.NumberTheory.Langlands.BlochKato.SW.Combo
import OAI.NumberTheory.Langlands.BlochKato.SW.Gain

/-!
# Subsidy move

Use a single vertex for pay (second vertex of a trivial fork).
A triangle estimate pays the voice costs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open Post
open scoped RealInnerProductSpace

namespace Subsidy

private lemma costs {n : ℕ} {m : Type} [Fintype m] {s b : ℝ}
    (ps : 0 < s) (pb : 0 < b)
    {F : Box n} (spin : Spin F)
    {U C V : Vox n m} (eq : U-C = F*V) :
    spend s (-(2*b)) U + spend s b C + spend s (-(2*b)) V ≤ 0 := by
  have h : ‖C‖^2 ≤ 2 * (‖U‖^2 + ‖V‖^2) := by
    rw [show C = U + -(F*V) by rw [← eq]; abel]
    simpa only [norm_neg,spin.echo] using twice_sq U (-(F*V))
  unfold spend
  rw [← add_div,← add_div]
  exact div_nonpos_of_nonpos_of_nonneg (by linear_combination b*h) ps.le

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p} [NeZero n] {j : ℤ} {D : ℝ} {req : Demand}

lemma backed {u c v : Badge H} {X Y}
    (h : Tick H) (l : L.Nice) (pd : 0 < D) (fee : 0 ≤ req.charge)
    (x : Rail p w u true j X)
    (y : Pole p w c true)
    (z : Rail p w v true (j + -1) Y)
    {s M b} (ok : SubsidyAt req D X Y u.temp c.temp v.temp s M b) :
    L.Backed w (D *
      (req.a * tr (u.d L w) + req.b * tr (c.d L w) + req.c * tr (v.d L w) +
        -(block n * req.charge))) := by
  obtain ⟨ps,ux,vy,pm,pb,us,cs,vs,du,dc,dv⟩ := ok
  let f : Fork := ⟨true,s/2,s,M,M,half_pos ps,half_lt_self ps,pm,pm⟩
  have tune_low (t : Temp) (a : 2*b ≤ s*t.W*(t.τ - M)) :
      CanTune (-(2*b)) (s*t.W*(M - t.τ)) :=
    Or.inr ⟨by linarith,by linear_combination a⟩
  obtain ⟨_,pu⟩ := (x.up f true rfl ux.le).play h.sound l du (tune_low _ us)
  obtain ⟨_,pc⟩ := (y.up f true rfl).play h.sound l dc (.inl ⟨pb,cs⟩)
  obtain ⟨_,pv⟩ := (z.up f true rfl vy.le).play h.sound l dv (tune_low _ vs)
  have zero : f.δ = 0 := by simp [f,Fork.δ]
  refine backed_three pu pc pv ?_ (r:=0)
    ⟨rfl,rfl,x.tandem y rfl ux,by rw [zero,zero_mul]⟩
    0 0 ⟨rfl,x.beam_ne y,rfl,by simp [IsHermitian],Or.inl rfl⟩ 0 ?_ ?_
  · simp [x.ne h.sound y,x.separate h.sound z (by omega),(z.ne h.sound y).symm]
  · have := block_pos n
    linear_combination (D * block n) * fee
  · intro m _ A U C V _ pu pc pv _
    rw [tapped_zero,bounce,zero_mul,add_zero,add_zero]
    exact costs ps pb (W.spin p w h.movie)
      (h.shift x z y (by omega) (Commute.one_right _) (A:=A true) pu pv pc)

end Subsidy

namespace Manifest.Valid

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]
  {p : B.C.split} {c : Clip R A} [NeZero n] {D : ℝ}
variable (v : M.Valid) (l : L.Nice)
include v l

lemma lyric_subsidy (hp : p ∈ g.primes) (pd : 0 < D) (h : Window c)
    (ne : c.region.Nonempty) (ok : c.Good g p D)
    {u a b} (e : c.move = .subsidy u a b) : M.Lyric L p c D := by
  have s := ok.sites
  have f := ok.fund ne
  rw [e] at s f
  obtain ⟨z,x,y,t,f⟩ := f
  have sc := v.layout.scale
  have q := sc.X_pos
  refine (((v.applies_seek l p h u 0 c.ask.a).add
    (v.applies_plant l h hp a c.ask.b) h q).add
    (v.applies_seek l p h b (-1) c.ask.c) h q).add (M.applies_flat L p sc h) h q
      |>.lyric (Bill.subsidy g e x y) ?_
  intro j w live
  obtain ⟨U,x',u',su,_⟩ := v.book l live x 0 (fun z => z)
    (by simp [e,Move.side]) (fun _ h => (s _ h).1)
  obtain ⟨V,y',b',sv,_⟩ := v.book l live y (-1) (· + g.q p)
    (by simp [e,Move.side,Side.pitch,add_comm])
    (fun _ h => (s _ h).2)
  obtain ⟨C,r',temp,sa,_⟩ := v.book_axis l hp w a (v.layout.axis_side z a)
  obtain ⟨_,_,_,m⟩ := f _ _ _ u' b'
  rw [← temp] at m
  rw [add_zero] at x'
  rw [su,sv,sa]
  exact Subsidy.backed ⟨v.hall,v.movie,d.weight_eq.mp z⟩ l pd t x' r' y' m

end Manifest.Valid

end OAI.NumberTheory.Langlands.BlochKato.SW
