module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Tune
public import OAI.NumberTheory.Langlands.BlochKato.SW.Hop
import OAI.NumberTheory.Langlands.BlochKato.SW.Combo
import OAI.NumberTheory.Langlands.BlochKato.SW.Gain

/-!
# Plus move

Square or triangle payment; relay discrepancy matches the opposite
axis audio through the positive-weight hop.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open Post
open scoped RealInnerProductSpace
namespace Plus

section
variable {n : ℕ} {m : Type} [Fintype m]
  {a c h g r q : ℝ}

private lemma forked (pg : 0 ≤ g) (xa : a ≤ g) (xr : 2*g ≤ r)
    (xc : (c ≤ g ∧ q = g) ∨ (c ≤ -(2*g) ∧ q = 0))
    (x y : Vox n m) :
    a * ‖x‖^2 + c * ‖y‖^2 ≤ r * ‖x-y‖^2 + 2*q*⟪x,y⟫ := by
  rcases xc with ⟨t,eq⟩ | ⟨t,rfl⟩
  · have := norm_sub_sq_real x y
    rw [eq]
    have z : g ≤ r := by linarith
    linear_combination ‖x‖^2 * xa + ‖y‖^2*t + ‖x-y‖^2*z - g*this
  · have e : ‖x‖^2 ≤ 2 * (‖x-y‖^2 + ‖y‖^2) := by simpa using twice_sq (x-y) y
    linear_combination ‖x‖^2 * xa + ‖y‖^2*t + ‖x-y‖^2*xr + g*e

private lemma probe (q u v k z : ℝ) (d : Box n) (x y : Vox n m) :
    tapPrice z (q • 1) 0 u v k d x y =
      (2*q*⟪x,y⟫ - q^2 / (u*v) * block n) / z := by
  unfold tapPrice probeFee
  rw [block_eq_card,smul_mul,Matrix.one_mul, real_inner_smul_right,
    norm_smul,mul_pow,identity_pow,Real.norm_eq_abs,sq_abs]
  simp only [Matrix.zero_mul,tr_zero,norm_zero,inner_zero_right]
  ring

private lemma costs [NeZero n] {f : Fork} {D e t u v : ℝ}
    (pg : 0 ≤ g) (xa : a ≤ g) (xr : 2*g ≤ r)
    (xc : (c ≤ g ∧ q = g) ∨ (c ≤ -(2*g) ∧ q = 0))
    (xh : e*r ≤ -h)
    (fee : q^2 / (u*v) ≤ D * t * f.y)
    {x y z δ : Vox n m} (hear : ‖δ‖^2 = e * ‖z‖^2) (k d) :
    spend f.y a x + spend f.y c y + spend f.s h z + D * -(block n * t) ≤
      bounce f r (x-y) δ + tapPrice f.y (q • 1) 0 u v k d x y := by
  have b := block_pos n
  have first : h * ‖z‖^2 ≤ -r * ‖δ‖^2 := by
    rw [hear]
    linear_combination ‖z‖^2 * xh
  have second :
      a * ‖x‖^2 + c * ‖y‖^2 + D * -(block n * t) * f.y ≤
        r * ‖x-y‖^2 + (2*q*⟪x,y⟫ - q^2 / (u*v) * block n) := by
    linear_combination forked pg xa xr xc x y + block n * fee
  have v := div_le_div_of_nonneg_right first f.spos.le
  have w := div_le_div_of_nonneg_right second f.ypos.le
  rw [add_div,mul_div_cancel_right₀ _ f.ypos.ne'] at w
  rw [probe]
  unfold spend bounce
  linear_combination v + w

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p} [NeZero n] {j : ℤ} {D : ℝ} {req : Demand}

private lemma choose_q {c g t y u v : ℝ} (pd : 0 < D) (py : 0 < y)
    (pu : 0 < u) (pv : 0 < v)
    (s : (c ≤ g ∧ g^2 ≤ D*t*y*u*v) ∨ (c ≤ -(2*g) ∧ 0 ≤ t)) :
    ∃ q, ((c ≤ g ∧ q = g) ∨ (c ≤ -(2*g) ∧ q = 0)) ∧
      q^2 / (u*v) ≤ D*t*y := by
  rcases s with ⟨z,cost⟩|⟨z,p⟩
  · refine ⟨g,.inl ⟨z,rfl⟩,(div_le_iff₀ (mul_pos pu pv)).mpr ?_⟩
    rwa [← mul_assoc]
  · exact ⟨0,.inr ⟨z,rfl⟩,by rw [zero_pow (by decide),zero_div]; positivity⟩

lemma backed {a c b : Badge H} {i X}
    (h : Hop H) (l : L.Nice) (pd : 0 < D)
    (x : Rail p w a i j X) (y : Pole p w c i) (z : Pole p w b (!i))
    {s t M N g} (ok : PlusAt req D a.drop X a.temp c.temp b.temp s t M N g) :
    L.Backed w (D *
      (req.a * tr (a.d L w) + req.b * tr (c.d L w) + req.c * tr (b.d L w) +
        -(block n * req.charge))) := by
  obtain ⟨ps,pt,room,pn,pm,da,dc,db,pg,xa,xr,xh,xc⟩ := ok
  let f : Fork := ⟨i,s,t,M,N,ps,pt,pm,pn⟩
  obtain ⟨q,uc,fee⟩ := choose_q pd f.ypos (a.weight_pos h.sound) (c.weight_pos h.sound) xc
  have pa := (x.up f true rfl room.le).full h.sound l da
  have pc := (y.up f true rfl).full h.sound l dc
  have bf : b.factor f (f.z false) = 1 := by rw [z.factor (f.z_pos _)]; simp [f]
  have pb : Pays (p:=p) L w f ⟨b,1,false,b.weight⟩
      (D * (req.c * tr (b.d L w))) (b.weight * (s*M-b.τ)) :=
    pays_one p l z.present (level_full (b.weight_pos h.sound))
      (by rw [gap,bf,one_mul]; rfl) (by rw [bf,mul_one]; exact db)
  let r := s * relay a.temp c.temp * (M-N) / (1-s/t)
  have e : f.δ * fuse a.weight c.weight = r := by
    change s * (M-N) / (1-s/t) * relay a.temp c.temp = _
    unfold r
    ring
  refine backed_three pa pc pb ?_ ⟨rfl,rfl,x.tandem y rfl room,e⟩
    (q • 1) 0 ⟨rfl,x.beam_ne y,rfl,by simp [IsHermitian],.inl rfl⟩
    (D * -(block n * req.charge)) (le_of_eq (by ring)) ?_
  · have sep := y.present.ne h.sound z.present
      (by rw [y.beam,z.beam]; cases i <;> simp [axisBeam])
    simp [x.ne h.sound y,x.ne h.sound z,sep]
  · intro m _ A U V Z δ _ _ sz sd
    exact costs (f:=f) (x:=U) (y:=V) pg xa xr uc xh fee
      (h.hear x y z (A:=A false) sz sd)
      (c.factor f t) (c.d L w)

end Plus

namespace Manifest.Valid

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]
  {p : B.C.split} {c : Clip R A} [NeZero n] {D : ℝ}
variable (v : M.Valid) (l : L.Nice)
include v l

lemma lyric_plus (hp : p ∈ g.primes) (pd : 0 < D) (h : Window c)
    (ne : c.region.Nonempty) (ok : c.Good g p D)
    {i m a u b} (e : c.move = .plus i m a u b) : M.Lyric L p c D := by
  have s := ok.sites
  have f := ok.fund ne
  rw [e] at s f
  obtain ⟨z,t,x,y,f⟩ := f
  have sc := v.layout.scale
  have q := sc.X_pos
  refine (((v.applies_seek l p h a 0 c.ask.a).add
    (v.applies_plant l h hp u c.ask.b) h q).add
    (v.applies_plant l h hp b c.ask.c) h q).add (M.applies_flat L p sc h) h q
      |>.lyric (Bill.plus g e t) ?_
  intro j w live
  obtain ⟨U,r,u',su,_⟩ := v.book l live t 0 (fun z => z)
    (by simp [e,Move.side]) (m:=m) s
  obtain ⟨C,x',tc,sc',_⟩ := v.book_axis l hp w u x
  obtain ⟨V,y',tv,sv,_⟩ := v.book_axis l hp w b y
  obtain ⟨_,_,_,_,_,k⟩ := f _ _ u'
  have pitch : (if U.seat.low then -U.y else U.y) = baseX g p c w j * g.s.X := by
    rw [r.low]
    exact Real.exp_injective r.pitch
  have drop : U.drop = Real.exp (-(d.input.w * (baseX g p c w j * g.s.X))) := by
    rw [Badge.drop,pitch]
    simp [Knobs.input]
  rw [← tc,← tv,← drop] at k
  rw [bit_swap] at y'
  rw [su,sc',sv]
  exact Plus.backed ⟨v.hall,v.movie,d.weight_pos.mp z⟩ l pd r x' y' k

end Manifest.Valid

end OAI.NumberTheory.Langlands.BlochKato.SW
