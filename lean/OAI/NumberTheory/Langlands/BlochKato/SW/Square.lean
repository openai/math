module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Tune
import OAI.NumberTheory.Langlands.BlochKato.SW.Square.SquareCost
import OAI.NumberTheory.Langlands.BlochKato.SW.Combo

/-!
# Square move

Relay at the low band leg closer to zero; off-diagonal probe
between adjacent legs across pitch zero. First vertex at the
low band lane's own depth; the relay pair hotter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open Post
open scoped RealInnerProductSpace

namespace Square

private lemma relayTune {s t q r u v : ℝ}
    (ps : 0 < s) (pt : s < t) (pq : 0 < q)
    (cap : q * (1 - s/t) ≤ r * (v-u)) :
    CanTune (-(s*q)) (s*r*(u-v)/(1-s/t)) := by
  have n : 0 < 1 - s/t := sub_pos.mpr ((div_lt_one (ps.trans pt)).mpr pt)
  exact .inr ⟨neg_lt_zero.mpr (mul_pos ps pq),
    (div_le_iff₀ n).mpr (by linear_combination s*cap)⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p} [NeZero n] {j : ℤ} {D : ℝ} {req : Demand}

lemma backed {x y z u v : Badge H} {X Y Z}
    (h : Tick H) (l : L.Nice)
    (px : Rail p w x false (j + 1) X)
    (py : Rail p w y true j Y)
    (pz : Rail p w z true (j + -1) Z)
    (pu : Rail p w u true j Y)
    (pv : Pole p w v true)
    (ne : y.index ≠ u.index) (matchTemp : u.τ = v.τ)
    {d a s r q} (nd : 0 ≤ d)
    (ok : SquareAt req D a d X Y Z x.temp y.temp z.temp u.temp v.temp s r q) :
    L.Backed w (D *
      (req.a * tr (x.d L w) +
        tr (share d req.b (crowd (W.rotor p w)) * y.d L w) +
        req.c * tr (z.d L w) +
        ticketFee req.charge d a (crowd (W.rotor p w)))) := by
  obtain ⟨ps,pr,room,first,zr,pq,pm,pn,tx,trate,tz,dx,dy,dz,cap,over⟩ := ok
  let f : Fork := ⟨true,s,r,y.τ,v.τ,ps,pr,pm,pn⟩
  have hs := h.sound
  have pos := mul_pos ps pq
  have xf : x.factor f (f.z false) = 1 :=
    (px.factor (f.z_pos _)).trans ((ite_eq_right (by simp [f])).trans
      (min_eq_left ((div_le_iff₀ px.pos).mp first.le)))
  obtain ⟨α,sz,tune⟩ := tune (x.weight_pos hs)
    (show CanTune (s*q) (x.weight * (s*y.τ - x.τ)) from .inl ⟨pos,tx⟩)
  have mx : Pays (p:=p) L w f ⟨x,1,false,α⟩ (D * (req.a * tr (x.d L w))) (s*q) :=
    pays_one p l px.present sz (by rw [gap,xf,one_mul]; exact tune) (by
      rw [xf,mul_one,mul_comm s q,show f.z false = s from rfl,
        mul_div_cancel_right₀ _ ps.ne']
      exact dx)
  have up := py.up f false rfl (pr.trans room).le
  have yg : gap f y false = 0 := by rw [up.gap_eq]; simp [f,Fork.level]
  have my := silent (L:=L) (cleared_one p py.present) (level_full (y.weight_pos hs)) yg
  have cz : CanTune (-(s*q)) (r * z.weight * (v.τ - z.τ)) :=
    .inr ⟨neg_lt_zero.mpr pos,by rw [← neg_sub z.τ v.τ,mul_neg]; exact neg_le_neg tz⟩
  obtain ⟨_,mz⟩ := (pz.up f true rfl zr.le).play hs l dz cz
  obtain ⟨_,_,mu,mv,echo⟩ := silent_echo (f:=f) pu pv rfl room matchTemp rfl hs L
    (cleared_one p pu.present) (cleared_one p pv.present)
    (relayTune ps pr pq trate)
  let F := W.rotor p w
  refine backed_five mx my mz mu mv ?_ echo (cross s q F) (eye s q F)
    ⟨rfl,?_,rfl,eye_herm ..,.inr yg⟩
    (D * tr (share d req.b (crowd F) * y.d L w) +
      D * ticketFee req.charge d a (crowd F)) ?_ ?_
  · simp [px.separate hs py (by omega),px.separate hs pz (by omega),px.separate hs pu (by omega),
      px.ne hs pv,py.separate hs pz (by omega),ne,py.ne hs pv,pz.separate hs pu (by omega),
      pz.ne hs pv,pu.ne hs pv]
  · change x.beam ≠ y.beam; rw [px.beam,py.beam]; simp
  · exact le_of_eq (by unfold F; ring)
  · intro m _ A _ _ _ _ _ _ sx sy sz' su sv duo
    rw [spend_zero,add_zero]
    simp only [tapped,up.factor]
    have rot : Spin F := W.spin p w h.movie
    exact costs (f:=f) rot
      (pays (y.d_pos l w) nd pos.le dy)
      (fee rot ps sz.1 (y.weight_pos hs) tune cap over)
      (h.square px py pu pv rfl (A:=A false) sx sy duo)
      (h.shift pu pz pv (by omega) (Commute.one_right _) (A:=A true) su sz' sv)

end Square

namespace Manifest.Valid

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]
  {p : B.C.split} {c : Clip R A} [NeZero n] {D : ℝ}
variable (v : M.Valid) (l : L.Nice)
include v l

lemma lyric_square (hp : p ∈ g.primes) (h : Window c)
    (ne : c.region.Nonempty) (ok : c.Good g p D)
    {i x y z a b} (e : c.move = .square i x y z a b) : M.Lyric L p c D := by
  have s := ok.sites
  have f := ok.fund ne
  rw [e] at s f
  obtain ⟨wt,sx,sy,sz,sa,diff,extra,f⟩ := f
  have sc := v.layout.scale
  have q := sc.X_pos
  have bright := bright_crowd v.movie p
  have fee := bright.fee c.ask.charge extra
  refine (((v.applies_seek l p h x 1 c.ask.a).add
    (v.applies_bright l p h y 0 (bright.share c.ask.b)) h q).add
    (v.applies_seek l p h z (-1) c.ask.c) h q).add (M.applies_fee L p sc h fee.1 fee.2) h q
      |>.lyric (Bill.square g e sx sy sz) ?_
  intro j w live
  obtain ⟨X,px,vx,mx,_⟩ := v.book l live sx 1 (g.q p - ·)
    (by simp [e,Move.side,Side.pitch,sub_eq_add_neg,add_comm]) (fun _ h => (s _ h).1)
  obtain ⟨Y,py,vy,my,ty⟩ := v.book l live sy 0 (fun t => t)
    (by simp [e,Move.side]) (fun _ h => (s _ h).2.1)
  obtain ⟨Z,pz,vz,mz,_⟩ := v.book l live sz (-1) (· + g.q p)
    (by simp [e,Move.side,Side.pitch,add_comm]) (fun _ h => (s _ h).2.2.1)
  obtain ⟨U,pu,vu,_,tu⟩ := v.book l live sa 0 (fun t => t)
    (by simp [e,Move.side]) (fun _ h => (s _ h).2.2.2)
  obtain ⟨V,pv,vv,_,_⟩ := v.book_axis l hp w b (v.layout.axis_side wt b)
  have sep : Y.index ≠ U.index := by
    intro k
    have h := congrArg M.tag k
    rw [ty,tu] at h
    simp [diff.symm] at h
  obtain ⟨age,_,_,_,k⟩ := f _ _ _ _ _ vx vy vz vu
  rw [← vv] at age k
  rw [add_zero] at py pu
  rw [mx,my,mz]
  exact Square.backed ⟨v.hall,v.movie,d.weight_eq.mp wt⟩ l px py pz pu pv
    sep age (demand_nonneg v.movie p) k

end Manifest.Valid

end OAI.NumberTheory.Langlands.BlochKato.SW
