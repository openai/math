module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Tune
import OAI.NumberTheory.Langlands.BlochKato.SW.Combo
import OAI.NumberTheory.Langlands.BlochKato.SW.Gain

/-!
# Bridge move

Projection nearly kills 1+F. Two-step transport of voice energy at
the cost of a small error term.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test
open Post
open scoped RealInnerProductSpace

namespace Bridge

section
variable {a b c η ε : ℝ}

private def side (a b c η ε : ℝ) :=
  0 ≤ a ∧ -(1 + ε) * a ≥ b ∧ (1 + 1/ε) * η^2 * a ≤ -c

private lemma pay {E : Type*} [NormedAddCommGroup E] {x y z e : E} (p : 0 < ε)
    (s : side a b c η ε) (eq : x = y + e) (err : ‖e‖^2 ≤ η^2 * ‖z‖^2) :
    a * ‖x‖^2 + c * ‖z‖^2 ≤ -(b * ‖y‖^2) := by
  subst x
  obtain ⟨ap,h,k⟩ := s
  linear_combination
    a * triangle_sq y e p + (a * (1+1/ε)) * err + ‖y‖^2 * h + ‖z‖^2 * k

variable {n : ℕ} {m : Type} [Fintype m]

private lemma costs {F P : Box n} (s : Spin F) {t} (ht : TunedTo F P t)
    (ge : 4 - η^2 ≤ t) (p : 0 < ε) (d : side a b c η ε ∨ side b a c η ε)
    {x y z w δ : Vox n m}
    (start : x = F * δ + (1+F) * (P * y))
    (stop : w = F * z) (f : Fork) :
    spend f.s a x + spend f.s c y + spend f.y b z ≤ bounce f b w δ := by
  have err := s.error ht ge y
  have h : a * ‖x‖^2 + c * ‖y‖^2 ≤ -(b * ‖δ‖^2) := by
    rw [← s.echo δ]
    rcases d with d|d
    · exact pay p d start err
    · have e := pay p d (show F*δ = x + -((1+F) * (P*y)) by rw [start]; abel)
        (z:=y) (by rwa [norm_neg])
      linarith
  rw [bounce,stop,s.echo]
  unfold spend
  have := f.spos
  linear_combination (1/f.s) * h

end
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} {L : Leak H W}
  {p : B.C.split} {w : W.Dot p} [NeZero n] {j : ℤ} {D : ℝ} {req : Demand}

variable {η β : ℝ} {P : Box n}

private lemma play (h : H.Sound) (l : L.Nice) (pb : 0 < β)
    {k : Key W p} {x : Badge H} (kc : Cleared p w x k)
    (f : Fork) (i : Bool) {a c}
    (dh : D * c ≤ β * a * x.factor f (f.z i) / f.z i)
    (can : CanTune a (x.weight * gap f x i)) :
    ∃ u, Pays (p:=p) L w f ⟨x,k,i,u⟩
      (D * tr (share β c k.proj * x.d L w)) a := by
  obtain ⟨u,s,m⟩ := tune (x.weight_pos h) can
  refine ⟨u,kc,s,m,?_⟩
  rw [share,ite_eq_right pb.ne',smul_mul_assoc,tr_smul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (kc.proj.tr_nonneg (x.d_pos l w))
  rw [← mul_div_assoc,div_le_iff₀ pb]
  exact dh.trans (le_of_eq (by dsimp; ring))

lemma backed {x y z u v : Badge H} {X Y Z}
    (h : Tick H) (l : L.Nice) (pd : 0 < D) (fee : 0 ≤ req.charge)
    (px : Rail p w x true j X)
    (py : Pole p w y true)
    (pz : Rail p w z true (j + -2) Z)
    (pu : Rail p w u true (j + -1) Y)
    (pv : Pole p w v true)
    (ne : y.index ≠ v.index) (matchTemp : u.τ = v.τ)
    (pb : 0 < β)
    {t} (ge : 4 - η^2 ≤ t) (tuned : TunedTo (W.rotor p w) P t)
    {s r M a c b ε}
    (ok : BridgeAt req D η β X Y Z x.temp y.temp z.temp u.temp v.temp s r M a c b ε) :
    L.Backed w (D *
      (tr (share β req.a P * x.d L w) + req.b * tr (y.d L w) +
        tr (share β req.c P * z.d L w) + -(block n * req.charge))) := by
  obtain ⟨ps,pr,room,zr,pm,pn,tx,ty,tz,trelay,dx,dy,dz,pe,side⟩ := ok
  let f : Fork := ⟨true,s,r,M,v.τ,ps,pr,pm,pn⟩
  have hs := h.sound
  obtain ⟨sp,back⟩ := W.spokes p w (px.present.lit px.beam) h.movie h.zero
  obtain ⟨k,wire,rfl,com,_⟩ := sp.key back tuned.blend
  have cl {d : Badge H} (e : d.Present w) : Cleared p w d k :=
    ⟨e,by rw [h.right]; exact wire,tuned.proj⟩
  have xf : x.factor f (f.z false) = min s X := (px.factor (f.z_pos _)).trans (ite_eq_left rfl)
  obtain ⟨_,mx⟩ := play (a:=a) (c:=req.a) (D:=D) hs l pb (cl px.present) f false
    (by rw [xf]; exact dx) (by rw [gap,xf]; exact tx)
  obtain ⟨_,my⟩ := (py.up f false rfl).play hs l dy ty
  have up := pz.up f true rfl zr.le
  obtain ⟨_,mz⟩ := play (a:=b) (c:=req.c) (D:=D) hs l pb (cl pz.present) f true
    (by rw [up.factor,mul_div_cancel_right₀ _ (f.z_pos _).ne']; exact dz)
    (by rw [up.rate]; exact tz)
  obtain ⟨_,_,mu,mv,echo⟩ := silent_echo (f:=f) pu pv rfl room matchTemp rfl
    hs L (cl pu.present) (cl pv.present) trelay
  refine backed_five mx my mz mu mv ?_ echo
    0 0 ⟨rfl,px.beam_ne py,rfl,by simp [IsHermitian],.inl rfl⟩ 0 ?_ ?_
  · simp [px.ne hs py,px.ne hs pv,px.separate hs pz (by omega),px.separate hs pu (by omega),
      ne,(pz.ne hs py).symm,(pu.ne hs py).symm,pz.separate hs pu (by omega),
      pz.ne hs pv,pu.ne hs pv]
  · have := block_pos n
    linear_combination (D * block n) * fee
  · intro m _ A _ _ _ _ _ _ sx sy sz su sv duo
    rw [tapped_zero,add_zero,add_zero]
    exact costs (a:=a) (b:=b) (c:=c) (W.spin p w h.movie) tuned ge pe side
      (h.bridge px py pu pv (by omega) com wire (A:=A false) sx sy duo)
      (h.shift pu pz pv (by omega) com (A:=A true) su sz sv) f

end Bridge

namespace Manifest.Valid

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {R A : Type} {d : Knobs B} {g : Layout d.input R A} {T : Type} {H : Hall B T} {M : Manifest g H}
  {W : Wave B} {L : Leak H W} [Fintype T]
  {p : B.C.split} {c : Clip R A} [NeZero n] {D : ℝ}
variable (v : M.Valid) (l : L.Nice)
include v l

lemma lyric_bridge (hp : p ∈ g.primes) (pd : 0 < D) (h : Window c)
    (ne : c.region.Nonempty) (ok : c.Good g p D)
    {i m x y z a b} (e : c.move = .bridge i m x y z a b) : M.Lyric L p c D := by
  have s := ok.sites
  have f := ok.fund ne
  rw [e] at s f
  obtain ⟨wt,sx,sz,sa,diff,fee,η,_,β,pb,⟨P,t⟩,f⟩ := f
  have sc := v.layout.scale
  have q := sc.X_pos
  have bright := Bright.pin t.continuous t.mean
  refine (((v.applies_bright l p h x 0 (bright.share c.ask.a)).add
    (v.applies_plant l h hp y c.ask.b) h q).add
    (v.applies_bright l p h z (-2) (bright.share c.ask.c)) h q).add (M.applies_flat L p sc h) h q
      |>.lyric (Bill.bridge g e sx sz) ?_
  intro j w live
  obtain ⟨X,px,vx,mx,_⟩ := v.book l live sx 0 (fun t => t)
    (by simp [e,Move.side]) (fun _ h => (s _ h).1)
  obtain ⟨Z,pz,vz,mz,_⟩ := v.book l live sz (-2) (· + 2*g.q p)
    (by intro; simp [e,Move.side,Side.pitch]; ring) (fun _ h => (s _ h).2.1)
  obtain ⟨U,pu,vu,_,_⟩ := v.book l live sa (-1) (· + g.q p)
    (by simp [e,Move.side,Side.pitch,add_comm]) (fun _ h => (s _ h).2.2)
  obtain ⟨Y,py,vy,my,ty⟩ := v.book_axis l hp w y (v.layout.axis_side wt y)
  obtain ⟨V,pv,vv,_,tv⟩ := v.book_axis l hp w b (v.layout.axis_side wt b)
  have sep : Y.index ≠ V.index := by
    intro k
    have h := congrArg M.tag k
    rw [ty,tv] at h
    simp [diff.symm] at h
  obtain ⟨age,_,_,_,_,_,_,_,k⟩ := f _ _ _ _ vx vz vu
  rw [← vv] at age k
  rw [← vy] at k
  rw [add_zero] at px
  rw [mx,my,mz]
  obtain ⟨_,ge,tune⟩ := t.tuned (W.spindle w)
  exact Bridge.backed ⟨v.hall,v.movie,d.weight_eq.mp wt⟩ l pd fee
    px py pz pu pv sep age pb ge tune.pin k

end Manifest.Valid

end OAI.NumberTheory.Langlands.BlochKato.SW
