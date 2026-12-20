module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.RenderAPI
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible

/-!
# Saturated slices in carpet realizations

Transferring interval slope laws. Density and convolution upper bound
on every bundle, via spanning.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Realization

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {W : Coh} {A : S.Obj} {s : W.C.Slice}
variable (R : P.Realization W)

theorem exists_regular (l : R.Link A) {X} (hx : W.Reg (R.bun l) X) :
    ∃ x, P.Reg x ∧ R.cut l x = X := by
  obtain ⟨x,rfl⟩ := R.cut_surj l ((R.eta l) ▸ hx.le)
  exact ⟨x,(R.reg ..).mp hx,rfl⟩

theorem exists_slice (sp : R.Spans) {B} (b : W.Bundle B) :
    ∃ A, ∃ l : R.Link A, ∃ s : W.C.Slice, W.Sat s ∧ s.host = R.bun l ∧ s.obj = B := by
  obtain ⟨A,l,K,i,p,-,ion,im,h,pon,pe⟩ := sp b
  exact ⟨A,l,⟨R.bun l,K,B,i,p⟩, ⟨⟨ion,pon,im,pe⟩, R.bundle l, b, h⟩, rfl, rfl⟩

theorem dense (sp : R.Spans) (hp : P.Ready) : W.Dense where
  visible {B X} h := by
    obtain ⟨A,l,s,v,e,rfl⟩ := R.exists_slice sp h.bundle
    rw [← v.eta.push_pull h.le]
    have t : (W.η.slice s).pull X ≤ (W.η.ob s.host).full := v.eta.pull_le X
    rw [e, R.eta] at t
    obtain ⟨x,hx⟩ := R.cut_surj l t
    rw [← hx]
    apply Coh.visible_iff.mpr
    have m : Set.MapsTo ((W.η.slice s).push ∘ R.cut l)
        {x | P.Reg x} {Y | W.Reg s.obj Y} := by
      intro y hy
      apply v.reg_push
      rw [e, R.reg]
      exact hy
    exact m.closure ((W.η.slice s).continuous_push.comp (R.isometry_cut l).continuous)
      (hp.dense A x)

theorem bounds (l : R.Link A) (v : W.Sat s) (e : s.host = R.bun l) :
    ∃ x y, P.Reg x ∧ P.Reg y ∧ x ≤ y ∧
      R.cut l x = (W.η.slice s).lo ∧ R.cut l y = (W.η.slice s).hi := by
  obtain ⟨x,hx,h⟩ := R.exists_regular l (e ▸ v.reg_lo)
  obtain ⟨y,hy,k⟩ := R.exists_regular l (e ▸ v.reg_hi)
  exact ⟨x,y,hx,hy, by rw [← R.cut_le_cut l, h, k]; exact (W.η.slice s).lo_le_hi, h,k⟩

theorem H_of_slice (l : R.Link A) (v : W.Sat s) (e : s.host = R.bun l)
    {x y} (lo : R.cut l x = (W.η.slice s).lo) (hi : R.cut l y = (W.η.slice s).hi) :
    (W.D s.obj).H = ((P.D A).interval x y).H := by
  have hx : P.Reg x := by
    rw [← R.reg l x, lo, ← e]
    exact v.reg_lo
  funext t
  have match_score (z : Set.Icc x y) (hz : P.Reg z.1) :
      W.Reg s.obj ((W.η.slice s).push (R.cut l z)) ∧
      (W.D s.obj).score t ((W.η.slice s).push (R.cut l z)) =
        ((P.D A).interval x y).score t z := by
    have r : W.Reg s.host (R.cut l z) := by rwa [e, R.reg]
    have a : (W.η.slice s).lo ≤ R.cut l z := by
      rw [← lo, R.cut_le_cut]; exact z.2.1
    have b : R.cut l z ≤ (W.η.slice s).hi := by
      rw [← hi, R.cut_le_cut]; exact z.2.2
    refine ⟨v.reg_push r, ?_⟩
    change W.deg s.obj _ - _ = _
    rw [v.deg_push r a b, v.eta.len_push b, gap_eq, inf_eq_right.mpr a, ← lo,
      R.len_cut, R.len_cut, e, R.deg l hz, R.deg l hx]
    rfl
  unfold Deg.H
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨X,h,rfl⟩
    change W.Reg s.obj X at h
    obtain ⟨z,hz,k⟩ := R.exists_regular l (e ▸ v.reg_pull h)
    have a : x ≤ z := by
      rw [← R.cut_le_cut l, lo, k]; exact Slice.lo_le_pull ..
    have b : z ≤ y := by
      rw [← R.cut_le_cut l, hi, k]; exact Slice.pull_le_hi ..
    refine ⟨⟨z,a,b⟩, hz, ?_⟩
    rw [← (match_score ⟨z,a,b⟩ hz).2]
    change (W.D s.obj).score t ((W.η.slice s).push (R.cut l z)) = _
    rw [k, v.eta.push_pull h.le]
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_, (match_score z hz).1, (match_score z hz).2⟩

theorem slope_of_slice (l : R.Link A) (v : W.Sat s) (e : s.host = R.bun l)
    {x y} (lo : R.cut l x = (W.η.slice s).lo) (hi : R.cut l y = (W.η.slice s).hi) :
    W.slope s.obj = P.slopes x y := by
  unfold Coh.slope slopes Deg.slope
  rw [R.H_of_slice l v e lo hi]

theorem upper [W.Strict] (sp : R.Spans) (hu : P.Upper) {X Y}
    (hx : W.Bundle X) (hy : W.Bundle Y) :
    (W.slope (X * Y)).CallLE (W.slope X * W.slope Y) := by
  obtain ⟨A,l,s,v,e,rfl⟩ := R.exists_slice sp hx
  obtain ⟨B,m,t,w,f,rfl⟩ := R.exists_slice sp hy
  obtain ⟨x,x',rx,rx',a,lo,hi⟩ := R.bounds l v e
  obtain ⟨y,y',ry,ry',b,lo',hi'⟩ := R.bounds m w f
  have p : R.cut (R.mul l m) (P.elbow x x' y y') = (W.η.slice (s*t)).lo := by
    rw [R.cut_elbow, lo, lo', hi, hi', v.eta_mul w, v.eta.lo_mul w.eta]
  have q : R.cut (R.mul l m) (P.box x' y') = (W.η.slice (s*t)).hi := by
    rw [R.cut_box, hi, hi', v.eta_mul w, Slice.hi_mul]
  have g : (s*t).host = R.bun (R.mul l m) := by rw [Slice.host_mul, e, f, R.bun_mul]
  rw [R.slope_of_slice l v e lo hi, R.slope_of_slice m w f lo' hi', ← Slice.obj_mul,
    R.slope_of_slice _ (v.mul w) g p q]
  exact hu.convol rx rx' a ry ry' b

end OAI.NumberTheory.BSD.RADCOM.Carpet.Realization
