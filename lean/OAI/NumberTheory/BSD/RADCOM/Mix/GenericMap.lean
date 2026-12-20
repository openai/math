module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Interpolate
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-! Generic maps of a mixed system. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Arr Ob LitMult

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
    {b c : Frame a} {Q Q' R R' A B d : HMat ℕ}

lemma src_gm (b Q R x) : (M.gm b Q R x).src = M.go b Q :=
  (M.gm_on ..).src

lemma tgt_gm (b Q R x) : (M.gm b Q R x).tgt = M.go b R :=
  (M.gm_on ..).tgt

section
variable [W.Strict] [M.Laws]

lemma go_add (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R) :
    M.go (b ⊔ c) (Q+R) = M.go b Q * M.go c R := by
  unfold go
  rwₒ [M.obj_add hd hq hr, W.η.ob_mul]

lemma gm_add_mul {x y} (hd : b.Apart c)
    (hq : b.OK Q) (hq' : b.OK Q') (hr : c.OK R) (hr' : c.OK R')
    (hx : x ∈ T.H (Q'-Q)) (hy : y ∈ T.H (R'-R)) :
    M.gm (b ⊔ c) (Q+R) (Q'+R') (x*y) = M.gm b Q Q' x * M.gm c R R' y := by
  unfold gm
  rwₒ [M.map_mul hd hq hq' hr hr' hx hy, W.η.arr_mul]

lemma go_apart (hd : b.Apart c) (hq : b.OK Q) (hr : c.OK R) :
    (M.go b Q).Apart (M.go c R) :=
  W.η.apart_obT (M.apart hd hq hr)

lemma gm_add {x y} (hq : b.OK Q) (hr : b.OK R)
    (hx : x ∈ T.H (R-Q)) (hy : y ∈ T.H (R-Q)) :
    M.gm b Q R (x+y) = M.gm b Q R x + M.gm b Q R y :=
  ((M.ex hq.valid).toAct.pushT W.η).map_add (hq.mem M) (hr.mem M) hx hy

lemma gm_comp {x y} (hq : b.OK Q) (hr : b.OK R) (hk : b.OK R')
    (hx : x ∈ T.H (R-Q)) (hy : y ∈ T.H (R'-R)) :
    M.gm b R R' y ⊚ M.gm b Q R x = M.gm b Q R' (y*x) :=
  ((M.ex hq.valid).toAct.pushT W.η).map_comp (hq.mem M) (hr.mem M) (hk.mem M) hx hy

end

section
variable [W.Coords] [M.Laws] [T.Laws] [Pen.Laws]

attribute [local wt] src_gm tgt_gm

lemma gm_ext_mul {f g X} (hd : b.Apart c)
    (hq : b.OK Q) (hq' : b.OK Q') (hr : c.OK R) (hr' : c.OK R') (h : Q ≤ Q') (k : R ≤ R')
    (hf : f :ₒ X ⟶ M.go (b ⊔ c) (Q+R)) (hg : g :ₒ X ⟶ M.go (b ⊔ c) (Q+R))
    (he : ∀ x ∈ T.H (Q'-Q), ∀ y ∈ T.H (R'-R),
      M.gm (b ⊔ c) (Q+R) (Q'+R') (x*y) ⊚ f = M.gm (b ⊔ c) (Q+R) (Q'+R') (x*y) ⊚ g) :
    f = g := by
  have ha := hq.add hr hd
  have ha' := hq'.add hr' hd
  apply M.gm_ext ha ha' (add_le_add h k) hf hg
  intro z hz
  refine (Pen.sections_split (hq'.width.sub hq.width)
    (hr'.width.sub hr.width) hd.disj).ind
      (fun z => M.gm _ _ _ z ⊚ f = M.gm _ _ _ z ⊚ g) ?_ ?_ hz
  · rintro _ ⟨_,hx,_,hy,rfl⟩
    exact he _ hx _ hy
  · intro x y hx hy ex ey
    rwₒ [M.gm_add ha ha' hx hy, add_comp, add_comp, ex, ey]

end

variable [W.Coords] [T.CoreBridge] [M.Preliminary]

lemma go_front (hv : b.Valid) (A) :
    M.go b.front A = W.η.ob (W.horiz T.E A) := by
  unfold go obj
  rw [M.pen_front hv]; rfl

lemma go_box (hv : b.Valid) (ha : A.PD b.mark) (hb : b.rear.OK B) :
    M.go b (A+B) = W.η.ob (W.horiz T.E A) * M.go b.rear B := by
  rw [← M.go_front hv, ← M.go_add hv.apart (hv.ok_front.mpr ha) hb, b.front_rear]

lemma gm_box [T.BasicLaws] {x} (hv : b.Valid)
    (ha : A.PD b.mark) (ha' : Q.PD b.mark) (hb : b.rear.OK B)
    (hx : x ∈ T.H (Q-A)) :
    M.gm b (A+B) (Q+B) x = W.η.arr (W.mark T A Q x) * (M.go b.rear B).id := by
  rwₒ [gm, (M.product_marker hv).map_left (M.ex hb.valid).toAct ha ha' (hb.mem M) hx,
    W.η.arr_mul, W.η.arr_idT]; rfl

end OAI.NumberTheory.BSD.RADCOM.Mix
