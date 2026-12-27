module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Wave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Horizon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.IsClear.TransportPeriod

/-!
# Column comparison through the transport

* `Ready.glaze`: exact comparison in a situation satisfying the
  local étale criterion. This includes monochromatic equations for
  global shoot matrices by `Solid.glaze`.
* `Ready.shines`: comparison for period columns up to a specified
  z-depth at the paying axis.

Both proofs use the tile rule of `Wave`. For Glaze, the comparison
holds for the cleared matrix in the profile ring modulo the coefficient
precision: check in Laurent using the mask calculation, then reflect.
For Shines, the comparison at the ring level is much deeper and we
invoke `IsClear.represents` from the disk theory.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf
open P3 Patch Space P2 Disk Common.Hodge SharedCat _root_.MeasureTheory MeasureTheory Function
open scoped SharedCat.Cut

variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

variable {p : Nat.Primes} {n : ℕ} {Y Z : Space C T}
variable {edge : Cut Seam → Cut T} {phys : NNReal →+o Cut T} {E E' : Cut Seam}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped _root_.Matrix

section Mask

variable (X : LocalRep p ι) (o : Dir) (h : EdgeProfile p)

private lemma dir_tag (g : WeilGroup p) (vx vy : ι → Salt p n)
    (eq : (X.clip n).act (WeilGroup.gal g) *ᵥ vy = vx) :
    (o.mat (X.actIso (WeilGroup.gal g))).map (PadicInt.toZModPow n) *ᵥ
      (o.src vx vy) = o.dest vx vy := by
  cases o
  · exact eq
  · change (X.clip n).act _ *ᵥ vx = vy
    rw [← eq,Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]

private def tint (R : Type*) [Semiring R] (v : ι → Salt p n) : ι → R :=
  fun k => (v k).val

omit [Fintype ι] [DecidableEq ι] in
private lemma tint_apply {R S : Type*} [Semiring R] [Semiring S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ι → Salt p n) (i) :
    f (tint R v i) = tint S v i :=
  map_natCast f _

omit [DecidableEq ι] in
private lemma tint_mulVec {R S : Type*} [Semiring R] [Semiring S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (M : Matrix ι ι R) (v : ι → Salt p n) (i) :
    f ((M *ᵥ tint R v) i) = (M.map f *ᵥ tint S v) i := by
  have : (f : R →+* S) ∘ tint R v = tint S v := funext (tint_apply f v)
  exact ((f : R →+* S).map_mulVec M _ i).trans (by rw [this]; rfl)

omit [Fintype ι] [DecidableEq ι] in
private lemma tint_same (v : ι → Salt p n) : tint _ v = v :=
  funext fun _ => ZMod.natCast_zmod_val _

private lemma mask_tint (vx vy : ι → Salt p n)
    (matchup : ∀ g ∈ h.support, (X.clip n).act (WeilGroup.gal g) *ᵥ vy = vx)
    (i) :
    (p : h.Laurent)^n ∣ (o.mat (X.maskAct h) *ᵥ tint _ (o.src vx vy)) i -
      tint _ (o.dest vx vy) i := by
  rw [X.mat_maskAct, ← tint_mulVec,
    ← tint_apply (algebraMap ℤ_[p] h.Laurent) (o.dest vx vy)]
  refine h.maskCont_mod_const _ _ _ fun g hg => ?_
  rw [← PadicInt.toZModPow_eq_iff, tint_apply, tint_same]
  let f := ContinuousMap.evalAlgHom ℤ_[p] ℤ_[p] g
  change PadicInt.toZModPow n (f ((X.contAct o *ᵥ _) i)) = _
  rw [tint_mulVec,tint_mulVec,tint_same]
  exact congrFun (dir_tag X o g vx vy (matchup g hg)) i

end Mask

section Shot

private def pigment (X : LocalRep p ι) (i : ℤ) (v : ι → Salt p n) : ι → AInf p :=
  X.shoot i *ᵥ tint _ v

private lemma pigment_spot (X : LocalRep p ι) (i : ℤ) (v : ι → Salt p n) (k) :
    WInt.map p n (pigment X i v k) = X.spotShoot i v k := by
  have eq : (algebraMap _ (WInt p n)) ∘ v = tint _ v := by
    nth_rw 1 [← tint_same v]
    exact funext (tint_apply _ _)
  rw [MatRep.spotShoot,pigment,tint_mulVec,eq]

private lemma pigment_away (X : LocalRep p ι) {m : ℤ} (w : X.DRWeights 0 m)
    (i : ℤ) (v : ι → Salt p n)
    {L : Type*} [Semiring L] (f : Mer p →+* L) :
    (f.comp (Mer.of p)) ∘ pigment X i v =
      ((X.frame i).map f).inv *ᵥ tint _ v := by
  funext k
  suffices eq : (X.shoot i).map (f.comp (Mer.of p)) = ((X.frame i).map f).inv by
    rw [Function.comp_apply,pigment,tint_mulVec,eq]
  exact congrArg (fun M => M.map f) (w.map_shoot i)

omit [DecidableEq ι] in
private lemma dvd_vec {L : Type*} [CommRing L] {z : L}
    (B : Matrix ι ι L) {v : ι → L} (h : ∀ k, z ∣ v k) (i) :
    z ∣ (B *ᵥ v) i :=
  Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_right (h k) _)

private lemma dvd_transport {R L : Type*} [CommRing R] [CommRing L]
    (f : R →+* L) (Bx By : MIso ι ι L) (ρ : Matrix ι ι L)
    (o : Dir) (vx vy : ι → Salt p n) {x y : ι → R}
    (hx : f ∘ x = Bx.inv *ᵥ tint _ vx)
    (hy : f ∘ y = By.inv *ᵥ tint _ vy)
    {z : L} (eq : ∀ k, z ∣ (ρ *ᵥ tint _ (o.src vx vy)) k - tint _ (o.dest vx vy) k)
    {T : Matrix ι ι R} {a : R}
    (h : T.map f = f a • ((o.dest Bx By).inv * ρ * (o.src Bx By).val)) (i) :
    z ∣ f ((T *ᵥ o.src x y) i - a * (o.dest x y) i) := by
  have hs : f ∘ o.src x y = (o.src Bx By).inv *ᵥ tint _ (o.src vx vy) := by
    cases o; exact hy; exact hx
  have hd : f ∘ o.dest x y = (o.dest Bx By).inv *ᵥ tint _ (o.dest vx vy) := by
    cases o; exact hx; exact hy
  rw [map_sub,map_mul,← Function.comp_apply (f := f) (g := o.dest x y),
    f.map_mulVec,h,hs,hd,Matrix.smul_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, MIso.val_inv, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_sub]
  rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
  exact dvd_mul_of_dvd_right (dvd_vec _ eq _) _

private lemma Table.drift_pigment {j : Job p ι} {e : Seam} {hc : e.Compact} {s F}
    (g : Table j hc s F) (v : j.Valid e)
    (vx vy : ι → Salt p n)
    (eq : ∀ w ∈ (e.roof hc s).support,
      (j.X.clip n).act (WeilGroup.gal w) *ᵥ vy = vx) (i) :
    (p : (e.roof hc s).R)^n ∣
      g.drift (pigment j.X g.ix vx) (pigment j.X g.iy vy) i := by
  obtain ⟨m,wt⟩ := v.effective
  let h := e.roof hc s
  rw [← EdgeProfile.pow_dvd_laurent_iff]
  have ht := g.clear.map
  rw [MatRep.mat_transport] at ht
  refine dvd_transport h.toLaurent.toRingHom _ _ _ j.o vx vy
    (x := h.x ∘ pigment j.X g.ix vx) (y := h.y ∘ pigment j.X g.iy vy)
    ?_ ?_ (mask_tint j.X j.o h vx vy eq) ht i
  · exact (funext fun _ => (h.xMer_of _).symm).trans (pigment_away j.X wt _ _ h.xMer)
  · exact (funext fun _ => (h.yMer_of _).symm).trans (pigment_away j.X wt _ _ h.yMer)

end Shot

namespace Shallows.Ready

variable {S : Shallows p n Y edge phys E} {j : Job p ι} {P : Cut T}
variable {s : Set (PhasePair p)}

lemma glaze (r : S.Ready j P) (ms : MeasurableSet s)
    {ux uy : ι → PhInt p n} (g : j.Glaze E s ux uy) (i) :
    S.ops.proj s * S.drift j P ux uy i = 0 := by
  obtain ⟨vx,vy,g⟩ := g
  rw [← mul_zero (S.ops.proj s)]
  refine event_eq S.ops.proj ms ?_
  filter_upwards [tiles_basic s, S.tiles_share r s, tiles_simple s vx, tiles_simple s vy]
  rintro t ⟨m,⟨z,zmem⟩,sub⟩ ⟨_,a,_,share⟩ x y
  have hx : ∀ i z', z' ∈ t → ux i z'.1 = WInt.map p n (pigment j.X a.ix (vx z) i) := by
    intro k z' mz
    rw [(g z' (sub mz)).1 k,pigment_spot,a.x z' mz,x mz zmem]
  have hy : ∀ i z', z' ∈ t → uy i z'.2 = WInt.map p n (pigment j.X a.iy (vy z) i) := by
    intro k z' mz
    rw [(g z' (sub mz)).2.1 k,pigment_spot,a.y z' mz,y mz zmem]
  have d := a.drift_pigment r.valid (vx z) (vy z) (fun w m => by
    obtain ⟨z',mz,p⟩ := (E.val.mem_roof_support _).mp m
    rw [y zmem mz,x zmem mz]
    exact (g z' (sub mz)).2.2 w p) i
  rw [share.drift r m hx hy,S.act_congr m (b := 0),map_zero,mul_zero,mul_zero]
  rwa [sub_zero]

end Shallows.Ready

/-! ## Horizontal columns -/

lemma tiles_simple_fst {α : Type} (s : Set (PhasePair p)) (f : SimpleFunc (Phase p) α) :
    ∀ᶠ t in tiles s, Constant t (fun z => f z.1) :=
  tiles_simple s (f.comp _ measurable_fst)

lemma tiles_simple_snd {α : Type} (s : Set (PhasePair p)) (f : SimpleFunc (Phase p) α) :
    ∀ᶠ t in tiles s, Constant t (fun z => f z.2) :=
  tiles_simple s (f.comp _ measurable_snd)

open Filter

namespace Shallows

lemma act_xPow_natCast (S : Shallows p n Y edge phys E) {s}
    (m : MeasurableSet s) (k : ℕ) (a) :
    S.act m ((E.val.roof S.compact s).X^k * a) = S.xPow k * S.act m a := by
  rw [← S.act_xPow_mul,← one_mul (k : ℚ≥0), AInf.zPow_mul_natCast, map_pow]
  rfl

variable {S : Shallows p n Y edge phys E} {j : Job p ι} {P : Cut T}
variable {s : Set (PhasePair p)}

lemma Ready.shines (r : S.Ready j P) (ms : MeasurableSet s)
    {D N : ℕ} (h : E.val.Horizon p D N)
    {vx vy : j.X.DC} (u : s ⊆ j.X.sync E vx vy)
    {a b} (xa : j.X.Shines j.cx D vx a) (yb : j.X.Shines j.cy N vy b) (i) :
    Y.shift (D • S.cx) ∣ S.ops.proj s * S.drift j P
      (Mist.red p n ∘ a) (Mist.red p n ∘ b) i := by
  have dvd : Y.shift (D • S.cx) ∣ S.xPow D :=
    let ⟨z,_,_,eq⟩ := S.x.dur_pow D
    ⟨z,(S.xPow_natCast D).trans eq⟩
  refine dvd.trans (event_glue S.ops.proj ms
    (fun e => _ ∣ e * S.drift j P _ _ i) (by simp)
    (fun _ _ x y => by rw [add_mul]; exact dvd_add x y) ?_)
  filter_upwards [tiles_basic s,S.tiles_share r s,
    eventually_all.mpr (fun k => tiles_simple_fst s (a k)),
    eventually_all.mpr (fun k => tiles_simple_snd s (b k))]
  rintro t ⟨m,⟨z,zmem⟩,sub⟩ ⟨_,g,w,sh⟩ x y
  obtain ⟨_,wt⟩ := r.valid.effective
  have ra := xa z.1
  have rb := yb z.2
  rw [g.x z zmem] at ra
  rw [g.y z zmem] at rb
  have d : (E.val.roof S.compact t).X^D ∣
      g.drift (fun k => a k z.1) (fun k => b k z.2) i :=
    g.clear.represents wt ra rb (g.covers r.valid)
      (fun _ => MatRep.sync_roof S.compact (sub.trans u)) dvd_rfl (h.dvd' t) i
  obtain ⟨q,hq⟩ := d
  rw [sh.drift r m (vx := fun k => a k z.1) (vy := fun k => b k z.2)]
  · rw [hq,S.act_xPow_natCast,(sh.commute_xPow _).left_comm]
    exact dvd_mul_right _ _
  · exact fun k _ kz => congrArg (WInt.map p n) (x k kz zmem)
  · exact fun k _ kz => congrArg (WInt.map p n) (y k kz zmem)

end Shallows
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf
