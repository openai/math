module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Shine

/-! # Shining on disjoint products

The formula in tensor coordinates. Commutation even at entry level,
by using both stack comparisons and then cancelling ordinary supports.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Scalar
open Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Ring R]
  {r : P} {G : Layout A P S r} {L : Plot R} {M : Support A R}
  (W : Scalar G L M)
  {D E F : Twist A P S} (d : G.Good D) (e : G.Good E) (hd : Disjoint (D.live r) (E.live r))
  (f : G.Good F) (eq : D.boxplus r E = F)

theorem joint_isIso : IsIso (W.rawMul d e hd f eq.le) := by
  subst F
  infer_instance

def peel : End (W.raw f) →+* End (W.source d e hd) :=
  letI := W.joint_isIso d e hd f eq
  P3.Track.byConj (asIso (W.rawMul d e hd f eq.le)).symm

theorem peel_eq (u : End (W.raw f)) (v : End (W.source d e hd)) :
    W.peel d e hd f eq u = v ↔
      v.coeHom ≫ W.rawMul d e hd f eq.le = W.rawMul d e hd f eq.le ≫ u.coeHom := by
  have := W.joint_isIso d e hd f eq
  let a := W.rawMul d e hd f eq.le
  change a ≫ u.coeHom ≫ inv a = v.coeHom ↔ _
  rw [← cancel_mono a, Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,eq_comm]

theorem peel_here {s t z} (x : Forked s t z) (u : G.On s D) (v : G.On t E) (w : G.On z F)
    (a : W.here u ⟶ W.here u) (b : W.here v ⟶ W.here v) (c : W.here w ⟶ W.here w)
    (h : (M.kron x).map a b ≫ W.hereMul x u v w eq.le = W.hereMul x u v w eq.le ≫ c) :
    (W.peel u.good v.good (u.disjoint v x) w.good eq c.raw).coeHom.matrix =
      mkron a.raw.matrix b.raw.matrix := by
  have hp : W.peel u.good v.good (u.disjoint v x) w.good eq c.raw = ((M.kron x).map a b).raw :=
    (W.peel_eq ..).mpr (congrArg (fun z => z.raw) h)
  rw [hp]
  rfl

end BSD.P2.Scalar

namespace BSD.P3.Track
open P2 Log Refinement SharedCat
open scoped RootOrder

variable (R : Realization) [R.World] {c p : Nat.Primes} {z : ℝ}
  {d e : Plain (Axis z)} {l m : Lamp c p (Axis z)}

omit [R.World] in
theorem big_disjoint (h : Disjoint (d.live R.ref) (e.live R.ref)) :
    Disjoint ((big R.ref d).live R.ref) ((big R.ref e).live R.ref) := by
  simp only [big,Twist.live_inflate]
  exact Set.disjoint_image_of_injective (incl z).injective h

abbrev weld (c : Nat.Primes) (n : ℕ) (u : Firm R.ref d) (v : Firm R.ref e)
    (hd : Disjoint (d.live R.ref) (e.live R.ref)) :=
  (R.framem (c.val ^ n)).peel (u.home R) (v.home R) (big_disjoint R hd)
    ((u.box v hd).home R) (big_box R.ref d e).symm

variable (n : ℕ)
local notation "W" => (R.framem (c.val ^ n))

theorem weld_right (u : Ready R.ref d l) (v : Firm R.ref e)
    (hd : Disjoint (needs R.ref d l) (e.live R.ref)) :
    (weld R c n u.firm v (hd.mono_left needs_fst) (shine R n (u.box_right v hd))).coeHom.matrix =
      mkron (shine R n u).coeHom.matrix (node R c n v).proj := by
  obtain ⟨I,_,_,B,hs,hc⟩ := find_block _ u.needs_finite
  obtain ⟨x,l',s⟩ := sees B hc
  obtain ⟨J,_,_,C,hs',hc'⟩ := find_block _ v.finite
  let y := e.restrict C.k
  obtain ⟨K,_,_,D,a,b,h,k⟩ := joint_block B C
  have h0 := h.booth
  have k0 := k.ord.trans D.sub_booth
  have hdis := AxBlock.disjoint_booth (show Disjoint B.s C.s by rwa [hs,hs'])
  have q : Located R.ref C.ord y (big R.ref e) :=
    v.at_ord C (Twist.inflate_restrict _ _ hc')
  have t : Sees R.ref D (d.boxplus R.ref e) l
      (Twist.joinMap R.ref a.optionMap (b.trans free) x y) (l'.map a) :=
    ⟨by rw [h0.inflate_joinMap k0, s.eq,q.eq,big_box],(s.grow h).map⟩
  have hy := (W).conc C.ord q.wide
  have hsquare := (relays R c p).stack n a _ h0 k0 hdis hy (s.on u) (t.on (u.box_right v hd))
  rw [Stack.right_app] at hsquare
  have uv := u.box_right v hd
  have e0 := (W).emit_stack _ _ h0 k0 hdis (s.loc u R.ref_nn) q (t.loc uv R.ref_nn)
    (big_box R.ref d e).ge
    (glow R n B.booth (s.on u)) 1 (glow R n D.booth (t.on uv)) hsquare
  rw [map_one] at e0
  rw [shine_eq R n u s, shine_eq R n uv t]
  exact (W).peel_here (big_box R.ref d e).symm _ _ _ _ _ _ _ e0

theorem weld_left (u : Ready R.ref d l) (v : Firm R.ref e)
    (hd : Disjoint (needs R.ref d l) (e.live R.ref)) :
    (weld R c n v u.firm (hd.mono_left needs_fst).symm (shine R n (u.box_left v hd.symm))).coeHom.matrix =
      mkron (node R c n v).proj (shine R n u).coeHom.matrix := by
  obtain ⟨I,_,_,B,hs,hc⟩ := find_block _ u.needs_finite
  obtain ⟨x,l',s⟩ := sees B hc
  obtain ⟨J,_,_,C,hs',hc'⟩ := find_block _ v.finite
  let y := e.restrict C.k
  obtain ⟨K,_,_,D,a,b,h,k⟩ := joint_block B C
  have h0 := h.booth
  have k0 := k.ord.trans D.sub_booth
  have hdis := AxBlock.disjoint_booth (show Disjoint B.s C.s by rwa [hs,hs'])
  have q : Located R.ref C.ord y (big R.ref e) :=
    v.at_ord C (Twist.inflate_restrict _ _ hc')
  have t : Sees R.ref D (e.boxplus R.ref d) l
      (Twist.joinMap R.ref (b.trans free) a.optionMap y x) (l'.map a) :=
    ⟨by rw [k0.inflate_joinMap h0, s.eq,q.eq,big_box],(s.grow h).map⟩
  have hy := (W).conc C.ord q.wide
  have hsquare := (relays R c p).stackLeft n _ a k0 h0 hdis.symm hy (s.on u) (t.on (u.box_left v hd.symm))
  rw [Stack.left_app] at hsquare
  have uv := u.box_left v hd.symm
  have e0 := (W).emit_stack _ _ k0 h0 hdis.symm q (s.loc u R.ref_nn) (t.loc uv R.ref_nn)
    (big_box R.ref e d).ge
    1 (glow R n B.booth (s.on u)) (glow R n D.booth (t.on uv)) hsquare
  rw [map_one] at e0
  rw [shine_eq R n u s, shine_eq R n uv t]
  exact (W).peel_here (big_box R.ref e d).symm _ _ _ _ _ _ _ e0

omit [R.World] in
private theorem mkron_reflect {S : Type*} [Ring S] (X Y : Raw S) (f : X ⟶ X) (g : Y ⟶ Y)
    (hx : ∀ i j k l, Commute (X.proj i j) (Y.proj k l))
    (hf : ∀ i j k l, Commute (f.matrix i j) (Y.proj k l))
    (hg : ∀ i j k l, Commute (X.proj i j) (g.matrix k l))
    (h : Commute (mkron f.matrix Y.proj) (mkron X.proj g.matrix))
    (i j k l) : Commute (f.matrix i j) (g.matrix k l) := by
  have ab :
      (mkron f.matrix Y.proj * mkron X.proj g.matrix) (i,k) (j,l) =
        (f.matrix * X.proj) i j * (Y.proj * g.matrix) k l := by
    simp only [Matrix.mul_apply,mkron_apply,Finset.sum_mul]
    simp only [Finset.mul_sum]
    erw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact (hx a j k b).symm.mul_mul_mul_comm _ _
  have ba :
      (mkron X.proj g.matrix * mkron f.matrix Y.proj) (i,k) (j,l) =
        (g.matrix * Y.proj) k l * (X.proj * f.matrix) i j := by
    simp only [Matrix.mul_apply,mkron_apply,Finset.sum_mul]
    simp only [Finset.mul_sum]
    erw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro a _
    rw [(hg i a k b).eq,(hf a j b l).eq]
    exact (hx i a b l).mul_mul_mul_comm _ _
  rw [h.eq, ba] at ab
  simpa [Commute, SemiconjBy] using ab.symm

theorem shine_far (h : Ready R.ref d l) (v : Firm R.ref e)
    (hd : Disjoint (needs R.ref d l) (e.live R.ref)) (i j k a) :
    Commute ((shine R n h).coeHom.matrix i j) ((node R c n v).proj k a) := by
  refine (R.paletteMod _).commute ?_ _ (shine_over R n h i j) _ ((W).over (v.home R) k a)
  rw [big, Twist.live_inflate]
  rw [Set.disjoint_insert_left]
  exact ⟨by rintro ⟨x,_,e⟩; exact x.property e, Set.disjoint_image_of_injective (incl z).injective hd⟩

/-- Disjoint operators commute even entrywise. -/
theorem shine_entries (u : Ready R.ref d l) (v : Ready R.ref e m)
    (hd : Disjoint (needs R.ref d l) (needs R.ref e m)) (i j k a) :
    Commute ((shine R n u).coeHom.matrix i j) ((shine R n v).coeHom.matrix k a) := by
  have hr := hd.mono_right needs_fst
  have hl := hd.mono_left needs_fst
  have hd0 := hr.mono_left needs_fst
  have g := (shine_commute R n (u.box_right v.firm hr) (v.box_left u.firm hl)
    (Lamp.apart.mpr (hd.mono needs_snd needs_snd))).map
      (weld R c n u.firm v.firm hd0)
  refine mkron_reflect _ _ _ _
    (fun _ _ _ _ => (R.paletteMod _).commute (big_disjoint R hd0)
      _ ((W).over _ _ _) _ ((W).over _ _ _))
    (shine_far R n u v.firm hr)
    (fun _ _ _ _ => (shine_far R n v u.firm hl.symm _ _ _ _).symm) ?_ _ _ _ _
  rw [← weld_right R n u v.firm hr, ← weld_left R n v u.firm hl.symm]
  exact congrArg (fun x => x.coeHom.matrix) g.eq

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
