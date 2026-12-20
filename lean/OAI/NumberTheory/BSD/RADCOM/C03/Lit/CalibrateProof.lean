module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Calibrate
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Port
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase

/-! # Proof of calibrated literal coordinates

Last step: extend to all shapes by retracts.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet Sheet.Ob Sheet.Arr Mold Mold.Mat Budget Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} {g : Ground}

namespace RawLit.Port

variable {L : W.RawLit g} {X Y Z T : Mold}
variable (a : L.Port X) (b : L.Port Y)

private def send (M : X.Mat Y) : a.H.Mat b.H := b.i ⊚ₘ M ⊚ₘ a.p

private def rep (M : X.Mat Y) : W.G.Arr := b.dn ⊚ L.map (send a b M) ⊚ a.up

attribute [local chase_on Reading.map] Reading.map_on
attribute [local chase_on up] up_on
attribute [local chase_on dn] dn_on

@[local chase_on rep]
private lemma rep_on (M : X.Mat Y) : rep a b M :ₒ W.η.ob a.obj ⟶ W.η.ob b.obj := by
  unfold rep; chase

namespace Valid

variable {a b} {c : L.Port Z} {d : L.Port T} {M : X.Mat Y}

private lemma raw (ha : a.Valid) (hb : b.Valid) (m : M.Global g) : (send a b M).Raw g :=
  ⟨ha.basic,hb.basic,hb.i.comp (m.comp ha.p)⟩

private lemma mono (ha : a.Valid) : a.up.Mono := by chase [ha.du]
private lemma epi (ha : a.Valid) : a.dn.Epi := by chase [ha.du]

private lemma sent_id (ha : a.Valid) :
    L.map (send a a X.id) = a.up ⊚ a.dn := by
  rw [ha.ud]
  exact (L.map_congr ha.idem (ha.p.toGood.id_comp.whiskerLeft _).symm).symm

private lemma sent_comp (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    {N : Y.Mat Z} (n : N.Global g) (m : M.Global g) :
    L.map (send a c (N ⊚ₘ M)) = L.map (send b c N) ⊚ L.map (send a b M) := by
  rw [← L.map_comp (hb.raw hc n) (ha.raw hb m)]
  apply L.map_congr (ha.raw hc (n.comp m))
  unfold send
  rw [Mat.comp_assoc N, Mat.comp_assoc, Mat.comp_assoc N, ← Mat.comp_assoc b.p]
  have e := ((hb.pi.whiskerRight (M ⊚ₘ a.p)).trans (m.comp ha.p).toGood.id_comp)
  exact (e.whiskerLeft N).symm.whiskerLeft _

private lemma sent_congr (ha : a.Valid) (hb : b.Valid) (m : M.Global g)
    {N : X.Mat Y} (e : M ≈ₘ N) :
    L.map (send a b M) = L.map (send a b N) :=
  L.map_congr (ha.raw hb m) ((e.whiskerRight _).whiskerLeft _)

private lemma sent (ha : a.Valid) (hb : b.Valid) (m : M.Global g) :
    L.map (send a b M) = b.up ⊚ rep a b M ⊚ a.dn := by
  have l := ha.sent_congr hb m m.toGood.id_comp.symm
  have r := ha.sent_congr hb m m.toGood.comp_id.symm
  rw [ha.sent_comp hb hb (global_id m.tgt) m, hb.sent_id] at l
  rw [ha.sent_comp ha hb m (global_id m.src), ha.sent_id] at r
  unfold rep
  chase

private lemma rep_id (ha : a.Valid) :
    rep a a X.id = (W.η.ob a.obj).id := by
  unfold rep
  chase [ha.du, ha.sent_id]

private lemma rep_add (ha : a.Valid) (hb : b.Valid) (m : M.Global g)
    {N : X.Mat Y} (n : N.Global g) :
    rep a b (M+N) = rep a b M + rep a b N := by
  have e : send a b (M+N) = send a b M + send a b N := by
    unfold send
    rw [Mat.add_comp, Mat.comp_add]
  unfold rep
  rw [e,L.map_add (ha.raw hb m) (ha.raw hb n)]
  chase

private lemma rep_comp (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    {N : Y.Mat Z} (n : N.Global g) (m : M.Global g) :
    rep a c (N ⊚ₘ M) = rep b c N ⊚ rep a b M := by
  have e := ha.sent_comp hb hc n m
  rw [ha.sent hc (n.comp m), hb.sent hc n, ha.sent hb m] at e
  chase [ha.du,hb.du,hc.du]

private lemma square (ha : a.Valid) (hb : b.Valid) (m : M.Global g)
    {B : a.H.Mat b.H} (r : B.Raw g) (e : B ⊚ₘ a.i ≈ₘ b.i ⊚ₘ M) :
    b.up ⊚ rep a b M = L.map B ⊚ a.up := by
  have k := ha.sent hb m
  have s : send a b M ≈ₘ B ⊚ₘ (a.i ⊚ₘ a.p) := by
    unfold send
    rw [← Mat.comp_assoc, ← Mat.comp_assoc]
    exact e.symm.whiskerRight _
  rw [L.map_congr (ha.raw hb m) s, L.map_comp r ha.idem, ← ha.ud] at k
  chase [ha.du]

private lemma recover (ha : a.Valid) (hb : b.Valid) (m : M.Global g) :
    b.p ⊚ₘ send a b M ⊚ₘ a.i ≈ₘ M := by
  unfold send
  rw [Mat.comp_assoc, Mat.comp_assoc M, ← Mat.comp_assoc]
  have e := (ha.pi.whiskerLeft M).trans m.toGood.comp_id
  exact (hb.pi.comp e).trans m.toGood.id_comp

private lemma rank_sandwich (M : X.Mat Y) (I : Y.Mat Z) (P : T.Mat X) (D) :
    ((I ⊚ₘ M ⊚ₘ P) D).rank ≤ (M D).rank :=
  (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

private lemma rank (ha : a.Valid) (hb : b.Valid) (m : M.Global g) :
    Tendsto M.rate L.ultra (𝓝 (len (rep a b M))) := by
  have h := L.rank (ha.raw hb m)
  have := rep_on a b M; have := b.up_on; have := a.dn_on
  rwₒ [ha.sent hb m, hb.mono.len_comp, ha.epi.len_comp] at h
  refine h.congr' (?_ : (send a b M).rate =ᶠ[L.ultra] M.rate)
  filter_upwards [(ha.recover hb m).filter_mono L.ultra_le] with D e
  have f := rank_sandwich (send a b M) b.p a.i D
  rw [e] at f
  rw [Mat.rate, Mat.rate, send, le_antisymm (rank_sandwich M b.i a.p D) f, ha.p.grade]

variable [W.Strict]

private lemma integral (ha : a.Valid) (hb : b.Valid) (m : M.Global g)
    {r : Bill} (hr : r.Over g) (pay : Pays r (entries M)) :
    W.Integral a.obj (L.line r * b.obj) (rep a b M) :=
  ((L.isLine hr).integral hb.dn).comp
    ((L.integral (ha.raw hb m) hr (by
      simpa [send] using ent_comp hb.i0 (ent_comp pay ha.p0 m.src) m.tgt)).comp ha.up)

private lemma rep_ten (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) (hd : d.Valid)
    (m : M.Global g) {N : Z.Mat T} (n : N.Global g) :
    rep (a.mul c) (b.mul d) (M.ten N) = rep a b M * rep c d N := by
  unfold rep Port.mul send
  dsimp
  rw [ten_comp_ten,ten_comp_ten]
  have e := L.map_ten (ha.raw hb m) (hc.raw hd n)
  unfold send at e
  have := a.up_on; have := c.up_on; have := b.dn_on; have := d.dn_on
  rwₒ [e, comp_mul_comp, comp_mul_comp]

omit [W.Strict] in
private lemma via (ha : a.Valid) (hb : b.Valid) (m : M.Global g)
    {B : a.H.Mat b.H} (pr : B.Prim g) (e : B ⊚ₘ a.i ≈ₘ b.i ⊚ₘ M)
    {f : W.G.Arr} (t : f.tgt = W.η.ob b.obj)
    (k : L.map B ⊚ a.up = b.up ⊚ f) :
    rep a b M = f := by
  exact hb.mono.cancel ((rep_on a b M).tgt.trans b.up_on.src.symm) (t.trans b.up_on.src.symm)
    ((ha.square hb m pr.raw e).trans k)

private lemma rep_fst (ha : a.Valid) (hb : b.Valid) (e : X.grade = Y.grade) :
    rep (a.add b) a (X.fst Y) = (W.η.ob a.obj).fst (W.η.ob b.obj) := by
  have g := ha.p.grade.trans (e.trans hb.p.grade.symm)
  refine (ha.add hb e).via ha (global_fst ha.i.src hb.i.src e) (prim_fst ha.basic hb.basic g)
    ?_ (by wt) ?_
  · change a.H.fst b.H ⊚ₘ a.i.both b.i ≈ₘ _
    rw [Mold.fst, Mold.fst, copair_comp_both, Mat.comp_copair, Mat.zero_comp, Mat.comp_zero]
    exact (ha.i.toGood.id_comp.trans ha.i.toGood.comp_id.symm).copair (.refl _)
  · dsimp [Port.add]; rw [L.map_fst ha.basic hb.basic g]
    chase

private lemma rep_snd (ha : a.Valid) (hb : b.Valid) (e : X.grade = Y.grade) :
    rep (a.add b) b (X.snd Y) = (W.η.ob a.obj).snd (W.η.ob b.obj) := by
  have g := ha.p.grade.trans (e.trans hb.p.grade.symm)
  refine (ha.add hb e).via hb (global_snd ha.i.src hb.i.src e) (prim_snd ha.basic hb.basic g)
    ?_ (by wt) ?_
  · change a.H.snd b.H ⊚ₘ a.i.both b.i ≈ₘ _
    rw [Mold.snd, Mold.snd, copair_comp_both, Mat.comp_copair, Mat.zero_comp, Mat.comp_zero]
    exact (Same.refl _).copair (hb.i.toGood.id_comp.trans hb.i.toGood.comp_id.symm)
  · dsimp [Port.add]; rw [L.map_snd ha.basic hb.basic g]
    chase

private lemma rep_swap (ha : a.Valid) (hb : b.Valid) :
    rep (a.mul b) (b.mul a) (X.swap Y) = (W.η.ob a.obj).swap (W.η.ob b.obj) := by
  refine (ha.mul hb).via (hb.mul ha) (global_swap ha.i.src hb.i.src)
    (prim_swap ha.basic hb.basic) (Mold.swap_comp ha.i.toGood hb.i.toGood) ?_ ?_
  · dsimp [Port.mul]; wt
  · dsimp [Port.mul]; rw [L.map_swap ha.basic hb.basic]
    exact swap_nat_on a.up_on b.up_on

private lemma rep_assoc (ha : a.Valid) (hb : b.Valid) (hc : c.Valid) :
    rep ((a.mul b).mul c) (a.mul (b.mul c)) (X.assoc Y Z) =
      (W.η.ob a.obj * W.η.ob b.obj * W.η.ob c.obj).id := by
  refine ((ha.mul hb).mul hc).via (ha.mul (hb.mul hc)) (global_assoc ha.i.src hb.i.src hc.i.src)
    (prim_assoc ha.basic hb.basic hc.basic) (Mold.assoc_comp ha.i.toGood hb.i.toGood hc.i.toGood) ?_ ?_
  · dsimp [Port.mul]; wt
  · dsimp [Port.mul]
    have := a.up_on; have := b.up_on; have := c.up_on
    rwₒ [L.map_assoc ha.basic hb.basic hc.basic, Arr.id_comp, Arr.comp_id, mul_assoc]

private lemma rep_lunit (ha : a.Valid) (u : (self L 1).Valid) :
    rep ((self L 1).mul a) a X.lunit = (W.η.ob a.obj).id := by
  refine (u.mul ha).via ha (global_lunit ha.i.src) (prim_lunit ha.basic)
    (Mold.lunit_comp ha.i.toGood) (by wt) ?_
  dsimp [Port.mul,self]
  have := a.up_on
  rwₒ [L.map_lunit ha.basic, L.obj_one, W.η.ob_one, Ob.id_one, one_mul, Arr.id_comp, Arr.comp_id]

private lemma rep_runit (ha : a.Valid) (u : (self L 1).Valid) :
    rep (a.mul (self L 1)) a X.runit = (W.η.ob a.obj).id := by
  refine (ha.mul u).via ha (global_runit ha.i.src) (prim_runit ha.basic)
    (Mold.runit_comp ha.i.toGood) (by wt) ?_
  dsimp [Port.mul,self]
  have := a.up_on
  rwₒ [L.map_runit ha.basic, L.obj_one, W.η.ob_one, Ob.id_one, mul_one, Arr.id_comp, Arr.comp_id]

end Valid
end RawLit.Port

open RawLit.Port

private lemma expand_raw [W.Strict] (L : W.RawLit g) :
    ∃ R : W.Lit g, R.toTwist = L.toTwist := by
  obtain ⟨a,e,add,mul,h⟩ := L.ports
  have u : (self L 1).Valid := e ▸ h good_one
  exact ⟨{
    toTwist := L.toTwist
    obj := fun X => (a X).obj
    obj_one := by rw [e]; exact L.obj_one
    obj_add := fun _ _ => by rw [add]; rfl
    obj_mul := fun _ _ => by rw [mul]; rfl
    neutral := fun x => (h x).neutral
    map := fun M => rep (a _) (a _) M
    map_on := fun M => rep_on _ _ M
    map_id := fun x => (h x).rep_id
    map_add := fun m => (h m.src).rep_add (h m.tgt) m
    map_comp := fun m n => (h n.src).rep_comp (h m.src) (h m.tgt) m n
    map_ten := fun m n => by
      rw [mul,mul]; exact (h m.src).rep_ten (h m.tgt) (h n.src) (h n.tgt) m n
    map_fst := fun x y d => by rw [add]; exact (h x).rep_fst (h y) d
    map_snd := fun x y d => by rw [add]; exact (h x).rep_snd (h y) d
    map_swap := fun x y => by rw [mul,mul]; exact (h x).rep_swap (h y)
    map_assoc := fun x y z => by rw [mul,mul,mul,mul]; exact (h x).rep_assoc (h y) (h z)
    map_lunit := fun x => by rw [mul,e]; exact (h x).rep_lunit u
    map_runit := fun x => by rw [mul,e]; exact (h x).rep_runit u
    ultra := L.ultra
    ultra_le := L.ultra_le
    rank := fun m => (h m.src).rank (h m.tgt) m
    integral := fun m hd pay => (h m.src).integral (h m.tgt) (m.global pay) hd pay
  }, rfl⟩

public theorem calibrateLit : CalibrateLit where
  run P h := by
    obtain ⟨L,hL⟩ := P.exists_rawLit h
    obtain ⟨R,e⟩ := expand_raw L
    exact ⟨R, fun v q h t => by rw [e]; exact hL v q h t⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
