module

public import OAI.NumberTheory.Langlands.EN.HeatSplitAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pasture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Weave
import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps

/-!
# Joint heat for a prefix of shifts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression _root_.Filter Topology

variable {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}

variable {A N C : Lab finiteKit} {b : Braid} {p : Piece b.Y C}

namespace Braid

variable (A N b) in
/-- joint (catalyst and pad) -/
def jack (p : Piece b.Y C) :
    Piece (b.loom A N).reg (A.prod p.rest) :=
  (.prod (.fst ..) p.compl)

variable {x y : State H (b.loom A N).reg} {t : ℝ}

structure Fires (p : Piece b.Y C) (x : State H (b.loom A N).reg) : Prop where
  low : LowAll x 0
  joint : entropy (jack A N b p) x = 0

variable [Duets] [Split H]

private lemma one (ht : 0 ≤ t) (e : Gate p.rest b.U)
    (h : ∀ i, e (p.compl i) = i.2.1) (hx : Fires p x) :
    let L := b.loom A N
    heat L.u (heat L.a x t) t = heat (jack A N b p) x t := by
  intro L
  have z : Duet L.a L.u (jack A N b p) :=
    ⟨(Gate.refl A).prod e,fun _ => Prod.ext rfl (h _)⟩
  exact ((z.on x).still ht (entropy_nonpos _ hx.low) (entropy_nonpos _ hx.low) hx.joint).2

private lemma both (ht : 0 ≤ t) (e : Gate p.rest (b.U.prod b.V))
    (h : ∀ i, e (p.compl i) = i.2) (hx : Fires p x) :
    let L := b.loom A N
    heat L.v (heat L.u (heat L.a x t) t) t = heat (jack A N b p) x t := by
  intro L
  let r : Piece L.reg (A.prod b.U) := (.prod (.fst ..) (.comp (.fst ..) (.snd ..)))
  have z : Duet r L.v (jack A N b p) :=
    ⟨((Gate.refl A).prod e).trans (Gate.assoc ..).symm, fun i =>
      congrArg (fun z => ((i.1.1,z.1),z.2)) (h i.2)⟩
  have u : Duet L.a L.u r := .pair (fun _ => rfl)
  have n := entropy_nonpos r hx.low
  have v := entropy_nonpos L.v hx.low
  have z0 := ((z.on x).both n v hx.joint).1
  rw [((u.on x).still ht (entropy_nonpos _ hx.low) (entropy_nonpos _ hx.low) z0).2]
  exact ((z.on x).still ht n v hx.joint).2

lemma Early.burn (h : b.Early p) (ht : 0 ≤ t) (hx : Fires p x) (hy : Fires p y)
    (k : heat (jack A N b p) x t = heat (jack A N b p) y t) :
    b.read H t x = b.read H t y := by
  simp only [read, Loom.read, Loom.run, Loom.step]
  rcases h with ⟨e,h⟩ | ⟨e,h⟩
  · rw [one ht e h hx, one ht e h hy, k]
  · rw [both ht e h hx, both ht e h hy, k]

end Braid

namespace Braid

private def rot (A N C : Lab finiteKit) :
    Gate (Compression.Scene A N C) ((N.prod C).prod A) :=
  (Gate.assoc ..).trans (.swap ..)

private def star (A N : Lab finiteKit) (p : Piece b.Y C) :
    Gate (Compression.Scene A N b.Y) (((N.prod C).prod p.rest).prod A) :=
  (rot ..).trans ((((Gate.refl _).prod p.coord).trans (Gate.assoc ..).symm).prod (.refl _))

private lemma castling {A : ALab finiteKit} {u : State H (Compression.Scene A.lab N C)}
    {x : State H (b.loom A.lab N).reg} (f : p.rest → A)
    (k : tile id x =
      tile (fun i => ((i.1.1 + f (p.compl i.2), i.1.2), p i.2)) u *
      tile (fun i => p.compl i.2) (0 : State H p.rest)) :
    Rest.Borrow (push (rot ..) u) (push (star _ _ p) x) := by
  refine ⟨(shear A ⟨f,True.intro⟩).trans (.swap ..),?_⟩
  rw [← push_trans,← tile_iff_push, tile_tens, tile_push]
  exact k

variable [HeatSplitAPI] [Duets]

private lemma same [Split H] [Control H] {A : ALab finiteKit}
    {u : State H (Compression.Scene A.lab N C)} {t : ℝ} (ht : 0 ≤ t)
    (low : LowAll u 0) (high : High (catShift A N C) u t)
    (act : entropy (catPiece ..) u = 0)
    (h : b.Early p) {x y : State H (b.loom A.lab N).reg}
    (hx : Rest.Borrow (push (rot ..) u) (push (star _ _ p) x))
    (hy : Rest.Borrow (push (rot ..) u) (push (star _ _ p) y)) :
    b.read H t x = b.read H t y := by
  let r := rot A.lab N C
  let s := star A.lab N p
  let v := push r u
  let j := jack A.lab N b p
  let g := Rest.pair (N.prod C) p.rest A.lab
  have hv : Struck v :=
    (entropy_push_of r _ _ (fun _ _ => Iff.rfl) _).trans act
  have lv := low.push r
  obtain ⟨a,ha⟩ := split_cat ht lv (high.push _ _ (fun _ _ => rfl)) hv
  have rule z z' : j z = j z' ↔ g (s z) = g (s z') :=
    (Gate.swap A.lab p.rest).injective.eq_iff.symm
  have fire (z) (hz : Rest.Borrow v (push s z)) : Fires p z :=
    ⟨(lowAll_push_iff _).mp (hz.low lv),
     (entropy_push_of _ _ _ rule _).symm.trans (hz.joint.trans hv)⟩
  apply h.burn ht (fire x hx) (fire y hy)
  apply push_injective s
  rw [push_heat _ _ _ rule, push_heat _ _ _ rule]
  have d (z) (hz : Rest.Borrow v z) :
      heat g z t = (a ⊗ₑ anchor H p.rest t) ⊗ₑ anchor H A.lab t :=
    dist_eq_zero.mp ((hz.dist_joint ht a).symm.trans (dist_eq_zero.mpr ha))
  exact (d _ hx).trans (d _ hy).symm

lemma Early.sew [FiniteAPI] (h : b.Early p)
    {m : Msg ι Unit C} {D : ALab finiteKit} {J : Mark ι Unit D}
    {x : State H D.lab} {t} (ok : OK w m J t x)
    {s : Stage ι Unit} (hv : s.Valid m J)
    (act : entropy (catPiece ..) (s.input m J t x) = 0)
    (f : p.rest → G ι Unit) (hf : ∀ j, f j ∈ grid (s.b.mesh m.σ) Unit) :
    b.read H t (s.input (sew p m f) J t x) =
    b.read H t (s.input (m.pull p) J t x) := by
  have := ok.good.split
  have := ok.good.control
  rw [← sew_zero]
  have v := FiniteAPI.stages ok hv
  apply same ok.nonneg v.low v.catalyst act h
  · exact castling (fun i => s.a.q (f i)) (sew_input ok hv p f hf)
  · exact castling (fun _ => s.a.q 0) (sew_input ok hv p 0 (fun _ => zero_mem _))

end Braid

lemma uniform_long [FiniteAPI] [ThermalAPI]
    {m : Msg ι Unit C} {s : Stage ι Unit}
    (g : d.Good w) (hm : m.Valid) (hv : s.Valid m d.J)
    {r : ℝ} (hr : 0 < r) (hrs : r ≤ 1)
    {D : ALab finiteKit} {J : Mark ι Unit D} {x : State H D.lab} (hj : J.Valid)
    (cap : Caps D x 0 (r*d.t))
    (ref : Refines d.J J (r*d.t) (interp 0 d.x r) x)
    (unif : m.Uniform (grid (s.b.mesh m.σ) Unit) J.J0) :
    entropy (catPiece ..) (s.input m d.J d.t d.x) = 0 := by
  have := g.geo.control
  have := g.geo.split
  have cover := FiniteAPI.covers g.valid hv.covers
  obtain ⟨R,P,e,chart⟩ := cover.chart
  obtain ⟨c,j⟩ := cover.precision hj g.geo cap ref
  have v := FiniteAPI.stages (show OK w m J _ x from ⟨g.geo,hm,hj,cap⟩)
    (show s.Valid m J from ⟨c,hv.supports,hv.mem⟩)
  have k : s.a.signal J (r*d.t) x = interp 0 (s.a.signal d.J d.t d.x) r := by
    apply push_injective e
    rw [← j,push_interp,push_zero,chart.push_signal (ref.caps cap),chart.push_signal g.caps,
      ← zero_tens_zero H R, interp_tens, ← zero_tens_zero H d.D.lab P, interp_tens]
    rw [show interp 0 (anchor H R d.t) r = _ by
          simpa using interp_anchor H R 0 d.t hr.le hrs]
    simp
    simpa using (interp_anchor H P 0 0 hr.le hrs).symm
  have eq : s.input m J (r*d.t) x = interp 0 (s.input m d.J d.t d.x) r := by
    unfold Stage.input
    rw [k,g.geo.thermal.ray _ _ g.nt hr.le hrs, ← interp_tens, zero_tens_zero,
      push_interp,push_zero]
  have l := entropy_interp_le (catPiece ..) 0 (s.input m d.J d.t d.x) hr.le hrs
  rw [← eq,v.uniform unif,entropy_zero,mul_zero,zero_add] at l
  exact le_antisymm (entropy_nonpos _ (FiniteAPI.stages (g.ok hm) hv).low)
    (nonneg_of_mul_nonneg_right l hr)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Peeling an activating shift
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression _root_.Filter Topology

variable {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}
variable {C : Lab finiteKit}

namespace Pasture

variable {m : Msg ι Unit C} {P : Pasture m.σ} {R e h ε : ℝ}

lemma patch (k : P.Ready ε) (s : P.b.Supports m.smooth)
    (pe : m.Peels R e h)
    {J : ML ι Unit} (lj : IsML J) (le : J ≤ P.field)
    (net : ∀ z, ∃ j ∈ J, dist z j.1 ≤ R) :
    ∃ (A : Lab finiteKit) (m' : Msg ι Unit (C.prod A)),
      Mend (m.pull Prod.fst) m' (e+ε) ∧ P.Hit m' ∧
      (P.post m').Uniform P.ground (J.push P.L (.refl _)) := by
  obtain ⟨Z,u,tr,bd⟩ := k.small_reps lj le net
  let := Fintype.ofFinite Z
  obtain ⟨A,Q,_,a,r,t⟩ := pe u bd
  let v (i : Z × Q) := u i.1 + r i.2
  let v' (i : Z × Q) := u i.1 + P.chop (r i.2)
  let m' := { m.pull (M' := C.prod A) Prod.fst with m := v' ∘ a.symm }
  refine ⟨A,m',⟨rfl,rfl,?_⟩,⟨rfl,(supports_pull _).mpr s,?_⟩,?_⟩
  · have h₁ : NearStrain m.σ (fun i => m.m (a i).1) v e := by
      apply NearStrain.symm
      rw [NearStrain,FinLaw.expect_unif, inv_mul_eq_div, Nat.card_eq_fintype_card,
        ← Finset.card_univ, ← Finset.expect_eq_sum_div_card]
      exact t.err
    have h₂ : NearStrain m.σ v v' ε := by
      refine NearStrain.of_forall fun i => (strain_add ..).trans ?_
      rw [strain_self,zero_add]
      exact k.cost _
    have h₃ := (h₁.trans h₂).equiv a.symm
    simp only [Equiv.apply_symm_apply] at h₃
    exact h₃
  · exact fun _ => add_mem (tr.mem _) (k.chopped _)
  · intro z hz
    have tr' := P.push_reps tr
    let g := (tr'.add hz).equiv tr'
    let j := a.symm.trans ((Equiv.prodCongr g (.refl _)).trans a)
    refine ⟨j,?_,?_⟩
    · intro i
      obtain ⟨⟨x,y⟩,rfl⟩ := a.surjective i
      change P.move (v' (a.symm (j _))) - (P.move (v' (a.symm (a _))) + _) ∈ J.push _ _
      simpa [j,g,v', add_right_comm _ _ z] using ((tr'.add hz).equiv_spec tr' x).mem
    · intro s hs i
      obtain ⟨⟨x,y⟩,rfl⟩ := a.surjective i
      obtain ⟨s,h',rfl⟩ := Option.map_eq_some_iff.mp hs
      change s.bit (j _).1 = _
      simpa [j] using t.bit s h' (g x) x y

variable [FiniteAPI] [ThermalAPI]

lemma patched (k : P.Ready ε) (s : P.b.Supports m.smooth)
    (pe : m.Peels R e h) (hm : m.Valid) (g : d.Good w) (net : d.Dawn R)
    (mem : d.J.J ≤ P.field) {a} (c : P.Cover d a) :
    ∃ (A : Lab finiteKit) (m' : Msg ι Unit (C.prod A)),
      Mend (m.pull Prod.fst) m' (e+ε) ∧ P.Hit m' ∧
      entropy (catPiece ..) (P.inlay d a m') = 0 := by
  obtain ⟨r,hr,hr',D,J,x,j,cap,ref,n⟩ := net
  obtain ⟨A,m',h',hit,u⟩ :=
    patch k s pe j.lattice0 (J.J0_le.trans (ref.le.trans mem)) n
  refine ⟨A,m',h',hit,?_⟩
  refine uniform_long (P.dial_good g)
    (P.post_valid (h'.valid (pull_valid hm (.fst ..)))) (hit.valid c)
    hr hr' (j.push P.L (.refl _)) cap (ref.push ..) ?_
  rw [Mark.push_J0,show (P.post m').σ = m.σ from hit.blur]
  exact u

end Pasture

namespace Pasture

variable {m m' : Msg ι Unit C} {σ : V ι} {P : Pasture σ}
variable [FiniteAPI] [HeatSplitAPI] [Duets] [RealAPI]

lemma dist_sew {ε e : ℝ} (k : P.Ready ε) (g : d.Good w) {a} (c : P.Cover d a)
    (hm : m.Valid) (me : Mend m m' e) (hit : P.Hit m')
    (act : entropy (catPiece ..) (P.inlay d a m') = 0)
    {b : Braid} {p : Piece b.Y C} (hp : b.Early p) (f : p.rest → GG ι) :
    dist (d.YA b (sew p m f)) (P.finite d a b (m'.pull p)) ≤
      (tug ι (e+ε) + sleeve ι ε) * d.scale w := by
  have := g.geo.split
  let f' := P.chop ∘ f
  have bd : NearStrain m.σ f f' ε := by
    rw [← me.blur,hit.blur]
    exact .of_forall fun _ => k.cost _
  have dist := k.approx g (b.probe H g.nt) (sew_valid hm p f)
    (me.sew p bd) (hit.sew p (fun _ => k.chopped _)) c
  have stitch : P.post (sew p m' f') = sew p (P.post m') (P.move ∘ f') :=
    Msg.ext rfl rfl (funext fun _ => map_add P.move _ _)
  have ok := (P.dial_good g).ok (P.post_valid (me.valid hm))
  have size (i) : (P.move ∘ f') i ∈
      grid ((P.stage a).b.mesh (P.post m').σ) Unit := by
    rw [show (P.post m').σ = σ from hit.blur]
    exact k.chopped _
  have ok' : OK w (P.post m') (P.dial d).J d.t d.x := ok
  unfold finite inlay at *
  rwa [stitch, hp.sew ok' (hit.valid c) act _ size,
    show (P.post m').pull p = P.post (m'.pull p) from rfl] at dist

end Pasture

namespace Braid
variable {b : Braid} {p : Piece b.Y C}

abbrev swell (b : Braid) (A : Lab finiteKit) : Braid := { b with M := b.M.prod A }

def prune (b : Braid) (A : Lab finiteKit) : Part (b.swell A) b :=
  ⟨.fst ..,.all _,.all _⟩

def hop (X Y Z : Lab finiteKit) :
    Gate ((X.prod Y).prod Z) ((X.prod Z).prod Y) :=
  (Gate.assoc ..).trans <| ((Gate.refl _).prod (.swap ..)).trans (Gate.assoc ..).symm

def widen (p : Piece b.Y C) (A : Lab finiteKit) :
    Piece (b.swell A).Y (C.prod A) :=
  ⟨p.rest,(hop ..).trans ((p.coord.prod (.refl A)).trans (hop ..))⟩

lemma Early.widen (h : b.Early p) (A : Lab finiteKit) :
    (b.swell A).Early (widen p A) := by
  rcases h with ⟨e,h⟩ | ⟨e,h⟩
  · exact .inl ⟨e,fun i => h (i.1.1,i.2)⟩
  · exact .inr ⟨e,fun i => h (i.1.1,i.2)⟩

omit [Fintype ι] in
lemma widen_sew (p : Piece b.Y C) (A : Lab finiteKit)
    (m : Msg ι Unit C) (f : p.rest → GG ι) :
    sew (widen p A) (m.pull Prod.fst) f = (sew p m f).pull (b.prune A).y := by
  cases m with | mk σ s a => cases s <;> rfl

end Braid

variable [FiniteAPI] [ThermalAPI] [HeatSplitAPI] [Duets] [RealAPI]

lemma Dial.Good.peel (g : d.Good w) {R : ℝ} (net : d.Dawn R)
    {b : Braid} {p : Piece b.Y C} (hp : b.Early p)
    {m : Msg ι Unit C} (hm : m.Valid) {e h : ℝ} (_he : 0 ≤ e) (pe : m.Peels R e h)
    (f : p.rest → G ι Unit) :
    dist (d.YA b (sew p m f)) (d.YA b (m.pull p)) ≤ 2 * tug ι e * d.scale w := by
  let r ε := 2 * (tug ι (e + ε + ε) + sleeve ι ε) * d.scale w
  have ct : Continuous r := by
    unfold r tug sleeve
    fun_prop (disch := positivity)
  rw [← sew_zero, show 2 * tug ι e * d.scale w = r 0 by
    simp [r,sleeve]]
  apply ge_of_tendsto ((ct.tendsto 0).mono_left nhdsWithin_le_nhds :
    Tendsto r (𝓝[>] 0) _)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with ε hε
  obtain ⟨_,_,k⟩ := pastures hm hε.1 hε.2
  obtain ⟨P,k,s,j,_⟩ := k _ g.valid.lattice
  obtain ⟨a,c⟩ := k.cover g j
  obtain ⟨A,m',me,hit,act⟩ := Pasture.patched k s pe hm g net j c
  have h0 : (m.pull (M' := C.prod A) Prod.fst).Valid := pull_valid hm (.fst ..)
  have z (f : p.rest → GG ι) := Pasture.dist_sew k g c h0 me hit act (hp.widen A) f
  have q := dist_triangle_right _ _ _ |>.trans (add_le_add (z f) (z 0))
  rw [Braid.widen_sew,Braid.widen_sew,← dist_push (b.prune A).m.coord,
    g.stretch _ (sew_valid hm p f), g.stretch _ (sew_valid hm p 0), dist_tens_tens_right] at q
  simpa only [r,two_mul,add_mul] using q

lemma braidAPI [ReadAPI] [RayAPI] [ActAPI] : BraidAPI where
  probe H _ g _ ht b := by
    have := g.split
    exact b.probe H ht
  stretch g := g.stretch
  peel g _ net _ _ _ hp := g.peel net hp
  solo g := g.solo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
