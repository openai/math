module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Value
public import OAI.NumberTheory.RankCircuits.Virtual.Bit
public import OAI.NumberTheory.RankCircuits.Virtual.Block

@[expose] public section
noncomputable section

/-! ## Source: RC Virtual.Sensor -/

/-!
# Horizontal split at the crossing; sensor test soundness.
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip NumberField

variable {K α : Type} [Field K] {m : Sensor K α} {x : ℝ} {v : K →+* L}

namespace XWorld
variable [Finite α] [Nonempty α] {W : XWorld S v α}

open Fence

omit [Finite α] [Nonempty α] in
lemma holds_read (hr : W.c.Holds (S.core x) m.read) :
    W.c.Holds (S.core x) (readVal v m) := hr.comp (fun i => v i)

lemma value_read (hr : W.c.Holds (S.core x) m.read) :
    W.value x (readWord S v m) = W.val x (reading v m) :=
  W.value_leaf (holds_read hr)

/-- Signal supported on a half, representing there the sensor reading. -/
structure Piece (W : XWorld S v α) (m : Sensor K α) (x : ℝ) {F : Frame S} (f : Fence F)
    (z : Sig S L α) : Prop where
  tap : W.Tap z (rod (S.core x) 0)
  steep : W.Steep z x f
  ne : f.b ≠ 0
  eq : W.e x F f.side (W.value x (readWord S v m)) = W.val x z

variable {F : Frame S} {f : Fence F} {z w : Sig S L α}

lemma Steep.fixed (h : W.Steep z x f) (ne : f.b ≠ 0) {y} (e : W.Eval y z) :
    W.e y F f.side (W.val y z) = W.val y z :=
  (e_fixed (Path.single f ne).cell).mpr ((keeps_singleton.mpr h).band (Path.single f ne) e)

lemma piece (ne : f.b ≠ 0) (hr : W.c.Holds (S.core x) m.read)
    (tz : W.Tap z (rod (S.core x) 0)) (sz : W.Steep z x f)
    (tw : W.Tap w (rod (S.core x) 0)) (sw : W.Steep w x f.flip)
    (add : reading v m = z + w) :
    W.Piece m x f z := by
  refine ⟨tz,sz,ne,?_⟩
  have nr : f.flip.b ≠ 0 := neg_ne_zero.mpr ne
  have zero : W.e x F f.side (W.val x w) = 0 :=
    (W.action x).disjoint_range F (Path.single _ ne).cell (Path.single _ nr).cell
      (fence_disjoint f) (sw.fixed nr tw.eval)
  rw [value_read hr, add, tz.eval.val_add tw.eval, map_add, zero, add_zero, sz.fixed ne tz.eval]

lemma slice (I : Integral v) (hr : W.c.Holds (S.core x) m.read) (F : Frame S) :
    ∃ z w, W.Piece m x (east F (peak m)) z ∧ W.Piece m x (west F (peak m)) w ∧
      reading v m = z + w := by
  have h : W.Tapped F (reading v m) {axis F x 0} := by
    refine tapped_singleton.mpr ?_
    rw [plot_axis]
    exact W.tap_leaf (holds_read hr) fun i => by simpa [readVal] using I (m.read i)
  have ax := Finset.mem_singleton_self (axis F x 0)
  have p : 0 < (east F (peak m)).b := peak_pos m
  obtain ⟨z,w,b,eq⟩ := split_exact h ax p.le (.inr ⟨rfl,_,rfl⟩)
  have l := b.left.on_axis ax
  have r := b.right.on_axis ax
  refine ⟨z,w,piece p.ne' hr l b.left_steep r b.right_steep eq,
    piece (neg_ne_zero.mpr p.ne') hr r b.right_steep l ?_ (eq.trans (add_comm ..)), eq⟩
  simpa using b.left_steep

/-- Expose a present sensor's recipe; after expansion the
sensor itself can be kept. -/
lemma sensor_taps (mem : m ∈ W.c.sensors) (pos : 0 < m.size) :
    ∃ z w, W.Tap z (rod (S.core m.plus) (rightH m)) ∧
      W.Tap w (rod (S.core m.minus) (leftH m)) ∧ reading v m = z+w := by
  obtain ⟨c,hc⟩ : ∃ c, W.c = c + XCfg.sensor m := by
    refine ⟨⟨W.c.records,W.c.sensors.erase m,W.c.tokens⟩,?_⟩
    ext1 <;> simp
    rw [add_comm,Multiset.singleton_add,Multiset.cons_erase mem]
  have good : c.Good := (XCfg.good_add.mp (hc ▸ W.good)).1
  let s : Shape S.Site := fun _ => sensorSplit S pos
  have p (n) : minus S m ∈ (s n).B.pairs := by simp [s,sensorSplit,Book.single,Book.pairs]
  have e : W.Exposes (name (reading v m) s) (reading v m) s := by
    apply Can.split (can_of (P:=fun _ => True) fun _ _ => trivial)
    refine fun t _ => ⟨by simp [reading,vars_ofFun], fun r hr => ?_⟩
    let a : Extra S _ _ _ := .split r (reading v m) s
    rw [hc, W.eng.free_sensor good pos (variableAt r) _, W.eng.sensor good pos r hr]
    have ha : a ∈ t + {a} := by simp
    exact Eventually.of_forall fun n =>
      ⟨⟨a,ha,.inl ⟨rfl,_,p n,fits_refl _⟩⟩,⟨a,ha,.inr ⟨rfl,fits_refl _⟩⟩⟩
  exact ⟨_,_,e.lo,e.row (Eventually.of_forall fun n => ⟨_,p n,fits_refl _⟩),
    (sub_add_cancel ..).symm⟩

lemma sensor (I : Integral v) (mem : m ∈ W.c.sensors) (hx : Interior m x)
    (hr : W.c.Holds (S.core x) m.read) (F : Frame S)
    (i : Band) (t) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ m.tent x r) :
    W.profile x ((readWord S v m).cut F (F.slab i) (F.slab_cell i)) ≤ exp (-t) := by
  obtain ⟨z,w,a,b,sum⟩ := slice I hr F
  obtain ⟨r,l,tr,tl,rl⟩ := sensor_taps mem hx.size
  have dif : r - z = w - l := by
    rw [← sub_eq_iff_eq_add.mpr rl,sum]; abel
  have ev : W.Eval x (r-z) := by
    refine Eval.bridge ?_ (tr.eval.sub (a.steep.right a.tap.eval hx.2)) hx
    rw [dif]; exact (b.steep.left b.tap.eval hx.1).sub tl.eval
  have er : W.Eval x r := by simpa using ev.add a.tap.eval
  have el : W.Eval x l := by simpa [dif] using b.tap.eval.sub ev
  rw [profile, W.value_cut, value_read hr, rl, er.val_add el, map_add]
  refine (W.ultra x ..).trans (max_le ?_ ?_)
  · rw [← site_core F] at tr
    refine tr.lower_bound (F.slab_cell i) er t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    cash [ht k.fst hk] unfold [Sensor.tent,rightH]
  · rw [← site_core F] at tl
    refine tl.lower_bound (F.slab_cell i) el t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    cash [ht k.fst hk] unfold [Sensor.tent,leftH]

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.InstallSensor -/

/-!
# Paying for a sensor
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip NumberField MeasureTheory Momentum

variable {K α : Type} [Field K] {m : Sensor K α} {x d : ℝ}
  {F : Frame S} {v : K →+* L}

namespace XWorld
variable [Finite α] [Nonempty α] {W : XWorld S v α} {f : Fence F} {z : Sig S L α}

lemma e_smaller {U V : Set F.M} (u : IsCell U) (v : IsCell V) (sub : U ⊆ V)
    (a : W.A x) : W.e x F U (W.e x F V a) = W.e x F U a := by
  simpa only [inter_eq_left.mpr sub] using! (W.action x).inter F u v a

abbrev Known (W : XWorld S v α) (m : Sensor K α) (x) (F : Frame S) :=
  Slabs (W.profile x) (readWord S v m) F (m.lo x) (m.hi x) (m.tent x)

variable {y b : ℝ}

lemma Piece.endpoint (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst) :
    W.Weak z (S.core y) b := by
  apply e.weak
  rw [← p.steep.fixed p.ne e]
  have cell := (Path.single _ p.ne).cell
  refine across F h.lo h.hi (glue (W.action y) F (W.val y z) _) cell ?_ ?_
  · intro V v sub out
    refine transport_bound p.tap.eval e v ((W.contraction x F v _).trans p.tap.norm_le)
      (fun k hk => ?_)
    rw [← side k (sub hk)]
    exact not_lt.mp (fun a => out k hk ((h.band _).mp a))
  · intro V lt v sub inside
    let i : Band := ⟨_,_,h.lo,lt⟩
    have vs : V ⊆ F.slab i := fun k => inside k
    refine recover p.tap.eval e ⟨v,i,vs⟩ ?_
    intro U u uv t ht
    have a := via_slabs (W.realistic x) (by unfold Sensor.tent; fun_prop) i known
      U (uv.trans vs) u t (fun k hk => (ht k hk).trans (side k (sub (uv hk))).ge)
    rw [profile,W.value_cut] at a
    rw [← p.eq,e_smaller u cell (uv.trans sub)]
    exact a

lemma Piece.pay (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst)
    (low : Away {f} ∨ b < 0) {y'} (eq : y' = y + d) (e' : W.Eval y' z)
    {g} (hg : Integrable g (Λ F.M)) (nn : ∀ k, 0 ≤ g k)
    (ok : ∀ k : F.M, 0 < (slide m d).tent x k.fst → d*k.fst ≤ g k) :
    W.Can (∫ k, f.side.indicator g k ∂Λ F.M) (Lit z (rod (S.core y') b)) := by
  have a := p.tap.weak
  have c := p.endpoint h known e side
  rw [← site_core F] at a c
  have s := Path.single _ p.ne
  refine (keeps_singleton.mpr p.steep).guard.improve e' a c b low _
    (hg.indicator s.cell.isOpen.measurableSet)
    (indicator_nonneg (fun k _ => nn k)) ?_
  rw [s.eq]
  intro k hk
  rw [real_inner_smul_left, real_inner_smul_left, F.inner_H,indicator_of_mem hk, eq]
  by_cases ht : 0 < (slide m d).tent x k.fst
  · cash [ok k ht]
  · rw [slide_tent, side k hk] at ht
    cash [nn k]

lemma pay_sensor {w : Sig S L α} {r l : ℝ}
    (cz : W.Can r (Lit z (rod (S.core m.plus) (rightH m))))
    (cw : W.Can l (Lit w (rod (S.core m.minus) (leftH m))))
    (sum : reading v m = z+w) (pos : 0 < m.size) (le : r+l ≤ b) :
    W.eng.cost (W.c + XCfg.sensor m) W.tape ≤ W.eng.cost W.c W.tape + b := by
  have can := (cz.pair cw (fun _ _ h e => e.mono h)).weaken le
  have good := XCfg.good_add.mpr ⟨W.good,XCfg.good_sensor.mpr pos.le⟩
  simpa using can.finish good (t:=0) (by simp [Physical,used_zero]) (fun u _ h => by
    rw [add_zero]
    exact W.eng.free_sensor W.good pos w (by rw [sum,add_sub_cancel_right]; exact h.2.and h.1))

open Fence

lemma pay_slide (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + XCfg.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) := by
  obtain ⟨z,w,r,l,sum⟩ := slice I hr F
  obtain ⟨g,hg,nn,ok,fee⟩ := toll F h' hd
  have rr {y} := r.steep.right r.tap.eval (y:=y)
  have ll {y} := l.steep.left l.tap.eval (y:=y)
  refine pay_sensor
    (r.pay (b:=rightH m) h known (rr h.2) ?_ (.inr (neg_lt_zero.mpr (mul_pos m.band.pos h.size)))
      (by simp [Sensor.plus]; ring) (rr h'.2) hg nn ok)
    (l.pay (b:=leftH m) h known (ll h.1) ?_ (.inl ⟨_, Finset.mem_singleton_self _,
        neg_lt_zero.mpr (peak_pos m)⟩)
      (by simp [Sensor.minus]; ring) (ll h'.1) hg nn ok)
    sum h'.size ?_
  · intro k hk
    cash [h.size,(east_side _ k).mp hk] unfold [Sensor.tent,Sensor.plus,Sensor.minus,peak,rightH]
  · intro k hk
    cash [h.size,(west_side _ k).mp hk] unfold [Sensor.tent,Sensor.plus,Sensor.minus,peak,leftH]
  apply le_trans _ fee
  have a := hg.indicator (Path.single _ r.ne).cell.isOpen.measurableSet
  have b := hg.indicator (Path.single _ l.ne).cell.isOpen.measurableSet
  rw [← integral_add a b]
  refine integral_mono (a.add b) hg (fun k => ?_)
  simp only [indicator,east_side,west_side]
  split_ifs <;> cash [nn k]

lemma install_sensor (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) :
    W.eng.cost (W.c + XCfg.sensor m) W.tape = W.eng.cost W.c W.tape := by
  apply le_antisymm _ (W.eng.mono W.good (XCfg.good_sensor.mpr h.size.le))
  have eq : slide m 0 = m := by ext <;> simp
  simpa [eq] using pay_slide I h hr known le_rfl (by rwa [eq])

lemma shift_sensor (I : Integral v) (mem : m ∈ W.c.sensors)
    (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + XCfg.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) :=
  pay_slide (F:=Classical.ofNonempty) I h hr (fun i _ _ => sensor I mem h hr _ i) hd h'

end XWorld
end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Bit -/

/-!
# A finite slab test suffices to copy a bit
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

variable {K : Type} [Field K] {v : K →+* L}

lemma copy_bitX (I : Integral v) (F : Frame S) (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ T, ∀ {α : Type} [Finite α] [Nonempty α] (W : XWorld S v α)
      {x : ℝ} {z : α → Bool}, W.c.Holds (S.core x) z →
      Quiet F d ε T (W.profile x) z →
      W.eng.cost (W.c + XCfg.record (S.core (x+d)) z) W.tape ≤ W.eng.cost W.c W.tape + ε := by
  obtain ⟨i,ia,fee⟩ := bit_band hd he
  obtain ⟨T,m⟩ := mesh F i (div_pos he hd)
  refine ⟨T, ?_⟩
  intro α _ _ W x z hz q
  let b : Sensor K α := ⟨i,fun j => if z j then 1 else 0,x,d⟩
  have hx : Interior b x := by simp [Interior,Sensor.plus,Sensor.minus,b,hd]
  have hr : W.c.Holds (S.core x) b.read := hz.comp (fun o => if o then 1 else 0)
  suffices known : W.Known b x F by
    apply (W.eng.bit W.good z i x d hd).trans
    exact add_le_add (XWorld.install_sensor I hx hr known).le (EReal.coe_le_coe fee)
  have bit : readWord S v b = bitWord S L z := by
    apply congrArg Word.leaf; funext j; cases e : z j <;> simp [readVal,b,e]
  unfold XWorld.Known
  rw [show b.lo x = i.a by simp [Sensor.lo,b,Sensor.plus,hd.ne'],
      show b.hi x = i.b by simp [Sensor.hi,b,Sensor.minus,hd.ne'],bit]
  apply to_slabs
  apply via_mesh_slab (W.realistic x) m
  intro j hj
  refine ⟨d*j.a-ε,fun r hr => ?_,by simpa using q j hj⟩
  apply (min_le_left ..).trans
  simp only [Sensor.plus,b]
  cash [hr.2,(m.tiny j hj).2.2]

end OAI.NumberTheory.RankCircuits.Virtual

/-! ## Source: RC Virtual.Block -/

/-!
# Compile job and blocks

Changed for EllipticRank: allow a seed tape.
-/

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β γ : Type} [Field K] {v : K →+* L} {z w : Sig S L α}
  {t u : Tape S L α} {f : β → α} {g : γ → β}

/-- Where a block must work: any world holding the target Word. -/
structure XTrial (J : Job S v α) where
  β : Type
  [fin : Finite β]
  [ne : Nonempty β]
  f : β → α
  surj : Function.Surjective f
  W : XWorld S v β
  held : (J.word.map f).All (W.c.Holds (S.core J.center))

attribute [instance] XTrial.fin XTrial.ne

variable {J : Job S v α}

def XTrial.after (x : XTrial J) (p : Physical t) : XTrial J :=
  { x with W := x.W.after (p.copy x.surj) }

/-- Preparation block. -/
structure XBlock (J : Job S v α) where
  tape : Tape S L α
  physical : Physical tape
  fresh : Disjoint J.avoid (used tape)
  free (x : XTrial J) (d : Disjoint (used x.W.tape \ used J.seed) (used tape)) :
    x.W.eng.cost x.W.c (x.W.tape + copy x.f tape) = x.W.eng.cost x.W.c (x.W.tape + copy x.f J.seed)

instance : Preorder (XBlock J) := .lift XBlock.tape

def XBlock.first (J : Job S v α) (p : Physical J.seed)
    (a : Disjoint J.avoid (used J.seed)) : XBlock J :=
  ⟨J.seed,p,a,fun _ _ => rfl⟩

variable {B C : XBlock J} {x : XTrial J}

def XTrial.Has (x : XTrial J) (B : XBlock J) := copy x.f B.tape ≤ x.W.tape

lemma XTrial.Has.down (h : x.Has C) (g : B ≤ C) : x.Has B :=
  (copy_mono _ g).trans h

abbrev XBlock.Owns (B : XBlock J) := Own B.tape

lemma XBlock.Owns.up (o : B.Owns z) (g : B ≤ C) : C.Owns z := o.mono g

namespace XBlock
variable {F : Frame S} {T : Lines F}

/-- Physical recipe extension. -/
lemma extend [Nonempty α] (o : B.Owns z)
    (tap : ∀ x : XTrial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (R : Recipe F T) :
    ∃ C, B ≤ C ∧ ∃ r, C.Owns (variableAt r) ∧
      ∀ x : XTrial J, x.Has C → x.W.HasRecipe r (signalPull x.f z) R := by
  obtain ⟨r,pr,fr⟩ := (rows_infinite S L).exists_notMem_finite ((J.fin.union (used_fin B.tape)).union (used_fin J.seed))
  obtain ⟨fr,frSeed⟩ := not_or.mp fr
  let t := B.tape + {Extra.split r z (design F R.s)}
  have u : used t = insert r (used B.tape) := by
    rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr o]
  have phys : Physical t := by rw [Physical,u]; exact insert_subset pr B.physical
  have fresh : Disjoint J.avoid (used t) := by
    rw [u, disjoint_insert_right]; exact ⟨fun h => fr (.inl h), B.fresh⟩
  have free (x : XTrial J) (d : Disjoint (used x.W.tape \ used J.seed) (used t)) :
      x.W.eng.cost x.W.c (x.W.tape + copy x.f t) = x.W.eng.cost x.W.c (x.W.tape + copy x.f J.seed) := by
    rw [copy_add,copy_single,← add_assoc]
    rw [u,disjoint_insert_right] at d
    refine Eq.trans ?_ (B.free x d.2)
    let y := x.after B.physical
    have h : y.Has B := (le_add_self : copy x.f B.tape ≤ x.W.tape + _)
    apply ((tap y h).ready R).install ((o.copy y.surj).mono h) r pr
    change r ∉ used (x.W.tape + copy x.f B.tape)
    rw [used_add,used_copy x.surj]
    exact not_or.mpr ⟨fun h => d.1 ⟨h,frSeed⟩,fun m => fr (.inr m)⟩
  refine ⟨⟨t,phys,fresh,free⟩,(le_self_add : B.tape ≤ t),r,?_,fun x h => ?_⟩
  · change vars _ ⊆ used t
    rw [vars_var,u]; simp
  · apply XWorld.exposes_mem
    refine Multiset.mem_of_le (h : copy x.f t ≤ x.W.tape) ?_
    rw [copy_add,copy_single]
    simp [Extra.pull]

open XWorld

variable [Nonempty α] {c h : ℝ}

/-- Uniform physical branch, positive orientation. -/
lemma branch_pos (o : B.Owns z)
    (tap : ∀ x : XTrial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) {f : Fence F} (hf : 0 ≤ f.b) :
    ∃ C, B ≤ C ∧ ∃ l r, C.Owns l ∧ C.Owns r ∧ ∀ x : XTrial J, x.Has C →
      x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r) := by
  obtain ⟨b,R,pr⟩ := promise_error ax (f.loc c)
  obtain ⟨A,ba,s,os,a⟩ := extend o tap R
  let m := spare f c b
  let w := z - variableAt s
  have ow : A.Owns w := (o.up ba).sub os
  have st (x : XTrial J) (ha : x.Has A) :
      x.W.Substitute T m (signalPull x.f z) (signalPull x.f w) := by
    rw [map_sub,sig_var]
    exact (a x ha).substitute pr (tap x (ha.down ba))
  have ax' : axis F c h ∈ insert m T := Finset.mem_insert_of_mem ax
  obtain ⟨R',pr'⟩ := promise_exact ax' hf (.inl ⟨b,Finset.mem_insert_self ..⟩)
  obtain ⟨C,ac,r,orr,d⟩ := extend ow (fun x g => (st x g).tapped) R'
  refine ⟨C,ba.trans ac,w-variableAt r,_,(ow.up ac).sub orr,orr, fun x g => ?_⟩
  rw [map_sub,sig_var]
  have u := st x (g.down ac)
  exact u.branch ((d x g).branch pr' u.tapped)

lemma branch (o : B.Owns z)
    (tap : ∀ x : XTrial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) (f : Fence F) :
    ∃ C, B ≤ C ∧ ∃ l r, C.Owns l ∧ C.Owns r ∧ ∀ x : XTrial J, x.Has C →
      x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r) := by
  rcases le_total 0 f.b with hn|hn
  · exact branch_pos o tap ax hn
  obtain ⟨C,d,l,r,ol,orr,b⟩ := branch_pos o tap ax (f:=f.flip) (neg_nonneg.mpr hn)
  exact ⟨C,d,r,l,orr,ol,fun x g => (b x g).flip⟩

lemma project (o : B.Owns z)
    (tap : ∀ x : XTrial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) {U : Set F.M} {s} (p : Path U s) :
    ∃ C, B ≤ C ∧ ∃ w, C.Owns w ∧ ∀ x : XTrial J, x.Has C →
      x.W.Run T c h (signalPull x.f z) U s (signalPull x.f w) := by
  induction p with
  | start => exact ⟨B,le_rfl,z,o,fun x g => start_run c h (tap x g)⟩
  | cut p f ok ih =>
    obtain ⟨A,d,v,ov,r⟩ := ih
    obtain ⟨C,e,w,_,ow,-,b⟩ :=
      branch ov (fun x g => (r x g).trail_ok) (trail_mem ax) f
    exact ⟨C,d.trans e,w,ow,fun x g => (r x (g.down e)).cut p ok (b x g)⟩

/-- Compile a subword. -/
lemma compile [Finite α] (B : XBlock J) (w : Word S L α)
    (held : ∀ x : XTrial J, (w.map x.f).All (x.W.c.Holds (S.core c))) :
    ∃ C, B ≤ C ∧ ∃ z, C.Owns z ∧ ∃ h : ℝ, ∀ x : XTrial J, x.Has C →
      x.W.Tap (signalPull x.f z) (rod (S.core c) h) ∧
      x.W.val c (signalPull x.f z) = x.W.value c (w.map x.f) := by
  induction w generalizing B with
  | leaf f =>
    obtain ⟨b,-,hb⟩ := leaf_bound f
    obtain ⟨h,hh⟩ := exp_bound b
    refine ⟨B,le_rfl,ofFun f,by simp [Owns,Own,vars_ofFun],h,fun x _ => ?_⟩
    rw [sig_leaf,Word.map]
    have a : x.W.c.Holds (S.core c) (f ∘ x.f) := by simpa [Word.map,Word.All] using held x
    exact ⟨x.W.tap_leaf a (fun i => (hb _).trans hh),(x.W.value_leaf a).symm⟩
  | add w w' i j =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B (fun x => (held x).1)
    obtain ⟨C,e,z,p,b,s⟩ := j A (fun x => (held x).2)
    refine ⟨C,d.trans e,y+z,(o.up e).add p,min a b,fun x g => ?_⟩
    obtain ⟨t,v⟩ := r x (g.down e)
    obtain ⟨t',v'⟩ := s x g
    rw [map_add,Word.map,value_add,t.eval.val_add t'.eval,v,v']
    exact ⟨(t.lower (min_le_left ..)).add (t'.lower (min_le_right ..)),rfl⟩
  | mul w w' i j =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B (fun x => (held x).1)
    obtain ⟨C,e,z,p,b,s⟩ := j A (fun x => (held x).2)
    refine ⟨C,d.trans e,y*z,(o.up e).mul p,a+b,fun x g => ?_⟩
    obtain ⟨t,v⟩ := r x (g.down e)
    obtain ⟨t',v'⟩ := s x g
    rw [map_mul,Word.map,value_mul,t.eval.val_mul t'.eval,v,v']
    exact ⟨t.mul_rod t',rfl⟩
  | cut F U h w i =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B held
    obtain ⟨s,p⟩ := path h
    have ax := Finset.mem_singleton_self (axis F c a)
    obtain ⟨C,e,z,oz,R⟩ := project o (fun x g =>
      tapped_singleton.mpr (by rw [plot_axis]; exact (r x g).1)) ax p
    refine ⟨C,d.trans e,z,oz,a,fun x g => ⟨(R x g).tapped.on_axis ax,?_⟩⟩
    rw [Word.map,value_cut,(R x g).val ax,(r x (g.down e)).2]

end XBlock
end OAI.NumberTheory.RankCircuits.Virtual
