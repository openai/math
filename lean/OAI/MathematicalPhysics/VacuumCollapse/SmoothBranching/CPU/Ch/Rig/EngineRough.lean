module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EnginePair

/-!
# Rough chain bounds

We use the single-step estimates, the pair tests and elementary
almost orthogonality to prove L² bounds for a step. Long chains are
then moderate, also as kernels (by peeling the outermost steps).

A live chain has live substrings and forces pairwise compatibility tests.
We also introduce tools for changing masks in these arguments.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll

open Ultra Param Filter Bichar MeasureTheory SpK
open scoped FastInstances FastInstances.Normed
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable [Scale]

/-! ## The white-noise tests

`Holds` denotes a moderate continuous kernel (with the support condition);
`Dead` denotes a negligible kernel. A live operator has a live kernel value.
-/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {x : Hy E} {y : Hy F}

omit [NormedSpace ℝ E] in
theorem Flat.unit (h : Flat x) : Ev (‖x‖ ≤ 1) :=
  by_contra fun g => h (.of_le (.of_forall zero_le_one)
    ((ev_not.mpr g).mono le_of_not_ge))

theorem Modest.map (h : Modest x) (T : E →L[ℝ] F) : Modest (T x) :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (T.le_opNorm _))) ((Budget.Bound.const _).mul_left h)

theorem Live.map (T : E →L[ℝ] F) (h : Live (T x)) : Live x :=
  h.up (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (T.le_opNorm _))) ((Budget.Bound.const _).mul_left .rfl))

omit [Scale] in
theorem bilinear_fee {u : Budget} (T : E →L[ℝ] F →L[ℝ] G) (x : Hy E) (y : Hy F) :
    ‖T x y‖ ≲[u] ‖x‖ * ‖y‖ :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (T.le_opNorm₂ ..))) (((Budget.Bound.const _).mul_left .rfl).mul .rfl)

variable (T : E →L[ℝ] F →L[ℝ] G)

theorem Modest.bilinear (h : Modest x) (g : Modest y) : Modest (T x y) :=
  (bilinear_fee T x y).trans (h.out.mul_left g)

theorem Live.left (g : Modest y) (hl : Live (T x y)) : Live x :=
  hl.up ((bilinear_fee T x y).trans (.mul_right .rfl g))

theorem Live.right (h : Modest x) (hl : Live (T x y)) : Live y :=
  hl.up ((bilinear_fee T x y).trans (h.out.mul_left .rfl))

end

structure Holds (K : Hy SpK) : Prop where
  nice : Ev K.Nice
  modest (x y : Hy (V 3)) : Modest (K x y)

def Dead (K : Hy SpK) : Prop :=
  ∀ x y : Hy (V 3), Flat (K x y)

omit [Scale] in
theorem op_pick {K : SpK} (h : K.Nice) :
    ∃ x y, ‖K.op‖ ≤ edgeIn * edgeOut * ‖K x y‖ := by
  have hn : disk.Nonempty := ⟨0,mem_disk.mpr (by rw [norm_zero]; positivity)⟩
  obtain ⟨z,_,he⟩ := (compact_disk.prod compact_disk).exists_isMaxOn
    (hn.prod hn) h.continuous.norm.continuousOn
  refine ⟨z.1,z.2,h.op_bound (norm_nonneg _) fun x y => ?_⟩
  by_cases hz : K x y ≠ 0
  · exact @he (x,y) (h.support hz)
  · rw [not_not.mp hz,norm_zero]
    exact norm_nonneg _

variable {K W : Hy SpK} {x y : Hy (V 3)}

theorem Live.op (hl : Live K.op) (h : Ev K.Nice) :
    ∃ x y : Hy (V 3), Live (K x y) := by
  obtain ⟨x,he⟩ := ev_exists.mp (h.mono op_pick)
  obtain ⟨y,he⟩ := ev_exists.mp he
  exact ⟨x,y,hl.up (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg K.op)) he)
    ((Budget.Bound.const _).mul_left .rfl))⟩

theorem Dead.op (hd : Dead K) (h : Ev K.Nice) : Flat K.op := by
  intro hl
  obtain ⟨x,y,e⟩ := Live.op hl h
  exact hd x y e

omit [Scale] in
theorem comp_disk {K W : SpK} (h : K.Nice) (g : W.Nice) (x y : V 3) :
    K.comp W x y = ∫ z in disk, K x z * W z y := by
  rw [h.comp_eq g]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz => by
    rw [h.right hz,zero_mul]

namespace Holds

variable (h : Holds K) (g : Holds W)
include h

theorem adj : Holds K.adj where
  nice := h.nice.mono Nice.adj
  modest x y := (h.modest y x).map flipM

include g

theorem comp_eq (x y : Hy (V 3)) :
    Ev (K.comp W x y = ∫ z in disk, K x z * W z y) :=
  filter_all _ => comp_disk ¡h.nice ¡g.nice x y

theorem comp : Holds (K.comp W) where
  nice := filter_all _ => (¡h.nice).comp ¡g.nice
  modest x y := (Modest.integral (f := fun z => K x z * W z y)
    (.of_forall compact_disk.measure_lt_top) (.const _)
    (fun z _ => (h.modest x z).bilinear mix (g.modest z y))).congr
      ((h.comp_eq g x y).mono Eq.symm)

theorem split (hl : Live (K.comp W x y)) :
    ∃ z : Hy (V 3), Live (K x z) ∧ Live (W z y) := by
  obtain ⟨z,_,e⟩ := (hl.congr (h.comp_eq g x y)).integral
    (.of_forall compact_disk.measure_lt_top) (.const _)
  exact ⟨z,e.left mix (g.modest z y),e.right mix (h.modest x z)⟩

end Holds

/-! ## Cotlar, with flat cross terms -/

def tax : ℝ := (Fintype.card Hue : ℝ) * 2

omit [Scale] in
theorem tax_nonneg : 0 ≤ tax := by unfold tax; positivity

section
open scoped Ultra.Grow

variable {K : Hy SpK} {t : Hy (Finset Label)} {M : Hy ℝ}
  (ht : ↑t.card ≲[powb] 1) (hm : Ev (1 ≤ M))

include ht hm in
theorem Dead.discount (hd : Dead K) (h : Ev K.Nice) :
    Ev (‖K.op‖ ≤ M^2 / (t.card+1 : ℝ)^2) := by
  have hflat := (hd.op h).out
  by_contra hh
  have he : Ev (1 ≤ ‖K.op‖ * (t.card+1 : ℝ)^2) := by
    filter_upwards [hm,ev_not.mpr hh] with _ hm e
    exact (one_le_pow₀ hm).trans ((div_le_iff₀ (by positivity)).mp (le_of_not_ge e))
  apply hflat
  ugrow [ht,he]

omit [Scale] in
theorem layer_bound {t : Finset Label} (layer : Label → SpK) {M : ℝ} (hm : 1 ≤ M)
    (h : ∀ i, (layer i).Nice) (hb : ∀ i, ‖(layer i).op‖ ≤ M)
    (off : ∀ (b : Bool) (i j : Label), i ≠ j → hue i = hue j →
      ‖(cross b b (layer i) (layer j)).op‖ ≤ M^2 / (t.card+1 : ℝ)^2) :
    ‖op (∑ i ∈ t, layer i)‖ ≤ tax * M := by
  rw [Nice.op_sum (fun i _ => h i)]
  refine cotlar_color (fun i _ => (h i).adjoint) (fun i _ => hb i) hue
    (zero_le_one.trans hm) fun i _ j _ e hc => ?_
  rw [← (h i).op_comp (h j).adj, ← (h i).adj.op_comp (h j), ← cross_ff]
  exact ⟨off false i j e hc,off true i j e hc⟩

include ht hm

theorem layering (layer : Hy (Label → SpK)) (he : Ev (K = ∑ i ∈ t, layer i))
    (h : ∀ i : Hy Label, Ev (layer i).Nice) (hb : ∀ i : Hy Label, Ev (‖(layer i).op‖ ≤ M))
    (off : ∀ (b : Bool) (i j : Hy Label), Ev (i ≠ j) → Ev (hue i = hue j) →
      Dead (cross b b (layer i) (layer j))) :
    Ev (‖K.op‖ ≤ tax * M) := by
  have aux (b : Bool) : Ev (∀ i j, i ≠ j → hue i = hue j →
      ‖(cross b b (layer i) (layer j)).op‖ ≤ M^2 / (t.card+1 : ℝ)^2) := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun j => ev_imp.mpr fun e =>
      ev_imp.mpr fun hc => (off b i j e hc).discount ht hm ?_
    exact filter_all _ => (toward_nice b ¡(h i)).adj.comp (toward_nice b ¡(h j))
  filter_upwards [he,hm,show Ev (∀ i, (layer i).Nice) from ev_forall.mpr h,
    show Ev (∀ i, ‖(layer i).op‖ ≤ M) from ev_forall.mpr hb,aux false,aux true] with
    _ he hm h hb h₁ h₂
  rw [he]
  exact layer_bound layer hm h hb (by intro b; cases b; exact h₁; exact h₂)

end

variable [Scene]

/-! ## Rough single-step bound -/

variable {T : Hy Take}

theorem Ready.fine (h : Ready 0.49 T) : Ready 0.498 T := h.mono (.of_forall (by intro; darith))

omit [Scale] [Scene] in
theorem fineTile : (0:ℝ) < 0.498 := by darith

theorem Ready.tile (h : Ready 0.49 T) (i : Hy Label) :
    Ready 0.498 (T.pin 0.498 i) := h.fine.pin fineTile (.of_forall le_rfl) i

theorem Ready.tile_bound (h : Ready 0.49 T) (i : Hy Label) :
    Lim ‖((T.pin 0.498 i).tap film).op‖ := by
  rcases flat_or_live ((T.pin 0.498 i).tap film).op with f|l
  · exact .of_le (.of_forall (norm_nonneg ((T.pin ..).tap _).op)) f.unit
  obtain ⟨x,y,e⟩ := l.op (h.tile i).nice
  obtain ⟨k,_,g,_,_⟩ := (h.tile i).fixed e
  obtain ⟨gp,c⟩ := pass_pin g
  obtain ⟨_,b⟩ := h.probe gp
  exact lim_rough h b (passes_disk gp) (c.localized fineTile b.pitch)

omit [Scale] [Scene] in
theorem roof {ι : Type} [Nonempty ι] (P : Hy (ι → Prop)) (f : Hy (ι → ℝ))
    (h : ∀ i : Hy ι, Ev (P i) → Lim (f i)) :
    ∃ M : Hy ℝ, Lim M ∧ Ev (1 ≤ M) ∧ ∀ i : Hy ι, Ev (P i) → Ev (f i ≤ M) := by
  obtain ⟨R,hR,_,he⟩ := ceiling P f h
  exact ⟨max 1 R,.max .rfl hR,.of_forall (le_max_left ..),fun i hi =>
    filter_all _ => ((¡he) i ¡hi).trans (le_max_right ..)⟩

theorem Ready.size (h : Ready 0.49 T) : Lim ‖(T.tap film).op‖ := by
  obtain ⟨M,hM,hm,hb⟩ := roof (fun _ => True) (fun i => ‖((T.pin 0.498 i).tap film).op‖)
    (fun i _ => h.tile_bound i)
  have he := layering (catalog_small _) hm (fun i => (T.pin 0.498 i).tap film)
    (tap_partition T fineTile) (fun i => (h.tile i).nice)
    (fun i => hb i (.of_forall trivial))
    (fun b _ _ => orthogonal b h.fine fineTile le_rfl)
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg (T.tap film).op)) he)
    ((Budget.Bound.const _).mul_left hM)

/-! ## Reel notation -/

structure Reel where
  M : Masks
  imp : Bool
  G : Grid

namespace Reel

omit [Scale] [Scene]
variable (R : Reel) (F : Sym)

def take (i : ℕ) : Take := ⟨R.G.time i,R.G.time (i+1),R.G.pulse R.imp i,R.M i⟩

def tap (F : Sym) (i : ℕ) : SpK := (R.take i).tap F

def strip (F : Sym) (i j : ℕ) : SpK := stack (R.tap F) i j

def chain (F : Sym) : SpK := F.chain R.M R.imp R.G

def sub (i j : ℕ) : Reel := ⟨R.M,R.G.pulse R.imp i,R.G.sub i j⟩

theorem chain_strip : R.chain F = R.strip F R.G.lo R.G.hi := rfl

theorem sub_chain {i j : ℕ} (hi : R.G.lo ≤ i) :
    (R.sub i j).chain F = R.strip F i j :=
  F.chain_sub _ _ _ _ _ hi

end Reel

abbrev Member (R : Hy Reel) (i : Hy ℕ) : Prop := Ev (i ∈ R.G.steps)
abbrev Piece (R : Hy Reel) (i j : Hy ℕ) : Prop := Ev (R.G.Piece i j)

structure Plays (p : Hy ℝ) (R : Hy Reel) : Prop where
  good : Grid.Good R.G room
  allows : AllowsAt p room R.M R.G

abbrev Runs := Plays 0.49

variable {R : Hy Reel} {p : Hy ℝ} {i j k : Hy ℕ}

namespace Plays

variable (h : Plays p R)
include h

theorem sub (hp : Piece R i j) : Plays p (R.sub i j) :=
  ⟨h.good.sub hp,h.allows.sub hp⟩

theorem ready (hi : Member R i) : Ready p (R.take i) :=
  ⟨h.good.slot hi,h.allows _ hi⟩

theorem nice : Ev (film.Nice R.M R.imp R.G) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hi => (h.ready hi).nice

theorem chain_nice : Ev (R.chain film).Nice := h.nice.mono Sym.Nice.chain

theorem mono {r : Hy ℝ} (he : Ev (p ≤ r)) : Plays r R :=
  ⟨h.good,h.allows.mono ok he⟩

theorem lt : Ev (R.G.lo < R.G.hi) := h.good.lt

theorem lo : Member R R.G.lo := h.good.fits.mono Grid.Fits.lo_mem
theorem last : Member R (R.G.hi-1) := h.good.fits.mono Grid.Fits.last_mem

theorem full : Piece R R.G.lo R.G.hi := h.lt.mono fun h => ⟨le_rfl,h,le_rfl⟩

end Plays

theorem Plays.runs (h : Plays 0.41 R) : Runs R :=
  h.mono (.of_forall (by intro; darith))

theorem strip_chain (hp : Piece R i j) :
    Ev (R.strip film i j = (R.sub i j).chain film) :=
  hp.mono fun h => (R.sub_chain film h.1).symm

theorem strip_one (he : Ev (i+1=j)) :
    Ev (R.strip film i j = R.tap film i) := by
  filter_upwards [he] with _ he
  rw [← he]
  exact stack_one ..

omit [Scale] [Scene] in
theorem piece_of_member (hi : Member R i) : Piece R i (i+1) :=
  hi.mono fun e => ⟨(R.G.mem_steps.mp e).1,Nat.lt_succ_self _,(R.G.mem_steps.mp e).2⟩

theorem Plays.join (h : Plays p R) (hp : Piece R i j) (hq : Piece R j k) :
    Ev (R.strip film i k = (R.strip film j k).comp (R.strip film i j)) := by
  filter_upwards [h.nice,hp,hq] with _ he hp hq
  exact stack_join (fun a ha => he a (R.G.sub_steps_mono i k hp.1 hq.2.2 ha))
    hp.2.1 hq.2.1

theorem Plays.strip_nice (h : Plays p R) (hp : Piece R i j) : Ev (R.strip film i j).Nice := by
  filter_upwards [(h.sub hp).chain_nice,strip_chain hp] with _ g he
  rwa [he]

/-! ## Peeling: op bounds back to kernel bounds -/

def cuff := 1 + edgeOut * edgeIn

omit [Scale] [Scene] in
theorem peel_det (R : Reel) (F : Sym) (hlen : R.G.lo < R.G.hi)
    (h : ∀ i ∈ R.G.steps, (R.tap F i).Nice)
    {N M : ℝ} (hn : 1 ≤ N) (hm : 1 ≤ M)
    (ht : ∀ i ∈ R.G.steps, ∀ x y, ‖R.tap F i x y‖ ≤ N)
    (hmiddle : ∀ i j, R.G.Piece i j → ‖(R.strip F i j).op‖ ≤ M)
    (x y : V 3) :
    ‖R.chain F x y‖ ≤ cuff * (N * N * M) := by
  have hN := zero_le_one.trans hn
  have hM := zero_le_one.trans hm
  have hc := mul_nonneg edgeOut_nonneg edgeIn_nonneg
  have hi := R.G.mem_steps.mpr ⟨le_rfl,hlen⟩
  rw [R.chain_strip, Reel.strip]
  rcases Nat.eq_or_lt_of_le hlen with e|g
  · rw [← e,stack_one]
    exact (ht _ hi ..).trans ((((le_mul_of_one_le_right hN hn).trans
      (le_mul_of_one_le_right (by positivity) hm))).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hc)))
  obtain ⟨j,e⟩ : ∃ j, R.G.hi = j+1 := ⟨R.G.hi-1,by omega⟩
  have gl : R.G.lo < j := by omega
  have hj : j ∈ R.G.steps := R.G.mem_steps.mpr ⟨gl.le,by omega⟩
  rw [e,stack_succ _ gl]
  have fee {D : ℝ} (hd : D ≤ M) :
      edgeOut * N * (D * (edgeIn * N)) ≤ cuff * (N * N * M) := by
    rw [show edgeOut * N * (D * (edgeIn * N)) = edgeOut * edgeIn * (N * N * D) from by ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) hc).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  rcases Nat.eq_or_lt_of_le gl with gj|gj
  · subst j
    rw [stack_one]
    have hh := fee hm
    rw [one_mul] at hh
    exact ((h _ hj).peel_two (h _ hi) hN hN (ht _ hj _) (fun _ => ht _ hi ..)).trans hh
  · rw [stack_join (i := R.G.lo) (n := j) (fun i he => h i (R.G.sub_steps_mono _ _ le_rfl
      (R.G.mem_steps.mp hj).2.le he)) (Nat.lt_succ_self _) gj,stack_one]
    have hp : R.G.Piece (R.G.lo+1) j := ⟨by omega,gj,by omega⟩
    exact ((h _ hj).peel (Nice.stack fun i he => h i (R.G.sub_steps_mono _ _ hp.1 hp.2.2 he))
      (h _ hi) hN hN (ht _ hj _) (fun _ => ht _ hi ..)).trans (fee (hmiddle _ _ hp))

theorem Plays.peel (h : Plays p R) {u : Budget} {N M : Hy ℝ}
    (hn : 1 ≲[u] N) (hm : 1 ≲[u] M)
    (ht : ∀ i : Hy ℕ, Member R i → ∀ x y : Hy (V 3), ‖R.tap film i x y‖ ≲[u] N)
    (ho : ∀ i j : Hy ℕ, Piece R i j → ‖(R.strip film i j).op‖ ≲[u] M)
    (x y : Hy (V 3)) :
    ‖R.chain film x y‖ ≲[u] N * N * M := by
  obtain ⟨n,hN,_,e⟩ := ceiling
    (fun z : ℕ × V 3 × V 3 => z.1 ∈ R.G.steps)
    (fun z => ‖R.tap film z.1 z.2.1 z.2.2‖)
    (fun _ hz => ht _ hz ..)
  obtain ⟨m,hM,_,g⟩ := ceiling
    (fun z : ℕ × ℕ => R.G.Piece z.1 z.2)
    (fun z => ‖(R.strip film z.1 z.2).op‖) (fun _ => ho _ _)
  have nn := hn.max hN
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg (R.chain film x y))) ?_)
    ((Budget.Bound.const cuff).mul_left ((nn.mul nn).mul (hm.max hM)))
  exact filter_all _ =>
    peel_det R film ¡h.lt ¡h.nice (le_max_left ..) (le_max_left ..)
      (fun i hi x y => le_max_of_le_right ((¡e) (i,x,y) hi))
      (fun i j hp => le_max_of_le_right ((¡g) (i,j) hp)) x y

omit [Scale] [Scene] in
theorem op_stack (K : ℕ → SpK) {i j : ℕ} (hlt : i < j)
    (h : ∀ k ∈ Finset.Ico i j, (K k).Nice) :
    (stack K i j).op = liftProd (fun k => (K k).op) i j := by
  induction j,hlt using Nat.le_induction with
  | base => rw [stack_one,liftProd_last _ le_rfl,liftProd_self,mul_one]
  | succ j he ih =>
    have g : ∀ k ∈ Finset.Ico i j, (K k).Nice :=
      fun k hk => h k (Finset.Ico_subset_Ico le_rfl (Nat.le_succ _) hk)
    have hl := h j (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [stack_succ _ he,hl.op_comp (Nice.stack g),ih g,liftProd_last _ (by omega)]

omit [Scale] [Scene] in
theorem liftProd_bound {i j : ℕ} (hle : i ≤ j) {f : ℕ → Op} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ k ∈ Finset.Ico i j, ‖f k‖ ≤ M) :
    ‖liftProd f i j‖ ≤ M^(j-i) := by
  induction j,hle using Nat.le_induction with
  | base =>
    rw [liftProd_self,Nat.sub_self,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ j he ih =>
    rw [liftProd_last _ he,Nat.succ_sub he,pow_succ']
    exact (norm_mul_le (f j) (liftProd f i j)).trans (mul_le_mul
      (h j (Finset.mem_Ico.mpr ⟨he,by omega⟩))
      (ih fun k hk => h k (Finset.Ico_subset_Ico le_rfl (Nat.le_succ _) hk))
      (norm_nonneg (liftProd f i j)) hm)

omit [Scale] [Scene] in
theorem level_cap {x y : Hy ℝ} (h : x ≲[Budget.level YY] y) (hy : Ev (0 ≤ y)) :
    ∃ c : Hy ℝ, Fine c ∧ Ev (x ≤ c * y) := by
  obtain ⟨w,hw,hp,he⟩ := h
  obtain ⟨c,hc,hcw⟩ := Budget.ok_level_iff.mp hw
  have g : Ev (w ≤ c) := hcw.mono fun g => (le_abs_self _).trans g
  refine ⟨c,⟨hc, filter_all _ => lt_of_lt_of_le ¡hp ¡g⟩, ?_⟩
  filter_upwards [hy,g,he] with _ hy g he
  rw [abs_of_nonneg hy] at he
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right g hy))

theorem cap_L {x : Hy ℝ} (h : x ≲[Budget.level YY] L) :
    ∃ c : Hy ℝ, Fine c ∧ Ev (x ≤ c * L) :=
  level_cap h (ok.L_pos.mono le_of_lt)

theorem exp_L (x : Hy ℝ) : Ev (Real.exp (x*L) = hh ^ (-x)) := by
  filter_upwards [ok.pos] with _ p
  rw [Real.rpow_def_of_pos p,L,Real.log_inv,mul_neg,mul_neg,mul_comm]

theorem modest_exp {x : Hy ℝ} (h : x ≲[Budget.level YY] L) :
    Real.exp x ≲[powb] 1 := by
  obtain ⟨c,hc,e⟩ := cap_L h
  refine ok.powb_iff.mpr ⟨-c,hc.std.map _,?_⟩
  filter_upwards [e,exp_L c] with _ e g
  rw [abs_of_pos (Real.exp_pos _),← g]
  exact Real.exp_le_exp.mpr e

omit [Scale] [Scene] in
theorem pow_fee (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x^n ≤ Real.exp (n*x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

theorem Plays.op (h : Plays p R) :
    Ev ((R.chain film).op = liftProd (fun i => (R.tap film i).op) R.G.lo R.G.hi) :=
  filter_all _ => op_stack (R.tap film) ¡h.lt ¡h.nice

theorem Runs.op_modest (h : Runs R) : Modest (R.chain film).op := by
  obtain ⟨M,hM,hm,he⟩ := ceiling (fun i => i ∈ R.G.steps)
    (fun i => ‖(R.tap film i).op‖) fun _ hi => (h.ready hi).size
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg (R.chain film).op)) ?_)
    (modest_exp ((h.good.length_bound motor.valid).mul_right hM))
  filter_upwards [h.op,h.lt,hm,he] with _ g hl hm he
  rw [g]
  exact (liftProd_bound hl.le hm he).trans (pow_fee _ hm)

theorem Runs.holds (h : Runs R) : Holds (R.chain film) where
  nice := h.chain_nice
  modest x y := by
    have g := h.peel (u := powb) .rfl .rfl (fun _ hi => (h.ready hi).tap_modest)
      (fun _ _ hp => Modest.congr (Runs.op_modest (h.sub hp))
        ((strip_chain hp).mono fun e => congrArg _ e.symm))
      x y
    simp only [mul_one] at g
    exact g

omit [Scene] in
theorem Holds.congr (h : Holds K) (he : Ev (K=W)) : Holds W where
  nice := filter_all _ => (¡he) ▸ (¡h.nice)
  modest x y := (h.modest x y).congr (he.mono fun e => by rw [e])

theorem Runs.strip (h : Runs R) (hp : Piece R i j) : Holds (R.strip film i j) :=
  (Runs.holds (h.sub hp)).congr ((strip_chain hp).mono Eq.symm)

theorem Plays.tap (h : Plays p R) (hi : Member R i) : Holds (R.tap film i) :=
  ⟨(h.ready hi).nice,(h.ready hi).tap_modest⟩

/-! ## Peel first/last -/

abbrev One (R : Hy Reel) := Ev (R.G.lo+1 = R.G.hi)
abbrev Many (R : Hy Reel) := Ev (R.G.lo+1 < R.G.hi)

theorem Plays.cases (h : Plays p R) : One R ∨ Many R :=
  ev_or.mp (h.lt.mono Nat.eq_or_lt_of_le)

section

omit [Scale] [Scene]

theorem Many.tail (hm : Many R) : Piece R (R.G.lo+1) R.G.hi :=
  hm.mono fun g => ⟨Nat.le_succ _,g,le_rfl⟩

theorem Many.init (hm : Many R) : Piece R R.G.lo (R.G.hi-1) :=
  hm.mono fun g => ⟨le_rfl,by dsimp only at *; omega,Nat.sub_le ..⟩

theorem One.last (ho : One R) : Ev (R.G.lo=R.G.hi-1) :=
  ho.mono fun g => by dsimp only at *; omega

end

theorem One.chain (ho : One R) : Ev (R.chain film = R.tap film R.G.lo) :=
  strip_one ho

theorem One.chain_last (ho : One R) : Ev (R.chain film = R.tap film (R.G.hi-1)) :=
  filter_all _ => (¡ho.chain).trans (congrArg _ ¡ho.last)

namespace Plays

variable (h : Plays p R)
include h

theorem end_eq : Ev (R.G.hi-1+1=R.G.hi) :=
  h.lt.mono fun g => by omega

theorem last_piece : Piece R (R.G.hi-1) R.G.hi :=
  h.lt.mono fun g => by unfold Grid.Piece; dsimp only at *; omega

theorem first (hm : Many R) :
    Ev (R.chain film = (R.strip film (R.G.lo+1) R.G.hi).comp (R.tap film R.G.lo)) :=
  filter_all _ => (¡(h.join (piece_of_member h.lo) hm.tail)).trans
    (congrArg _ (stack_one ..))

theorem final (hm : Many R) :
    Ev (R.chain film = (R.tap film (R.G.hi-1)).comp (R.strip film R.G.lo (R.G.hi-1))) :=
  filter_all _ => (¡(h.join hm.init h.last_piece)).trans
    (congrArg (comp · _) ¡(strip_one (R := R) h.end_eq))

end Plays

/-! ## Lipschitz -/

omit [Scale] [Scene] in
theorem comp_diff {K W : SpK} (h : K.Nice) (g : W.Nice) (x y z : V 3) :
    K.comp W x y - K.comp W x z =
      ∫ w in disk, K x w * (W w y - W w z) := by
  rw [comp_disk h g,comp_disk h g]
  have hi (v : V 3) : IntegrableOn (fun w => K x w * W w v) disk :=
    ((h.ct continuous_const continuous_id).mul
      (g.ct continuous_id continuous_const)).continuousOn.integrableOn_compact compact_disk
  simp only [mul_sub]
  exact (integral_sub (hi _) (hi _)).symm

theorem Runs.lip (h : Runs R) (x y z : Hy (V 3)) :
    ‖R.chain film x y - R.chain film x z‖ ≲[powb] ‖y-z‖ := by
  rcases h.cases with ho|hm
  · refine Budget.Bound.trans (.of_ev_eq ?_) ((h.ready h.lo).tap_lip x y z)
    filter_upwards [ho.chain] with _ e
    rw [e]
    rfl
  let K : Hy SpK := R.strip film (R.G.lo+1) R.G.hi
  let W : Hy SpK := R.tap film R.G.lo
  have hk : Holds K := h.strip hm.tail
  have hw : Holds W := h.tap h.lo
  have e : Ev (R.chain film x y - R.chain film x z =
      ∫ w in disk, K x w * (W w y - W w z)) := by
    filter_upwards [h.first hm,hk.nice,hw.nice] with _ e hk hw
    rw [e]
    exact comp_diff hk hw x y z
  refine Budget.Bound.trans (.of_ev_eq (e.mono fun e => congrArg _ e))
    (pay (.of_forall compact_disk.measure_lt_top) (.const _) fun w _ => ?_)
  simp only [one_mul]
  exact (bilinear_fee mix (K x w) (W w y - W w z)).trans
    ((hk.modest x w).out.mul_left ((h.ready h.lo).tap_lip w y z))

theorem Runs.dy (h : Runs R) (x y : Hy (V 3)) : Modest (fderiv ℝ (R.chain film x) y) := by
  obtain ⟨C,hC,hp,he⟩ := powb.uniform (fun _ : V 3 × V 3 => True)
    (fun z => ‖R.chain film x z.1 - R.chain film x z.2‖) (fun z => ‖z.1-z.2‖)
    fun _ _ => h.lip ..
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg (fderiv ℝ (R.chain film x) y)))
    ?_) (powb.bound_one.mpr hC)
  filter_upwards [hp,he] with _ hp he
  refine norm_fderiv_le_of_lipschitz ℝ (C := ⟨C,hp.le⟩) (.of_dist_le_mul fun y z => ?_)
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [abs_norm] using! he (y,z) trivial

/-! ## A live chain has live substrings -/

omit [Scene] in
theorem Live.rw {x' y' : Hy (V 3)} (h : Live (K x y))
    (he : Ev (K=W)) (hx : Ev (x=x') := by exact .of_forall rfl)
    (hy : Ev (y=y') := by exact .of_forall rfl) : Live (W x' y') :=
  h.congr (by filter_upwards [he,hx,hy] with _ he hx hy; rw [he,hx,hy])

omit [Scene] in
theorem Live.eq (h : Live (K x y)) (he : Ev (K=W)) : Live (W x y) := h.rw he

namespace Runs

variable (h : Runs R) (hl : Live (R.chain film x y))
include h hl

private theorem pre (hp : Piece R R.G.lo j) :
    ∃ z : Hy (V 3), Live (R.strip film R.G.lo j z y) ∧ Ev (j=R.G.hi → z=x) := by
  by_cases he : Ev (j=R.G.hi)
  · refine ⟨x,hl.eq ?_,.of_forall (by intros; rfl)⟩
    filter_upwards [he] with _ he
    rw [he]
    rfl
  · have hq : Piece R j R.G.hi := by
      filter_upwards [hp,ev_not.mpr he] with _ hp he
      exact ⟨hp.2.1.le,hp.2.2.lt_of_ne he,le_rfl⟩
    obtain ⟨z,_,g⟩ := (h.strip hq).split (h.strip hp) (hl.eq (h.join hp hq))
    exact ⟨z,g,(ev_not.mpr he).mono fun h e => (h e).elim⟩

theorem extract (hp : Piece R i j) :
    ∃ z w : Hy (V 3), Live (R.strip film i j z w) ∧ Ev (j=R.G.hi → z=x) := by
  have he : Piece R R.G.lo j :=
    hp.mono fun g => ⟨le_rfl,lt_of_le_of_lt g.1 g.2.1,g.2.2⟩
  obtain ⟨z,hz,e⟩ := h.pre hl he
  by_cases g : Ev (R.G.lo=i)
  · exact ⟨z,y,hz.eq (g.mono fun h => by rw [h]),e⟩
  · have hq : Piece R R.G.lo i := by
      filter_upwards [hp,ev_not.mpr g] with _ hp g
      exact ⟨le_rfl,hp.1.lt_of_ne g,hp.2.1.le.trans hp.2.2⟩
    obtain ⟨w,f,_⟩ := (h.strip hp).split (h.strip hq) (hz.eq (h.join hq hp))
    exact ⟨z,w,f,e⟩

theorem initial :
    ∃ q : Hy Phase, ∃ e : Hy ℝ, Passes (R.take R.G.lo) q ∧ Pitch e q.2 ∧
      Gap (0.499*e) (entry film R.G.start (R.G.time (R.G.lo+1)) q).1 y ∧
      Ev (R.G.lo+1=R.G.hi → q.1=x) := by
  obtain ⟨z,l,e⟩ := h.pre hl (piece_of_member h.lo)
  obtain ⟨k,r,g,p,d⟩ := (h.ready h.lo).fine.fixed (l.eq (strip_one (.of_forall rfl)))
  exact ⟨(z,k),r,g,p,d,e⟩

end Runs

def Reel.entry (R : Reel) (F : Sym) (i : ℕ) : Phase → Phase :=
  Rig.entry F (R.G.time i) (R.G.time (i+1))

def Reel.exit (R : Reel) (F : Sym) (i : ℕ) : Phase → Phase :=
  Rig.exit F (R.G.time i) (R.G.time (i+1))

def Reel.gate (R : Reel) (F : Sym) (i : ℕ) : Phase → Prop :=
  (R.take i).gate F

theorem Runs.link (h : Runs R) (hl : Live (R.chain film x y))
    (hi : Member R i) (hj : Member R (i+1)) :
    ∃ (e : Hy ℝ) (p q : Hy Phase),
      Passes (R.take i) p ∧ Passes (R.take (i+1)) q ∧ Pitch e p.2 ∧
      Tie e (0.499*e) (R.exit film i p) (R.entry film (i+1) q) ∧
      Ev (i+1+1=R.G.hi → q.1=x) := by
  have he : Piece R i (i+1+1) := filter_all _ =>
    ⟨(R.G.mem_steps.mp ¡hi).1,Nat.lt_succ_of_lt (Nat.lt_succ_self _),
      (R.G.mem_steps.mp ¡hj).2⟩
  obtain ⟨z,w,hz,hx⟩ := h.extract hl he
  have e : Ev (R.strip film i (i+1+1) = cross false true (R.tap film (i+1)) (R.tap film i)) :=
    .of_forall (by intro; rw [cross_ft, Reel.strip, stack_succ _ (Nat.lt_succ_self _),stack_one])
  obtain ⟨r,q,p,hq,hp,_,g,t,ex,_⟩ := Rig.link (h.ready hj).fine (h.ready hi).fine (hz.eq e)
  exact ⟨r,p,q,hp,hq,g.pitch,t.symm,filter_all _ => fun u => (¡(ex rfl)).trans ((¡hx) u)⟩

/-! ## Reel mask changes -/

def Reel.trim (R : Reel) (b : Masks) : Reel :=
  { R with M := R.M * b }

def atGate (G : Grid) (b : Masks) (i : ℕ) (q : Phase) : ℝ :=
  b i (G.time i) (G.time (i+1)) q.1 q.2

omit [Scale] [Scene] in
theorem Reel.trim_gate (R : Reel) (b : Masks) (F : Sym) (i : ℕ) (q : Phase) :
    (R.trim b).gate F i q ↔ R.gate F i q ∧ atGate R.G b i q ≠ 0 :=
  (R.take i).gate_trim ..

structure Dye (p : Hy ℝ) (m : Hy Band) : Prop where
  mask : Mask p m
  nonneg : Ev (∀ s t x k, 0 ≤ m s t x k)

def Veil (p : Hy ℝ) (R : Hy Reel) (b : Hy Masks) : Prop :=
  ∀ i : Hy ℕ, Member R i → Dye p (b i)

namespace Dye

variable {m : Hy Band}

theorem one : Dye p 1 := ⟨Band.MaskAt.one,.of_forall (by intros; exact zero_le_one)⟩

theorem congr {n : Hy Band} (h : Dye p m) (he : Ev (m=n)) : Dye p n :=
  ⟨h.mask.congr he,filter_all _ => (¡he) ▸ (¡h.nonneg)⟩

theorem complement (h : Dye p m) : Mask p (1-m) := by
  refine mask_sub Band.MaskAt.one h.mask ?_
  intro K e s t x u ht
  filter_upwards [h.nonneg,h.mask.bounded ht] with _ hn g
  exact abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (sub_nonneg.mpr (le_of_abs_le g)),
    sub_le_self 1 (hn s t x (K • u))⟩

variable {s : ℝ} (hs : 0 < s) (he : Ev (s ≤ p))
include hs he

theorem tile (q : Hy Phase) : Dye p (tile s q).band :=
  ⟨(tile_mask hs q).mono ok he,.of_forall (by intro _ _ _ x k; exact stencil_nonneg s q (x,k))⟩

theorem mosaic (l : Hy (Finset Label)) : Dye p (mosaic s l) :=
  ⟨(mosaic_mask hs l).mono ok he,.of_forall (by
    intros
    rw [mosaic_eq]
    exact Finset.sum_nonneg (fun _ _ => ink_nonneg ..))⟩

end Dye

def tear (b : Masks) (i : ℕ) : Masks := (1 : Masks).diff b i

omit [Scale] [Scene] in
theorem tear_diff (M b : Masks) (i : ℕ) :
    M.diff (M*b) i = M * tear b i := by
  funext j
  unfold tear Masks.diff
  simp only [Pi.mul_apply]
  by_cases e : j=i
  · subst j
    rw [Masks.put_eq, Masks.put_eq, mul_sub, Pi.one_apply,mul_one]
  · rw [Masks.put_ne _ _ _ e,Masks.put_ne _ _ _ e]
    unfold Masks.splice
    split
    · rw [Pi.one_apply,mul_one]
    rfl

omit [Scale] [Scene] in
theorem tear_active (G : Grid) (b : Masks) (i : ℕ) (q : Phase) :
    atGate G (tear b i) i q = 1 - atGate G b i q := by
  unfold atGate tear Masks.diff
  rw [Masks.put_eq]
  rfl

omit [Scale] [Scene] in
theorem tear_next (G : Grid) (b : Masks) (i : ℕ) (q : Phase) :
    atGate G (tear b i) (i+1) q = atGate G b (i+1) q := by
  unfold atGate tear Masks.diff
  rw [Masks.put_ne _ _ _ (Nat.succ_ne_self i),Masks.splice, ite_eq_right (by omega)]

omit [Scale] [Scene] in
theorem tear_eq (R : Reel) (F : Sym) (b : Masks) (x y : V 3) :
    R.chain F x y - (R.trim b).chain F x y =
      ∑ i ∈ R.G.steps, (R.trim (tear b i)).chain F x y := by
  have e := (F.chain_site R.imp R.G).telescope R.M (R.M * b)
  simp only [tear_diff] at e
  change (F.chain R.M R.imp R.G - F.chain (R.M * b) R.imp R.G) x y = _
  rw [e,Finset.sum_apply,Finset.sum_apply]
  rfl

variable {b : Hy Masks}

theorem Veil.allows (g : Veil p R b) : AllowsAt p room b R.G :=
  fun i hi => (g i hi).mask

namespace Plays

variable (h : Plays p R)
include h

theorem trim (g : AllowsAt p room b R.G) : Plays p (R.trim b) :=
  ⟨h.good,fun i hi => mask_mul (h.allows i hi) (g i hi)⟩

theorem veil (g : Veil p R b) : Plays p (R.trim b) :=
  h.trim g.allows

theorem tear (g : Veil p R b) (hi : Member R i) : Plays p (R.trim (tear b i)) :=
  h.trim ((AllowsAt.one.splice g.allows i).put i (g i hi).complement)

theorem short_card : ↑R.G.steps.card ≲[powb] 1 := by
  simp only [Grid.steps,Nat.card_Ico]
  exact (h.good.length_sub motor.valid).mono sub_le_powb

theorem tear_live (hl : Live (R.chain film x y - (R.trim b).chain film x y)) :
    ∃ i : Hy ℕ, Member R i ∧ Live ((R.trim (Rig.tear b i)).chain film x y) :=
  (hl.congr (.of_forall (tear_eq R film b x y))).sum h.short_card
    (f := fun i => (R.trim (Rig.tear b i)).chain film x y)

end Plays

variable {q : Hy Phase}

theorem trim_pass (g : Passes ((R.trim b).take i) q) :
    Passes (R.take i) q ∧ Ev (atGate R.G b i q ≠ 0) :=
  pass_trim (m := b i) (T := R.take i) g

theorem active_pass (g : Passes ((R.trim (tear b i)).take i) q) :
    Passes (R.take i) q ∧ Ev (atGate R.G b i q ≠ 1) := by
  obtain ⟨p,e⟩ := trim_pass g
  exact ⟨p,e.mono fun e he => e (by rw [tear_active,he,sub_self])⟩

theorem next_pass (g : Passes ((R.trim (tear b i)).take (i+1)) q) :
    Passes (R.take (i+1)) q ∧ Ev (atGate R.G b (i+1) q ≠ 0) := by
  simpa only [tear_next] using trim_pass g

theorem Runs.pass (h : Runs R) (hl : Live (R.chain film x y)) (hi : Member R i) :
    ∃ q : Hy Phase, Passes (R.take i) q := by
  obtain ⟨z,w,l,-⟩ := h.extract hl (piece_of_member hi)
  obtain ⟨k,_,p,_,_⟩ := (h.ready hi).fine.fixed (l.eq (strip_one (.of_forall rfl)))
  exact ⟨(z,k),p⟩

/-! ## Pinning -/

def markAt (j : ℕ) (a : Band) : Masks :=
  (1 : Masks).put j a

omit [Scale] [Scene] in
theorem cut_eq (M : Masks) (j : ℕ) (a : Band) :
    cut M j a = M * markAt j a := by
  funext k
  rw [cut,Pi.mul_apply,markAt]
  by_cases e : k = j
  · subst k
    rw [Masks.put_eq,Masks.put_eq]
  · rw [Masks.put_ne _ _ _ e,Masks.put_ne _ _ _ e,Pi.one_apply,mul_one]

def Reel.pin (R : Reel) (j : ℕ) (s : ℝ) (n : Label) :=
  R.trim (markAt j (pane s n))

omit [Scale] [Scene] in
theorem Reel.pin_take (R : Reel) (j : ℕ) (s : ℝ) (n : Label) :
    (R.pin j s n).take j = (R.take j).pin s n := by
  change (R.take j).trim (markAt j (pane s n) j) = _
  rw [markAt,Masks.put_eq]
  rfl

variable {s : ℝ} {n : Hy Label}

theorem pin_cover (g : Passes ((R.pin i s n).take i) q) :
    Covers s (mark n) q := by
  simp only [Reel.pin_take] at g
  exact (pass_pin g).2

theorem Plays.pin (h : Plays p R) (i : Hy ℕ) (hs : 0 < s) (he : Ev (s ≤ p))
    (n : Hy Label) : Plays p (R.pin i s n) :=
  h.trim (AllowsAt.one.put i (Dye.tile hs he (mark n)).mask)

omit [Scale] [Scene] in
theorem Atlas.reel {t : Finset Label} {F : Sym} (h : Atlas s t F) (R : Reel)
    {i : ℕ} (hi : i ∈ R.G.steps) :
    R.chain F = ∑ n ∈ t, (R.pin i s n).chain F := by
  have e := h.chain R.M R.imp R.G hi
  simp only [cut_eq] at e
  exact e

theorem pin_partition (hs : 0 < s) (hi : Member R i) :
    Ev (R.chain film = ∑ n ∈ catalog s, (R.pin i s n).chain film) :=
  filter_all _ => (¡(atlas hs)).reel R ¡hi

theorem Live.pin_chain {E : Type} [NormedAddCommGroup E] [Module ℝ E]
    (f : Hy (SpK →ₗ[ℝ] E)) (hs : 0 < s) (hi : Member R i)
    (h : Live (f (R.chain film))) :
    ∃ n : Hy Label, Live (f ((R.pin i s n).chain film)) := by
  have e : Ev (f (R.chain film) = ∑ n ∈ catalog s, f ((R.pin i s n).chain film)) := by
    filter_upwards [pin_partition hs hi] with _ e
    rw [e,map_sum]
  obtain ⟨n,_,g⟩ := (h.congr e).sum (catalog_small s)
  exact ⟨n,g⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
