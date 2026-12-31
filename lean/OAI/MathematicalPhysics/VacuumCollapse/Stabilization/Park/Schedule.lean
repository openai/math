module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park.Goal
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park.Slit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park

open Stabilization

/-!
# Timing, contacts, and assembly of controller design

`Cut`: local conditions giving the geometry of `Slit.Setup`.
`Sparse`: arrange them on a sparse pilot, compatible with the
stabilization wiring. `assembly`: `API` from `Sparse.Frame.works`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching
open Stabilization.Branching

open Filter Set
open SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control.Design SmoothBranching.Stab.Pole
open scoped Topology

variable {n : ℕ}

/-!
## Cut-and-paste lemma for opening a gap

The untuned layout has slots `(block, channel)`. A gap connects
send slots `X` to read slots `Y` of the next block (cyclic).
Each new wire connects a Y to an X of its own block; to have
a wire template on this pair is an open condition.

`Raw` describes all *open* requirements at the layout where
all X's and all Y's of a block are duplicates. We prove that
after additionally splitting X-events, achieving off-diagonal freedom
in the gaps, and tuning diagonal near-hit links, we have `SetStage`.
-/

namespace Cut

open Stabilization.Branching.Stab.Port.Control.Design.Rig Slit Layer

abbrev Gap (n L : ℕ) := Layer.Slot n L

variable {L P : ℕ}

abbrev Next (j i : Gap n L) := i.1.val = j.1.val + 1

abbrev End (j i : Gap n L) := j.1 = Fin.last L ∧ i.1 = 0

def over (j : Gap n L) : Fin (L+1) :=
  if h : j.1 = Fin.last L then 0 else ⟨j.1.val+1,by have := Fin.val_last L; omega⟩

variable [Rig] {a b : Node} {E : Type}

def aim (P : ℕ) (Y : Slots n L) (j : Gap n L) (k : Fin n) : Node :=
  if j.1 = Fin.last L then echo P (Y (over j,k)) else Y (over j,k)

/-- Freedom of a (send,read) pair except for adjacent blocks the
term joining the gap. -/
structure Safe (P : ℕ) (j i : Gap n L) (a b : Node) : Prop where
  here : ¬Next j i → Quiet shell O a.ray b.ray
  later : ¬End j i → Later shell O P a.ray b.ray
  more : Later shell O P a.ray (echo P b).ray
  prev : Later shell O P b.ray a.ray

/-- The A,C pair of an old wire. -/
def point (v : Trip) : Bool → Node
  | false => v .A
  | true => v .C

structure Loose (P : ℕ) (v : E → Trip) (X : Slots n L) : Prop where
  same (j i) : j.1 ≠ i.1 → Date (X j) (X i)
  mixed (j e r) : Apart shell O P (X j).ray (point (v e) r).ray

structure Raw (P : ℕ) (v : E → Trip) (X Y : Slots n L) : Prop where
  x : Loose P v X
  y : Loose P v Y
  safe (j i) : Safe P j i (X j) (Y i)
  can (j i) : j.1 = i.1 → Pilot.Can P (Y i) (X j)

variable {X Y : Slots n L} {v : E → Trip} {j i : Gap n L}

/-! ### On-axis pairs -/

lemma aim_next (h : Next j i) : aim P Y j i.2 = Y i := by
  have ne : j.1 ≠ Fin.last L := by unfold Next at h; have := Fin.val_last L; omega
  have eq : over j = i.1 := by rw [over, dite_eq_right ne]; exact Fin.ext h.symm
  rw [aim, ite_eq_right ne, eq]

lemma aim_end (h : End j i) : aim P Y j i.2 = echo P (Y i) := by
  have eq : over j = i.1 := by rw [over, dite_eq_left h.1]; exact h.2.symm
  rw [aim, ite_eq_left h.1, eq]

lemma later_of (h : Later shell O P a.ray (echo P b).ray)
    (f : Free shell O a.ray (echo P b).ray) : Later shell O P a.ray b.ray := by
  rw [later_iff] at *
  rintro (_|_|k) hk
  · omega
  · simpa
  · rw [show (k+1+1)*P = P + (k+1)*P by ring, echo_add]
    exact h _ (Nat.succ_pos _)

lemma Safe.clear (h : Safe P j i a (Y i))
    (free : i.2 ≠ j.2 → Free shell O a.ray (aim P Y j i.2).ray) :
    Clear P j i a (Y i) where
  here ns := by
    by_cases hn : Next j i
    · rw [← aim_next (P := P) (Y := Y) hn]
      exact Or.inl (free fun e => ns ⟨hn,e⟩)
    exact h.here hn
  later nw := by
    by_cases he : End j i
    · refine later_of h.more ?_
      rw [← aim_end he]
      exact free fun e => nw ⟨he.1,he.2,e⟩
    exact h.later he
  later_echo _ := h.more

lemma Safe.apart (h : Safe P j i a (Y i))
    (free : Free shell O a.ray (aim P Y j i.2).ray) :
    Apart shell O P a.ray (Y i).ray where
  here := by
    by_cases hn : Next j i
    · rw [aim_next hn] at free; exact Or.inl free
    exact h.here hn
  next := by
    by_cases he : End j i
    · rw [aim_end he] at free; exact later_of h.more free
    exact h.later he
  prev := h.prev

lemma tuned {s : ℝ} (gain : s * direct a (aim P Y j j.2) = 1) :
    Tuned P j i a (Y i) s where
  now h := by rw [← aim_next (P := P) (Y := Y) h.1,h.2]; exact gain
  delayed h := by rw [← aim_end (j := j) ⟨h.1,h.2.1⟩,h.2.2]; exact gain

lemma Raw.admit (h : Raw P v X Y) (i) :
    Admitted shell O (X i) ∧ Admitted shell O (Y i) := by
  obtain ⟨w,m,r,t⟩ := h.can i i rfl
  rw [← r, ← t]
  exact ⟨(m.ready _).toAdmitted,(m.ready _).toAdmitted⟩

/-! ### Openness -/

lemma c_echo (P : ℕ) : Continuous (echo P) :=
  (continuous_fst.add continuous_const).prodMk continuous_snd

lemma c_aim (P : ℕ) (j : Gap n L) (k : Fin n) :
    Continuous (fun Y => aim P Y j k) := by
  unfold aim
  split
  · exact (c_echo P).comp (continuous_apply _)
  · exact continuous_apply _

section

variable [OK] {U : Type} {l : Filter U} {A B : U → Node}

lemma near_date (h : Date a b) (ta : Tendsto A l (𝓝 a)) (tb : Tendsto B l (𝓝 b)) :
    ∀ᶠ u in l, Date (A u) (B u) := by
  have x := (ray_cts.tendsto a).comp ta
  have y := (ray_cts.tendsto b).comp tb
  rcases h with h|h
  · exact ((x.prodMk_nhds y).eventually (OK.dance.ordered_nhds h)).mono fun _ => Or.inl
  · exact ((y.prodMk_nhds x).eventually (OK.dance.ordered_nhds h)).mono fun _ => Or.inr

lemma Safe.near (h : Safe P j i a b) (ta : Tendsto A l (𝓝 a)) (tb : Tendsto B l (𝓝 b)) :
    ∀ᶠ u in l, Safe P j i (A u) (B u) := by
  have x := (ray_cts.tendsto a).comp ta
  have y := (ray_cts.tendsto b).comp tb
  have z := ((ray_cts.comp (c_echo P)).tendsto b).comp tb
  have g := eventually_all.mpr fun hn =>
    (x.prodMk_nhds y).eventually (OK.dance.quiet_nhds (h.here hn))
  have k := eventually_all.mpr fun hn =>
    (x.prodMk_nhds y).eventually (OK.dance.later_nhds (h.later hn))
  filter_upwards [g,k, (x.prodMk_nhds z).eventually (OK.dance.later_nhds h.more),
    (y.prodMk_nhds x).eventually (OK.dance.later_nhds h.prev)]
    with _ q m s t
  exact ⟨q,m,s,t⟩

lemma near_can [Node.Theory] (h : Pilot.Can P a b)
    (ta : Tendsto A l (𝓝 a)) (tb : Tendsto B l (𝓝 b)) :
    ∀ᶠ u in l, Pilot.Can P (A u) (B u) := by
  obtain ⟨w,t,rfl,rfl⟩ := h
  obtain ⟨_,hd,_,he,_,hf,m⟩ := tripBox t.toPosture.near
  have forward := OK.dance.forward t.ab he
  rw [t.bc] at forward
  filter_upwards [ta hd,tb hf,(ta.prodMk_nhds ((event_cts.tendsto _).comp tb)).eventually forward]
    with u hv hw ⟨_,g,hit,e⟩
  exact ⟨_,⟨m hv g hw,hit,e⟩,rfl,rfl⟩

variable [Finite E] {X' Y' : U → Slots n L}

lemma Loose.near (h : Loose P v X) (tx : Tendsto X' l (𝓝 X)) :
    ∀ᶠ u in l, Loose P v (X' u) := by
  have x := tendsto_pi_nhds.mp tx
  have g := eventually_all.mpr fun j => eventually_all.mpr fun i =>
    eventually_all.mpr fun ne => near_date (h.same j i ne) (x j) (x i)
  have k := eventually_all.mpr fun j => eventually_all.mpr fun e =>
    eventually_all.mpr fun r =>
      (((ray_cts.tendsto _).comp (x j)).prodMk_nhds tendsto_const_nhds).eventually
        (OK.dance.apart_nhds (h.mixed j e r))
  exact (g.and k).mono fun _ ⟨s,m⟩ => ⟨s,m⟩

lemma Raw.near [Node.Theory] (h : Raw P v X Y)
    (tx : Tendsto X' l (𝓝 X)) (ty : Tendsto Y' l (𝓝 Y)) :
    ∀ᶠ u in l, Raw P v (X' u) (Y' u) := by
  have x := tendsto_pi_nhds.mp tx
  have y := tendsto_pi_nhds.mp ty
  have g := eventually_all.mpr fun j => eventually_all.mpr fun i =>
    (h.safe j i).near (x j) (y i)
  have k := eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun e =>
    near_can (h.can j i e) (y i) (x j)
  filter_upwards [h.x.near tx,h.y.near ty,g,k] with _ hx hy s c
  exact ⟨hx,hy,s,c⟩

end

/-! ### Post-tune assembly -/

lemma put_event {a' b' : Node} (h : Preview a b) (ma : a'.ray ∈ O) (mb : b'.ray ∈ O)
    (x : a'.event = a.event) (y : b'.event = b.event) : Preview a' b' := by
  rcases h with (h|h)|h
  · exact Or.inl (.inl ⟨ma,mb,show Earlier _ a'.event b'.event by rw [x,y]; exact h.earlier⟩)
  · exact Or.inl (.inr ⟨mb,ma,show Earlier _ b'.event a'.event by rw [x,y]; exact h.earlier⟩)
  · exact Or.inr (by rw [x,y,h])

lemma to_point {w : Trip} (h : Template P w) (i : Peg) :
    ∃ r, (w i).event = (point w r).event := by
  cases i
  · exact ⟨false,rfl⟩
  · exact ⟨true,h.bc⟩
  · exact ⟨true,rfl⟩

lemma preview_template {w z : Trip} (h : Template P w) (k : Template P z)
    (p : ∀ r s, Preview (point w r) (point z s)) (i j : Peg) : Preview (w i) (z j) := by
  obtain ⟨_,x⟩ := to_point h i
  obtain ⟨_,y⟩ := to_point k j
  exact put_event (p ..) (h.ready i).mem (k.ready j).mem x y

lemma raw_stage [Fintype E] {f : E → ℝ} {s : Gap n L → ℝ}
    (c : Charted P v f) (h : Raw P v X Y)
    (xx : ∀ j i, Preview (X j) (X i))
    (yy : ∀ j i, Preview (Y j) (Y i))
    (free : ∀ j k, Free shell O (X j).ray (aim P Y j k).ray)
    (gain : ∀ j, s j * direct (X j) (aim P Y j j.2) = 1) :
    SetStage P v X Y s := by
  choose w hw a b using (fun e => h.can _ _ (same_block e).symm)
  have xy (j i) := (h.safe j i).apart (free j _)
  have mix (e g r t) : Quiet shell O (point (w e) r).ray (point (v g) t).ray := by
    cases r
    · rw [point, a]; exact (h.y.mixed ..).here
    · rw [point, b]; exact (h.x.mixed ..).here
  refine ⟨⟨Sum.elim v w, ⟨?_,?_⟩, funext (Sum.rec (fun _ => rfl) a),
    funext (Sum.rec (fun _ => rfl) b)⟩, ?_, fun j _ => tuned (gain j),
    fun j => left_ne_zero_of_mul_eq_one (gain j)⟩
  · exact Sum.rec c.slate.each hw
  · rintro (e|e) (g|g) ne
    · exact c.slate.preview (ne ∘ congrArg _)
    · exact preview_template (c.slate.each e) (hw g)
        (fun _ _ => preview_of_quiet (mix ..).symm)
    · exact preview_template (hw e) (c.slate.each g)
        (fun _ _ => preview_of_quiet (mix ..))
    · refine preview_template (hw e) (hw g) ?_
      rintro (_|_) (_|_) <;> simp only [Sum.elim_inr, point, a, b]
      · exact yy ..
      · exact preview_of_quiet (xy ..).symm.here
      · exact preview_of_quiet (xy ..).here
      · exact xx ..
  · rintro (e|e) (g|g)
    · exact c.apart ..
    · exact (h.y.mixed _ e true).symm
    · exact h.x.mixed _ g false
    · exact xy ..

end Cut

/-!
## Splitting the seed gaps

Starting with gaps with one contact hit each, split into
n channels per gap. The first move varies directions on
the receiving side, preserving events: the off-diagonal
pairs can't hit by uniqueness. On the sending side split
events vertically so the final tuning can move events
freely while preserving comparability.
-/

namespace Cut

open Stabilization.Branching.Stab.Port.Control.Design.Rig Slit Layer

variable {L P : ℕ} {X Y : Slots n L} {E : Type} {v : E → Trip}

section

variable [Rig]

structure Seed (P : ℕ) (v : E → Trip) (X Y : Slots n L) : Prop extends Raw P v X Y where
  hit (j) : Hits shell O (X j) (aim P Y j j.2)
  dup_x (j i) : j.1 = i.1 → X j = X i
  dup_y (j i) : j.1 = i.1 → Y j = Y i

structure Split (P : ℕ) (v : E → Trip) (X Y : Slots n L) : Prop extends Raw P v X Y where
  hit (j) : Hits shell O (X j) (aim P Y j j.2)
  xd (j i) : j ≠ i → Date (X j) (X i)
  yp (j i) : Preview (Y j) (Y i)
  off (j k) : k ≠ j.2 → Free shell O (X j).ray (aim P Y j k).ray

end

/-! ### Seed to split -/

lemma choose_momentum (y : Fin n → Node) (U : Fin n → Set Node) (u : ∀ i, U i ∈ 𝓝 (y i)) :
    ∃ z : Fin n → Node, (∀ i, z i ∈ U i ∧ (z i).event = (y i).event) ∧
      Function.Injective (fun i => dir (z i).p) := by
  induction n with
  | zero => exact ⟨y, finZeroElim, fun {i} => i.elim0⟩
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := ih _ _ (fun i => u i.succ)
    let f (p) : Node := ((y 0).event, p, (y 0).2.2)
    have t : Tendsto f (𝓝 (y 0).p) (𝓝 (y 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    have g := eventually_all.mpr fun i => momentum (dir (z i).p)
    have d := mem_closure_iff_frequently.mp (dense_of_mem_residual g (y 0).p)
    obtain ⟨p,m,ne⟩ := frequently_iff.mp d (t (u 0))
    refine ⟨Fin.cons (f p) z, Fin.cases ⟨m,rfl⟩ hz, ?_⟩
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (ne _ e).elim
    · exact (ne _ e.symm).elim
    · exact congrArg _ (h e)

lemma y_split (Y : Slots n L) : ∃ᶠ Z in 𝓝 Y,
    (∀ j, (Z j).event = (Y j).event) ∧ ∀ b, Function.Injective (fun k => dir (Z (b,k)).p) := by
  intro hn
  obtain ⟨U,u,h⟩ := gridBox hn
  choose z hz inj using fun b => choose_momentum _ _ (fun k => u (b,k))
  exact h (fun j => z j.1 j.2) (fun j => (hz ..).1) ⟨fun _ => (hz ..).2, inj⟩

variable [Rig] [OK] {a b : Node}

lemma dated {x : V 4} {r t : ℝ} (ma : a.ray ∈ O) (mb : b.ray ∈ O)
    (ea : a.event = x + tx r 0) (eb : b.event = x + tx t 0)
    (ne : r ≠ t) : Date a b := by
  have same : sp b.event = sp a.event := by rw [ea,eb,sp_add,sp_add,sp_tx,sp_tx]
  rcases ne.lt_or_gt with h|h
  · exact Or.inl ⟨ma,mb,OK.dance.vertical (OK.dance.tube ma).le same
      (show a.event 0 < b.event 0 by rw [ea,eb]; simpa)⟩
  · exact Or.inr ⟨mb,ma,OK.dance.vertical (OK.dance.tube mb).le same.symm
      (show b.event 0 < a.event 0 by rw [ea,eb]; simpa)⟩

lemma dodge {c : Node} (h : Hits shell O a b) (mc : Admitted shell O c)
    (e : b.event = c.event) (ne : dir c.p ≠ dir b.p) :
    Free shell O a.ray c.ray :=
  miss h.src mc ⟨h.src.mem,mc.mem,show Earlier _ a.event c.event by rw [← e]; exact h.earlier⟩
    fun k => ne ((OK.dance.uniq k h rfl e.symm).mp rfl)

lemma Seed.spread [Finite E] [Node.Theory] (h : Seed P v X Y) :
    ∃ W Z : Slots n L, Split P v W Z := by
  have near : ∀ᶠ p in 𝓝 (X,Y), Raw P v p.1 p.2 :=
    h.toRaw.near continuousAt_fst continuousAt_snd
  obtain ⟨U,u,V,g,f⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨S,s,k⟩ := gridBox u
  let e (j : Gap n L) (t : ℝ) := (X j).event + tx (t*j.2.val) 0
  have te (j) : Tendsto (e j) (𝓝 0) (𝓝 (X j).event) := by
    have c : Continuous (e j) := continuous_const.add ((txCLE 3).continuous.comp
      ((continuous_id.mul continuous_const).prodMk continuous_const))
    simpa [e] using c.tendsto 0
  have back := eventually_all.mpr fun j =>
    ((((c_aim P j j.2).tendsto Y).comp (continuous_fst.tendsto (Y,(0:ℝ)))).prodMk_nhds
      ((te j).comp continuousAt_snd)).eventually (OK.dance.backward (h.hit j) (s j))
  obtain ⟨_,v₁,_,v₂,q⟩ := mem_nhds_prod_iff.mp back
  obtain ⟨Z,⟨zv,m⟩,ez,inj⟩ := frequently_iff.mp (y_split Y) (inter_mem g v₁)
  obtain ⟨t,mt,nt⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds v₂)
    (self_mem_nhdsWithin (s := {0}ᶜ)))
  have chooseW : ∀ j, ∃ a ∈ S j, Hits shell O a (aim P Z j j.2) ∧ a.event = e j t :=
    q (a := (Z,t)) ⟨m,mt⟩
  choose W w hit ew using chooseW
  have raw : Raw P v W Z := f (a := (W,Z)) ⟨k W w,zv⟩
  have same j i (e' : j.1 = i.1) : (Z j).event = (Z i).event := by rw [ez,ez,h.dup_y _ _ e']
  refine ⟨W,Z,raw,hit,?_,?_,?_⟩
  · intro j i ji
    rcases eq_or_ne j.1 i.1 with g|g
    · have w' := ew j
      unfold e at w'
      rw [h.dup_x _ _ g] at w'
      refine dated (hit j).src.mem (hit i).src.mem w' (ew i) (fun eq => ji (Prod.ext g ?_))
      exact Fin.ext (by exact_mod_cast mul_left_cancel₀ (show t ≠ 0 from nt) eq)
    exact raw.x.same _ _ g
  · intro j i
    rcases eq_or_ne j.1 i.1 with g|g
    · exact Or.inr (same _ _ g)
    exact Or.inl (raw.y.same _ _ g)
  · intro j k ne
    have ok := (raw.admit (over j,k)).2
    have e' := same (over j,j.2) (over j,k) rfl
    have d := (inj (over j)).ne ne
    apply dodge (hit j)
    · unfold aim; split
      · exact admit_echo ok _
      · exact ok
    · unfold aim; split
      · exact congrArg (· + _) e'
      · exact e'
    · unfold aim; split <;> exact d

/-! ### Split to setup -/

lemma tune (h : Hits shell O a b) :
    ∃ᶠ p in 𝓝 (a,(0:ℝ)), Free shell O p.1.ray b.ray ∧ p.2 * direct p.1 b = 1 := by
  intro hn
  obtain ⟨_,u,V,v,bad⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨M,m⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (tendsto_inv_atTop_zero.eventually v))
  obtain ⟨c,uc,f,k⟩ := frequently_iff.mp
    (OK.sound.tune h.src h.dst h.earlier h.contact M one_ne_zero) u
  rw [one_mul] at k
  obtain ⟨pos,z⟩ := m (direct c b) k.le
  exact bad (a := (c,_)) ⟨uc,z⟩ ⟨f,inv_mul_cancel₀ pos.ne'⟩

lemma tune_all (h : Split P v X Y) :
    ∃ᶠ p in 𝓝 (X,(0 : Gap n L → ℝ)), ∀ j,
      Free shell O (p.1 j).ray (aim P Y j j.2).ray ∧ p.2 j * direct (p.1 j) (aim P Y j j.2) = 1 :=
  have c : Continuous (fun f : Gap n L → Node × ℝ => ((fun j => (f j).1),fun j => (f j).2)) :=
    (continuous_pi fun j => (continuous_apply j).fst).prodMk
      (continuous_pi fun j => (continuous_apply j).snd)
  (c.tendsto (fun j => (X j,0))).frequently (gridPath (fun j => tune (h.hit j)))

variable [Node.Theory] [Fintype E] {f : E → ℝ}

lemma Split.setup (h : Split P v X Y) (pos : 0 < P) (c : Charted P v f) :
    Setup P v f X Y where
  pos := pos
  old := c
  x_ok j := (h.toRaw.admit j).1
  y_ok i := (h.toRaw.admit i).2
  clear j i := (h.safe j i).clear (h.off j i.2)
  x_old j e := h.x.mixed j e false
  old_y e i := (h.y.mixed i e true).symm
  tune := by
    have t := continuous_fst.tendsto (X,(0 : Gap n L → ℝ))
    have x := tendsto_pi_nhds.mp t
    have d := eventually_all.mpr fun j => eventually_all.mpr fun i =>
      eventually_all.mpr fun ne => near_date (h.xd j i ne) (x j) (x i)
    have g := eventually_all.mpr fun j => eventually_all.mpr fun k =>
      eventually_all.mpr fun ne =>
        (((ray_cts.tendsto _).comp (x j)).prodMk_nhds tendsto_const_nhds).eventually
          (OK.dance.free_nhds (h.off j k ne))
    have r := h.toRaw.near t tendsto_const_nhds
    refine ((tune_all h).and_eventually (r.and (d.and g))).mono ?_
    rintro p ⟨hit,raw,d',g'⟩
    refine raw_stage c raw ?_ h.yp ?_ (fun j => (hit j).2)
    · intro j i; rcases eq_or_ne j i with rfl|ne
      · exact Or.inr rfl
      · exact Or.inl (d' j i ne)
    · intro j k; rcases eq_or_ne k j.2 with rfl|ne
      · exact (hit j).1
      · exact g' j k ne

lemma Seed.done (h : Seed P v X Y) (pos : 0 < P) (c : Charted P v f)
    {tol : ℝ} (ht : 0 < tol) : Done n P tol := by
  obtain ⟨_,_,s⟩ := h.spread
  exact (s.setup pos c).done ht

end Cut

/-!
## A coarsening of the pilot

Keep the stabilization layout of SB's Pilot but take blocks on a much
sparser schedule. Each new pilot block has length `2*D`:
* slot 0: reads for the new wires;
* slot 1: a whole old pilot block;
* slot 2 (just before next block): sends for new wires.

A single contact pair sits at the slot 2 to slot 0 seam. Choose the pair
before sparsing the pilot so no condition on its duration is required.
-/

namespace Sparse

open Stabilization.Branching.Stab.Port.Control.Design.Rig Cut

/-! ### Coarsening -/

variable [Rig]

def place (d i : ℕ) := (2*i+1)*d

lemma before_place {d i j : ℕ} {s t : Design.Slot} (hd : 0 < d) (h : Before i s j t) :
    Before (place d i) s (place d j) t :=
  h.imp (fun h => Nat.mul_lt_mul_of_pos_right (by omega) hd)
    (fun h => ⟨congrArg (place d) h.1,h.2⟩)

variable [OK] [Node.Theory]

lemma li_send (p : Pilot) (i : ℕ) :
    LinearIndependent ℝ (fun z => send (p.node i (.inr z))) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  rw [show p.node i = fun z => echo (i*p.len) (p.node 0 z) from
    funext (p.echoes i)] at h
  simp only [echo,period_int,send_shift (p.admitted ..),← map_smul,← map_sum] at h
  exact Fintype.linearIndependent_iff.mp p.input g
    ((Rig.R.A ^ (-((i*p.len : ℕ):ℤ))).injective (h.trans (map_zero _).symm))

lemma li_recv (p : Pilot) (i : ℕ) :
    LinearIndependent ℝ (fun z => recv (p.node i (.inl z))) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  rw [show p.node i = fun z => echo (i*p.len) (p.node 0 z) from funext (p.echoes i)] at h
  apply Fintype.linearIndependent_iff.mp p.output g
  apply rad_eq_zero.mp
  rw [← sq_eq_zero_iff, rad_sq]
  suffices ∀ x, (∑ z, g z • recv (p.node 0 (.inl z))) ⬝ᵥ x = 0 from this _
  intro x
  obtain ⟨v,rfl⟩ := (Rig.R.A ^ ((i*p.len : ℕ):ℤ)).surjective x
  simpa only [sum_dotProduct,smul_dotProduct,echo,period_int,recv_shift (p.admitted ..),
    zero_dotProduct] using congrArg (· ⬝ᵥ v) h

def stretch (p : Pilot) {m : ℕ} (hm : 0 < m) : Pilot where
  len := 2*(m*p.len)
  pos := by have := p.pos; positivity
  node i := p.node (place m i)
  shift i k s := by
    rw [show place m (i+k) = place m i + k*2*m by unfold place; ring, p.shift]
    simp only [mul_assoc]
  ready {i n} hi s := by
    rw [← mul_assoc, ← mul_assoc]
    exact p.ready (Nat.mul_lt_mul_of_pos_right (by omega) hm) s
  apart h := p.apart (before_place hm h)
  targets h := p.targets (Nat.mul_le_mul_right _ (by omega))
  input := li_send ..
  output := li_recv ..

/-! ### Seam pair -/

lemma early (o : O.Nonempty) : ∃ a, Admitted shell O a ∧ a.time < -1 := by
  obtain ⟨z,hz⟩ := o
  obtain ⟨a,ha,_⟩ := OK.dance.exists_admitted hz
  obtain ⟨k,hk⟩ := (period_top.eventually (eventually_gt_atTop (a.time+1))).exists
  refine ⟨_,OK.dance.admitted_shift ha (-k),?_⟩
  rw [time_shift, Int.cast_neg, neg_mul, ← period_int]
  linarith

omit [Node.Theory] in
lemma aim_at {a b : Node} (ma : Admitted shell O a) (mb : Admitted shell O b) :
    ∃ᶠ x in 𝓝 a, ∀ᶠ k in atTop, Targets shell O x (echo k b).event :=
  (OK.dance.audience ma (countable_singleton b.event)
    (singleton_subset_iff.mpr ⟨b.ray,mb.mem,rfl⟩)).mono fun _ h => h.2 _ rfl

lemma seam (o : O.Nonempty) :
    ∃ x y, Hits shell O x y ∧ x.time < -1 ∧ 1 < y.time ∧
      ∀ᶠ k in atTop, Targets shell O y (echo k x).event := by
  obtain ⟨z,mz,tz⟩ := early o
  obtain ⟨a,h,ta⟩ :=
    ((aim_at mz mz).and_eventually ((time_cts.tendsto _).eventually (gt_mem_nhds tz))).exists
  obtain ⟨k,⟨b,hit,e⟩,t⟩ :=
    (h.and (period_top.eventually (eventually_gt_atTop (1-z.time)))).exists
  have tb : 1 < b.time := by
    rw [Node.time, e, ← Node.time, echo_time]
    linarith
  have back := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (OK.dance.backward hit univ_mem)
  obtain ⟨y,target,ty,x,_,xy,event⟩ := ((aim_at hit.dst hit.src).and_eventually
    (((time_cts.tendsto _).eventually (lt_mem_nhds tb)).and back)).exists
  change x.event = a.event at event
  refine ⟨x,y,xy,by rw [Node.time,event]; exact ta,ty,?_⟩
  change ∀ᶠ j in atTop, Targets shell O y (x.event + tx (period j) 0)
  rw [event]
  exact target

/-! ### Frame -/

def stamp (D i : ℕ) := echo (i*D)

def Clear (S : Set Node) (D : ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ i j, i < j →
    Free shell O (stamp D i a).ray (stamp D j b).ray

structure Frame where
  p : Pilot
  D : ℕ
  len : p.len = 2*D
  S : Set Node
  clear : Clear S D
  x : Node
  y : Node
  mx : x ∈ S
  my : y ∈ S
  hit : Hits shell O x y
  rx : Ready shell O p.len (stamp D 2 x)
  ry : Ready shell O p.len y
  target : Targets shell O y (stamp D 2 x).event
  old (i s) : ∃ a ∈ S, p.node i s = stamp D (2*i+1) a

omit [Node.Theory] in
lemma clear_top {S : Set Node} (fin : S.Finite)
    (adm : ∀ a ∈ S, Admitted shell O a) : ∀ᶠ D in atTop, Clear S D := by
  apply fin.eventually_all.mpr
  intro a ma
  apply fin.eventually_all.mpr
  intro b mb
  obtain ⟨_,u,_,v,g⟩ := OK.dance.long (adm a ma).mem (adm b mb).mem
  obtain ⟨k,h⟩ := eventually_atTop.mp g
  refine (eventually_ge_atTop k).mono fun D le i j lt => ?_
  obtain ⟨l,dl,e⟩ := Schedule.gap D lt
  rw [stamp,stamp,e,echo_add]
  exact free_echo (h l (le.trans dl) _ (mem_of_mem_nhds u) _ (mem_of_mem_nhds v)) _

omit [Rig] [OK] [Node.Theory] in
lemma mul_top {p : ℕ} (hp : 0 < p) : Tendsto (fun m => m*p) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hp) tendsto_id

theorem frame (o : O.Nonempty) : Nonempty Frame := by
  obtain ⟨p⟩ := pilot_exists
  obtain ⟨x,y,h,tx,ty,g⟩ := seam o
  let S := insert x (insert y (range (p.node 0)))
  have clear : ∀ᶠ D in atTop, Clear S D := by
    refine clear_top (((finite_range _).insert _).insert _) ?_
    rintro a (rfl|rfl|⟨s,rfl⟩)
    · exact h.src
    · exact h.dst
    · exact p.admitted 0 s
  have t := period_top.eventually ((eventually_gt_atTop (1-x.time)).and
    (eventually_gt_atTop (y.time+1)))
  have d : Tendsto (fun D : ℕ => 2*D) atTop atTop := by
    simp only [mul_comm 2]; exact mul_top (by decide)
  obtain ⟨m,pos,c,target,t₁,t₂⟩ := ((eventually_gt_atTop 0).and
    ((mul_top p.pos).eventually (clear.and (d.eventually (g.and t))))).exists
  refine ⟨stretch p pos,m*p.len,rfl,S,c,x,y,.inl rfl,.inr (.inl rfl),h,
    ⟨admit_echo h.src _,?_⟩,⟨h.dst,ty,?_⟩,target,?_⟩
  · change _ ∈ Ioo 1 (period (2*(m*p.len))-1)
    rw [stamp,echo_time]
    constructor <;> linarith
  · change y.time < period (2*(m*p.len))-1
    linarith
  · intro i s
    refine ⟨p.node 0 s,.inr (.inr ⟨s,rfl⟩),?_⟩
    rw [stamp, ← mul_assoc]
    exact p.echoes _ s

end Sparse

/-!
## Scheduling

This combines the original stabilized ideal wiring of SB on the sparse
pilot with new wires in every block through an arbitrarily large number
of blocks. The new layout is built by repeating the single seam pair.
-/

namespace Sparse.Frame

open Stabilization.Branching.Stab.Port.Control.Design.Rig Cut Stabilization.Branching.Stab.Port.Control.Design.Peg

variable [Rig] (r : Frame) {a b : Node} {i j L N : ℕ}

def span (N : ℕ) := N*r.p.len

lemma stamp_echo (i j : ℕ) (a : Node) :
    echo (r.span j) (stamp r.D i a) = stamp r.D (i + 2*j) a := by
  rw [span,r.len,stamp,stamp,← echo_add,mul_comm 2 j,add_mul,mul_assoc]

lemma quiet (ha : a ∈ r.S) (hb : b ∈ r.S) (ne : i ≠ j) :
    Quiet shell O (stamp r.D i a).ray (stamp r.D j b).ray :=
  ne.lt_or_gt.imp (r.clear _ ha _ hb _ _) (r.clear _ hb _ ha _ _)

lemma later (ha : a ∈ r.S) (hb : b ∈ r.S) (lt : i < j + 2*N) :
    Later shell O (r.span N) (stamp r.D i a).ray (stamp r.D j b).ray := by
  rw [Slit.later_iff]
  intro k hk
  rw [show k*r.span N = r.span (k*N) from (mul_assoc ..).symm,r.stamp_echo]
  exact r.clear _ ha _ hb _ _ (by have := Nat.le_mul_of_pos_left N hk; omega)

lemma apart (ha : a ∈ r.S) (hb : b ∈ r.S) (ne : i ≠ j)
    (lt : i < j + 2*N) (gt : j < i + 2*N) :
    Apart shell O (r.span N) (stamp r.D i a).ray (stamp r.D j b).ray :=
  ⟨r.quiet ha hb ne,r.later ha hb lt,r.later hb ha gt⟩

def X (j : Gap n L) := stamp r.D (2*(j.1.val+1)) r.x
def Y (i : Gap n L) := stamp r.D (2*i.1.val) r.y

lemma safe (j i : Gap n L) :
    Safe (r.span (L+1)) j i (r.X j) (r.Y i) where
  here h := r.quiet r.mx r.my (by unfold Next at h; omega)
  later h := r.later r.mx r.my (by
    by_contra! g
    exact h ⟨Fin.ext (by rw [Fin.val_last]; omega), Fin.ext (by rw [Fin.val_zero]; omega)⟩)
  more := by
    rw [Y,r.stamp_echo]
    exact r.later r.mx r.my (by omega)
  prev := r.later r.my r.mx (by omega)

lemma over_hit [OK] [Node.Theory] (j : Gap n L) :
    Hits shell O (r.X j) (aim (r.span (L+1)) r.Y j j.2) := by
  have h : aim (r.span (L+1)) r.Y j j.2 = stamp r.D (2*(j.1.val+1)) r.y := by
    by_cases e : j.1 = Fin.last L
    · simp [aim,over,e,Y,r.stamp_echo]
    · simp [aim,over,e,Y]
  rw [h,X,stamp,echo,echo,period_int]
  exact OK.dance.hits_shift r.hit _

def Inside {E : Type} (N : ℕ) (v : E → Trip) :=
  ∀ e t, ∃ k, k < N ∧ ∃ s, point (v e) t = r.p.node k s

lemma loose {E : Type} {v : E → Trip} (inside : r.Inside (L+1) v)
    (ha : a ∈ r.S) {d : ℕ} (hd : d ≤ 1) :
    Loose (r.span (L+1)) v (fun j : Gap n L => stamp r.D (2*(j.1.val+d)) a) where
  same j i ne := (r.quiet ha ha (by omega)).imp (·.toOrdered) (·.toOrdered)
  mixed j e t := by
    obtain ⟨k,hk,s,m⟩ := inside e t
    obtain ⟨b,hb,g⟩ := r.old k s
    rw [m,g]
    exact r.apart ha hb (by omega) (by omega) (by omega)

def Seat (N : ℕ) :=
  ∀ i < N, Pilot.Can (r.span N) (stamp r.D (2*i) r.y) (stamp r.D (2*(i+1)) r.x)

lemma seed [OK] [Node.Theory] {E : Type} {v : E → Trip} (inside : r.Inside (L+1) v)
    (seat : r.Seat (L+1)) : Seed (r.span (L+1)) v (r.X (n := n) (L := L)) r.Y where
  x := by unfold X; exact r.loose inside r.mx le_rfl
  y := by
    unfold Y
    simpa only [Nat.add_zero] using r.loose (n := n) inside r.my (Nat.zero_le _)
  safe := r.safe
  can j i ji := by rw [X,ji]; exact seat _ i.1.isLt
  hit := r.over_hit
  dup_x _ _ e := by unfold X; rw [e]
  dup_y _ _ e := by unfold Y; rw [e]

lemma span_top : Tendsto r.span atTop atTop := mul_top r.p.pos

section

variable [OK] [Node.Theory]

lemma repeat_ready (ha : Ready shell O r.p.len a) (hi : i < N) :
    Ready shell O (r.span N) (echo (r.span i) a) := by
  refine ⟨admit_echo ha.toAdmitted _,?_⟩
  rw [span,span,echo_time,period_mul]
  change 1 < _ ∧ _ < period _ - 1
  rw [period_mul]
  have pos := period_pos r.p.pos
  refine ⟨ha.window.1.trans_le (le_add_of_nonneg_right (by positivity)),?_⟩
  have lt : a.time < period r.p.len - 1 := ha.window.2
  have le : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  linarith only [lt, mul_le_mul_of_nonneg_right le pos.le]

lemma seat_top : ∀ᶠ N in atTop, r.Seat N := by
  obtain ⟨b,h,e⟩ := r.target
  let w := trip r.y b (stamp r.D 2 r.x)
  have mem (s) : (w s).ray ∈ O := by
    cases s
    · exact h.src.mem
    · exact h.dst.mem
    · exact r.rx.mem
  have l := eventually_all.mpr fun s => eventually_all.mpr fun t =>
    r.span_top.eventually (OK.dance.eventually_later (mem s) (mem t))
  filter_upwards [l] with N later i hi
  have l' (s t) : Later shell O (r.span N) (echo (r.span i) (w s)).ray
      (echo (r.span i) (w t)).ray := by
    rw [echo,echo,period_int]
    exact OK.dance.later_shift (later s t) _
  have rb : Ready shell O r.p.len b := ⟨h.dst,by rw [Node.time,e]; exact r.rx.window⟩
  have rw' (s) : Ready shell O r.p.len (w s) := by
    cases s
    · exact r.ry
    · exact rb
    · exact r.rx
  let z s := echo (r.span i) (w s)
  have a : z A = stamp r.D (2*i) r.y := by
    change echo (r.span i) r.y = _
    rw [stamp,span,r.len,mul_comm 2 i,mul_assoc]
  have c : z C = stamp r.D (2*(i+1)) r.x := by
    change echo (r.span i) (stamp r.D 2 r.x) = _
    rw [r.stamp_echo,mul_add,mul_one,add_comm]
  refine ⟨z,⟨⟨fun s => r.repeat_ready (rw' s) hi,l',?_⟩,?_,?_⟩,a,c⟩
  · rw [a,c]
    exact r.clear _ r.my _ r.mx _ _ (by omega)
  · unfold z
    rw [echo,echo,period_int]
    exact OK.dance.hits_shift h _
  · exact congrArg (· + _) e

end

open Stabilization.Branching.Stab.Port.Control.Design.Pilot

variable [OK] [Node.Theory]

lemma works {tol : ℝ} (ht : 0 < tol) : ∃ᶠ N in atTop, Done n (r.span N) tol := by
  obtain ⟨d,hd,g⟩ := ((eventually_gt_atTop 0).and r.p.no_feedback).exists
  have freq : ∃ᶠ N in atTop, d ∣ N := (mul_top hd).frequently
    (Frequently.of_forall fun _ => dvd_mul_left ..)
  refine (freq.and_eventually ((eventually_gt_atTop 0).and
    ((r.p.short d).and r.seat_top))).mono ?_
  rintro (_|L) ⟨dvd,pos,s,t⟩
  · cases pos
  obtain ⟨v,a,c,_,h⟩ := r.p.charted hd s (g _ pos dvd)
  have i : r.Inside (L+1) v := by
    rintro e (_|_)
    · rw [point,a]
      exact ⟨_,(src d e).1.isLt,_,rfl⟩
    · rw [point,c]
      exact ⟨_,e.1.1.isLt,_,rfl⟩
  exact (r.seed i t).done (mul_pos pos r.p.pos) h ht

end Sparse.Frame

public theorem assembly : API where
  design o n _ ht := by
    obtain ⟨r⟩ := Sparse.frame o
    exact r.span_top.frequently (r.works (n := n) ht)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Park.assembly

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Park
