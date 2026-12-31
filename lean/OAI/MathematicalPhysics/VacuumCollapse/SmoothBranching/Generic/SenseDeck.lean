module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Sampler
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense.Reading

/-!
# Firing into a sensor bank

Cf. Combine readings and ambient rule. In the obstruction to sensing,
one linear combination on a finite bank would have finite rank modulo
the plateau equations (fees). Choose a link with nonzero coefficient.
Fire a private volley shortly before its cut. On-trial value of combination
+ fees reduces exactly to the one-link reading plus phase jet test — the
rest is static, including lateral test vector, by privacy.

Conclusion: on an incoming sky we have both a sampling pool and a clash.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false

@[expose] public section

noncomputable section

open Code Sense Bichar Filter Set Kick
open Hb hiding Phase
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

namespace Panel

/-- A primitive on each link socket. -/
structure Deck (h : Panel) (L : Finset Code.Link) where
  sub : L ⊆ h.j.c.links
  P : L → End → h.Desk → V 3 → ℝ

variable {h : Panel} {L : Finset Code.Link}

namespace Deck
variable (d : h.Deck L)

def dial (i : L) (s : End) : Dial h := ⟨i,s,d.sub i.property⟩
def pre (i : L) := d.dial i .unstable
def plate (i : L) := (d.pre i).plate (d.P i .unstable)

def read (q : h.Desk) (i : L) (s : End) : ℝ :=
  (d.dial i s).read (d.P i s) q

def level (q : h.Desk) (i : L) : ℝ :=
  d.read q i .unstable - d.read q i .stable

def Lit (q : h.Desk) : Prop :=
  ∀ i s, (d.dial i s).Lit q (d.P i s)

lemma Lit.eventually {d : h.Deck L} {q} (hl : d.Lit q) : ∀ᶠ r in 𝓝 q, d.Lit r :=
  eventually_all.mpr fun i => eventually_all.mpr fun s => (hl i s).eventually

end Deck

namespace Base

variable [MarkAPI] {Ω : Set (V 4)} {p : Program} {q : h.Desk}
  (hx : h.Base q.1 Ω p)
include hx

lemma deck [CellAPI] [TailAPI] [BridgeAPI] [ShrinkAPI]
    (sub : L ⊆ h.j.c.links)
    (fast : ∀ n ∈ h.j.c.nodes, 4 ≤ h.j.d.rate n - h.j.d.gap) :
    ∃ d : h.Deck L, d.Lit q := by
  have lt (d : Dial h) := hx.lit d (hx.rapid d (fast _ (d.hn hx.works.job)))
  choose P hp using lt
  exact ⟨⟨sub, fun i s => P ⟨i,s,sub i.property⟩⟩, fun _ _ => hp _⟩

variable [ReadingAPI] {d : h.Deck L} (hl : d.Lit q)
include hl

lemma level_cd : ContDiffAt ℝ 3 d.level q := by
  refine contDiffAt_pi.mpr fun i => ?_
  exact ((hx.read_cd _ (hl i .unstable)).sub (hx.read_cd _ (hl i .stable))).of_le
    (by unfold order; norm_cast; omega)

lemma level_zero [CellAPI] [TailAPI] {s : Sample} {g m : Met}
    (r : ∀ i side, (d.dial i side).Report p q s g m)
    (zero : ∀ i : L, Tendsto (fun ab => (sensor s h.j.d i).read g m ab.1 ab.2)
      (atBot ×ˢ atTop) (𝓝 0)) :
    d.level q = 0 := by
  funext i
  apply tendsto_nhds_unique
    ((hx.report _ (hl i .unstable) (r i _)).sub (hx.report _ (hl i .stable) (r i _)))
  let f := d.dial i
  have p := hx.works.job.1
  have t : Tendsto (fun n => ((f .unstable).dates n,(f .stable).dates n)) atTop
      (atBot ×ˢ atTop) := (edge_bot p _).prodMk (edge_top p _)
  exact ((zero i).comp t : _)

end Base

/-! ## Contribution of fee rows -/

namespace Deck
variable (d : h.Deck L) (i : L)

/-- Covered sockets (all but the fired-into one). -/
def hood : Set Socket := {(d.pre i).w}ᶜ

lemma stable (e : Code.Link) : .link e .stable ∈ d.hood i := by
  simp [hood,pre,dial,Dial.w]

lemma other {j : L} (ne : j ≠ i) (s) : (d.dial j s).w ∈ d.hood i := by
  simp [hood,pre,dial,Dial.w,show j.val ≠ i.val from fun a => ne (Subtype.ext a)]

def row (k : Taylor.through (Fin 3) h.j.depth) : h.j.rows :=
  ⟨.link i k, mem_rows.mpr ⟨d.sub i.property,Taylor.mem_through.mp k.property⟩⟩

lemma row_inj : Function.Injective (d.row i) := by
  intro a b
  simp [row]

lemma shielded (r : h.j.rows) (n : r ∉ range (d.row i)) :
    r.val.shielded (d.hood i) := by
  obtain ⟨r,hr⟩ := r
  cases r with
  | link e k =>
    have ne : e ≠ i.val := by
      rintro rfl
      exact n ⟨⟨_,Taylor.mem_through.mpr (mem_rows.mp hr).2⟩,rfl⟩
    simp [Row.shielded,hood,pre,dial,Dial.w,ne]
  | _ => simp [Row.shielded,hood,pre,dial,Dial.w]

def bed (x : h.Space) (y) :=
  (d.dial i .stable).lamp x y +
  targetLink h.j.d 0 i ((h.sample x).linkCoords h.j.d i y)

lemma bed_eq {x y} (p : h.Hushed (d.hood i) x y) :
    d.bed i y =ᶠ[𝓝 0] d.bed i x := by
  have m := d.stable i i
  exact (p.lamp (d.dial i .stable) m).add ((p.coords (d.dial i .stable) m).fun_comp _)

lemma bed_cd [MarkAPI] [ReadingAPI] {x : h.Space} {Ω : Set (V 4)} {p : Program}
    (hx : h.Base x Ω p) :
    ContDiffAt ℝ h.j.depth (d.bed i x) 0 := by
  have r := ReadingAPI.tends hx.sample_cd hx.works.job
    (fun _ ha => (hx.run.regular.self_of_nhds.tetrad _ ha).scale.ne')
  have he := d.sub i.property
  have l : (h.j.depth : ℕ∞ω) ≤ ((20 + h.j.depth : ℕ) : ℕ∞ω) := by norm_cast; omega
  exact ((r.cutPhase _ he .stable).contDiffAt.of_le l |>.comp (f := fun y => (x,y)) _
    (contDiffAt_const.prodMk contDiffAt_id)).add
    (((ReadingAPI.cd_targetLink h.j.d 0 i).of_le (show (h.j.depth : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp_contDiffAt _
      ((r.coords _ he).contDiffAt.of_le l |>.comp (f := fun y => (x,y)) _
        (contDiffAt_const.prodMk contDiffAt_id)))

lemma row_eval {x} (b : ContDiffAt ℝ h.j.depth (d.bed i x) 0)
    (a : ContDiffAt ℝ (h.order + 1) ((d.pre i).lamp x) 0) (k) :
    h.eval x (d.row i k) = Taylor.coeff ((d.pre i).lamp x) k - Taylor.coeff (d.bed i x) k := by
  have l := Taylor.mem_through.mp k.property
  rw [← Taylor.coeff_sub (a.of_le (by unfold order; norm_cast; omega))
    (b.of_le (Nat.cast_le.mpr l))]
  simp only [bed, ← sub_sub]
  rfl

lemma tax_diff {x y} (p : h.Hushed (d.hood i) x y)
    (b : ContDiffAt ℝ h.j.depth (d.bed i x) 0)
    (a : ContDiffAt ℝ (h.order + 1) ((d.pre i).lamp x) 0)
    (a' : ContDiffAt ℝ (h.order + 1) ((d.pre i).lamp y) 0)
    (w : h.Fees) {c : ℝ} (hc : c ≠ 0) :
    let fw := fun k => w (d.row i k) / c
    h.tax w y - h.tax w x =
      c * (jetTest _ fw ((d.pre i).lamp y) - jetTest _ fw ((d.pre i).lamp x)) := by
  intro fw
  symm
  simp only [jetTest,tax, ← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub]
  refine Fintype.sum_of_injective _ (d.row_inj i) _ _ (fun r nr => ?_) (fun k => ?_)
  · rw [p.eval r.property (d.shielded i r nr), sub_self,mul_zero]
  · have e := d.bed_eq i p
    dsimp only [fw]
    rw [d.row_eval i (b.congr_of_eventuallyEq e) a',d.row_eval i b a,
      Taylor.coeff_congr e,sub_sub_sub_cancel_right,
      ← mul_assoc, mul_div_cancel₀ _ hc]

end Deck

structure Mix (h : Panel) (L : Finset Code.Link) where
  sum : (L → ℝ) →L[ℝ] ℝ
  fees : h.Fees

namespace Mix
variable (m : Mix h L)

def bill (d : h.Deck L) (q : h.Desk) := m.sum (d.level q) + h.tax m.fees q.1
def coeff (i : L) := m.sum (Pi.single i 1)

lemma chosen (ne : m.sum ≠ 0) : ∃ i, m.coeff i ≠ 0 := by
  by_contra! k
  apply ne
  ext x
  rw [← Finset.univ_sum_single x]
  rw [zero_apply,map_sum]
  unfold coeff at k
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show Pi.single i (x i) = (x i) • (Pi.single i 1 : L → ℝ) by
        funext j; by_cases e : j = i <;> simp [e],
      map_smul,k,smul_zero]

lemma sum_diff {x y : L → ℝ} {i} (p : ∀ j, j ≠ i → x j = y j) :
    m.sum x - m.sum y = m.coeff i * (x i - y i) := by
  have : x - y = (x i - y i) • (Pi.single i 1 : L → ℝ) := by
    funext j; by_cases e : j = i
    · simp [e]
    · simp [e,p j e]
  rw [← map_sub,this,map_smul,smul_eq_mul,mul_comm, coeff]

end Mix

namespace Deck
variable (d : h.Deck L) (q : h.Desk) (m : h.Mix L) (i : L)

def stand (A t : ℝ) : Stand h.Desk :=
  ⟨d.plate i, q, {
      m := h.j.depth + 2
      S := Taylor.through (Fin 3) h.j.depth
      w := fun k => m.fees (d.row i k) / m.coeff i
      v := (d.pre i).v q.1
      two := by omega
      enough := fun k => le_trans (Taylor.mem_through.mp k.property) (by omega)
    }, h.order, (d.pre i).loc q.1, A, (d.pre i).time q.1, t, (d.pre i).dates⟩

/-- Privacy for a shot at the pre socket from A. -/
structure Private (p : Program) (A : ℝ) (r : h.Desk) : Prop where
  shot : (d.pre i).Mute p (d.hood i) A q r
  hood : ∀ j s, (d.dial j s).w ∈ d.hood i →
    (d.dial j s).Mute p (d.hood i) ((d.dial j s).time q.1) q r

end Deck

structure Tuned (c : Stand h.Desk) (f : h.Desk → ℝ) (a : ℝ) (r : h.Desk) : Prop where
  attached : c.Attached r
  valid : (c.family r).Valid c.k c.T c.B c.x 0
  diff : f r - f c.root = a * (c.tax r - c.tax c.root)

/-- Fee reduction for all nearby short-private shots. -/
structure Range (d : h.Deck L) (q : h.Desk) (p : Program) (m : h.Mix L)
    (i : L) (A t : ℝ) : Prop where
  good : (d.stand q m i A t).Good
  ne : (d.stand q m i A t).e.v ≠ 0
  pull : let c := d.stand q m i A t
    Function.Surjective (c.d.pull c.B c.x c.t)
  coeff : m.coeff i ≠ 0
  tuned : ∀ᶠ r in 𝓝 q, d.Private q i p A r →
    Tuned (d.stand q m i A t) (m.bill d) (m.coeff i) r

namespace Base

variable [MarkAPI] [ReadingAPI] [CellAPI] [TailAPI]
  {Ω : Set (V 4)} {p : Program} {d : h.Deck L} {q : h.Desk}
  (hx : h.Base q.1 Ω p) (hl : d.Lit q) (m : h.Mix L) (i : L)
include hx hl

lemma level_diff (A : ℝ) :
    ∀ᶠ r in 𝓝 q, d.Private q i p A r →
      m.sum (d.level r) - m.sum (d.level q) =
      m.coeff i * (d.read r i .unstable - d.read q i .unstable) := by
  have e : ∀ᶠ r in 𝓝 q, ∀ j s, (d.dial j s).w ∈ d.hood i →
      d.Private q i p A r → d.read r j s = d.read q j s := by
    simp only [eventually_all]
    exact fun j s hj => (hx.read_quiet _ (hl j s) hj (d.stable i _)).mono
      fun _ h u => h (u.hood j s hj)
  filter_upwards [e] with r hr
  intro u
  rw [m.sum_diff (i := i)]
  · rw [Deck.level,Deck.level,hr i _ (d.stable i _) u, sub_sub_sub_cancel_right]
  · intro j ne
    rw [Deck.level,Deck.level,hr j _ (d.other i ne _) u,hr j _ (d.other i ne _) u]

lemma tuned [BridgeAPI] [TransferAPI] (ne : m.coeff i ≠ 0) :
    ∀ᶠ A in 𝓝[<] ((d.pre i).time q.1), ∀ t, ∀ᶠ r in 𝓝 q, d.Private q i p A r →
      Tuned (d.stand q m i A t) (m.bill d) (m.coeff i) r := by
  have lt : (d.pre i).Lit q _ := hl i .unstable
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hx.attaches _ lt (d.hood i)),
    self_mem_nhdsWithin] with A ha a
  intro t
  have b : (d.pre i).beyond ((d.pre i).time q.1) A := by
    change 0 ≤ -(A - _)
    exact neg_nonneg.mpr (sub_nonpos.mpr (le_of_lt a))
  filter_upwards [ha b, lt.eventually,hx.level_diff hl m i A] with r att lr diff
  intro u
  have hs := u.shot.hush
  have v := lr.valid.self_of_nhds hs.detune
  rw [hs.time,hs.loc] at v
  refine ⟨att u.shot,v,?_⟩
  change m.bill d r - m.bill d q = _
  rw [Mix.bill,Mix.bill,add_sub_add_comm,diff u,d.tax_diff i hs (d.bed_cd i hx)
      (hx.valid _ lt).self_of_nhds.phase v.phase m.fees ne]
  have eq : d.read r i .unstable =
      fderiv ℝ (d.P i .unstable r) 0 ((d.pre i).v q.1) := by
    rw [Deck.read,Dial.read,hs.v _ (d.stable i _)]
    rfl
  rw [eq,← mul_add,add_comm]
  simp only [Stand.tax,Ear.tax,Ear.test,one_mul]
  rw [sub_add_sub_comm]
  rfl

lemma ranges [BridgeAPI] [TransferAPI] (ne : m.coeff i ≠ 0) :
    ∀ᶠ A in 𝓝[<] ((d.pre i).time q.1),
      ∀ t ∈ uIoo A ((d.pre i).time q.1), Range d q p m i A t := by
  have lt : (d.pre i).Lit q _ := hl i .unstable
  obtain ⟨l,r,hB,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hx.valid _ lt).self_of_nhds.eventually_pull
  filter_upwards [hx.tuned hl m i ne,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (eventually_gt_nhds hB.1)] with A g a al
  intro t ht
  rw [uIoo_of_lt a] at ht
  have b : (d.pre i).beyond ((d.pre i).time q.1) A :=
    (neg_nonneg.mpr (sub_nonpos.mpr (le_of_lt a)))
  obtain ⟨live,pull⟩ := sub (a := t) ⟨lt_trans al ht.1,lt_trans ht.2 hB.2⟩
  refine ⟨⟨?_, hx.dock _ lt b, ?_, live⟩, hx.v_ne (d.pre i), pull, ne,g t⟩
  · change h.j.depth + 2 + 2 ≤ h.order
    unfold order; omega
  · change ContDiffAt ℝ (h.order+1) _ (q,(0,0))
    exact ((((hx.lamp_cd (d.pre i)).of_le (by norm_cast; omega)).comp
      (f := fun z => (z.1.1,z.2.2)) (q,0) (contDiffAt_fst.fst.prodMk contDiffAt_snd.snd)).add
        (contDiffAt_snd.fst.mul (lt.cd.comp (f := fun z => (z.1,z.2.2)) (q,0)
          (contDiffAt_fst.prodMk contDiffAt_snd.snd))) : _)

end Base

open Ultra

def Mix.small (m : Mix h L) (d : h.Deck L) (x : HC h.Desk) : Prop :=
  Dim (coef duo (m.bill d x))

lemma Tuned.dim {c : Stand h.Desk} {f : h.Desk → ℝ} {a : ℝ} {x : HC h.Desk}
    (n : a ≠ 0) (t : Ev (OnCube duo (Tuned c f a x))) :
    Dim (coef duo (f x)) ↔ Dim (coef duo (c.tax x)) := by
  have e : Ev (coef duo (f x) = a * coef duo (c.tax x)) := by
    filter_upwards [t] with _ h
    have hh : OnCube duo (f x - f c.root = a • (c.tax x - c.tax c.root)) :=
      fun _ z => (h z).diff
    have k := coef_congr hh
    rwa [coef_sub,coef_smul,coef_sub,coef_const (by decide),coef_const (by decide),
      sub_zero,sub_zero,smul_eq_mul] at k
  exact ⟨fun h => (dim_coeff n).mp (h.congr e),
    fun h => ((dim_coeff n).mpr h).congr (e.mono Eq.symm)⟩

end Panel

open Panel Ultra Stab

def desk [Tracks] (u : Arena) (p : Page) (r : Choir) : u.panel.Desk :=
  (u.G (p,0),u.choir r (p,0))

namespace Kick.Ready
variable [Tracks] {u : Arena} {p : Page} {r : Choir} {c : Backdrop} {x : Chord u}
  (hx : Ready u p r c x)
include hx

lemma regular : Regular duo x := by
  obtain ⟨_,_,e⟩ := hx.extra
  exact e.trial.reg.pair e.reg

lemma root : Ev (vertex ∅ x = desk u p r) := by
  obtain ⟨_,_,e⟩ := hx.extra
  filter_upwards [e.trial.root,e.root] with i a b using Prod.ext a b

lemma eventually {P : u.panel.Desk → Prop} (n : ∀ᶠ v in 𝓝 (desk u p r), P v) :
    Ev (OnCube duo (P x)) :=
  ev_cube.mpr fun b hb => show Ev (P (vertex b x)) from
    ((hx.regular.close_vertex hb).trans (.of_ev hx.root)).tendsto.eventually n

end Kick.Ready

namespace Arena.Good
variable [Tracks] [Stadium] [ScreenAPI] {u : Arena} {p : Page}
  (h : u.Good) (hp : u.Has p) {r : Choir} {x : Chord u}
include h hp

lemma desk_base (r) :
    u.panel.Base (desk u p r).1 keyhole (u.star p).site.program :=
  (h.screen hp).toBase

lemma private_trial [MarkAPI] {L} (d : u.panel.Deck L) (i : L) {A}
    (hx : Ready u p r (LinkRest u p i A) x) :
    Ev (OnCube duo (d.Private (desk u p r) i (u.star p).site.program A x)) := by
  obtain ⟨S,⟨cov,past⟩,tg,tm⟩ := hx.tubes
  rw [← h.starMetric hp] at cov past tg
  obtain ⟨_,_,ex⟩ := hx.extra
  filter_upwards [ex.trial.hushed (h.desk_base hp r) hx.fixed cov tg,
    tg.agrees,tm.agrees,hx.root,tm.root] with _ hushed eg em z rt
  change unmask (vertex ∅ x).2 = _ at rt
  rw [z] at rt; rw [← rt] at em
  intro _ b
  have hush := hushed b
  have qt := cov.quiet (eg b)
  have mute (D : u.panel.Dial) (t) (mem : ∀ t', D.beyond t t' →
      (u.star p).site.program.point (u.panel.metric (desk u p r).1) D.w.cord t' ∈ S) :
      D.Mute (u.star p).site.program (d.hood i) t (desk u p r) x :=
    ⟨hush,qt,fun s a => (eg b _ (mem s a)).symm, fun s a => (em b _ (mem s a)).symm⟩
  exact ⟨mute _ _ (fun t a => past t (sub_nonpos.mp (neg_nonneg.mp a))),
    fun j s hw => mute _ _ (fun t a => cov.socket _ (d.dial j s).hw hw t
      (((h.desk_base hp r).mem_half (d.dial j s)).mpr a))⟩

lemma aligned [MarkAPI] {L} (d : u.panel.Deck L) (m : u.panel.Mix L) (i : L) {A t}
    (w : Range d (desk u p r) (u.star p).site.program m i A t)
    (hx : Ready u p r (LinkRest u p i A) x) (e) :
    (d.stand (desk u p r) m i A t).Aligned
      (goal u p r (LinkRest u p i A) e (m.small d)) x := by
  have tn : Ev (OnCube duo (Tuned (d.stand (desk u p r) m i A t) (m.bill d) (m.coeff i) x)) := by
    filter_upwards [hx.eventually w.tuned,h.private_trial hp d i hx] with _ g pr
    intro _ b; exact g b (pr b)
  exact ⟨⟨hx.root,hx.regular,
    tn.mono (by intro _ g _ b; exact (g b).attached),
    tn.mono (by intro _ g _ b; exact (g b).valid)⟩,
    .of_forall (by intro _ _ _; exact ⟨rfl,rfl⟩), Tuned.dim w.coeff tn⟩

end Arena.Good

lemma Kick.SkyVolley.sky_ok [Tracks] {u : Arena} {p : Page} {c : Backdrop} {d : Passage} {U}
    (v : SkyVolley u p c d U) :
    Sliced (d.g d.event) ∧ d.hit.2 ≠ 0 ∧ (interior U).Nonempty :=
  let a := (v.through.1.sub (Ioo_subset_Icc_self v.between)).p_finish
  ⟨a.1.sliced,a.2, by rw [v.op.interior_eq]; exact v.ne⟩

/-- A clash on a sky with a sampling pool. -/
def Conflict [Tracks] (u : Arena) (p : Page) (W : Word) : Prop :=
  ∃ G k U e, ∃ c : Clash, Sliced G ∧ k ≠ 0 ∧ (interior U).Nonempty ∧
    (∀ q ∈ U, 0 < skyRate G k q) ∧ Pool u p e U ∧
    c.W = W ∧ c.label = u.label p e ∧ c.Full (sky G k '' U)

namespace Arena.Good

variable [Tracks] [Stadium] [ScreenAPI] [MarkAPI] {u : Arena} {p : Page}
  (h : u.Good) (hp : u.Has p) {r : Choir} {L} {d : u.panel.Deck L} {m : u.panel.Mix L}
include h hp

lemma conflict_here {W} (a : Arrangement (u.star p).toTake W r) (pr : ProperWord W)
    (rule : Rule (p,0) (u.panel.Extra u.G (u.choir r) p) (m.small d))
    {i : L} {A t} (w : Range d (desk u p r) (u.star p).site.program m i A t)
    {U} (vol : SkyVolley u p (LinkRest u p i A) (d.stand (desk u p r) m i A t).court U)
    (pool : Pool u p (d.stand (desk u p r) m i A t).court.event U) :
    Conflict u p W := by
  let c := d.stand (desk u p r) m i A t
  refine ⟨_,_,_,_,c.clash W (u.label p c.court.event),
    vol.sky_ok.1,vol.sky_ok.2.1,vol.sky_ok.2.2,vol.pos,pool,rfl,rfl,?_⟩
  exact w.good.full pr w.ne w.pull a.order
    (funext fun _ => a.symbol _ _) (vol.volley a.ok rule) (fun _ hx => h.aligned hp d m i w hx _)

lemma link [SamplerAPI] (d : u.panel.Deck L) (r) (m) (i : L) :
    ∀ᶠ A in 𝓝[<] ((d.pre i).time (desk u p r).1), ∃ t U,
      SkyVolley u p (LinkRest u p i A) (d.stand (desk u p r) m i A t).court U ∧
      Pool u p (d.stand (desk u p r) m i A t).court.event U := by
  let D := d.pre i
  have b := h.desk_base hp r
  have g := SamplerAPI.link h hp (d.sub i.property)
  dsimp only at g
  have eq : (u.star p).site.program.time (.link i) = D.time (desk u p r).1 :=
    (b.time D).symm
  have me : (u.star p).I = u.panel.metric (desk u p r).1 := (h.starMetric hp).symm
  rw [me,eq] at g
  filter_upwards [g] with A hA
  have along : normed (D.foot (desk u p r).1 A) =
      (u.star p).site.program.along (u.panel.metric (desk u p r).1) D.w.cord A := by
    rw [Program.along, ← b.time D, ← b.normed_state D,pRay_normed]
    rfl
  obtain ⟨t,U,v,z⟩ := hA _ along
  have court : (d.stand (desk u p r) m i A t).court =
      ⟨u.panel.metric (desk u p r).1,A,D.time (desk u p r).1,D.foot (desk u p r).1 A,t⟩ :=
    congrArg (fun z => (⟨_,A,_,z,t⟩ : Passage)) (b.foot D _ A)
  exact ⟨t,U,by rw [court]; exact ⟨v,z⟩⟩

lemma conflict [SamplerAPI] [ReadingAPI] [CellAPI] [TailAPI] [BridgeAPI] [TransferAPI]
    (lit : d.Lit (desk u p r)) {W} (a : Arrangement (u.star p).toTake W r)
    (pr : ProperWord W) (ne : m.sum ≠ 0)
    (rule : Rule (p,0) (u.panel.Extra u.G (u.choir r) p) (m.small d)) :
    Conflict u p W := by
  obtain ⟨i,hi⟩ := m.chosen ne
  obtain ⟨A,w,t,U,v,pool⟩ := (((h.desk_base hp r).ranges lit m i hi).and
    (h.link hp d r m i)).exists
  exact h.conflict_here hp a pr rule (w t v.between) v pool

end Arena.Good

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
