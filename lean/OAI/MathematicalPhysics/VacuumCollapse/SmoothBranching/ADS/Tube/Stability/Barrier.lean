module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Overture

/-!
# Preventing exit

After scaling, the difference from the pad satisfies the linearized
equation up to negligible errors. Normalize this variation a second
time to bring the negative and energy arguments to bear. This gives
negligibility of the scaled difference in L², and then of all its
derivatives short of top order.

To do the top derivative estimate, differentiate the system k times.
There is a single potentially ill-behaved commutator term, in which
one derivative lands on the coefficient and there is a full order k
derivative of the scaled variation at the other factor. We show this
gives an `Allow` forcing at a top derivative selected by a weighted norm.
The energy argument again forces a gain. This contradicts being on
an exit threshold involving the L² norms through order k.

For this analysis we use an equation `pulse` modulo tiny errors
even through k. Its leading term must have the actual solution in
the coefficient (even tiny coefficient error dangerous, multiplying
order k+1 derivatives). A helpful rearrangement instead puts
derivatives of the *pad* in the lower part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

namespace Barrier
open scoped Toll.Ring Toll.Tactic FilterAll PolyFamily RealArith Ultra.Grow

/-- Two tests and a payoff proposition. To prove the payoff, suffice
to prove the implication of tests at all admissible scales. We track
a critical scale by its inverse (an obstruction weight). -/
def Bet (low high : Hy ℝ → Prop) (pay : Prop) : Prop :=
  ∃ z : Hy ℝ, (∀ c : Hy ℝ, c*z ≲[loss] 1 → low c) ∧
    (∀ c : Hy ℝ, high c → c*z ≺[loss] 1) ∧ (Tiny z → pay)

section

variable {low high low' high' : Hy ℝ → Prop} {pay pay' : Prop}

lemma Bet.collect (h : Bet low high pay)
    (f : ∀ (a : ℝ) (c : Hy ℝ), Size a c → low c → high c) : pay := by
  obtain ⟨z,hl,hh,hp⟩ := h
  refine hp fun a => Size.real.mpr (by_contra fun g => ?_)
  have h : w^a ≺[loss] z := g
  have hn : Ev (w^a ≠ 0) := .of_forall (wppos _).ne'
  have hw : Ev (w^(-a) = (w^a)⁻¹) := .of_forall (Real.rpow_neg wpos.le a)
  exact hh _ (f (-a) z⁻¹ (Size.real.mpr (by ugrow [hw,h,hn])) (hl _ (by ugrow [h,hn])))
    (by ugrow [h,hn])

lemma Bet.pair (h : Bet low high pay) (g : Bet low' high' pay') :
    Bet (fun c => low c ∧ low' c) (fun c => high c ∧ high' c) (pay ∧ pay') := by
  obtain ⟨x,l,e,p⟩ := h
  obtain ⟨y,k,f,q⟩ := g
  by_cases h : y ≲[loss] x
  · exact ⟨x, fun c hc => ⟨l c hc,k c (by ugrow [hc,h])⟩, fun c hc => e c hc.1,
      fun t => ⟨p t,q (fun a => Size.real.mpr (h.trans (Size.real.mp (t a))))⟩⟩
  · have h : x ≲[loss] y := (show x ≺[loss] y from h).bound

    exact ⟨y, fun c hc => ⟨l c (by ugrow [hc,h]),k c hc⟩, fun c hc => f c hc.2,
      fun t => ⟨p (fun a => Size.real.mpr (h.trans (Size.real.mp (t a)))),q t⟩⟩

end

lemma bet_cash {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (a : ℝ) {f : HF E} (hf : Ev (Quiet f)) :
    Bet (fun c => Cash k a (c • f)) (fun c => Gain (Cash k) a (c • f))
      (Ghost (Cash k) f) := by
  have hn : Ev (w^a ≠ 0) := .of_forall (wppos _).ne'
  have he (c : Hy ℝ) : Ev (folio k 0 (c • f) = |c| * folio k 0 f) :=
    filter_all _ => folio_smul c ¡hf
  refine ⟨folio k 0 f / w^a, fun c h => ⟨?_,?_⟩,?_,?_⟩
  · filter_upwards [hf] with _ h; tollq [h]
  · show folio k 0 (c • f) ≲[loss] w^a
    ugrow [h,he c,hn]
  · rintro c ⟨b,hb,h⟩
    have h : folio k 0 (c • f) ≲[loss] w^b := h.est
    ugrow [he c,hn,h,wp_strict hb]
  · refine fun t b => ⟨hf,?_⟩
    show folio k 0 f ≲[loss] w^b
    have hw : Ev (w^(b-a) = w^b / w^a) := .of_forall (Real.rpow_sub wpos ..)
    ugrow [Size.real.mp (t (b-a)),hn,hw]

/-! ## The system -/

section
omit [Setup]

def knock (h : Tri HP) : Res := (0,0,0,h)

def shaft (u : Split) (p : Frm Split) := d₂ (fun i => ell₁ u (p i))

def front (p : Frm Split) : Res :=
  (Split.I ∘ p,d₁ (Split.U ∘ p),d₂ (Split.b ∘ p),0)

@[toll_rule]
lemma knock_lin : IsLinearMap ℝ knock := by poly_fam

@[toll_rule]
lemma front_lin : IsLinearMap ℝ front := by poly_fam

@[toll_rule]
lemma shaft_bi : IsBilinearMap ℝ shaft := by poly_fam

def leading (u : Split) (p : Frm Split) : Res := front p + knock (shaft u p)

/-- Zeroth order coefficients. -/
def muted (u : Split) (p : Frm Split) : Split →L[ℝ] Res :=
  Lines.asCL (fun v => knock (shaft v p) + low₁ u v)

lemma muted_eq (u : Split) (p : Frm Split) (v : Split) :
    muted u p v = knock (shaft v p) + low₁ u v := rfl

lemma front_field {v : Fld Split} (hv : Fine v) (k : Fld (Two HP)) (x : V 4) :
    dHigh v k x = front (parts v x) + knock (d₂ (parts k x)) := by
  have h {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Split → F}
      (l : IsLinearMap ℝ L) : parts (L ∘ v) x = L ∘ parts v x :=
    funext fun i => congrFun (hv.pdMap l i) x
  simp [dHigh,h Rules.linear.Split.I,h Rules.linear.Split.U,h Rules.linear.Split.b,
    front,knock]

  exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm
    (Prod.ext (add_zero _).symm (zero_add _).symm))

lemma lin_term {u v : Fld Split} (hu : Fine u) (hv : Fine v) (x : V 4) :
    linT u v x = leading (u x) (parts v x) + muted (u x) (parts u x) (v x) := by
  have e : parts (fun y => ell₁ (u y) (v y)) x =
      (fun i => ell₁ (v x) (parts u x i)) + (fun i => ell₁ (u x) (parts v x i)) :=
    funext fun i => (congrFun (hu.pdBi hv Rules.bi.ell₁ i) x).trans
      (congrArg₂ (· + ·) (show ell₁ (pd i u x) (v x) = ell₁ (v x) (pd i u x) from add_comm ..) rfl)
  unfold leading shaft
  rw [linT,front_field hv,e,Rules.linear.d₂.map_add,knock_lin.map_add,muted_eq]
  unfold shaft
  abel

lemma lin_scale {u v : Fld Split} (hu : Fine u) (hv : Fine v) (c : ℝ) :
    linT u (c • v) = c • linT u v := by
  have hf : Fine (c • v) := by tollq [hv]
  funext x
  have h : parts (c • v) x = c • parts v x :=
    funext fun i => congrFun (hv.pdMap
      (c • (LinearMap.id : Split →ₗ[ℝ] Split)).isLinear i) x
  rw [lin_term hu hf,h]
  simp only [Pi.smul_apply,map_smul,lin_term hu hv,leading]
  tollring

lemma self_field {v : Fld Split} (hv : Fine v) (x : V 4) :
    dHigh 0 (Split.ell ∘ v) x = knock (shaft (v x) (parts v x)) := by
  have hz : parts (0 : Fld Split) x = 0 := by ext; simp [parts,pd]
  have he : parts (Split.ell ∘ v) x = fun i => ell₁ (v x) (parts v x i) := by
    funext i
    change pd i (fun y => kinetic (v y).e (v y).a) x = _
    rw [(hv.map Rules.linear.Split.e).pdBi (hv.map Rules.linear.Split.a) Rules.bi.kinetic]
    simp only [hv.pdMap Rules.linear.Split.e,hv.pdMap Rules.linear.Split.a]
    exact add_comm ..
  rw [front_field (by exact .const 0),hz,front_lin.map_zero,zero_add,he]
  rfl

def stub (u v : Split) (d : ℝ) :=
  low₂ u v - d • low₃ u v + d • d • low₄ v

lemma quotient [EngineAPI] {p u v : Fld Split} (hu : Fine u) (hv : Fine v)
    {d : ℝ} (hd : d ≠ 0) (h : p = u + (-d) • v) :
    (fun x => leading (u x) (parts v x)) +
      (fun x => muted (u x) (parts p x) (v x)) =
    d⁻¹ • (T u - T p) + d • (fun x => stub (u x) (v x) d) := by
  subst p
  funext x
  have hf : Fine (-d • v) := by tollq [hv]
  have he : parts (u + (-d) • v) x = parts u x + (-d) • parts v x :=
    funext fun i => (congrFun (hu.pdsAdd hf [i]) x).trans
      (congrArg (pd i u x + ·) (congrFun (hv.pdMap
        ((-d) • (LinearMap.id : Split →ₗ[ℝ] Split)).isLinear i) x))
  apply smul_right_injective _ hd
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply]
  rw [smul_add d (d⁻¹ • _),smul_inv_smul₀ hd]

  rw [he,EngineAPI.T_poly (hu.diff x) (hv.diff x),self_field hv,lin_term hu hv]
  simp only [muted_eq,stub]
  tollring

end

lemma gain0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℝ} {f : HF E}
    (h : Cash 0 a f) (g : Gain Sea a f) : Gain (Cash 0) a f :=
  let ⟨_,hb,hg⟩ := g
  ⟨_,hb,Cash.of_sea hg h.quiet⟩

theorem base [Ready] [Pick] [EnergyAPI] [NegativeAPI] {u v : HF Split}
    (hu : Backdrop u) (hv : Ev (Silent v)) (hk : Ev (known.EqOn v 0))
    (ex : Ghost Sea (linT u v)) :
    Ghost Sea v := by
  have hI := filter_all _ => (¡hv).tractor.quiet
  have hU := filter_all _ => (¡hv).connection.quiet
  have hb := filter_all _ => (¡hv).b.quiet
  have ha := filter_all _ => (¡hv).pot.quiet
  have h := (bet_cash 0 2 hI).pair ((bet_cash 0 2 hU).pair ((bet_cash 0 1 hb).pair
    ((bet_cash 0 0 ha).pair ((bet_cash 1 2 hb).pair (bet_cash 1 2 ha)))))
  refine (h.collect ?_).elim fun p q => ?_

  · clear h
    rintro a c hc ⟨i,k,b,p,nb,na⟩
    have he : Ghost Sea (linT u (c • v)) := by
      have hc : Peak slab a (fun _ => c) := ⟨.of_forall (.const _),fun _ => hc⟩
      have g : Ghost Sea (c • linT u v) := by toll [hc,ex]
      exact fun x => (g x).congr (filter_all _ => (lin_scale ¡hu.peak.fine (¡hv).quiet.toFine c).symm)
    have hk' : Ev (known.EqOn (c • v) 0) := by
      filter_upwards [hk] with _ hk x hx
      simp [hk hx]
    have t : Trial u (c • v) :=
      ⟨(filter_all _ => ((¡hv).smul c).quiet), hk', (filter_all _ => ((¡hv).smul c).gauge ¡span),
       p.sea,b.sea,i.sea,k.sea,na,nb,by toll [he],by toll [he],by toll [he],by toll [he]⟩
    have hw := NegativeAPI.improve hu t he (EnergyAPI.base hu t he)
    exact ⟨gain0 i hw.tractor,gain0 k hw.connection,gain0 b hw.b,gain0 p hw.pot,hw.negB,hw.negA⟩
  · rcases q with ⟨q,r,s,_⟩
    change Ghost Sea (fun x => ((v x).I,(v x).U,(v x).b,(v x).a))
    intro a
    toll [(p a).sea,(q a).sea,(r a).sea,(s a).sea]

/-! ## Finite regularity calculus -/

variable {k : ℕ}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def mildWave : Ply where
  fits := Mild Sea
  gather := {
    zero := by toll []
    add := by
      intro _ _ h g
      toll [h,g]
    congr := fun ⟨_,hf⟩ e => ⟨_,hf.congr e⟩ }
  map := fun h ⟨_,hf⟩ => ⟨_,hf.map h⟩

def rough (k : ℕ) : Ply := Ply.jets k (fun _ => mildWave)

abbrev Rough (k : ℕ) (f : HF E) := (rough k).fits f

omit [Setup] in
lemma detune {ι : Type} (s : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ v, P i v) : ∃ b, ∀ i ∈ s, ∃ v ≥ b, P i v := by
  obtain ⟨v,hv⟩ := show ∃ v : s → ℝ, ∀ i, P i.val (v i) from
    Classical.axiomOfChoice (fun i : s => h i.1 i.2)
  obtain ⟨b,hb⟩ := (Set.finite_range v).bddBelow
  exact ⟨b,fun i hi => ⟨_,hb (Set.mem_range_self _),hv ⟨i,hi⟩⟩⟩

namespace Rough
variable {f : HF E}

lemma sea (h : Rough k f) (l : Word) (hl : l.length ≤ k) : Mild Sea (pds l f) :=
  h.est l hl

lemma burden_cost (h : Rough k f) : Mild Size (burden k f) := by
  obtain ⟨b,hb⟩ := detune (words k) (fun l v => Sea v (pds l f))
    (fun l hl => h.sea l (mem_words.mp hl))
  refine ⟨b,(size_burden_sea h.fine).mpr fun l hl => ?_⟩
  obtain ⟨_,hle,h⟩ := hb l (mem_words.mpr hl)
  exact h.mono hle

lemma of_burden (hf : Ev (Fine f)) {v : ℝ} (h : Size v (burden k f)) : Rough k f :=
  ⟨hf,fun l hl => ⟨_,(size_burden_sea hf).mp h l hl⟩⟩

variable [Ready]

lemma peak (h : Rough k f) (l : Word) (hl : 3+l.length ≤ k) :
    Mild (Peak slab) (pds l f) :=
  let ⟨_,hs⟩ := h.burden_cost
  ⟨_,peak_pds_of_burden h.fine hs hl⟩

lemma of_spot (k : ℕ) {p : ℝ} (h : Mild (Spot slab p) f) (hp : 0 ≤ p) : Rough k f :=
  let ⟨_,h⟩ := h
  of_burden h.fine (h.size_burden hp k)

lemma const (k : ℕ) {c : Hy E} (hc : Mild Size c) : Rough k (fun _ => c) :=
  let ⟨_,hc⟩ := hc
  of_spot k ⟨_,Spot.const hc⟩ (le_refl _)

end Rough

open Toll

@[toll_rule]
lemma rough_rule :
    SyntaxFor (FreeRate (Rough (E := E) k)) (rough k).basket (fiber E)
      (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

variable [Ready]

lemma rough_mul (hk : 20 ≤ k) : (rough k).MulTo (rough k) (rough k) := by
  intro E F G _ _ _ _ _ _ _ _ _ B f g h hf hg
  change Rough k f at hf
  change Rough k g at hg
  refine ⟨filter_all _ => Fine.bi h ¡hf.fine ¡hg.fine, fun l hl =>
    pdsBi_mem h hf.fine hg.fine mildWave.gather l (fun i j hlen => ?_)⟩
  change Mild Sea (fun x => B (pds i f x) (pds j g x))
  by_cases hi : 3+i.length ≤ k
  · toll [h,hf.peak i hi,hg.sea j (by omega)]
  · toll [h,hf.sea i (by omega),hg.peak j (by omega)]

lemma roughTimes (hk : 20 ≤ k) :
    Times (rough k).basket (rough k).basket (rough k).basket :=
  Ply.MulTo.rule (rough_mul hk)

class Many (k : ℕ) : Prop where
  le : 20 ≤ k

@[toll_rule]
lemma rough_times [Many k] :
    Times (rough k).basket (rough k).basket (rough k).basket :=
  roughTimes (Many.le (k := k))

variable [Many k] {u v : HF Split}

lemma low_rough (hu : Rough k u) (hv : Rough k v) :
    Rough k (fun x => low₁ (u x) (v x)) := by
  simp only [low₁_eq,delay,delay₁,Split.ell,Split.J,J₁,current_eq,JC]
  tollq [hu,hv]

lemma stub_rough {d : Hy ℝ} (hu : Rough k u) (hv : Rough k v)
    (hd : Rough k (fun _ => d)) :
    Rough k (fun x => stub (u x) (v x) d) := by
  have h (u v : Split) (d : ℝ) : stub u v d =
      (rumble v (delay₁ u v) + rumble u (0,v.ell,J₂ u v)) -
      d • (rumble v (0,v.ell,J₂ u v) + rumble u (0,0,v.J)) +
      d • d • rumble v (0,0,v.J) := rfl
  simp only [h,delay₁,Split.ell,Split.J,J₁,J₂,current_eq,JC]
  tollq [hu,hv,hd]

omit [Setup] [Ready] in
lemma operators {P : Ply} {a : HF (E →L[ℝ] F)} (h : ∀ y : E, P.fits (fun x => a x y)) :
    P.fits a := by
  let b := Module.finBasis ℝ E
  let L (i) (z : F) := ((b.coord i).smulRight z).toContinuousLinearMap
  have hl (i) : IsLinearMap ℝ (L i) := by
    constructor
    · intro u v; ext y; exact smul_add (b.repr y i) u v
    · intro c v; ext y; exact smul_comm (b.repr y i) c v
  refine (Ply.fits.sum (s := Finset.univ) (a := fun i x => L i (a x (b i)))
    (fun i _ => (h (b i)).map (hl i))).congr (.of_forall ?_)
  intro _
  funext x
  ext y
  simp only [Finset.sum_apply,sum_apply]
  change ∑ i, b.repr y i • a x (b i) = _
  simp only [← map_smul, ← map_sum,b.sum_repr]

lemma muted_rough (hu : Rough k u) {p : HF (Frm Split)} (hp : Rough k p) :
    Rough k (fun x => muted (u x) (p x)) := by
  refine operators (P := rough k) (fun y => ?_)
  have hy : Rough k (fun _ => y) :=
    Rough.const k ⟨0, Size.const _⟩
  change Rough k (fun x => knock (shaft y (p x)) + low₁ (u x) y)
  tollq [hu,hp,hy,low_rough hu hy]

/-! ## Commuting the system -/

def pulse (u : Fld Split) (q : Fld (Frm Split)) (v : Fld Split) :=
  (fun x => leading (u x) (parts v x)) +
  (fun x => muted (u x) (q x) (v x))

def echo (u v : Fld Split) (l : Word) :=
  pds l (fun x => shaft (u x) (parts v x)) -
    fun x => shaft (u x) (pds l (parts v) x)

def slack (u : Fld Split) (q : Fld (Frm Split)) (v : Fld Split) (l : Word) :=
  pds l (fun x => muted (u x) (q x) (v x)) -
    fun x => muted (u x) (q x) (pds l v x)

attribute [local toll_rule] bi_eval

omit [Ready] [Setup] in
lemma pulse_pds {u v : Fld Split} {q : Fld (Frm Split)}
    (hu : Fine u) (hv : Fine v) (hm : Fine (fun x => muted (u x) (q x))) (l : Word) :
    linT u (pds l v) + knock ∘ echo u v l =
    pds l (pulse u q v) - slack u q v l +
      (fun x => knock (shaft (pds l v x) ((parts u - q) x))) := by
  have h₁ : Fine (fun x => front (parts v x)) := hv.parts.map front_lin
  have h₂ : Fine (fun x => shaft (u x) (parts v x)) := by tollq [hu,hv.parts]
  have h₃ : Fine (fun x => muted (u x) (q x) (v x)) := by tollq [hm,hv]

  have he : pds l (pulse u q v) = _ := (h₁.add (h₂.map knock_lin)).pdsAdd h₃ l
  rw [he,h₁.pdsAdd (h₂.map knock_lin),hv.parts.pdsMap front_lin,h₂.pdsMap knock_lin]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,slack,echo,Function.comp_apply,hv.pdsParts,
    lin_term hu (hv.pds _),leading,muted_eq]
  tollring

omit [Ready] in
lemma gather_ghost : Tube.Gather (Ghost (Sea (E := E))) where
  zero := by toll []
  add := by intro _ _ h g; toll [h,g]
  congr h e := fun a => (h a).congr e

variable [Pick]

/-- An obstruction to stability: a scaled variation v, the mixed
system with leading coefficient u satisfied up through order k,
still carrying mass through that order. -/
structure Tower (k : ℕ) (u : HF Split) (q : HF (Frm Split)) (v : HF Split) : Prop where
  backdrop : Backdrop u
  silent : Ev (Silent v)
  sector : Ev (known.EqOn v 0)
  ambient : Rough k u
  timber : Rough k q
  close : Ghost (Peak slab) (parts u - q)
  source (l : Word) : l.length ≤ k → Ghost Sea (pds l (pulse u q v))
  size : Ev (burden k v = 1)

namespace Tower
variable {q : HF (Frm Split)}

section
omit [Ready] [Many k]

lemma quiet (h : Tower k u q v) : Ev (Quiet v) :=
  filter_all _ => (¡h.silent).quiet

lemma fine (h : Tower k u q v) : Ev (Fine v) :=
  filter_all _ => (¡h.quiet).toFine

lemma sized (h : Tower k u q v) : Size 0 (burden k v) := by
  rw [Size.real]
  simp only [Real.rpow_zero]
  ugrow [h.size]

lemma sea (h : Tower k u q v) (l : Word) (hl : l.length ≤ k) :
    Sea 0 (pds l v) :=
  (size_burden_sea h.fine).mp h.sized l hl

end

lemma cabinet (h : Tower k u q v) :
    Rough k (fun x => muted (u x) (q x)) :=
  muted_rough h.ambient h.timber

lemma pay (h : Tower k u q v) (l : Word) (hl : l.length ≤ k)
    (hs : Ghost Sea (slack u q v l)) :
    Ghost Sea (linT u (pds l v) + knock ∘ echo u v l) :=
  gather_ghost.congr (by toll [hs,h.close,h.source l hl,h.sea l hl])
    (filter_all _ => (pulse_pds ¡h.backdrop.peak.fine ¡h.fine ¡h.cabinet.fine l).symm)

lemma penny (h : Tower k u q v) :
    Ghost Sea (linT u v) := by
  have hs : Ghost Sea (slack u q v []) := by
    simp only [slack,pds_nil,sub_self]
    exact gather_ghost.zero
  refine gather_ghost.congr (h.pay [] (Nat.zero_le k) hs) (.of_forall ?_)
  intro _
  simp only [echo,pds_nil,sub_self]
  funext; simp [knock_lin.map_zero]

variable [NegativeAPI] [EnergyAPI]

lemma melted (h : Tower k u q v) :
    Ghost Sea v :=
  base h.backdrop h.silent h.sector h.penny

lemma fade (h : Tower k u q v) (l : Word) (hl : l.length < k) :
    Ghost Sea (pds l v) :=
  h.melted.interp ⟨_,h.sized⟩ hl

lemma soft (h : Tower k u q v) (l : Word) (hl : 3+l.length < k) :
    Ghost (Peak slab) (pds l v) :=
  fun a => peak_pds_of_burden h.fine (h.melted.tiny_burden ⟨_,h.sized⟩ hl a) le_rfl

lemma paid (h : Tower k u q v) (l : Word) (hl : l.length ≤ k) :
    Ghost Sea (linT u (pds l v) + knock ∘ echo u v l) := by
  -- Error tiny except for commutator of leading kinetic term.
  refine h.pay l hl (pdsBi_comm_mem bi_eval h.cabinet.fine h.fine gather_ghost l ?_)
  intro i j he hi
  have := Many.le (k := k)
  by_cases hz : 3+j.length < k
  · toll [h.soft j hz, h.cabinet.sea i (by omega)]
  · toll [h.fade j (by omega), h.cabinet.peak i (by omega)]

lemma clean (h : Tower k u q v) (l : Word) (hl : l.length ≤ k) :
    Ghost Sea (Res.E ∘ linT u (pds l v)) ∧ Ghost Sea (Res.F ∘ linT u (pds l v)) ∧
      Ghost Sea (Res.G ∘ linT u (pds l v)) := by
  refine ⟨fun a => ((h.paid l hl a).map Rules.linear.Res.E).congr (.of_forall ?_),
    fun a => ((h.paid l hl a).map Rules.linear.Res.F).congr (.of_forall ?_),
    fun a => ((h.paid l hl a).map Rules.linear.Res.G).congr (.of_forall ?_)⟩
  all_goals intro; funext x; exact add_zero _

lemma low_fade (h : Tower k u q v) (l : Word) (hl : l.length < k) :
    Ghost Sea (fun x => low₁ (u x) (pds l v x)) :=
  fun _ => low₁_bound h.backdrop.peak (h.fade l hl _)

section
omit [Many k] [NegativeAPI] [EnergyAPI]

lemma acts (h : Tower k u q v) (l : Word) :
    Ev (Silent (pds l v)) := filter_all _ => (¡h.silent).pds ¡span l

lemma zone (h : Tower k u q v) (l : Word) :
    Ev (known.EqOn (pds l v) 0) := by
  filter_upwards [h.sector,h.fine,sound] with _ hk hf hs x hx
  exact (hs.startKnown.eq_pds hf Fine.zero hk l hx).trans pds_zero

end

variable [SlabAPI]

omit [Pick] [NegativeAPI] [EnergyAPI] in
lemma last {v : HF Split} (hv : Ev (Fine v))
    {L : Split → E} (ll : IsLinearMap ℝ L) {d : Frm E →ₗ[ℝ] F}
    {W : Wavelet F E}
    (t : ∀ l : Word, Loom d W (L ∘ pds l v))
    (s : ∀ l : Word, l.length < k → Ghost Sea (extD d (L ∘ pds l v)))
    (l : Word) (hl : l.length = k) :
    Ghost Sea (L ∘ pds l v) := by
  have := Many.le (k := k)
  cases l with
  | nil => simp at hl; omega
  | cons i l =>
  have hk : l.length < k := by simp at hl; omega
  have hp : Ghost Sea (parts (L ∘ pds l v)) :=
    fun a => (t l).parts_plain (s l hk a)
  have he : Ghost Sea (fun x => parts (L ∘ pds l v) x i) := by toll [hp]
  exact gather_ghost.congr he (filter_all _ => ((¡hv).pds l).pdMap ll i)

lemma lastI (h : Tower k u q v) (l : Word) (hl : l.length = k) :
    Ghost Sea (Split.I ∘ pds l v) :=
  last h.fine Rules.linear.Split.I (d := alt₀) (W := H₁)
    (fun l => filter_all _ => (¡(h.acts l)).tractor)
    (fun j hj => gather_ghost.congr (by toll [(h.clean j hj.le).1,h.low_fade j hj])
      (.of_forall (lawI u (pds j v)).symm)) l hl

lemma lastU (h : Tower k u q v) (l : Word) (hl : l.length = k) :
    Ghost Sea (Split.U ∘ pds l v) :=
  last h.fine Rules.linear.Split.U (d := alt₁) (W := H₂)
    (fun l => filter_all _ => (¡(h.acts l)).connection)
    (fun j hj => gather_ghost.congr (by toll [(h.clean j hj.le).2.1,h.low_fade j hj])
      (.of_forall (lawU u (pds j v)).symm)) l hl

lemma lastb (h : Tower k u q v) (l : Word) (hl : l.length = k) :
    Ghost Sea (Split.b ∘ pds l v) :=
  last h.fine Rules.linear.Split.b (d := alt₂) (W := H₃)
    (fun l => filter_all _ => (¡(h.acts l)).b)
    (fun j hj => gather_ghost.congr (by toll [(h.clean j hj.le).2.2,h.low_fade j hj])
      (.of_forall (lawB u (pds j v)).symm)) l hl

lemma lastE (h : Tower k u q v) (l : Word) (hl : l.length = k) :
    Ghost Sea (Split.e ∘ pds l v) :=
  fun a => show Sea a (legs ∘ Split.U ∘ pds l v) from (h.lastU l hl a).map Rules.linear.legs

lemma residual (h : Tower k u q v) (l : Word) (hl : l.length = k) :
    Ghost (Cash 1) (pds l v) := by
  have := Many.le (k := k)
  cases l with
  | nil => simp at hl; omega
  | cons i l =>
    have hk : l.length < k := by simp at hl; omega
    exact fun a => (Cash.of_sea (h.fade l hk a) (filter_all _ => (¡(h.acts l)).quiet)).pd i

def battalion (j : Word) (v : Fld Split) (i : Fin 4) := pds (i::j) v

omit [SlabAPI] in
lemma spin_fade (h : Tower k u q v) (j : Word) (hj : j.length + 1 < k) :
    Ghost Sea (pds j (parts v)) := by
  have he : Ghost Sea (parts (pds j v)) := fun a =>
    Surf.pi (fun i => h.fade (i::j) hj a)
  exact gather_ghost.congr he (filter_all _ => ((¡h.fine).pdsParts _).symm)

omit [SlabAPI] in
lemma spin_soft (h : Tower k u q v) (j : Word) (hj : 3 + (j.length + 1) < k) :
    Ghost (Peak slab) (parts (pds j v)) := by
  exact fun a => ⟨filter_all _ => ((¡h.fine).pds j).parts,fun hx => Size.pi fun i =>
    (h.soft (i::j) hj a).val hx⟩

lemma salvo (h : Tower k u q v) (j : Word) (hj : j.length + 1 = k) (i : Fin 4) :
    Ghost Sea ((fun x => shaft (pd i u x) (pds j (parts v) x)) -
      squeal u i (battalion j v)) := by
  have leg : Ghost Sea (fun x μ => (battalion j v μ x).e) :=
    fun _ => Surf.pi (fun μ => h.lastE (μ::j) hj _)
  have := Many.le (k := k)
  have low : Mild (Peak slab) (pd i u) := h.ambient.peak [i] (by simp; omega)

  let g : Frm Legs → Split → Tri HP := fun p z => d₂ (fun μ => kinetic (p μ) z.a)
  have bi : IsBilinearMap ℝ g := by unfold g; poly_fam
  have hp : Ghost Sea (fun x => g (fun μ => (battalion j v μ x).e) (pd i u x)) := by
    toll [bi,leg,low]
  refine gather_ghost.congr hp ?_
  filter_upwards [h.fine,h.backdrop.peak.fine] with _ hv hu
  funext x
  rw [hv.pdsParts]
  simp only [Pi.sub_apply,squeal,Function.comp_def,hu.pdMap Rules.linear.Split.e]
  rw [shaft, ← Rules.linear.d₂.map_sub]
  exact congrArg d₂ (funext fun μ => (add_sub_cancel_left ..).symm)

lemma echo_pay (h : Tower k u q v) (l : Word) (hl : l.length = k)
    {P : HF (Tri HP) → Prop} (hp : Tube.Gather P)
    (quiet : ∀ f, Ghost Sea f → P f)
    (loud : ∀ j : Word, j.length + 1 = k → ∀ i, P (squeal u i (battalion j v))) :
    P (echo u v l) := by
  -- Modulo tiny errors, only the case of exactly one derivative
  -- on u survives; there we also use that a kth derivative of the
  -- coframe variation has *already* been estimated.
  refine pdsBi_comm_mem shaft_bi h.ambient.fine (filter_all _ => (¡h.fine).parts) hp l ?_
  intro i j he hi
  by_cases hj : j.length + 1 = k
  · obtain ⟨μ,rfl⟩ := List.length_eq_one_iff.mp (show i.length = 1 by omega)
    exact hp.congr (hp.add (quiet _ (h.salvo j hj μ)) (loud j hj μ)) (.of_forall (sub_add_cancel ..))
  apply quiet
  have := Many.le (k := k)
  by_cases hg : 3+i.length ≤ k
  · toll [h.ambient.peak i hg,h.spin_fade j (by omega)]
  · have hs : Ghost Sea (fun x => shaft (pds i u x) (parts (pds j v) x)) := by
      toll [h.ambient.sea i (by omega),h.spin_soft j (by omega)]
    exact gather_ghost.congr hs (filter_all _ => by rw [(¡h.fine).pdsParts])

omit [SlabAPI] in
lemma kinetic_residual (h : Tower k u q v) (l : Word) (hl : l.length = k) :
    Ghost Sea (Res.H ∘ linT u (pds l v) + echo u v l) :=
  fun a => (h.paid l hl.le a).map Rules.linear.Res.H

lemma trial (h : Tower k u q v) (l : Word) (hl : l.length = k) :
    Trial u (pds l v) := by
  obtain ⟨hE,hF,hG⟩ := h.clean l hl.le
  refine ⟨filter_all _ => (¡(h.acts l)).quiet, h.zone l,
    filter_all _ => (¡(h.acts l)).gauge ¡span,
    (h.sea l hl.le).map Rules.linear.Split.a,
    h.lastb l hl _,h.lastI l hl _,h.lastU l hl _,
    (h.residual l hl 2).map Rules.linear.Split.a,(h.residual l hl 2).map Rules.linear.Split.b,
    ?_,hE,hF,hG⟩
  have he : Sea 0 (echo u v l) := by
    refine h.echo_pay l hl ⟨by toll [],fun x y => by toll [x,y],fun x => x.congr⟩
      (fun _ q => q 0) (fun j hj i => ?_)
    have hz : Sea 0 (fun x μ => (battalion j v μ x).a) :=
      Surf.pi (fun μ => (h.sea (μ::j) hj.le).map Rules.linear.Split.a)
    let g : Legs → Frm Pot → Tri HP := fun z p => d₂ (fun i => kinetic z (p i))
    have hg : IsBilinearMap ℝ g := by unfold g; poly_fam
    change Sea 0 (fun x => g (pd i (Split.e ∘ u) x) (fun μ => (battalion j v μ x).a))
    toll [hg,hz,(h.backdrop.coframe_even.pd i).peak]
  exact ((h.kinetic_residual l hl 0).sub he).congr
    (.of_forall (add_sub_cancel_right ..))

lemma quartet (h : Tower k u q v) (j : Word) (hj : j.length + 1 = k) :
    Quartet u (battalion j v) := by
  refine ⟨fun μ => h.trial (μ::j) hj,?_⟩
  filter_upwards [h.fine] with _ hf
  have he : edge₀ (Split.a ∘ pds j v) = kineticGroup (battalion j v) :=
    funext fun x => funext fun i => congrFun ((hf.pds j).pdMap Rules.linear.Split.a i) x
  rw [← he]
  have hq := (hf.pds j).map Rules.linear.Split.a; exact dd₀ hq

lemma admissible (h : Tower k u q v) (A : Hy ℝ)
    (ha : ∀ l : Word, l.length = k → loudness (pds l v) ≲ A)
    (l : Word) (hl : l.length = k) :
    Allow u A (Res.H ∘ linT u (pds l v)) := by
  have he : Allow u A (echo u v l) :=
    h.echo_pay l hl ⟨.small (by toll []),Allow.add,Allow.congr⟩
      (fun _ q => .small (by toll [q]))
      (fun j hj => .comm (h.quartet j hj) (fun μ => ha (μ::j) hj))
  have hr : Gain Sea 0 (Res.H ∘ linT u (pds l v) + echo u v l) := by
    toll [h.kinetic_residual l hl]
  exact .congr (.add (.small hr) he.neg) (.of_forall (add_neg_cancel_right ..))

lemma falls (h : Tower k u q v) : False := by
  have hm (l : Word) : loudness (pds l v) ≐[loss] mass 0 (Split.a ∘ pds l v) :=
    folio_loss (k := 0) (filter_all _ => (¡(h.acts l)).pot.quiet)
  let s := (words k).filter (fun l => l.length = k)
  have hs (l : Word) : l ∈ s ↔ l.length = k := by
    simp only [s,Finset.mem_filter,mem_words]
    exact and_iff_right_of_imp Eq.le
  have he : s.Nonempty := ⟨List.replicate k 0,(hs _).2 (by simp)⟩
  have hm' : ∃ x : s, Ev (∀ y : s, loudness (pds y.val v) ≤ loudness (pds x.val v)) := by
    by_contra! hn
    have hb : ∀ x : s, Ev (¬∀ y : s, loudness (pds y.val v) ≤ loudness (pds x.val v)) :=
      fun x => ev_not.mpr (hn x)
    obtain ⟨_,h⟩ := (eventually_all.mpr hb).exists
    obtain ⟨l,hl,hle⟩ := s.exists_max_image (fun l => loudness (pds l v)) he
    exact h ⟨l,hl⟩ fun y => hle y y.property
  obtain ⟨⟨x,hx⟩,hn⟩ := hm'
  have hx := (hs x).1 hx
  have hh (l : Word) (hl : l.length = k) :
      loudness (pds l v) ≲ loudness (pds x v) :=
    .of_le (.of_forall mass_nonneg) (hn.mono fun h => h ⟨l,(hs l).2 hl⟩)

  obtain ⟨a,ha,hwin⟩ := EnergyAPI.top h.backdrop (h.trial x hx)
    (by toll [h.lastE x hx]) (h.admissible _ hh x hx)
  have hb : Size a (burden k v) := by
    refine (size_burden_sea h.fine).mpr fun l hl => ?_
    rcases hl.lt_or_eq with hl|hl
    · exact h.fade l hl a
    have hpot : Sea a (Split.a ∘ pds l v) :=
      ⟨(h.trial l hl).pot.fine,Size.real.mpr ((hm l).2.trans
        ((loss.of_bound (hh l hl)).trans ((hm x).1.trans (Size.real.mp hwin.est))))⟩
    change Sea a (fun y => ((pds l v y).I,(pds l v y).U,(pds l v y).b,(pds l v y).a))
    toll [h.lastI l hl,h.lastU l hl,h.lastb l hl,hpot]
  apply wp_strict ha
  simp only [Real.rpow_zero]
  ugrow [h.size, Size.real.mp hb]

end Tower

/-! ## Applying the estimate -/

variable {p : HF Split} {δ : Hy ℝ}

lemma pad_spot (hp : Pad p) : Spot slab 2 0 p :=
  let h : Spot slab 2 0 (p - refSol) := ⟨hp.bounds.all.fine,hp.bounds.all.est⟩
  (h.add (spotRef.rate (by unfold q₀; norm_num))).congr (.of_forall (sub_add_cancel ..))

lemma pad_active (hp : Pad p) : Ghost (Spot active 2) (T p) :=
  let h : Ghost (Spot active 2) target :=
    fun _ => ⟨filter_all _ => (¡loaded).targetFine,fun l x hx => given.targetTiny l x hx _⟩
  fun a => (((hp.residual a).shrink (show Ev (active ⊆ slab) from .of_forall fun hx => hx.1)).add (h a)).congr
    (.of_forall (sub_add_cancel ..))

section
omit [Pick]

variable {f : HF E}

omit [Setup] [Ready] in
lemma pds_scale {f : Fld E} (hf : Fine f) (d : ℝ) (l : Word) :
    pds l (d • f) = d • pds l f :=
  hf.pdsMap (d • (LinearMap.id : E →ₗ[ℝ] E)).isLinear l

omit [Ready] [Many k] in
lemma flush (hf : Rough k f) (hd : Tiny δ) (l : Word) (hl : l.length ≤ k) :
    Ghost Sea (pds l (δ • f)) :=
  let hc : Ghost (Peak slab) (fun _ => δ) :=
    fun a => ⟨.of_forall (.const _),fun _ => hd a⟩
  gather_ghost.congr (by toll [hf.sea l hl,hc]) (filter_all _ => (pds_scale ¡hf.fine δ l).symm)

lemma low_flush (hf : Rough k f) (hd : Tiny δ) :
    Ghost (Evenly 2) (δ • f) :=
  let h : Tiny (burden k (δ • f)) := fun a =>
    size_burden.mpr (fun l hl => (flush hf hd l hl a).est)
  let hg : Ev (Fine (δ • f)) := (flush hf hd [] (Nat.zero_le _) 0).fine
  fun a => ⟨hg,fun _ hl _ hx =>
    (peak_pds_of_burden hg (h a) (by have := Many.le (k:=k); omega)).val hx⟩

omit [Ready] in
lemma grade (h : Ghost (Evenly 2) f) :
    Ghost (Peak slab) (parts f) :=
  fun a => Evenly.peak (k := 1) (mint_parts (by decide) (h a))

omit [Ready] [Many k] in
lemma scaled_burden [UIdx] {f : Fld E} (hf : Fine f) (c : ℝ) :
    burden k (c • f) = |c| * burden k f := by
  unfold burden
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [pds_scale hf]; exact localMass.smul c

end

def shock (δ : ℝ) (p u : Fld Split) :=
  δ⁻¹ • (T u - T p)

omit [Setup] [Ready] [Pick] [FiniteDimensional ℝ E] in
lemma parts_add {f g : Fld E} (hf : Fine f) (hg : Fine g) :
    parts (f+g) = parts f + parts g :=
  funext fun x => funext fun i => congrFun (hf.pdsAdd hg [i]) x

lemma aftershock (hp : Pad p)
    (hz : Ghost (Evenly 2) (T u - T p)) :
    Ghost (Peak active) (T u) ∧ Ghost (Peak active) (parts (T u)) := by
  have s : Ev (active ⊆ slab) := .of_forall fun hx => hx.1
  have tp := pad_active hp
  refine ⟨fun a => peak_congr (((hz a).peak.shrink s).add (tp a).peak)
    (.of_forall (sub_add_cancel ..)),fun a =>
    peak_congr (((grade hz a).shrink s).add ((tp (a+2)).parts.peak.mono (by rarith))) ?_⟩
  filter_upwards [(hz a).fine,(tp a).fine] with _ h g
  rw [← parts_add h g,sub_add_cancel]

/-- Make a tower from an exact exit. -/
lemma raise [EngineAPI] [BackdropAPI]
    (hp : Pad p) (hd : Ev (0 < δ)) (ht : Tiny δ)
    (hv : Ev (Silent v)) (hk : Ev (known.EqOn v 0))
    (he : Ev (u = p + δ • v))
    (hs : Ev (burden k v = 1))
    (hr : Tiny (burden k (shock δ p u))) :
    Tower k u (parts p) v := by
  have vz := filter_all _ => (¡hv).quiet.toFine
  have rv : Rough k v := by
    refine Rough.of_burden vz (v:=0) (Size.real.mpr ?_)
    simp only [Real.rpow_zero]
    ugrow [hs]
  have rp := pad_spot hp

  have p₀ : Rough k p := Rough.of_spot k ⟨_,rp⟩ (by norm_num)
  have rc := Rough.const k ⟨_,ht 0⟩
  have ru : Rough k u := by
    have g : Rough k (p+δ • v) := by tollq [p₀,rv,rc]
    exact Ply.fits.congr g (he.mono fun h => h.symm)
  have rq : Rough k (parts p) := Rough.of_spot k ⟨_,rp.parts⟩ (by norm_num)
  let b : HF Res := fun x => stub (u x) (v x) δ
  have rb : Rough k b := stub_rough ru rv rc
  have law : Ev (pulse u (parts p) v = shock δ p u + δ • b) := by
    filter_upwards [vz,hd,he,ru.fine] with _ hv hd he hu
    refine quotient hu hv hd.ne' ?_
    rw [he,neg_smul,add_neg_cancel_right]
  have bf : Ev (Fine (δ • b)) := (flush rb ht [] (Nat.zero_le _) 0).fine
  have tq : Ev (Fine (shock δ p u)) := by
    filter_upwards [vz,ru.fine,(muted_rough ru rq).fine,bf,law] with _ hv hu hm hb hw
    have h : Fine (pulse u (parts p) v) := by
      unfold pulse leading; tollq [hu,hv.parts,hm,hv]
    rw [hw] at h
    simpa only [add_sub_cancel_right] using h.sub hb
  have gap : Ghost (Evenly 2) (u-p) := fun a =>
    (low_flush rv ht a).congr (he.mono fun h => by rw [h,add_sub_cancel_left])
  obtain ⟨s,g⟩ := aftershock (u := u) hp (fun a =>
    (low_flush (Rough.of_burden tq (hr 0)) ht a).congr
      (hd.mono fun h => smul_inv_smul₀ h.ne' _))
  refine ⟨BackdropAPI.backdrop hp gap s g,hv,hk,ru,rq,
    fun a => peak_congr (grade gap a) ?_,fun l hl a =>
    (((size_burden_sea tq).mp (hr a) l hl).add (flush rb ht l hl a)).congr ?_,hs⟩
  · exact filter_all _ => funext fun x => funext fun i =>
      congrFun ((¡ru.fine).pdsSub ¡rp.fine [i]) x
  · exact filter_all _ => by rw [¡law,(¡tq).pdsAdd ¡bf]

lemma noExit [EngineAPI] [BackdropAPI] [SlabAPI] [EnergyAPI] [NegativeAPI]
    (hp : Pad p) (hd : Ev (0 < δ)) (ht : Tiny δ)
    (hv : Ev (Quiet v)) (hk : Ev (known.EqOn v 0))
    (hg : Ev (slab.EqOn (longitudinal v) 0))
    (hr : Tiny (burden k (shock δ p (p+v)))) :
    Ev (burden k v ≠ δ) := by
  refine ev_not.mpr fun hs => ?_
  refine (raise (v := δ⁻¹ • v) hp hd ht ?_ ?_ ?_ ?_ hr).falls
  · exact filter_all _ => (Silent.of_gauge ¡span ¡hv ¡hg).smul _
  · filter_upwards [hk] with _ h x hx
    simp [h hx]

  · exact hd.mono fun h => by rw [smul_inv_smul₀ h.ne']
  · exact filter_all _ => by rw [scaled_burden (¡hv).toFine,¡hs,
      abs_inv,abs_of_pos ¡hd,inv_mul_cancel₀ (¡hd).ne']

end Barrier

omit [Setup] in
theorem makeWall [EngineAPI] [BackdropAPI] [SlabAPI] [EnergyAPI] [NegativeAPI] :
    WallAPI where
  wall := by
    intro _ _ _ k hk _ hp _ hd ht _ hv hn hg hr
    have : Barrier.Many k := ⟨hk⟩
    exact Barrier.noExit hp hd ht hv hn hg hr

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Stability.makeWall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
