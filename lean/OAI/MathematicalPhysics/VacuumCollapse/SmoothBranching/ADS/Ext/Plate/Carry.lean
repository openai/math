module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Reading
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Mixed
import Mathlib.Tactic.ScopedNS

/-!
# Carrying the plate

Proof of contracts `CarryTheory`, `PrecomposeTheory`. Each plate encodes
a canonical map on extended phase space, with a mixed generator. To carry,
we postcompose with a thin Hamiltonian flow, keeping the whole operation
time-preserving. We can then read off the mixed generator of the composite
from the chord. All the inversions here are *thin* -- the incoming plate
need not be thin, but the change of mixed coordinates is. Importantly,
we can propagate fit at any price, locally on a region where the moving
Hamiltonian satisfies its homotopy equation to that price.

Proof roadmap:

* `Session` calculations for `transport`: thinness, price displacement,
  preservation of spatial time.
* `tiny` inverts remix; `Many` lemmas allow dependence throughout
  on another parameter as in `carry_works`.
* `plain`: the padding operation used to define the generator leaves
  its raw value unchanged on the momentum band. `equiv` handles
  simultaneous rotation and time translation.
* `Record` (central mnemonic for the differential identity).
  `record`: in new mixed coordinates we have this identity
  between `origin` (old reference point) and `endAt` (new physical
  point) on extended phase space.
* `paid`: a mean value bound applied to the generator, with the new
  mixed coordinates held fixed. Then validity of the new plate.
* `energy`: key consequence relating old and new target by transport.
* `track` and `fits`: to propagate precision we now need just a mean
  value bound following the homotopy.
* `Edit`: precomposition proof.

Some factoring, including explicit definitional equalities such as
`bridge`, is to lower compilation time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Carry

set_option autoImplicit false

noncomputable section

open ZoomCalc OpticK Set

section
variable [Zoom]

structure Session (w m : ℝ) (p : Plate K) (G : Family K) (a : K) : Prop where
  pos : 0 < w
  ten : 100*w ≤ m
  start : Valid w p
  reg : Stream w m G
  base : Price 0 a

structure Many (w m : ℝ) (P : Suite K) (F : K → Family K) (a : K) : Prop where
  pos : 0 < w
  ten : 100*w ≤ m
  start : Works w P
  reg : Streams w m F
  base : Price 0 a

/-! ## Flights -/

def U : Set (Full K) := drop ⁻¹' band

def gen (F : K → Family K) (v s : K) : FullFn K := F v s ∘ drop

def transport (G : Family K) (a : K) : K → Full K → Full K :=
  fun b u => flowZ (fun s => X (G s ∘ drop)) a u b

/-- Old mixed from new mixed. -/
def invMix (p : Plate K) (G : Family K) (a b : K) :=
  nearInv (remix p.S G a b)

/-- Old physical point upstairs, picked with temporal momentum zero. -/
def startAt (p : Plate K) (G : Family K) (a b : K) (z : Pt K) : Full K :=
  hang (dst p.S (invMix p G a b z)) 0

/-- New physical point upstairs. -/
def endAt (p : Plate K) (G : Family K) (a b : K) (z : Pt K) : Full K :=
  transport G a b (startAt p G a b z)

/-- Old reference point upstairs. -/
def origin (p : Plate K) (G : Family K) (a b : K) (z : Pt K) : Full K :=
  rewind p (startAt p G a b z)

def carriedS (p : Plate K) (G : Family K) (a b : K) := (carry p G a b).S

theorem conic (p : Plate K) (G : Family K) (a b : K) :
    Conic (carriedS p G a b) := by
  have eq : carriedS p G a b = rehang 1 (action p.S G a b) := by
    funext z
    simp only [carriedS, carry, padded_eq, rehang, snapUnit, pow_one]
  rw [eq, ← degree_one]
  apply degree_rehang

-- Private development under a common class context.

set_option linter.unusedSectionVars false

variable [Theory] [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [IntegrationTheory] [SolveTheory]
variable {w m : ℝ} {p : Plate K} {G : Family K} {P : Suite K} {F : K → Family K}
  {a b : K} {z : Pt K} {u : Full K}

theorem Many.single (h : Many w m P F a) (v) : Session w m (P v) (F v) a :=
  ⟨h.pos,h.ten,h.start.valid v,h.reg.at_v v,h.base⟩

theorem Session.many (h : Session w m p G a) :
    Many w m (fun _ => p) (fun _ => G) a :=
  ⟨h.pos,h.ten,h.start.const,
    ⟨fun _ => h.reg.conic, fun x hx =>
      (h.reg.hol _ hx).comp Hol.id.snd (fun _ hy => by rw [disc_prod] at hy; exact hy.2),
      h.reg.lifts.comp LiftsOn.id.snd (fun _ hx => hx),fun _ => h.reg.paid⟩,
    h.base⟩

theorem Many.thin (h : Many w m P F a) : ThinGenerator w m U (gen F) where
  width := h.pos.le
  gap := by linarith only [h.pos,h.ten]
  thick hu _ hy := disc_subset_band hu h.pos.le (drop_mem_disc hy)
  hol x hx := (h.reg.hol (x.1,x.2.1,drop x.2.2) hx.2).comp
    (Hol.id.fst.pair (Hol.id.snd.fst.pair (Hol.id.snd.snd.linear dropLin))) (by
      intro y hy
      rw [disc_prod,disc_prod] at hy ⊢
      exact ⟨hy.1,hy.2.1,drop_mem_disc hy.2.2⟩)
  lifts := h.reg.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
    (LiftsOn.id.snd.snd.linear dropLin))) (fun _ hy => hy.2)
  price v _ _ ht hz := h.reg.paid v _ ht _ hz

namespace Session

theorem pilot (h : Session w m p G a) : Pilot w p := h.start

theorem thin (h : Session w m p G a) :
    ThinGenerator w m U (gen fun _ => G) := h.many.thin

theorem move (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U) :
    Price (m-w) (transport G a b u - u) :=
  h.thin.thin.move 0 h.base hb hu

theorem hol (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U) :
    HolAt (Function.uncurry (transport G a)) (b,u) :=
  h.thin.thin.holAt_transit 0 h.base hb hu

theorem euler (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U) :
    difZ (G b ∘ drop) u (OpticK.euler u) = G b (drop u) := by
  have hz := band_subset_slit hu
  rw [dif_drop (h.reg.holAt_z hb hz)]
  exact Conic.euler (h.reg.conic _ hb) hz (h.reg.holAt_z hb hz)

theorem time (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U) :
    (transport G a b u).1 0 = u.1 0 := by
  have hp := (h.thin.thin.flow 0 h.base hu).lifts.fst.apply 0
  refine (Clock.equal hp (fun s hs => ?_) h.base hb).trans ?_
  · have hv := h.thin.thin.land 0 h.base hs hu
    refine ((h.thin.thin.deriv 0 h.base hs hu).fst.apply 0).congr_value ?_
    change difZ (G s ∘ drop) _ (0,Pi.single 0 1) = _
    rw [dif_drop (h.reg.holAt_z hs (band_subset_slit hv)), drop_τ, difZ_dir_zero]
  rw [flowZ_self]

end Session

/-! ## Remix inversion -/

namespace Many

abbrev A := K × K × Pt K

def via (P : Suite K) (x : A) :=
  (x.1,x.2.1,hang (dst (P x.1).S x.2.2) 0)

def post (P : Suite K) (F : K → Family K) (a : K) (x : A) : Full K :=
  transport (F x.1) a x.2.1 (via P x).2.2

variable {x y : A}

theorem flight (h : Many w m P F a) :
    Flight.FlightMap w (dstMap fun v => (P v).S) :=
  (h.start.mix.dstSmall h.start.safe).flight

theorem hang_mem (τ : K) (hz : z ∈ band) : hang z τ ∈ U := by
  show drop _ ∈ band
  rwa [drop_hang]

theorem via_mem (h : Many w m P F a) (hx : x ∈ strips) :
    via P x ∈ region U :=
  ⟨trivial,hx.1,hang_mem _ (h.flight.band_mem (x.1,_) hx.2)⟩

theorem skip (hy : y ∈ disc w x) : (y.1,y.2.2) ∈ disc w (x.1,x.2.2) := by
  rw [disc_prod,disc_prod] at hy
  rw [disc_prod]
  exact ⟨hy.1,hy.2.2⟩

theorem via_disc (h : Many w m P F a) (hx : x ∈ strips) (hy : y ∈ disc w x) :
    via P y ∈ disc w (via P x) := by
  have hd := h.flight.disc (x := (x.1,_)) hx.2 h.pos.le (skip hy)
  rw [disc_prod] at hd
  rw [disc_prod,disc_prod] at hy ⊢
  exact ⟨hy.1,hy.2.1,hang_mem_disc hd.2 mem_disc_self⟩

theorem lifts_via (h : Many w m P F a) : LiftsOn (via P) strips :=
    LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
      (((h.flight.lifts.snd.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)
         (fun _ hx => hx.2)).pair (.const 0)).linear hangLin))

theorem hol_via (h : Many w m P F a) (hx : x ∈ strips) :
    Hol (via P) (disc w x) :=
    Hol.id.fst.pair (Hol.id.snd.fst.pair
      ((((h.flight.hol (x.1,_) hx.2).snd.comp (Hol.id.fst.pair Hol.id.snd.snd)
        (fun _ => skip)).pair (.const 0)).linear hangLin))

theorem bridge (F : K → Family K) (a : K) :
    jointly (transit (vectorField (gen F)) a) =
      fun y => transport (F y.1) a y.2.1 y.2.2 := rfl

theorem post_eq (P : Suite K) (F : K → Family K) (a : K) :
    post P F a = jointly (transit (vectorField (gen F)) a) ∘ via P := by
  rw [bridge]
  rfl

theorem lifts_post (h : Many w m P F a) :
    LiftsOn (post P F a) strips := by
  rw [post_eq]
  exact (h.thin.thin.lifts_transit h.base).comp h.lifts_via (fun _ => h.via_mem)

theorem hol_post (h : Many w m P F a) (hx : x ∈ strips) :
    Hol (post P F a) (disc w x) := by
  rw [post_eq]
  exact (h.thin.thin.hol_transit h.base _ (h.via_mem hx)).comp
    (h.hol_via hx) (fun _ => h.via_disc hx)

def mix (P : Suite K) (F : K → Family K) (a : K) (x : A) :=
  remix (P x.1).S (F x.1) a x.2.1 x.2.2

theorem hol_mix (h : Many w m P F a) (hx : x ∈ strips) :
    Hol (mix P F a) (disc w x) :=
  Hol.id.snd.snd.fst.pair ((h.hol_post hx).linear dropLin).snd

theorem lifts_mix (h : Many w m P F a) :
    LiftsOn (mix P F a) strips :=
  LiftsOn.id.snd.snd.fst.pair (h.lifts_post.linear dropLin).snd

end Many

namespace Session

theorem tiny (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    Tiny w (m-w) (remix p.S G a b) z where
  gap := h.thin.gap
  hol := (h.many.hol_mix (x:=(0,b,z)) ⟨hb,hz⟩).comp
    ((Hol.const 0).pair ((Hol.const b).pair .id)) (by
      intro y hy
      rw [disc_prod,disc_prod]
      exact ⟨mem_disc_self,mem_disc_self,hy⟩)
  small y hy := by
    have hd := price_drop (h.move hb (Many.hang_mem 0 (h.pilot.dst_map.band_mem
      (disc_subset_band hz h.pos.le hy))))
    rw [drop_sub,drop_hang] at hd
    exact ⟨show Price _ (y.1-y.1) by rw [sub_self]; exact .zero, hd.snd⟩

theorem remix_inv (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    remix p.S G a b (invMix p G a b z) = z :=
  (h.tiny hb hz).rightInv mem_disc_self

theorem inv_eq (h : Session w m p G a) (hb : Price 0 b) {y : Pt K} (hy : y ∈ band)
    (e : remix p.S G a b y = z) :
    invMix p G a b z = y := e ▸ (h.tiny hb hy).leftInv mem_disc_self

theorem inv_disc (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    invMix p G a b z ∈ disc w z :=
  (h.tiny hb hz).inv.mapsTo mem_disc_self

theorem inv_mem (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    invMix p G a b z ∈ band :=
  disc_subset_band hz h.pos.le (h.inv_disc hb hz)

theorem via (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    startAt p G a b z ∈ U :=
  Many.hang_mem _ (h.pilot.dst_map.band_mem (h.inv_mem hb hz))

end Session

namespace Many

def revise (P : Suite K) (F : K → Family K) (a : K) (x : A) :=
  (x.1,x.2.1,invMix (P x.1) (F x.1) a x.2.1 x.2.2)

variable {x y : A}

theorem thick (h : Many w m P F a) (hx : x ∈ strips) : disc w x ⊆ strips :=
  strips_thick hx h.pos.le

theorem revise_disc (h : Many w m P F a) (hx : x ∈ strips) :
    revise P F a x ∈ disc w x := by
  rw [disc_prod,disc_prod]
  exact ⟨mem_disc_self,mem_disc_self,(h.single x.1).inv_disc hx.1 hx.2⟩

theorem lifts_revise (h : Many w m P F a) :
    LiftsOn (revise P F a) strips := by
  refine LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
    (Captured.lifts (fun x hx => ((h.single x.1).tiny hx.1 hx.2).captured mem_disc_self)
      ?_ LiftsOn.id.snd.snd))
  exact h.lifts_mix.comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.snd))
    (fun _ hx => ⟨hx.1.1,disc_subset_band hx.1.2 h.pos.le hx.2⟩)

theorem hol_revise (h : Many w m P F a) (hx : x ∈ strips) :
    Hol (revise P F a) (disc w x) := by
  refine Hol.id.fst.pair (Hol.id.snd.fst.pair
    (Tiny.hol_inv (fun y hy => (h.single y.1).tiny (h.thick hx hy).1 (h.thick hx hy).2)
      Hol.id.snd.snd ?_))
  refine (h.hol_mix hx).comp (Hol.id.fst.fst.pair (Hol.id.fst.snd.fst.pair Hol.id.snd)) ?_
  rintro _ ⟨h1,h2⟩
  rw [disc_prod,disc_prod] at h1 ⊢
  exact ⟨h1.1,h1.2.1,disc_subset h1.2.2 h2⟩

theorem end_eq (P : Suite K) (F : K → Family K) (a : K) :
    (fun y : A => endAt (P y.1) (F y.1) a y.2.1 y.2.2) =
      (fun y => post P F a (revise P F a y)) := rfl

theorem hol_end (h : Many w m P F a) (hx : x ∈ strips) :
    Hol (fun y => endAt (P y.1) (F y.1) a y.2.1 y.2.2) (disc w x) := by
  rw [end_eq]
  exact (h.hol_post hx).comp (h.hol_revise hx)
    (fun _ hy => disc_subset hy (h.revise_disc (h.thick hx hy)))

theorem lifts_end (h : Many w m P F a) :
    LiftsOn (fun y : A => endAt (P y.1) (F y.1) a y.2.1 y.2.2) strips := by
  rw [end_eq]
  exact h.lifts_post.comp h.lifts_revise (fun _ hy => h.thick hy (h.revise_disc hy))

theorem start_eq (P : Suite K) (F : K → Family K) (a : K) :
    (fun y : A => startAt (P y.1) (F y.1) a y.2.1 y.2.2) =
      (fun y => (via P (revise P F a y)).2.2) := rfl

theorem hol_start (h : Many w m P F a) (hx : x ∈ strips) :
    Hol (fun y => startAt (P y.1) (F y.1) a y.2.1 y.2.2) (disc w x) := by
  rw [start_eq]
  exact (h.hol_via hx).snd.snd.comp (h.hol_revise hx)
    (fun _ hy => disc_subset hy (h.revise_disc (h.thick hx hy)))

end Many

namespace Session

/-! ## Equivariances -/

theorem raw (p : Plate K) (G : Family K) (a b : K) (z : Pt K) :
    action p.S G a b z = z.2 ⬝ᵥ ksp ((advect G a b (dst p.S (invMix p G a b z))).1 - z.1) := rfl

variable {r : K}

theorem routing (G : Family K) (a : K) :
    transport G a = transit (vectorField (gen fun _ => G)) a 0 := rfl

theorem zoom_transport (h : Session w m p G a) (hb : Price 0 b) (hr : 0 < r)
    (hr' : ExactPrice 0 r) (hu : u ∈ U) :
    transport G a b (scale r u) = scale r (transport G a b u) := by
  have d (x v : Full K) : difZ (scale r) x v = scale r v :=
    (HasDifZ.id.linear (scaleₗ r)).difZ
  rw [routing]
  refine h.thin.intertwines (f := scale r) h.thin 0 h.base hb hu (LiftsOn.id.linear (scaleₗ r))
    (fun _ _ => HolAt.id.linear (scaleₗ r)) (fun _ hx => zoom_mem_band hx hr')
    hr.ne' (fun _ _ v s => ?_)
    (fun _ hs _ hx => h.reg.conic _ hs (band_subset_slit hx) hr)
  rw [d,d,omega,omega,scale,scale]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,mul_sub]

theorem zoom_hang (r : K) (z : Pt K) :
    hang (zoom r z) 0 = scale r (hang z 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i using Fin.cases <;> simp [scale,hang_zero,hang_succ,zoom]

theorem zoom_launch (h : Session w m p G a) (hb : Price 0 b) (hr : 0 < r)
    (hr' : ExactPrice 0 r) (hz : z ∈ band) :
    advect G a b (dst p.S (zoom r z)) = zoom r (advect G a b (dst p.S z)) := by
  change drop (transport G a b (hang _ 0)) = _
  rw [h.pilot.dst_map.zoom_eq (band_subset_slit hz) hr,zoom_hang,
    h.zoom_transport hb hr hr' (Many.hang_mem 0 (h.pilot.dst_map.band_mem hz))]
  rfl

theorem zoom_action (h : Session w m p G a) (hb : Price 0 b) (hr : 0 < r)
    (hr' : ExactPrice 0 r) (hz : z ∈ band) :
    action p.S G a b (zoom r z) = r * action p.S G a b z := by
  have hm := h.inv_mem hb hz
  have e : remix p.S G a b (zoom r (invMix p G a b z)) =
      zoom r (remix p.S G a b (invMix p G a b z)) := by
    rw [remix,h.zoom_launch hb hr hr' hm]
    rfl
  rw [h.remix_inv hb hz] at e
  rw [raw,raw,h.inv_eq hb (zoom_mem_band hm hr') e,h.zoom_launch hb hr hr' hm]
  exact smul_dotProduct r _ _

/-- On the band we don't need to rescale. -/
theorem plain (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    carriedS p G a b z = action p.S G a b z := by
  have hs := band_subset_slit hz
  simp only [carriedS, carry, padded_eq]
  exact (h.zoom_action hb (len_pos hs) (exactPrice_len hz) (snapUnit_mem_band hs)).symm.trans
    (by rw [zoom_snapUnit hs])

section

def roll (t θ : K) (x : Full K) : Full K :=
  (AxK.rot θ x.1 + Pi.single 0 t, AxK.rot θ x.2)

theorem roll_hang (t θ : K) (z : Pt K) :
    hang (rigid t θ z) 0 = roll t θ (hang z 0) :=
  Prod.ext rfl (rot_ktx θ z.2 0).symm

theorem drop_roll (t θ : K) (x : Full K) : drop (roll t θ x) = rigid t θ (drop x) :=
  Prod.ext rfl (ksp_rot θ x.2)

variable {t θ : K} {q : Plate K} {L : Family K}

theorem dif_roll (x v : Full K) :
    difZ (roll t θ) x v = (AxK.rot θ v.1, AxK.rot θ v.2) := by
  have h : HasDifZ (fun x => x) x v v := .id
  exact ((((h.fst.linear (rot4Lin θ)).add (.const (Pi.single 0 t : KV 4))).congr_value
    (add_zero _)).pair (h.snd.linear (rot4Lin θ))).difZ

theorem hol_roll (x : Full K) : HolAt (roll t θ) x :=
  ((HolAt.id.fst.linear (rot4Lin θ)).add (.const (Pi.single 0 t : KV 4))).pair
    (HolAt.id.snd.linear (rot4Lin θ))

theorem roll_transport (h : Session w m p G a) (k : Session w m q L a) (hb : Price 0 b)
    (hg : ∀ s, Price 0 s → Like t θ (G s) (L s)) (hu : u ∈ U) :
    transport L a b (roll t θ u) = roll t θ (transport G a b u) := by
  have hl : LiftsOn (roll t θ) U := ((LiftsOn.id.fst.linear (rot4Lin θ)).add (.const (Pi.single 0 t : KV 4))).pair
    (LiftsOn.id.snd.linear (rot4Lin θ))
  simp only [routing]
  refine h.thin.intertwines (f := roll t θ) k.thin 0 h.base hb hu hl
    (fun _ _ => hol_roll _) ?_ one_ne_zero ?_ ?_
  · intro x hx
    show drop _ ∈ band
    rw [drop_roll]
    exact rigid_mem_band _ _ hx
  · intro x hx v r
    rw [one_mul,dif_roll,dif_roll]
    simp only [omega,dot_rot4_rot4]
  intro s hs x hx
  rw [one_mul]
  change L s (drop _) = _
  rw [drop_roll]
  exact hg s hs _ (band_subset_slit hx)

theorem roll_launch (h : Session w m p G a) (k : Session w m q L a) (hb : Price 0 b)
    (hl : Like t θ p.S q.S) (hg : ∀ s, Price 0 s → Like t θ (G s) (L s)) (hz : z ∈ band) :
    advect L a b (dst q.S (rigid t θ z)) =
      rigid t θ (advect G a b (dst p.S z)) := by
  change drop (transport L a b (hang _ 0)) = _
  rw [hl.dst (band_subset_slit hz) (k.start.mix.holAt (rigid_mem_band _ _ hz)), roll_hang,
    h.roll_transport k hb hg (Many.hang_mem 0 (h.pilot.dst_map.band_mem hz)), drop_roll]
  rfl

theorem equiv (h : Session w m p G a) (k : Session w m q L a) (hb : Price 0 b)
    (hl : Like t θ p.S q.S) (hg : ∀ s, Price 0 s → Like t θ (G s) (L s)) :
    Like t θ (carriedS p G a b) (carriedS q L a b) := by
  refine Like.of_band (degree_one.mpr (conic _ _ _ _)) (degree_one.mpr (conic _ _ _ _)) ?_
  intro z hz
  have hm := h.inv_mem hb hz
  have e : remix q.S L a b (rigid t θ (invMix p G a b z)) =
      rigid t θ (remix p.S G a b (invMix p G a b z)) := by
    rw [remix,h.roll_launch k hb hl hg hm]
    rfl
  rw [h.remix_inv hb hz] at e
  rw [k.plain hb (rigid_mem_band _ _ hz),h.plain hb hz,raw,raw,
    k.inv_eq hb (rigid_mem_band _ _ hm) e, h.roll_launch k hb hl hg hm]
  simp only [ksp_sub,rigid_ksp,rigid_snd,dotProduct_sub,dot_rot3_rot3]

end

/-! ## Boundary data -/

theorem chord_dst (h : Session w m p G a) (hz : z ∈ band) :
    z.2 ⬝ᵥ ksp ((dst p.S z).1 - z.1) = p.S z := by
  have hf := h.start.mix.holAt hz
  rw [← Conic.euler h.start.mix.conic (band_subset_slit hz) hf, dif_eq_dot hf]
  simp [dst, dotProduct_comm]
  exact congrArg _ (ksp_ktx ..)

theorem quiet (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band)
    (he : advect G a b (dst p.S z) = dst p.S z) :
    carriedS p G a b z = p.S z := by
  have e : remix p.S G a b z = z := by rw [remix,he]; rfl
  rw [h.plain hb hz, raw, h.inv_eq hb hz e, he, h.chord_dst hz]

theorem initial (h : Session w m p G a) (hz : z ∈ slit) :
    carriedS p G a a z = p.S z := by
  exact eq_of_conic (conic _ _ _ _) h.start.mix.conic
    (fun _ hx => h.quiet h.base hx (by rw [advect,flowZ_self,drop_hang])) hz

theorem still (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U)
    (he : ∀ s, Price 0 s → ∀ᶠ x in nhdsZ (drop u), G s x = 0) :
    transport G a b u = u := by
  refine h.thin.thin.still 0 h.base hb hu (fun s hs => ?_)
  change X (G s ∘ drop) u = _
  exact (X_congr (holAt_drop.contAtZ.tendsto.eventually (he s hs))).trans (X_const ..)

theorem kept (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ slit)
    (he : ∀ s, Price 0 s → ∀ᶠ x in nhdsZ (dst p.S z), G s x = 0) :
    carriedS p G a b z = p.S z := by
  obtain ⟨r,hr,hm⟩ := exists_zoom_mem_band hz
  apply mul_left_cancel₀ hr.ne'
  rw [← conic _ _ _ _ hz hr, ← h.start.mix.conic hz hr]
  have hy := h.pilot.dst_map.band_mem hm
  refine h.quiet hb hm ?_
  change drop (transport G a b (hang _ 0)) = _
  rw [h.still hb (Many.hang_mem _ hy), drop_hang]
  rw [drop_hang]
  intro s hs
  have ha : HolAt (zoom r⁻¹) (dst p.S (zoom r z)) :=
    ⟨0,(hol_zoom _).mono (subset_univ _)⟩
  have ht := ha.contAtZ.tendsto
  rw [show zoom r⁻¹ (dst p.S (zoom r z)) = dst p.S z by
    rw [h.pilot.dst_map.zoom_eq hz hr, zoom_inv hr.ne']] at ht
  filter_upwards [ht.eventually (he s hs), eventually_slit (band_subset_slit hy)] with x hx hm
  rw [h.reg.conic s hs hm (inv_pos.mpr hr)] at hx
  exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero hr.ne')

/-! ## Read the generator

Here is the essential calculation. Using the inverse remix, the old
and new physical endpoints have canonical transitions to reference
and one another. We work in mixed coordinates of the new graph and
record some data at the point level and at the germ level. Then a
differential form identity computes all partial derivatives at once.
-/

structure Ends (z : Pt K) (x y : Full K) : Prop where
  place : x.1 = z.1
  time : y.1 0 = x.1 0
  momentum : (drop y).2 = z.2

theorem start_drop (p : Plate K) (G : Family K) (a b : K) (z : Pt K) :
    drop (startAt p G a b z) = dst p.S (invMix p G a b z) := drop_hang ..

theorem origin_drop (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    drop (origin p G a b z) = src p.S (invMix p G a b z) := by
  rw [origin,drop_rewind,start_drop,h.pilot.back_dst (band_subset_slit (h.inv_mem hb hz))]

theorem ends (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    Ends z (origin p G a b z) (endAt p G a b z) := by
  have he := h.remix_inv hb hz
  have hx : (origin p G a b z).1 = (invMix p G a b z).1 :=
    congrArg Prod.fst (h.origin_drop hb hz)
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  refine ⟨hx.trans h1, ?_, h2⟩
  rw [endAt,h.time hb (h.via hb hz),hx]
  simp [startAt,hang,dst]

theorem stamp_eq (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    carriedS p G a b z = z.2 ⬝ᵥ ksp ((endAt p G a b z).1 - z.1) := by
  rw [h.plain hb hz,raw]
  rfl

theorem Ends.chord_eq {x y : Full K} (h : Ends z x y) :
    chord x y = z.2 ⬝ᵥ ksp (y.1 - z.1) := by
  rw [OpticK.chord_eq,dotProduct,Fin.sum_univ_succ,
    Pi.sub_apply,h.time,sub_self,mul_zero,zero_add,h.place,← h.momentum]
  rfl

theorem stamp_chord (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    carriedS p G a b z = chord (origin p G a b z) (endAt p G a b z) := by
  rw [h.stamp_eq hb hz,(h.ends hb hz).chord_eq]

structure Record (S : Family K) (b : K) (z : Pt K) (x y : Full K) (g : K) : Prop
    extends Ends z x y where
  hol : HolAt (Function.uncurry S) (b,z)
  dif (s : K) (v : Pt K) :
    difZ (Function.uncurry S) (b,z) (s,v) =
      (x.2-y.2) ⬝ᵥ v.1 + ksp (y.1-x.1) ⬝ᵥ v.2 + s*g

namespace Record

variable {S : Family K} {x y : Full K} {g : K}

theorem of_chord {f j : K × Pt K → Full K} (hf : HolAt f (b,z))
    (hj : HolAt j (b,z)) (he : ∀ᶠ c in nhdsZ (b,z), Ends c.2 (f c) (j c))
    (hs : ∀ᶠ c in nhdsZ (b,z), Function.uncurry S c = chord (f c) (j c))
    (hl : ∀ v : K × Pt K, liouville (j (b,z)) (difZ j (b,z) v) =
      v.1 * g + liouville (f (b,z)) (difZ f (b,z) v)) :
    Record S b z (f (b,z)) (j (b,z)) g := by
  have h := of_eventually_nhdsZ he
  refine ⟨h,(holAt_chord hf hj).congr (hs.mono fun _ e => e.symm),fun s v => ?_⟩
  have hid : HasDifZ (fun c => c) (b,z) (s,v) (s,v) := .id
  have h1 := ((hf.hasDifZ (s,v)).fst.congr (he.mono fun _ e => e.place)).difZ.symm.trans
    hid.snd.fst.difZ
  have h2 := ((((hj.hasDifZ (s,v)).linear dropLin).snd.congr
    (he.mono fun _ e => e.momentum))).difZ.symm.trans hid.snd.snd.difZ
  have h3 := difZ_chord hf hj (s,v)
  have pair : ((j (b,z)).1 - (f (b,z)).1) ⬝ᵥ (difZ j (b,z) (s,v)).2 =
      ksp ((j (b,z)).1 - (f (b,z)).1) ⬝ᵥ v.2 := by
    rw [dotProduct,Fin.sum_univ_succ,Pi.sub_apply,h.time,sub_self,zero_mul,zero_add,← h2]
    rfl
  rw [hl,h1,pair,sub_add_eq_sub_sub, sub_right_comm,
    sub_self,zero_sub,← sub_eq_add_neg] at h3
  rw [difZ_congr hs]
  exact sub_eq_iff_eq_add.mp h3

theorem clock (h : Record S b z x y g) : ds S b z = g := by
  have hd := h.dif 1 0
  rw [difZ_left] at hd
  simp only [Prod.fst_zero,Prod.snd_zero,dotProduct_zero,zero_add,one_mul] at hd
  exact hd

theorem spatial (h : Record S b z x y g) (v : Pt K) :
    difZ (S b) z v = (x.2-y.2) ⬝ᵥ v.1 + ksp (y.1-x.1) ⬝ᵥ v.2 := by
  have hd := h.dif 0 v
  rw [difZ_right,zero_mul,add_zero] at hd
  exact hd

theorem cost (h : Record S b z x y g) :
    dt (S b) z = x.2 0 - y.2 0 := by
  simp [dt,h.spatial]

theorem source (h : Record S b z x y g) : src (S b) z = drop x := by
  refine Prod.ext h.place.symm (funext fun i => ?_)
  change z.2 i + dx (S b) z i = x.2 i.succ
  simp [dx,h.spatial,← h.momentum,drop]

theorem target (h : Record S b z x y g) : dst (S b) z = drop y := by
  have hp : dp (S b) z = ksp (y.1-x.1) := funext fun i => by simp [dp,h.spatial]
  refine Prod.ext ?_ h.momentum.symm
  change z.1 + ktx 0 (dp (S b) z) = y.1
  rw [hp,← h.place,show 0 = (y.1 - x.1) 0 by rw [Pi.sub_apply,h.time,sub_self],
    ktx_ksp,add_sub_cancel]

end Record

theorem hol_in (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    HolAt (Function.uncurry (startAt p G a)) (b,z) :=
  ((h.many.hol_start (x:=(0,b,z)) ⟨hb,hz⟩).atZ (.disc ..)).comp
    ((HolAt.const 0).pair .id)

theorem fee (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U)
    (r : K) (v : Full K) :
    liouville (transport G a b u) (difZ (Function.uncurry (transport G a)) (b,u) (r,v)) =
      r * G b (drop (transport G a b u)) + liouville u v := by
  rw [routing]
  exact h.thin.liouville_moving 0 h.base hb hu (fun _ hs _ hx => h.euler hs hx) r v

theorem record (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    Record (carriedS p G a) b z (origin p G a b z) (endAt p G a b z)
      (G b (drop (endAt p G a b z))) := by
  have hu := h.via hb hz
  have hs := band_subset_slit hu
  have hf := h.hol_in hb hz
  have ht := h.hol hb hu
  have hr := h.pilot.rewind_hol hs
  have hn : ∀ᶠ c in nhdsZ (b,z), c ∈ strip :=
    show NearZ (b,z) strip from ⟨0,strip_thick ⟨hb,hz⟩ le_rfl⟩
  let f := Function.uncurry (startAt p G a)
  let j (c : K × Pt K) := (c.1,f c)
  change HolAt f (b,z) at hf
  change HolAt (rewind p) (f (b,z)) at hr
  change HolAt _ (j (b,z)) at ht
  have hj : HolAt j (b,z) := HolAt.id.fst.pair hf
  refine Record.of_chord (hr.comp hf) (ht.comp hj)
    (hn.mono fun _ hc => h.ends hc.1 hc.2)
    (hn.mono fun _ hc => h.stamp_chord hc.1 hc.2) ?_
  intro v
  have dh : HasDifZ j (b,z) v (v.1,difZ f (b,z) v) := HasDifZ.id.fst.pair (hf.hasDifZ v)
  have hd := (dh.comp ht).difZ
  change drop (f (b,z)) ∈ slit at hs
  rw [hr.difZ_comp hf,hd,h.pilot.liouville hs]
  exact h.fee hb hu v.1 (difZ f (b,z) v)

end Session

/-! ## Regularity -/

namespace Many

def S (P : Suite K) (F : K → Family K) (a : K) (v : K) :=
  carriedS (P v) (F v) a

def write (P : Suite K) (F : K → Family K) (a : K) (x : A) :=
  x.2.2.2 ⬝ᵥ ksp ((endAt (P x.1) (F x.1) a x.2.1 x.2.2).1 - x.2.2.1)

theorem writes (h : Many w m P F a) :
    EqOn (write P F a) (unpack (S P F a)) strips :=
  fun _ hx => ((h.single _).stamp_eq hx.1 hx.2).symm

theorem lifts (h : Many w m P F a) :
    LiftsOn (unpack (S P F a)) strips := by
  have hf := h.lifts_end.fst.sub LiftsOn.id.snd.snd.fst
  have hw : LiftsOn (write P F a) strips := by
    unfold write dotProduct ksp
    apply LiftsOn.sum
    exact fun i _ => (LiftsOn.id.snd.snd.snd.apply i).mul (hf.apply i.succ)
  exact hw.congr h.writes

theorem hol (h : Many w m P F a) {x} (hx : x ∈ strips) :
    Hol (unpack (S P F a)) (disc w x) := by
  have hf := (h.hol_end hx).fst.sub Hol.id.snd.snd.fst
  have hw : Hol (write P F a) (disc w x) := by
    unfold write dotProduct ksp
    apply Hol.sum
    exact fun i _ => (Hol.id.snd.snd.snd.apply i).mul (hf.apply i.succ)
  exact hw.congr (fun _ hy => h.writes (h.thick hx hy))

end Many

namespace Session

theorem derivative (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    HasDifZ (fun s => carriedS p G a s z) b 1 (G b (drop (endAt p G a b z))) := by
  have ht := h.record hb hz
  have ha : HolAt (fun s => carriedS p G a s z) b :=
    ht.hol.comp (f:=fun s => (s,z)) (HolAt.id.pair (.const z))
  exact (ha.hasDifZ _).congr_value ht.clock

theorem end_mem (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    drop (endAt p G a b z) ∈ band := by
  rw [mem_band,(h.ends hb hz).momentum]
  exact hz

theorem paid (h : Session w m p G a) (hb : Price 0 b) :
    Paid m (carriedS p G a b - p.S) := by
  intro z hz
  have hs := Clock.ord.uIcc_subset h.base hb
  have hl : LiftsOn (fun s => carriedS p G a s z) (uIcc a b) :=
    h.many.lifts.comp ((LiftsOn.const 0).pair (LiftsOn.id.pair (.const z)))
      (fun _ ht => ⟨hs ht,hz⟩)
  obtain ⟨t,ht,e⟩ := intermediate hl (fun _ ht => h.derivative (hs ht) hz)
  rw [Pi.sub_apply, ← h.initial (band_subset_slit hz), e, ← add_zero m]
  exact (h.reg.paid _ (hs ht) _ (h.end_mem (hs ht) hz)).mul (hb.sub h.base)

end Session

namespace Many

theorem streams (h : Many w m P F a) : Streams w (-w) (S P F a) where
  conic _ _ _ := conic _ _ _ _
  hol _ := h.hol
  lifts := h.lifts
  paid v b hb := by
    have hp := (h.single v).paid hb
    exact fun z hz => by
      have ht := ((hp z hz).mono (show -w ≤ m by linarith only [h.ten,h.pos])).add
        (h.start.mix.paid v z hz)
      rw [Pi.sub_apply,sub_add_cancel] at ht
      exact ht

theorem joint (h : Many w m P F a) (hb : Price 0 b) :
    Joint w (fun v => S P F a v b) where
  nonneg := h.pos.le
  conic _ := conic _ _ _ _
  hol x hx := (h.streams.hol (x.1,b,x.2) ⟨hb,hx⟩).comp
    (Hol.id.fst.pair ((Hol.const b).pair Hol.id.snd)) (by
      intro y hy
      rw [disc_prod] at hy
      rw [disc_prod,disc_prod]
      exact ⟨hy.1,mem_disc_self,hy.2⟩)
  lifts := h.lifts.comp (LiftsOn.id.fst.pair ((LiftsOn.const b).pair LiftsOn.id.snd))
    (fun _ hx => ⟨hb,hx⟩)
  paid v := h.streams.paid v _ hb

theorem works (h : Many w m P F a) (hb : Price 0 b) :
    Works w (fun v => carry (P v) (F v) a b) :=
  ⟨h.joint hb,h.start.graph,h.start.shiftSafe (h.joint hb)
    (fun v => (h.single v).paid hb) (by linarith only [h.pos,h.ten])⟩

end Many

namespace Session

theorem valid (h : Session w m p G a) (hb : Price 0 b) :
    Pilot w (carry p G a b) :=
  (h.many.works hb).valid 0

theorem stream (h : Session w m p G a) :
    Stream w (-w) (carriedS p G a) :=
  h.many.streams.at_v 0

theorem ode (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ slit) :
    ds (carriedS p G a) b z = G b (dst (carriedS p G a b) z) := by
  have hy : ShiftMap w (dst (carriedS p G a b)) := (h.valid hb).dst_map
  have hc : Conic (G b ∘ dst (carriedS p G a b)) := by
    intro x hx r hr
    rw [Function.comp_apply,hy.zoom_eq hx hr,h.reg.conic _ hb (hy.slit_mem hx) hr]
    rfl
  refine eq_of_conic (h.stream.conic_ds hb) hc ?_ hz
  intro x hx
  rw [Function.comp_apply,(h.record hb hx).clock,(h.record hb hx).target]

theorem change_target (h : Session w m p G a) (hb : Price 0 b) :
    Paid (m - 10*w) ((carry p G a b).target - p.target) := by
  intro x hx
  have hm := h.pilot.ofDst_map.band_mem hx
  have ht := h.start.read.local_price (h.valid hb).valid hx
    (show 2*w < m by linarith only [h.pos,h.ten])
    (fun _ hy => h.paid hb _ (disc_subset_band hm h.pos.le hy))
  rw [show (carry p G a b).H = p.H from rfl, sub_self,sub_zero] at ht
  exact ht.mono (by linarith only [h.pos])

/-! ## Fit -/

theorem energy (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    over (carry p G a b).target (endAt p G a b z) = over p.target (startAt p G a b z) := by
  have hr := h.record hb hz
  calc
    _ = over p.H (origin p G a b z) := by
      have ht : (carry p G a b).target (dst (carriedS p G a b) z) =
          p.H (src (carriedS p G a b) z) + dt (carriedS p G a b) z :=
        (h.valid hb).target_dst (band_subset_slit hz)
      rw [over,over,← hr.target,ht,hr.source,hr.cost]
      abel
    _ = _ := congrFun (over_rewind p) _

variable {L : Family K} {d e : ℝ} {s : K}

theorem discrepancy (h : Session w m p G a) (hs : Price 0 s) (hu : u ∈ U)
    (hl : HolAt (Function.uncurry L) (s,drop u)) :
    difZ (fun t => over (L t) u) s 1 + br (G s ∘ drop) (over (L s)) u =
      error L G s (drop u) := by
  have hg := h.reg.holAt_z hs (band_subset_slit hu)
  have hx : HolAt (L s) (drop u) :=
    hl.comp (f:=fun v => (s,v)) ((HolAt.const s).pair .id)
  have ht : HolAt (fun t => L t (drop u)) s :=
    hl.comp (f:=fun t => (t,drop u)) (HolAt.id.pair (.const _))
  have hd := ((HasDifZ.const (u.2 0)).add (ht.hasDifZ 1)).difZ
  have hg' : HolAt (G s ∘ drop) u := hg.comp holAt_drop
  rw [br_skew hg' (holAt_over hx), drift_drop hx hg]
  unfold over
  rw [hd,zero_add,error,ds,sub_eq_add_neg]

theorem within (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U)
    (hd : d ≤ m - 10*w) :
    drop (transport G a b u) ∈ disc d (drop u) :=
  drop_mem_disc ((h.move hb hu).high (by linarith only [hd,h.pos]))

theorem track (h : Session w m p G a) (hb : Price 0 b) (hu : u ∈ U)
    (hd : 0 ≤ d) (hd' : d ≤ m - 10*w) (hz : z ∈ band) (huz : drop u ∈ disc d z)
    (hl : LiftsOn (Function.uncurry L) strip)
    (hr : ∀ x ∈ strip, HolAt (Function.uncurry L) x)
    (he : ∀ s, Price 0 s → ∀ y ∈ disc d z, Price e (error L G s y)) :
    Price e (over (L b) (transport G a b u) - over (L a) u) := by
  rw [routing]
  refine h.thin.traces (L:=fun s => over (L s)) 0 h.base hb hu ?_ ?_ ?_
  · have ht : LiftsOn (fun x : K × Full K => (x.1,drop x.2)) (clock ×ˢ U) :=
      LiftsOn.id.fst.pair (LiftsOn.id.snd.linear dropLin)
    have ht' : LiftsOn (fun x : K × Full K => x.2.2 0) (clock ×ˢ U) :=
      LiftsOn.id.snd.snd.apply 0
    exact ht'.add (hl.comp ht (fun _ hx => hx))
  · intro x hx
    have ht : HolAt (fun y => (y.1,drop y.2)) x :=
      HolAt.id.fst.pair (HolAt.id.snd.linear dropLin)
    have ht' : HolAt (fun y => y.2.2 0) x := HolAt.id.snd.snd.apply 0
    let f (y : K × Full K) := (y.1,drop y.2)
    change HolAt f x at ht
    have h₀ := (hr (f x) hx).comp ht
    exact ht'.add h₀
  intro s hs
  have ht := Clock.ord.uIcc_subset h.base hb hs
  let y := transport G a s u
  have hy : drop y ∈ disc d z := disc_subset huz (h.within ht hu hd')
  have hy' : y ∈ U := disc_subset_band hz hd hy
  rw [← routing]
  change Price e (difZ (fun t => over (L t) y) s 1 + br (G s ∘ drop) (over (L s)) y)
  rw [h.discrepancy ht hy' (hr _ ⟨ht,hy'⟩)]
  exact he s ht _ hy

theorem covers (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band) :
    ∃ x ∈ band, drop (endAt p G a b x) = z := by
  have hx := (h.valid hb).ofDst_map.band_mem hz
  exact ⟨_,hx,(h.record hb hx).target.symm.trans
    ((h.valid hb).dst_ofDst (band_subset_slit hz))⟩

theorem over_sub (f g : Fn K) (v : Full K) :
    over f v - over g v = f (drop v) - g (drop v) :=
  add_sub_add_left_eq_sub ..

theorem fits (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ band)
    (hd : 0 ≤ d) (hd' : d ≤ m - 10*w)
    (hl : LiftsOn (Function.uncurry L) strip)
    (hr : ∀ x ∈ strip, HolAt (Function.uncurry L) x)
    (he : ∀ s, Price 0 s → ∀ y ∈ disc d z, Price e (error L G s y))
    (hi : Fits p (L a) e (disc d z)) :
    Fits (carry p G a b) (L b) e (disc d z) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := h.covers hb (disc_subset_band hz hd hy)
  have hu := h.via hb hx
  have hd2 := h.within hb hu hd'
  have hd3 := disc_subset hy (show drop _ ∈ _ from (mem_disc.mp hd2).sub_symm)
  rw [← over_sub,h.energy hb hx]
  refine Price.sub_trans ?_ (h.track hb hu hd hd' hz hd3 hl hr he).sub_symm
  rw [over_sub]
  exact hi _ hd3

theorem sphere_extend (hz : z ∈ sphere) (hd : 0 ≤ d) {f : Fn K}
    (hf : Conic f) (hs : ∀ y ∈ sphere ∩ disc d z, Price e (f y)) :
    ∀ y ∈ disc d z, Price e (f y) := by
  intro y hy
  have hz' := sphere_subset_band hz
  have hy' := disc_subset_band hz' hd hy
  have hx := band_subset_slit hy'
  have hsphere := snapUnit_mem_sphere hx
  have hy2 := snapUnit_mem_disc hz' hd hy
  rw [snapUnit_sphere hz] at hy2
  rw [← zoom_snapUnit hx,hf (snapUnit_mem_slit hx) (len_pos hx), ← zero_add e]
  exact (exactPrice_len hy').price.mul (hs _ ⟨hsphere,hy2⟩)

theorem fits_sphere (h : Session w m p G a) (hb : Price 0 b) (hz : z ∈ sphere)
    (hd : 0 ≤ d) (hd' : d ≤ m - 10*w)
    {w' r : ℝ} (hl : Stream w' r L)
    (he : ∀ s, Price 0 s → ∀ y ∈ sphere ∩ disc d z, Price e (error L G s y))
    (hi : Fits p (L a) e (sphere ∩ disc d z)) :
    Fits (carry p G a b) (L b) e (sphere ∩ disc d z) := by
  have hc : Conic (fun y => p.target y - L a y) := by
    intro x hx t ht
    dsimp only
    rw [h.start.target.conic hx ht,hl.conic _ h.base hx ht,mul_sub]
  intro y hy
  exact h.fits hb (sphere_subset_band hz) hd hd' hl.lifts (fun _ hx => ⟨_,hl.hol _ hx⟩)
    (fun s hs => sphere_extend hz hd (hl.conic_error h.reg hs) (he s hs))
    (sphere_extend hz hd hc hi) y hy.2

theorem result (h : Session w m p G a) : Carried w m p G a where
  valid hb := (h.valid hb).valid
  stream := h.stream
  initial := h.initial
  ode := h.ode
  change_S hb := (h.paid hb).mono (by linarith only [h.pos])
  change_target := h.change_target
  kept := h.kept
  fits hb := h.fits hb
  fits_sphere hb hz hd hd' hl := h.fits_sphere hb hz hd hd' hl

end Session

end

public theorem provideCarry [Theory] [ArcTheory] [GenericTheory] [TransferTheory]
    [FilterTheory] [ElemTheory] [IntegrationTheory] [SolveTheory] :
    CarryTheory where
  carried hw ht hp hg ha := Session.result ⟨hw,ht,hp,hg,ha⟩
  carry_equiv hw ht ha hb hp hq hg hl :=
    Session.equiv ⟨hw,ht,hp,hg,ha⟩ ⟨hw,ht,hq,hl,ha⟩ hb
  carry_works hw ht ha hb hp hf := Many.works ⟨hw,ht,hp,hf,ha⟩ hb
  carry_streams hw ht ha hp hf := Many.streams ⟨hw,ht,hp,hf,ha⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Plate.Carry.provideCarry

/-! ## Editing the source plate

An edit of the reference by `G` is transported by carrying backwards
on the physical side. Use equivariance of the graph dynamics and
the costless fit clause.
-/

namespace Edit
variable [Zoom] [Theory] {w m e : ℝ} {p : Plate K} {G L : Family K}
  {a b s : K} {z : Pt K}

def through (p : Plate K) (G : Family K) (s : K) := G s ∘ p.back

def board (p : Plate K) (L : Family K) (s : K) : Plate K := ⟨p.S,L s⟩

def field (p : Plate K) (L : Family K) (s : K) := (board p L s).target

omit [Theory] in
theorem ready (hp : Valid w p) (hl : Stream w (-w) L) (hs : Price 0 s) :
    Valid w (board p L s) :=
  ⟨hp.mix,hl.regular hp.nonneg le_rfl hs,hp.safe⟩

theorem pull (hp : Valid w p) (hg : Stream w m G) :
    Stream w m (through p G) where
  conic _ hs _ hz _ hr := by
    have h := hp.read.back_map
    rw [through,Function.comp_apply,h.zoom_eq hz hr,hg.conic _ hs (h.slit_mem hz) hr]
    rfl
  hol x hx := by
    have h := hp.read.back_map
    rw [disc_prod]
    refine (hg.hol (x.1,p.back x.2) ⟨hx.1,h.band_mem hx.2⟩).comp
      (Hol.id.fst.pair ((h.hol hx.2).comp Hol.id.snd (fun _ hy => hy.2))) ?_
    intro y hy
    rw [disc_prod]
    exact ⟨hy.1,h.preserves hx.2 hp.nonneg hy.2⟩
  lifts := by
    have h := hp.read.back_map
    exact hg.lifts.comp (LiftsOn.id.fst.pair (h.lifts.comp LiftsOn.id.snd (fun _ hx => hx.2)))
      (fun _ hx => ⟨hx.1,h.band_mem hx.2⟩)
  paid _ hs _ hz := hg.paid _ hs _ (hp.read.back_map.band_mem hz)

theorem screen (hp : Valid w p) (hl : Stream w (-w) L) :
    Stream w (-w) (field p L) := by
  have hn := pull hp hp.graph.neg.stream
  have e : field p L = through p L +
      (through p (fun _ => -p.H) + (fun _ => p.target)) := by
    funext s x
    change L s (p.back x) + dt p.S (ofDst p.S x) =
      L s (p.back x) + (-p.H (p.back x) + p.target x)
    rw [Plate.target,neg_add_cancel_left]
  rw [e]
  exact (pull hp hl).add (hn.add hp.target.stream)

theorem back_dst (hp : Valid w p) (hz : z ∈ slit) :
    p.back (dst p.S z) = src p.S z := by rw [Plate.back,hp.read.ofDst_dst hz]

variable [ArcTheory] [ElemTheory]

theorem same (hp : Valid w p) {t θ} (h : Like t θ p.S p.S)
    (hg : Like t θ (G s) (G s)) : Like t θ (through p G s) (through p G s) := by
  intro x hx
  rw [← hp.read.dst_ofDst hx]
  have hz := hp.read.ofDst_map.slit_mem hx
  have hr := rigid_mem_slit t θ hz
  have ha := hp.mix.holAt_slit hr
  rw [through,Function.comp_apply,Function.comp_apply,← h.dst hz ha,back_dst hp hr,
    back_dst hp hz,h.src hz ha]
  exact hg _ (hp.read.src_map.slit_mem hz)

theorem cost (hp : Valid w p) (hg : Stream w m G) (hl : Stream w (-w) L)
    (hs : Price 0 s) (hz : z ∈ band) :
    error (field p L) (through p G) s z = error L G s (p.back z) := by
  have hx := hp.read.back_map.slit_mem (band_subset_slit hz)
  have ht := (((hl.holAt_s hs hx).hasDifZ 1).add (.const (dt p.S (ofDst p.S z)))).difZ
  rw [add_zero] at ht
  have hk : drift (field p L s) (through p G s) z = drift (L s) (G s) (p.back z) :=
    (ready hp hl hs).read.drift (Y:=G s) (band_subset_slit hz) (hg.holAt_z hs hx)
  exact congrArg₂ (· - ·) ht hk

theorem result [CarryTheory] (hw : 0 < w) (hm : 100*w ≤ m) (ha : Price 0 a) (hb : Price 0 b)
    (hp : Valid w p) (hg : Stream w m G) (hl : Stream w (-w) L)
    (he : ∀ z ∈ band, L a z = p.H z) :
    Precomposed w m p G a b L := by
  have ht := pull hp hg
  have hs := screen hp hl
  have hk := carried hw hm (ready hp hl hb) ht hb
  refine ⟨hk.valid ha,hk.change_S ha,?_,?_,?_⟩
  · intro z hz h
    refine hk.kept ha hz ?_
    have hv := (hp.read.back_map.holAt_slit (hp.read.dst_map.slit_mem hz)).contAtZ.tendsto
    rw [back_dst hp hz] at hv
    exact fun _ hq => hv.eventually (h _ hq)
  · intro t θ h hlk
    exact carry_equiv hw hm hb ha hp hp ht ht h (fun _ hq => same hp h (hlk _ hq))
  intro e h z hz
  have ef : field p L a z = p.target z := by
    change L a (p.back z) + dt p.S (ofDst p.S z) = _
    rw [he _ (hp.read.back_map.band_mem hz)]
    rfl
  rw [Pi.sub_apply, ← ef]
  refine hk.fits ha hz le_rfl (by linarith only [hw,hm]) hs.lifts
    (fun _ hx => ⟨_,hs.hol _ hx⟩) ?_ ?_ z mem_disc_self
  · intro s hq y hy
    have hy' := disc_subset_band hz le_rfl hy
    rw [cost hp hg hl hq hy']
    exact h _ hq _ (hp.read.back_map.band_mem hy')
  intro y _
  rw [field,sub_self]
  exact Price.zero

end Edit

public theorem providePrecompose [Theory] [CarryTheory] [ArcTheory] [ElemTheory] :
    PrecomposeTheory where
  precomposed := Edit.result

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Plate.Carry.providePrecompose

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Carry
