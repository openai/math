module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Harness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Frames
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Mat.Little
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# Certificates for the pressure comparison

A certificate `Ticket` at a given `Shot`, contraction parameters `j,c`
and rotation `Q` is built from:
* A world certificate connecting worlds on a common alphabet;
* A cap block into the row side, which, by connection to those worlds,
  realizes the left factors of interest up to cash.

It charges additive cost: the world exchange budget plus matrix cost. We
get the needed pressure comparison (`Ticket.compare`), with a small further
cost due to target scores.

`Pass` is the asymptotic predicate: for all rotations, the certificate
is available; we use Haar-average cost and renormalize to metric units;
we quantify also over self-dilation of the ray and require a linear cost
bound in this parameter. This gives the transfer inequality
(`Pass.transfer`), and is closed under tensor and cheap matrix action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open _root_.Filter Filter Row MeasureTheory
open BSD.P2.Count (Scale)
open scoped NumberField NNReal Packet

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {σ : Scale} {s : Finset (FPlace F)}
  {R R' : Shape Tick} {Λ : Type} [Fintype Λ]
variable {k : Shot} {j : ℝ} {Q : Packet.Frame}

/-- Ratio for the short comparison. -/
def short (j : ℝ) : ℝ≥0 := ⟨tiny j, by unfold tiny; positivity⟩

lemma short_small (hj : 1 ≤ j) : short j ≤ 1 := by
  change tiny j ≤ (1:ℝ)
  have : 0 ≤ j := by linarith
  unfold tiny
  nlinarith only [inv_nonneg.mpr this, inv_le_one_of_one_le₀ hj]

def side (σ : Scale) (k : Shot) (j : ℝ) (Q : Packet.Frame) : Base :=
  (-(U σ k * j^4)) • Q east

abbrev row (k : Shot) (R : Shape Tick) := R.pull (Tick.mk k)

def place (Q : Packet.Frame) (a : Base) (d : ℝ≥0) : Point → Point :=
  Space.map (fun x => Q x + (d:ℝ) • a)

@[simp] lemma place_origin (Q : Packet.Frame) (a : Base) (d : ℝ≥0) :
    place Q a d 0 = Base.place ((d:ℝ) • a) := by
  change Base.place (Q 0 + _) = _
  rw [map_zero,zero_add]

/-- Realization by a world and cap block: the left factor placed at the given side,
in the given rotation, agrees up to cash with the connected system. -/
def Emits (σ : Scale) (k : Shot) (j : ℝ) (Q : Packet.Frame) (d : ℝ≥0)
    (b : Wagon s R)
    (G : CapBlock F (U σ k) j Λ (row k R)) (L : World s Λ) : Prop :=
  ∀ (v : s) (i : DeskIx), ∃ p,
    Factor.map (place Q (side σ k j Q) d) (b (d*horizon j) v ⟨k,i.2⟩) =
      G.wrap v.val (side σ k j Q) d i.2 (L v i) * Factor.cash p

/-- A certificate. -/
def Ticket (σ : Scale) (k : Shot) (j : ℝ) (Q : Packet.Frame) (c : ℝ≥0)
    (b : Wagon s R) (p : ℝ) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ)
    (G : CapBlock F (U σ k) j Λ (row k R)) (L S : World s Λ) (z : ℝ),
    z + G.z ≤ p ∧
    Emits σ k j Q c b G L ∧ Emits σ k j Q (short j) b G S ∧
    World.Cert (side σ k j Q) c L S z

/-- The asymptotic pressure condition. -/
def Pass (σ : Scale) (b : Wagon s R) (p : ℝ) : Prop :=
  ∀ ξ > (0:ℝ), ∀ c : ℝ≥0, 0 < (c:ℝ) → ∀ ε > (0:ℝ),
  ∀ᶠ j in atTop, ∀ᶠ k in (shot σ).toFilter,
    ∃ f, Integrable f Packet.haar ∧
      j / U σ k * (∫ Q, f Q ∂Packet.haar) ≤ ξ*p + ε ∧
      ∀ Q, Ticket σ k j Q c (b.dil ξ) (f Q)

lemma norm_side (σ : Scale) (k : Shot) (j : ℝ) (Q : Packet.Frame) :
    ‖side σ k j Q‖ = U σ k * j^4 := by
  have u := U_pos σ k
  rw [side,norm_smul,Q.norm_map,east.property, mul_one, norm_neg,
    Real.norm_of_nonneg (by positivity)]

variable {d c : ℝ≥0} {b : Wagon s R} {b' : Wagon s R'} {p p' : ℝ}

lemma Emits.pair {Λ' : Type} [Fintype Λ']
    {G : CapBlock F (U σ k) j Λ (row k R)} {L : World s Λ}
    {H : CapBlock F (U σ k) j Λ' (row k R')} {L' : World s Λ'}
    (h : Emits σ k j Q d b G L) (g : Emits σ k j Q d b' H L') :
    Emits σ k j Q d (b.tensor b') (G.tensor H) (L.pair L') := by
  intro v i
  obtain ⟨p,h⟩ := h v i
  obtain ⟨q,g⟩ := g v i
  refine ⟨p+q,?_⟩
  rw [Wagon.tensor, Scroll.tensor_apply, map_mul]
  erw [← Factor.pull_map, ← Factor.pull_map, h, g]
  erw [map_mul,map_mul, Factor.pull_cash,Factor.pull_cash,mul_mul_mul_comm,
    Factor.cash_add]
  congr 1
  exact (G.wrap_pair H _ _ _ _ (L v i) (L' v i)).symm

lemma Ticket.pair (h : Ticket σ k j Q c b p) (h' : Ticket σ k j Q c b' p') :
    Ticket σ k j Q c (b.tensor b') (p+p') := by
  obtain ⟨_,_,_,G,_,_,z,r,l,k,g⟩ := h
  obtain ⟨_,_,_,H,_,_,z',r',l',k',g'⟩ := h'
  refine ⟨_,_, inferInstance, G.tensor H, _,_, z+z',?_,l.pair l', k.pair k', g.pair g'⟩
  exact (add_add_add_comm z z' G.z H.z).trans_le (add_le_add r r')

omit [NumberField F] [Places F] in
lemma post_split (k : Shot) (f : Coords R' R (𝓞 F)) :
    (f.mat.pull (Tick.mk k)).Retracts :=
  ⟨_,(f.pull _).inv_mat⟩

lemma post_bound (k : Shot) {f : Coords R' R (𝓞 F)} (cheap : f.Small) :
    ∃ K, ∀ t i (v : IPlace F),
      ∑ l, v.abs (f.mat.pull (Tick.mk k) t i l) ≤ K := by
  obtain ⟨K,h⟩ := cheap.mat.tr.bound
  refine ⟨K,fun t i v => ?_⟩
  exact h (fun r => v.abs r) (by simp) (by simp) (by simp)
    (fun x y => by simpa using v.abs.add_le (x:F) (y:F)) _ _

def post (G : CapBlock F (U σ k) j Λ (row k R)) {f : Coords R' R (𝓞 F)} (cheap : f.Small) :
    CapBlock F (U σ k) j Λ (row k R') :=
  G.post _ (post_split k f) (post_bound k cheap)

lemma Emits.post {G : CapBlock F (U σ k) j Λ (row k R)} {L : World s Λ}
    (h : Emits σ k j Q d b G L) {f : Coords R' R (𝓞 F)} (cheap : f.Small) :
    Emits σ k j Q d (b.act f.mat) (Approx.post G cheap) L := by
  intro v i
  obtain ⟨p,h⟩ := h v i
  refine ⟨p,?_⟩
  rw [Wagon.act, Scroll.act_apply,Factor.map_matmul,h,Factor.matmul_mul_cash,
    Approx.post,CapBlock.wrap_post]; rfl

lemma Ticket.post (h : Ticket σ k j Q c b p)
    {f : Coords R' R (𝓞 F)} (cheap : f.Small) :
    Ticket σ k j Q c (b.act f.mat) p := by
  obtain ⟨_,_,_,G,L,S,z,r,l,k,g⟩ := h
  exact ⟨_,_, ‹_›,Approx.post G cheap,L,S,z,r,l.post cheap,k.post cheap,g⟩

variable {m : Menu Tick} {X : m.rig (𝓞 F)}

private lemma rotate (Q : Packet.Frame) (T : Target X) (k : Shot) (b : Wagon s X.shape)
    (d : ℝ≥0) (j w : ℝ) (v : s) (t : Temp) (ω : Coin v.val t) :
    let f := (supply F).loc v.val t ω
    let r := (d:ℝ)*horizon j
    (T.experiment σ b (r*j) r w v ⟨k,t⟩).price f =
      (Factor.map (place Q (side σ k j Q) d) (b r v ⟨k,t⟩) *
        Wagon.chart σ s T.e T.f w v ⟨k,t⟩).price f := by
  intro f r
  rw [← Factor.price_invariant ((supply F).loc_invariant v.val t ω Q Q.isometry)]
  rw [Target.experiment,map_mul,Factor.map_map]
  have zero : Space.map Q 0 = (0:Point) := by
    change Base.place (Q 0) = _
    rw [map_zero]; rfl
  have p : (fun x => Space.map Q
      (Space.map (· + (-(U σ k*(r*j)) • (east:Base))) x)) =
      place Q (side σ k j Q) d := by
    have a : -(U σ k*(r*j)) = d * (-(U σ k*j^4)) := by dsimp [r,horizon]; ring
    ext x
    all_goals simp [place,side,a,mul_smul]
  rw [p,Wagon.chart,Factor.map_of,Layout.map_leg,zero]

private lemma tested [Nonempty Λ] (Q : Packet.Frame) (T : Target X)
    (hj : 0 < j) (slow : Slow X.shape)
    (G : CapBlock F (U σ k) j Λ (row k X.shape)) :
    ∃ M : Table F Λ, M.boundedBy (U σ k * T.B) ∧
      M.charge = G.z + (2 * (U σ k * T.B))/j^2 ∧
      ∀ (d : ℝ≥0) (b : Wagon s X.shape) (L : World s Λ),
        Emits σ k j Q d b G L → T.Plays σ k b j M d L := by
  let score (t : Temp) (r : row k T.col t) := U σ k * T.f ⟨k,t⟩ r
  have u := U_pos σ k
  have bd (t r) : |score t r| ≤ U σ k * T.B := by
    dsimp [score]
    rw [abs_mul,abs_of_pos u]
    exact mul_le_mul_of_nonneg_left (T.bound ..) u.le
  have diff (t r r') : score t r - score t r' ≤ 2 * (U σ k * T.B) := by
    rw [two_mul,sub_eq_add_neg]; exact add_le_add (le_of_abs_le (bd ..)) (le_trans (neg_le_abs _) (bd ..))
  have sm : Slow T.col := fun i => by simp_rw [← T.e.card]; exact slow i
  let e := T.e.dual.symm
  have cheap : e.Small := T.cheap.dual.symm
  let M := (post G cheap).table score u hj (norm_side _ _ _ Q) (sm k)
    ⟨_,Eventually.of_forall bd⟩ (Eventually.of_forall diff)
  refine ⟨M,bd,rfl, ?_⟩
  intro d b L h v i ω
  obtain ⟨p,h⟩ := h v i
  obtain ⟨q,g⟩ := G.price_wrap v.val (side σ k j Q) d i.2 (L v i)
    ((supply F).loc v.val i.2 ω) _ (post_split k e) (post_bound k cheap) score
  refine ⟨q+p, fun w => ?_⟩
  dsimp only
  rw [rotate Q,h,mul_right_comm, Factor.price_mul_cash,EReal.coe_add, ← add_assoc]
  apply congrArg (· + (p:EReal))
  rw [Wagon.chart]
  have sc : (fun r => U σ k * (w * T.f ⟨k,i.2⟩ r)) = fun r => w * score i.2 r :=
    funext fun _ => mul_left_comm ..
  rw [sc]
  exact g w

theorem Ticket.compare (T : Target X)
    (hj : 1 ≤ j) (hc : 0 < (c:ℝ)) (slow : Slow X.shape)
    {b : Wagon s X.shape} (h : Ticket σ k j Q c b p) {z : ℝ}
    (estimate : j / U σ k * p + 2*T.B/j ≤ z) :
    (T.read σ b j (c*horizon j) c).Compare
      (T.read σ b j (tiny j*horizon j) 1) k z := by
  have j0 : 0 < j := by linarith
  obtain ⟨_,_,_,G,_,_,w,r,l,k,g⟩ := h
  obtain ⟨M,hb,e,f⟩ := tested (s:=s) Q T j0 slow G
  exact T.compare j0 hc (short_small hj) g hb (f _ _ _ l) (f _ _ _ k) (by
    rw [e, ← add_assoc, mul_add]
    have u := U_pos σ ‹Shot›
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left r (by positivity)) ?_) estimate
    apply le_of_eq
    field_simp)

namespace Pass

lemma mono (h : Pass σ b p) (le : p ≤ p') : Pass σ b p' := by
  intro ξ hξ c hc ε he
  filter_upwards [h ξ hξ c hc ε he] with j g
  filter_upwards [g] with k g
  obtain ⟨f,i,e,t⟩ := g
  exact ⟨f,i,e.trans (add_le_add (mul_le_mul_of_nonneg_left le hξ.le) le_rfl),t⟩

lemma post (h : Pass σ b p) {f : Coords R' R (𝓞 F)} (cheap : f.Small) :
    Pass σ (b.act f.mat) p := by
  intro ξ hξ c hc ε he
  filter_upwards [h ξ hξ c hc ε he] with j g
  filter_upwards [g] with k g
  obtain ⟨f,i,e,t⟩ := g; exact ⟨f,i,e,fun Q => (t Q).post cheap⟩

lemma pair (h : Pass σ b p) (h' : Pass σ b' p') :
    Pass σ (b.tensor b') (p+p') := by
  intro ξ hξ c hc ε he
  filter_upwards [h ξ hξ c hc (ε/2) (by positivity),
    h' ξ hξ c hc (ε/2) (by positivity)] with j g g'
  filter_upwards [g,g'] with k g g'
  obtain ⟨f,i,e,t⟩ := g
  obtain ⟨f',i',e',t'⟩ := g'
  refine ⟨fun Q => f Q + f' Q, i.add i',?_,fun Q => (t Q).pair (t' Q)⟩
  rw [integral_add i i']
  linarith only [e,e']

lemma dil (h : Pass σ b p) {x : ℝ} (hx : 0 < x) : Pass σ (b.dil x) (x*p) := by
  intro ξ hξ c hc ε he
  rw [show (b.dil x).dil ξ = b.dil (x * ξ) from funext (fun r =>
    congrArg b (mul_assoc x ξ r).symm), ← mul_assoc ξ x, mul_comm ξ x]
  exact h _ (mul_pos hx hξ) c hc ε he

theorem transfer {b : Wagon s X.shape} (h : Pass σ b p)
    (slow : Slow X.shape) : Transfer σ X b p := by
  intro T c hc ε he
  let d : ℝ≥0 := ⟨c,hc.le⟩
  have ev := h 1 one_pos d hc (ε/3) (by positivity)
  rw [show b.dil 1 = b by funext; simp [Wagon.dil],one_mul] at ev
  have lim : Tendsto (fun j => 2*T.B/j) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [ev, eventually_ge_atTop 1,
    lim.eventually (ge_mem_nhds (by positivity : 0 < ε/3))] with j g hj small
  filter_upwards [g] with k g
  obtain ⟨f,i,e,t⟩ := g
  have pick : ∃ Q, j / U σ k * f Q ≤ p + 2*(ε/3) := by
    by_contra! bad
    have est := integral_mono (integrable_const _) (i.const_mul (j / U σ k)) (fun Q => (bad Q).le)
    rw [integral_const_mul,integral_const,probReal_univ,one_smul] at est
    linarith only [e,he,est]
  obtain ⟨Q,g⟩ := pick
  exact (t Q).compare (c:=d) T hj hc slow (by linarith only [small,g])

end Pass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
