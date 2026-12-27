module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Modulation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Sounding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.PhasePoly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# PM marked operation and obstruction estimate

First: moment weights and replication.

On the marked clock the actual phase exponential has the expected support
and envelope. Uniformly for PM tests its moment
operations can be imitated on dyadic grids; for dynamic phases this
is an immediate application of P4's polynomial forecast.
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

/-- Normal PM interval at allowance B (lower end). -/
def left (P : Rail u) (B : ℝ) (i : I) := -B * (if P.bi then P.roof i else 0)
/-- Normal PM interval at allowance B (upper end). -/
def right (P : Rail u) (B : ℝ) (i : I) := B * P.roof i

lemma Fits.window {a : I → ℝ} (h : Fits P a) :
    ∃ B, 0 < B ∧ left P B ≤ a ∧ ∀ i, 1 + a i ≤ right P B i := by
  obtain ⟨k,hk,t⟩ := h.size
  refine ⟨1+k, by positivity, fun i => ?_,fun i => ?_⟩
  · unfold left
    split
    · linarith [(abs_le.mp (t i)).1,P.one_le_roof i]
    · rw [mul_zero]; exact h.pos (Bool.eq_false_iff.mpr ‹¬_›) i
  · unfold right
    linarith [(abs_le.mp (t i)).2,P.one_le_roof i]

lemma scale_poly (hs : C.Zone s) (u : I → ℝ) : Poly u (hs.wx u).b.u :=
  ((Poly.const u 1).add (Poly.refl u).abs).congr (fun _ => (Log.Budget.basic_u ..).symm)

variable {e : Crossing (hs.wx u)} {F : Flavor I} {X : Daylit (hs.wx u)}
  {d : (hs.wx u).T} {R : (hs.wx u).arch.Cat} {o : I → ℝ}

/-- Actual series on one index. -/
def play {D : Type*} [Category* D] [Preadditive D] [Linear ℝ D]
    {Y : D} (x : End Y) : Bool → Series Y Y
  | true => Formal.Exp x
  | false => Formal.const x

namespace Calibrated
variable (a : Calibrated P e F X)

def literal (r : Sample X d R) (i : I) :=
  play (r.see i a.signal) F.dynamic

/-- Moment operations have weight zero and are forecast at the posted rate,
for PM testing on some normal window. -/
def Replica (r : Sample X d R) : Prop :=
  ∃ B, 0 < B ∧
    ∀ (J : Type) (v : J → ℝ) (i : J → I), Poly v (fun j => u (i j)) →
      ∀ p : J → Polynomial ℝ,
        (∀ j, IsTest (left P B (i j)) (right P B (i j)) (p j)) →
        Moderate v (fun j => (p j).natDegree) →
        let z j : End _ := moment (a.literal r (i j)) (p j)
        Weight v (fun _ => 0) (fun j => (z j).coeHom) ∧
        ∀ (f : Cut (hs.wx u).P) (N : I → ℝ), (∀ x, 0 ≤ N x) → Moderate u N →
          e.Rate f (fun x => N x + Real.log 2 * F.extra x) (fun _ s => s) →
          Forecast e f v (fun j => N (i j)) i a.view.lit a.view.watch r z

private lemma grid_loss (o : ℝ) : (grid o).loss = 0 := by simp [grid,Ticks.loss]

open Polynomial hiding X C in
private lemma replica_dynamic (r : Sample X d R) (dyn : F.dynamic) : a.Replica r := by
  obtain ⟨o,c,hc,L⟩ := a.dynamic_formula dyn r
  obtain ⟨B,hB,l,k⟩ := hc.window
  refine ⟨B,hB,?_⟩
  intro J v i hv p hp hd
  have hub := hv.trans ((scale_poly hs u).comp i)
  let g j := mesh (o (i j)) (F.extra (i j))
  have hg : Ticks.Allowed v g := ((a.mesh_F o).reindex i).mono hub
  let b j := (a.view.pane r (i j)).bits (g j)
  have hb : Bit.Controlled v b := ((a.view.bits r (a.mesh_F o)).reindex i).mono hub
  let q j := (p j).comp (Polynomial.X + Polynomial.C (c (i j)))
  have hq : UnitTest v q := by
    refine ⟨hd.congr (fun j => ?_), _, .const _ 1, fun j x hx => ?_⟩
    · unfold q
      rw [natDegree_comp,natDegree_X_add_C,mul_one]
    · unfold q
      rw [eval_comp,eval_add,eval_X,eval_C]
      exact hp j _ ⟨(l _).trans (le_add_of_nonneg_left hx.1),(add_le_add hx.2 le_rfl).trans (k _)⟩
  intro z
  have read : z = fun j => aeval (b j).time (q j) := by
    funext j
    dsimp only [z,literal,b,g,q]
    rw [dyn,play,Formal.moment_Exp,L,aeval_comp,map_add,aeval_X,aeval_C,
      Algebra.algebraMap_eq_smul_one,add_comm]
  rw [read]
  refine ⟨hq.weight hb, ?_⟩
  rintro f N - hN ⟨δ,hδ,pay⟩
  refine Forecast.of_poly a.view.lit a.view.watch a.kill r hub hg hq
    ((hN.comp i).mono hv) (hub.trans (hδ.comp i)) (fun j => ?_)
  obtain ⟨w,hw,fare⟩ := pay (i j)
  refine ⟨w,hw,(Fare.any fare _).mono (sub_le_sub (add_le_add le_rfl ?_) le_rfl)⟩
  simpa only [g,mesh,grid_loss,zero_add] using (grid (o (i j))).loss_dyadic (F.extra (i j))

private lemma replica_stripe (a : Calibrated P e (.stripe o) X)
    (r : Sample X d R) : a.Replica r := by
  obtain ⟨B,hB,l,k⟩ := (Fits.zero P).window
  have w : PMWeight u (left P B) (right P B) (fun _ => 0) (a.literal r) := by
    have w := PMWeight.const (((hs.wx u).arch.weight_eval
      (r.send r ((Γmap a.signal).app d))).reindex (fun i : I => i))
    exact (w.mono (scale_poly hs u)).relax l (fun i =>
      (le_add_of_nonneg_left zero_le_one).trans (k i))
  refine ⟨B,hB,?_⟩
  intro J v i hv p hp hd z
  refine ⟨((w.reindex i).mono hv).test hp hd, ?_⟩
  rintro f N nn - ⟨δ,hδ,pay⟩
  let R j := N (i j) - δ (i j)
  refine Forecast.binned (grid_allowed v (o ∘ i)).loss (R := R) ?_ (fun j => ?_)
  · let t j := |v j| + max (R j) 0
    have ht : Poly t v := (Poly.refl _).of_le' fun j =>
      le_add_of_nonneg_right (le_max_right _ _)
    have hub := ht.trans (hv.trans ((scale_poly hs u).comp i))
    refine ((Poly.refl t).add (hub.trans (hδ.comp i))).of_le' (fun j => ?_)
    rw [abs_of_nonneg (nn _)]
    unfold t R
    linarith [le_max_left (N (i j) - δ (i j)) 0, abs_nonneg (v j)]
  · obtain ⟨v,hv,fare⟩ := pay (i j)
    refine ⟨fun s => (p j).eval 0 * lamp (s ∈ (grid (o (i j))).stripe),
      ?_,?_,v,hv,(Fare.any fare _).mono ?_⟩
    · dsimp only [z,literal]
      rw [Flavor.dynamic,play,moment_const]
      exact (a.stripe_law r (i j)).smul _
    · intro x _ y _ eq
      dsimp only [Function.comp_apply] at eq ⊢
      rw [Ticks.mem_stripe,Ticks.mem_stripe,eq]
    · simp [R, Flavor.extra, grid_loss]

lemma replica (r : Sample X d R) : a.Replica r := by
  cases F with
  | stripe => exact a.replica_stripe r
  | _ => exact a.replica_dynamic r rfl

/-- Samplewise realization follows from the weight assertion. -/
lemma can_play (r : Sample X d R) :
    ∃ p, (P.pm C s).Pulse F.dynamic (X := R)
      (r.send r ((Γmap a.signal).app d)) p := by
  cases dyn : F.dynamic with
  | false => exact ⟨_,rfl⟩
  | true =>
    obtain ⟨B,hB,k⟩ := a.replica r
    have w : PMWeight u (left P B) (right P B) (fun _ => 0) (a.literal r) :=
      PMWeight.of_test (fun J v i h p hp hd => (k J v i h p hp hd).1)
    refine (P.pm C s).exists_exponential _ hB ?_
    refine w.congr (fun i => ?_)
    rw [literal,dyn,play]
    rfl

/-- Track this pulse literally at evaluations. -/
lemma played (r : Sample X d R) {p}
    (h : (P.pm C s).Pulse F.dynamic (X := R)
      (r.send r ((Γmap a.signal).app d)) p) :
    ∃ s', (P.pm C s).Tracks s' p ∧
      ∀ i, ((P.pm C s).look i).map s' = a.literal r i := by
  cases dyn : F.dynamic with
  | false =>
    rw [dyn,PMBase.Pulse] at h
    subst p
    refine ⟨_,(P.pm C s).tracks_const _,fun i => ?_⟩
    rw [literal,dyn,play,PMBase.look_const]
    rfl
  | true =>
    rw [dyn,PMBase.Pulse] at h
    refine ⟨_,h.tracks,fun i => ?_⟩
    rw [literal,dyn,play,PMBase.look_expansion]
    rfl

end Calibrated

/-! ### Marked phase operation -/

abbrev Deck (P : Rail u) (hs : C.Zone s) :=
  (P.pm C s).Console (hs.wx u).rays

/-- A calibrated seam in a console. -/
def Tuned (c : Deck P hs) (e : Crossing (hs.wx u)) (F : Flavor I) : Prop :=
  Calibrated P e F c.X

variable {c c' : Deck P hs}

namespace Tuned

abbrev calibration (a : Tuned c e F) : Calibrated P e F c.X := a

/-- Signal at exact level. -/
abbrev wave (a : Tuned c e F) : c.X ⟶ c.X := a.calibration.signal

lemma existence (a : Tuned c e F) : ∃ p, c.Sounds F.dynamic a.wave p :=
  c.sounds fun r => a.calibration.can_play r

/-- Marked operation on PM sheaf. -/
@[no_expose]
def phase (a : Tuned c e F) : c.Y ⟶ c.Y := a.existence.choose

lemma sounds (a : Tuned c e F) : c.Sounds F.dynamic a.wave a.phase :=
  a.existence.choose_spec

variable {e' e'' : Crossing (hs.wx u)}

lemma central (a : Tuned c e F) (a' : Tuned c' e' F)
    (x : e.x = e'.x) (y : e.y = e'.y)
    {f : Sat c.X c'.X d} {g : Sat c.Y c'.Y d}
    (rel : c.txn.Rel c'.txn f g) :
    g.prepend a.phase = g.append a'.phase :=
  a.sounds.sat a'.sounds rel (a.calibration.central a'.calibration x y f)

lemma swap (a : Tuned c e F) {F'} (a' : Tuned c e' F') :
    a.phase ≫ a'.phase = a'.phase ≫ a.phase :=
  a.sounds.swap a'.sounds (a.calibration.comm a'.wave)

lemma same (a : Tuned c e F) {F'} (a' : Tuned c e' F')
    (dyn : F.dynamic = F'.dynamic) (eq : a.wave = a'.wave) :
    a.phase = a'.phase := by
  apply a.sounds.unique
  rw [dyn,eq]
  exact a'.sounds

lemma saw_zero (a : Tuned c e (.saw o 0)) (a' : Tuned c e (.exp (-o))) :
    a.phase = a'.phase :=
  a.same a' rfl (a.calibration.saw_zero a'.calibration)

lemma stripe_eq (a : Tuned c e (.stripe o)) {o'} (a' : Tuned c e (.stripe o'))
    (agree : ∀ i t, t ∈ (e.p i).times →
      (t ∈ (grid (o i)).stripe ↔ t ∈ (grid (o' i)).stripe)) :
    a.phase = a'.phase :=
  a.same a' rfl (a.calibration.stripe_eq a'.calibration agree)

lemma stripe_full (a : Tuned c e (.stripe o))
    (full : ∀ i, (e.p i).times ⊆ (grid (o i)).stripe) :
    a.phase = 𝟙 _ := by
  apply a.sounds.unique
  have h : a.wave = 𝟙 _ := a.calibration.stripe_full full
  rw [h]
  exact .id _

lemma stripe_void (a : Tuned c e (.stripe o))
    (void : ∀ i, (e.p i).times ⊆ (grid (o i)).stripeᶜ) :
    a.phase = 0 := by
  apply a.sounds.unique
  have h : a.wave = 0 := a.calibration.stripe_void void
  rw [h]
  exact .zero _

variable {b b' b'' : I → ℝ}

lemma triangle (a : Tuned c e (.exp b)) (a' : Tuned c e' (.exp b'))
    (a'' : Tuned c e'' (.exp b''))
    (x : e.x = e''.x) (y : e.y = e'.x) (z : e'.y = e''.y) (sum : b + b' = b'') :
    a.phase ≫ a'.phase = a''.phase := by
  apply (a.sounds.comp a'.sounds (a.calibration.comm a'.wave)).unique
  have h : a.wave + a'.wave = a''.wave :=
    a.calibration.triangle a'.calibration a''.calibration x y z sum
  rw [h]
  exact a''.sounds

lemma roundtrip (a : Tuned c e (.exp b)) (a' : Tuned c e' (.exp b'))
    (x : e.x = e'.y) (y : e.y = e'.x) (sum : b + b' = 0) :
    a.phase ≫ a'.phase = 𝟙 _ := by
  apply (a.sounds.comp a'.sounds (a.calibration.comm a'.wave)).unique
  have h : a.wave + a'.wave = 0 :=
    a.calibration.roundtrip a'.calibration x y sum
  rw [h]
  exact .origin _

end Tuned
end BSD.P6.Phase


namespace BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}

def Ready.cap (h : Ready P e f F) : Cut (hs.wx u).P :=
  ⟨(feeCap (hs.wx u) f).uniform, fun i => by
    change 0 ≤ Pole.uniform _
    rw [← Pole.uniform_zero]
    exact Pole.uniform_le.mpr (arch_nonneg h.nonneg i)⟩

lemma pay_val (h : Ready P e f F) : (e.pay h.cap).val = charge e f := rfl

private lemma log_lower : 1/2 < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
  rw [Real.log_inv] at h; linarith

private lemma half_lt (l : Nat.Primes) : 1/2 < Real.log l.val :=
  log_lower.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast l.prop.two_le))

/-- Thin seam: quoted sharp rate for arch-only payment. -/
lemma Thin.rate {H} (thin : Thin e H)
    {b : Cut (hs.wx u).P} {U : I → ℝ}
    (pay : ∀ i, ∃ x, 0 ≤ x ∧ H i * U i ≤ x ∧
      Pole.uniform (Finsupp.single (.infinite ()) x) ≤ b.val i) :
    e.Rate b U (fun _ t => t) := by
  refine ⟨_,.const _ (10000 + 3*(1/2)),fun i => ?_⟩
  obtain ⟨x,hx,le,fee⟩ := pay i
  refine ⟨_,fee,Fare.of_span (Finsupp.single_nonneg.mpr hx) (thin i) ?_
    fun l hl => False.elim ((half_lt l).not_ge hl)⟩
  rwa [Finsupp.single_eq_same,show 10000 + (U i - (10000 + 3*(1/2))) + 3*(1/2) = U i by ring]

variable {X Y : Daylit (hs.wx u)} {R S T : (hs.wx u).arch.Cat} {d : (hs.wx u).T}

/-- Core analytic estimate on the evaluated sandwich, at the sharp rate. -/
lemma literal_gain {b : Cut (hs.wx u).P}
    {N : I → ℝ} (nn : ∀ i, 0 ≤ N i) (hN : Moderate u N)
    (pay : e.Rate b (fun i => N i + Real.log 2 * F.extra i) (fun _ s => s))
    (a : Calibrated P e F Y)
    {m : X ⟶ Y} (test : Sounding m e b d)
    (r : Sample X d R) (t : Sample Y (d + (e.pay b).val) T)
    {q} (hq : (Γmap m).app (d + (e.pay b).val) ≫ q =
      (0 : _ ⟶ (Γ Y).obj (d + (e.pay b).val))) :
    ∃ B, 0 < B ∧ PMWeight u (left P B) (right P B) (fun i => -N i)
      (fun i => Formal.const (r.shot t i (sound m e b d)) ≫
        a.literal t i ≫ Formal.const (t.shot t i q)) := by
  obtain ⟨B,hB,k⟩ := a.replica t
  refine ⟨B,hB, PMWeight.of_test (fun J v i hv p hp hd => ?_)⟩
  simp only [moment_const_comp,moment_comp_const]
  obtain ⟨wt,fr⟩ := k J v i hv p hp hd
  exact test.balance r t hq (hv.trans ((scale_poly hs u).comp i)) wt (fr _ _ nn hN pay)

/-- Thus literal PM obstruction zero. -/
private lemma obstruction (h : Ready P e f F)
    (a : Calibrated P e F Y)
    {m : X ⟶ Y} (test : Sounding m e h.cap d)
    (r : Sample X d R) (t : Sample Y (d + (e.pay h.cap).val) T)
    {q} (hq : (Γmap m).app (d + (e.pay h.cap).val) ≫ q =
      (0 : _ ⟶ (Γ Y).obj (d + (e.pay h.cap).val)))
    {p} (play : (P.pm C s).Pulse F.dynamic (X := T)
      (t.send t ((Γmap a.signal).app _)) p) :
    (P.pm C s).warm.map (X := R) (Y := T) (r.send t (sound m e h.cap d)) ≫
      p ≫ (P.pm C s).warm.map (X := T) (Y := T) (t.send t q) = 0 := by
  obtain ⟨H,thin,fund⟩ := h.paid
  obtain ⟨c,hc,g⟩ := (fund_iff ..).mp fund
  have pay : e.Rate h.cap (fun i => c * P.N i + Real.log 2 * F.extra i) (fun _ s => s) := by
    refine thin.rate (fun i => ⟨_, h.nonneg i,(mul_le_mul_of_nonneg_left ?_
      (thin i).nonneg).trans (g i),le_rfl⟩)
    have l : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (F.extra i)) l]
  obtain ⟨B,hB,w⟩ := literal_gain (fun i => mul_nonneg hc.le (P.nonneg i))
    ((Moderate.const _ c).mul P.bound.moderate) pay a test r t hq
  obtain ⟨M,tr,l⟩ := a.played t play
  refine (((P.pm C s).tracks_const _).comp (tr.comp
    ((P.pm C s).tracks_const _))).zero_of_wt hB hc ?_
  simp only [← neg_mul] at w
  apply w.congr
  intro i
  symm
  rw [Functor.map_comp,Functor.map_comp,PMBase.look_const,PMBase.look_const,l]
  rfl

private lemma split_lift {D E : Type*} [Category* D] [Preadditive D] [Category* E] [Preadditive E]
    {A B : D} {A' B' T : E} {i : A ⟶ B} {j : A' ⟶ B'} {G : D ⥤ E} [G.Additive]
    (r : G.obj A ≅ A') (t : G.obj B ≅ B') (s : G.map i ≫ t.hom = r.hom ≫ j)
    (split : IsSplitMono i) {f : T ⟶ B'}
    (vanish : ∀ q : B ⟶ B, i ≫ q = 0 → ∀ q' : B' ⟶ B',
      G.map q ≫ t.hom = t.hom ≫ q' → f ≫ q' = 0) :
    IsSplitMono j ∧ ∃ a, a ≫ j = f := by
  obtain ⟨⟨⟨p,hp⟩⟩⟩ := split
  let w := t.inv ≫ G.map p ≫ r.hom
  have hw : t.hom ≫ w = G.map p ≫ r.hom := Iso.hom_inv_id_assoc ..
  constructor
  · refine ⟨⟨⟨w,?_⟩⟩⟩
    rw [← cancel_epi r.hom, ← Category.assoc, ← s, Category.assoc, hw, ← Category.assoc,
      ← G.map_comp,hp,G.map_id,Category.id_comp,Category.comp_id]
  · have h : f ≫ (𝟙 _ - w ≫ j) = 0 := by
      refine vanish (𝟙 _ - p ≫ i) ?_ _ ?_
      · rw [Preadditive.comp_sub,Category.comp_id, ← Category.assoc,hp,Category.id_comp,sub_self]
      · rw [G.map_sub,G.map_id,Preadditive.sub_comp,Category.id_comp, Preadditive.comp_sub,
          Category.comp_id, G.map_comp, Category.assoc, s, ← Category.assoc, ← hw, Category.assoc]
    rw [Preadditive.comp_sub,Category.comp_id, ← Category.assoc, sub_eq_zero] at h
    exact ⟨_, h.symm⟩

universe w

private lemma txn_lift
    {L T : Type} {A : Type*} {B : Type*} [Finite L] [LinearOrder L] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category.{w} A] [Category.{w} B] [Preadditive A] [Preadditive B]
    {X X' : Sh L T (Obj A)} {Y Y' : Sh L T (Obj B)}
    {G : A ⥤ B} [G.Additive] {τ : TMap T T}
    (c : Txn (Obj.change G) τ X Y) (c' : Txn (Obj.change G) τ X' Y')
    {m : X ⟶ X'} {n : Y ⟶ Y'} (rel : c.NatRel c' m n)
    {d b : T} (w : d ≤ b) (split : IsSplitMono ((Γmap m).app b))
    {R T' : A} (r : RepAt X d R) (t : RepAt X' b T')
    (p : (Γ Y').obj (τ b) ⟶ (Γ Y').obj (τ b))
    (vanish : ∀ q, (Γmap m).app b ≫ q = 0 →
      G.map (r.send t ((Γ X).map (homOfLE w) ≫ (Γmap m).app b)) ≫
        (t.viaTxn c').send (t.viaTxn c') p ≫ G.map (t.send t q) = 0) :
    IsSplitMono ((Γmap n).app (τ b)) ∧
      ∃ x, x ≫ (Γmap n).app (τ b) =
        (Γ Y).map (homOfLE (τ.monotone w)) ≫ (Γmap n).app _ ≫ p := by
  refine split_lift (c.app b) (c'.app b) (rel b) split ?_
  intro q hq q' sq
  rw [← Category.assoc, Category.assoc _ _ q']
  have step :
      (Obj.change G).map ((Γ X).map (homOfLE w) ≫ (Γmap m).app b) ≫ (c'.app b).hom =
        (c.app d).hom ≫ (Γ Y).map (homOfLE (τ.monotone w)) ≫ (Γmap n).app _ := by
    rw [Functor.map_comp,Category.assoc,rel b, ← Category.assoc,c.naturality,Category.assoc]
  apply (RepBy.send_inj (r.viaTxn c) (t.viaTxn c')).mp
  rw [RepBy.send_zero, RepBy.send_comp _ (t.viaTxn c'), RepBy.send_comp _ (t.viaTxn c'),
    c.viaTxn_send c' r t step, c'.viaTxn_send c' t t sq]
  exact vanish q hq

def LiftAt {L T : Type} [Finite L] [LinearOrder L]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] [Abelian A] {X Y : Sh L T A} {k : T}
    (hk : 0 ≤ k) (n : X ⟶ Y) (p : Y ⟶ Y) (d : T) :=
  ∃ x, x ≫ (Γmap n).app (d+k) =
    (Γ X).map (homOfLE (le_add_of_nonneg_right hk : d ≤ _)) ≫
      (Γmap n).app _ ≫ (Γmap p).app _

/-- At a sounding, the PM phase lifts after paying. -/
theorem Tuned.lift {c c' : Deck P hs} (a : Tuned c' e F) (h : Ready P e f F)
    {m : c.X ⟶ c'.X} {n : c.Y ⟶ c'.Y} (rel : c.txn.NatRel c'.txn m n)
    (test : Sounding (W := hs.wx u) m e h.cap d) :
    IsSplitMono ((Γmap n).app (d + charge e f)) ∧
      LiftAt h.charge_nonneg n a.phase d := by
  obtain ⟨_,⟨r⟩⟩ := test.source
  obtain ⟨_,⟨t⟩⟩ := test.target
  exact txn_lift c.txn c'.txn rel (le_add_of_nonneg_right h.charge_nonneg)
    test.split r t ((Γmap a.phase).app _) fun _ hq =>
      obstruction h a.calibration test r t hq (a.sounds t)

end BSD.P6.Phase

end OAI.NumberTheory.BirchSwinnertonDyer
