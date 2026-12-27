module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Roll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.GoodFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Fund
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Coordinates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Parcel.ParcelBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Level

/-!
# Light — Polynomial size control

There are few possible test colors across sectors for fixed `m`: tag
representatives and a fixed finite family of marks suffice to obtain all
the short test readings. Crucially we can use tags at an auxiliary modulus
polynomial in N (separation on the short ball), even for much larger m.
And the tests are holomorphic under continuation,
bounded when restricted to propagation scale.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

namespace BSD.P4.Proxy
open Interp Interp.Propagation Hol Filter
open Common TruncPath
open scoped Analytic

variable {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ}
  (S : Slice X d a b) (L : Gauge (Loop (cx X a)))

variable (P : Rig S)
variable {V : Type} [Fintype V] [DecidableEq V]
variable {M : Log.Shape} (C : Chart X d a b V M)

def pale (n : ℕ) := (D n ^ 4)⁻¹

/-- Finite palette and magnification estimates. -/
structure Light (n : ℕ) (m : ℕ+) (H : ℕ) where
  amp : ℝ
  pos : 0 < amp
  pale_ok : pale n ≤ Slide.radius (N n)
  Z : Finset ℂ
  card : Z.card ≤ N n ^ H
  run (e : Emb) (g) (hg : L.size g ≤ reach n) (x : (P.back e).scene.D)
    (hx : x ∈ (P.back e).scene.explore (P.K * J n ^ 2)) (i j) :
    ‖C.run S g x i j‖ ≤ amp * pale n
  palette {e} (p : Patch S L P e n m) {u} (i : S.B.Index u m) (j l) :
    C.run S (p.loop i) (Patch.mark P e i) j l ∈ Z
  input {e} (p : Patch S L P e n m) {u} (i : S.B.Index u m) (j) :
    |(C.input (p.pose i a) j : ℝ)| ≤ D n ^ H
  out {e} (p : Patch S L P e n m) {u} (i : S.B.Index u m) (j l) :
    |(C.out (p.pose i b) j l : ℝ)| ≤ D n ^ H
  read {e} (p : Patch S L P e n m) {u} (i : S.B.Index u m) (j) :
    amp * ‖C.read (p.pose i b) j‖ ≤ D n ^ H
  deck (t : S.Tag m) (i j) : |(C.deck (S.deck L t) i j : ℝ)| ≤ (m.val:ℝ)^H
  deckInv (t : S.Tag m) (i j) : |(C.deck (S.deck L t)⁻¹ i j : ℝ)| ≤ (m.val:ℝ)^H

private abbrev Point := (Set.range P.back) × (Σ u : Entry, (S.B.table u).I)

private def center (w : Point S P) := (w.1.val.dest w.2.1).d w.2.2 0

private def cost (k c : ℕ) := c + (k+1)*k + 360*k + k+6

private structure Bounds (k : ℕ) : Prop where
  tag (m : ℕ+) : Nat.card (S.Tag m) ≤ m.val ^ k
  run (e : Emb) (r) (g) (hg : L.size g ≤ r) (x : (P.back e).scene.D)
    (hx : x ∈ (P.back e).scene.explore r) (i j) :
    ‖C.run S g x i j‖ ≤ max 2 r ^ k
  deck (i j g) : |(C.deck g i j : ℝ)| ≤ max 2 (L.size g) ^ k
  input (w : Point S P) (i g) :
    |(C.input (S.poseAt g (center S P w) _) i : ℝ)| ≤ max 2 (L.size g) ^ k
  out (w : Point S P) (i j g) :
    |(C.out (S.poseAt g (center S P w) _) i j : ℝ)| ≤ max 2 (L.size g) ^ k
  read (w : Point S P) (i g) :
    ‖C.read (S.poseAt g (center S P w) _) i‖ ≤ max 2 (L.size g) ^ k

private lemma of_slow {I : Type*} {r f : I → ℝ} (h : Slow r f) :
    ∀ᶠ k : ℕ in atTop, ∀ i, f i ≤ max 2 (r i) ^ k := by
  obtain ⟨k,h⟩ := h
  filter_upwards [eventually_ge_atTop k] with j hj i
  exact (h i).trans (pow_le_pow_right₀ (le_max_of_le_left (by norm_num)) hj)

private lemma bounds : ∃ k, Bounds S L P C k := by
  have : Finite (Set.range P.back) := P.back_finite
  obtain ⟨t,ht⟩ := tag_card S
  have hr : ∀ᶠ k : ℕ in atTop, ∀ w : Set.range P.back,
      ∀ r g, L.size g ≤ r → ∀ x ∈ w.val.scene.explore r,
        ∀ i j, ‖C.run S g x i j‖ ≤ max 2 r ^ k := by
    refine eventually_all.mpr fun w => ?_
    obtain ⟨k,h⟩ := C.bound L S w.val.scene
    filter_upwards [eventually_ge_atTop k] with l hl r g hg x hx i j
    exact (h r g hg x hx i j).trans (pow_le_pow_right₀ (le_max_of_le_left (by norm_num)) hl)
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop t, hr,
    eventually_all.mpr (fun i => eventually_all.mpr fun j => of_slow (C.deck_slow L i j)),
    eventually_all.mpr (fun w => eventually_all.mpr fun i =>
      of_slow (C.input_slow L (S.poseAt 1 (center S P w) _) i)),
    eventually_all.mpr (fun w => eventually_all.mpr fun i => eventually_all.mpr fun j =>
      of_slow (C.out_slow L (S.poseAt 1 (center S P w) _) i j)),
    eventually_all.mpr (fun w => eventually_all.mpr fun i =>
      of_slow (C.read_slow L (S.poseAt 1 (center S P w) _) i))]
    with k hk r w v x y
  refine ⟨fun m => (ht _).trans (Nat.pow_le_pow_right m.2 hk),
    fun e => r ⟨_,Set.mem_range_self e⟩, w, ?_, ?_, ?_⟩
  all_goals intros; rw [S.poseAt_smul]; first | apply v | apply x | apply y

private lemma palette :
    ∃ c : ℕ, ∀ᶠ n in atTop, ∃ Z : Finset ℂ, Z.card ≤ N n ^ c ∧
      ∀ g, L.size g ≤ reach n → ∀ w i j, C.run S g (center S P w) i j ∈ Z := by
  obtain ⟨k,hk⟩ := separates_poly L d
  obtain ⟨l,hl⟩ : ∃ l : ℕ, ∀ᶠ n in atTop, 2 * reach n ^ k < D n ^ l := by
    apply Size.below_power
    unfold reach
    roll_size
  obtain ⟨t,ht⟩ := tag_card S
  refine ⟨l*t + 1, ?_⟩
  filter_upwards [hl, show ∀ᶠ n in atTop, 2 ≤ reach n by unfold reach; roll_size,
    tendsto_N.eventually (eventually_ge_atTop (Nat.card (Point S P × M × M)))]
    with n hn hr hs
  let m : ℕ+ := ⟨N n ^ l, pow_pos (N_pos n) _⟩
  have sep := hk m.val (reach n) (by
    rw [max_eq_right hr]
    refine hn.trans_le ?_
    rw [show m.val = N n ^ l from rfl, Nat.cast_pow]
    exact pow_le_pow_left₀ (D_pos n).le (D_le_N n) l)
  obtain ⟨rep,hrep⟩ := sep.representatives L

  classical
  have : Finite (Set.range P.back) := P.back_finite
  let := Fintype.ofFinite (S.Tag m × Point S P × M × M)
  let f := fun x : S.Tag m × Point S P × M × M =>
    C.run S (rep x.1) (center S P x.2.1) x.2.2.1 x.2.2.2
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans ?_, fun g hg w i j => ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_prod, pow_succ, pow_mul]
    exact Nat.mul_le_mul (ht m) hs
  · rw [C.run_congr S (hrep g hg)]
    exact Finset.mem_image.mpr ⟨(_,w,i,j),Finset.mem_univ _,rfl⟩

theorem light : ∃ H, ∀ᶠ n in atTop, ∀ m, window n m → Nonempty (Light S L P C n m H) := by
  obtain ⟨k,bounds⟩ := bounds S L P C
  have := zero_lt_one.trans_le P.ge
  obtain ⟨c,palette⟩ := palette S L P C
  refine ⟨cost k c, ?_⟩
  filter_upwards [show ∀ᶠ n in atTop, pale n ≤ Slide.radius (N n) by
      unfold pale Slide.radius; roll_size, palette,
    show ∀ᶠ n in atTop, P.K * J n ^ 2 ≤ reach n by unfold J reach; push_cast; roll_size,
    show ∀ᶠ n in atTop, 2 ≤ reach n by unfold reach; roll_size]
    with n prec pal rad large m hm
  have hd := D_pos n
  let amp := D n ^ (180*k+4)
  have amp_pos : 0 < amp := pow_pos hd _
  have test : reach n ^ k ≤ amp * pale n := by
    rw [pale, ← div_eq_mul_inv, le_div_iff₀ (by positivity), reach, ← pow_mul, ← pow_add]
  have pose : reach n ^ k ≤ D n ^ cost k c := by
    rw [reach, ← pow_mul]
    exact pow_le_pow_right₀ (one_le_D _) (by unfold cost; omega)
  have pose' : amp * reach n ^ k ≤ D n ^ cost k c := by
    rw [reach, ← pow_mul]
    dsimp [amp]
    rw [← pow_add]
    exact pow_le_pow_right₀ (one_le_D _) (by unfold cost; omega)
  have m1 : (1:ℝ) ≤ m.val := by exact_mod_cast m.pos
  have largeDeck (i j g) (hg : L.size g ≤ Nat.card (S.Tag m)) :
      |(C.deck g i j : ℝ)| ≤ (m.val:ℝ)^cost k c := by
    calc
      _ ≤ _ := bounds.deck i j g
      _ ≤ ((m.val:ℝ)^(k+1))^k := by
        apply pow_le_pow_left₀ (by positivity)
        refine max_le (hm.1.trans (le_self_pow₀ m1 (by omega)))
          (hg.trans ?_)
        exact_mod_cast (bounds.tag m).trans (Nat.pow_le_pow_right m.2 (by omega))
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ m1 (by unfold cost; omega)
  obtain ⟨Z,card,colors⟩ := pal
  let w (e : Emb) {u} (i : S.B.Index u m) : Point S P :=
    (⟨_,Set.mem_range_self e⟩, ⟨u,i.base⟩)
  have fee {e} (p : Patch S L P e n m) {u} (i : S.B.Index u m) :
      max 2 (L.size (p.loop i))^k ≤ reach n ^ k :=
    pow_le_pow_left₀ (by positivity) (max_le large (p.loop_bound i)) _
  refine ⟨⟨amp, amp_pos, prec, Z, card.trans ?_,
    ?_, ?_, ?_, ?_, ?_, fun t i j => largeDeck _ _ _ (S.deck_size L t), ?_⟩⟩
  · exact Nat.pow_le_pow_right (N_pos n) (by unfold cost; omega)
  · intro e g hg x hx i j
    have he := bounds.run e _ _ hg x ((P.back e).scene.explore_mono rad hx) i j
    rw [max_eq_right large] at he
    exact he.trans test
  · intro e p u i j l
    exact colors _ (p.loop_bound i) (w e i) j l
  · intro e p u i j
    exact (bounds.input (w e i) j (p.loop i)).trans ((fee p i).trans pose)
  · intro e p u i j l
    exact (bounds.out (w e i) j l (p.loop i)).trans ((fee p i).trans pose)
  · intro e p u i j
    exact (mul_le_mul_of_nonneg_left
      ((bounds.read (w e i) j (p.loop i)).trans (fee p i)) amp_pos.le).trans pose'
  · intro t i j
    apply largeDeck
    simpa [Gauge.size,L.inv] using S.deck_size L t

end BSD.P4.Proxy

end

/-!
# Write — Writing rolls

Assume an integral labeling intertwining action at each finite modulus.
-/

noncomputable section

namespace BSD.P4.Proxy
open Interp Interp.Propagation Hol Filter
open Common TruncPath
open scoped Analytic

variable {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ}
  (S : Slice X d a b) (L : Gauge (Loop (cx X a)))
open CategoryTheory
open scoped _root_.Matrix

variable (P : Rig S)
variable {B : Coeff} {M : Log.Shape} (c : Chart X d a b B.ι M)

/-- The labeling intertwines the actions. -/
structure Writer (q : Set (B.ι → ℤ)) : Prop where
  mem (x) : c.val x ∈ q
  gal (γ : ArchSector) (m : ℕ+) (x y : RatArc X a b)
    (h : RatFinite.move X d m a b baseEmb γ.emb.toRingHom (cls _ d x) = cls _ d y)
    (ℓ : Nat.Primes) (e : ℕ) (he : ℓ.val ^ e ∣ m.val) :
    (fun i => (c.val y i : ZMod (ℓ.val ^ e))) =
      action B ℓ e γ *ᵥ (fun i => c.val x i)

namespace Light

variable {S L P c} {n : ℕ} {m : ℕ+} {H : ℕ}
variable (h : Light S L P c n m H)

def tint (z : ℂ) := (h.amp : ℂ)⁻¹ * z

open Classical in
def colors : Finset ℂ :=
  (h.Z.image h.tint).filter fun z => ‖z‖ ≤ ((D n)^4)⁻¹

variable {e : Emb} (p : Patch S L P e n m) {u : Entry}

def flare (i : S.B.Index u m) :=
  (h.amp:ℂ)⁻¹ • c.run S (p.loop i) (Patch.mark P e i)

lemma flare_pose (i : S.B.Index u m) (x : X.pts ℚ) (hx : S.At x i.base) :
    h.flare p i = (h.amp:ℂ)⁻¹ • c.test (p.pose i x) := by
  unfold flare Patch.pose
  rw [c.run_at S _ _ (Patch.mark_at P e i x hx)]

lemma flash (i : S.B.Index u m) (x) (hx : x ∈ (P.back e).scene.explore (P.K * J n ^ 2))
    (j l) : ‖h.tint (c.run S (p.loop i) x j l)‖ ≤ pale n := by
  rw [tint, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
    inv_mul_le_iff₀ h.pos]
  exact h.run e _ (p.loop_bound i) x hx j l

lemma norm_flare (i : S.B.Index u m) (j l) :
    ‖h.flare p i j l‖ ≤ ((D n)^4)⁻¹ := by
  have := zero_lt_one.trans_le P.ge
  exact h.flash p i _
    ((P.back e).scene.core_mem (Patch.mem_mark P e i) (by positivity)) j l

lemma flare_mem (i : S.B.Index u m) (j l) :
    h.flare p i j l ∈ h.colors := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, h.palette p i j l, rfl⟩,
    h.norm_flare p i j l⟩

def src (j l : M) (i : S.B.S.Index m) :=
  fun x : (P.back e).scene.D => h.tint (c.run S (p.srcLoop i) x j l)

lemma probe (j l) :
    Slide.Check.Accurate (param n) P e (i := u) p.bad (h.src p j l)
      (fun i => h.flare p i j l) := by
  intro i
  obtain ⟨g,a,b,k⟩ := p.hike i
  refine ⟨g,fun x => h.tint (c.run S (p.loop i) x j l),
    ⟨a, ?_, fun x hx => (h.flash _ i x hx j l).trans h.pale_ok, ?_⟩, b, rfl⟩
  · intro d s hd x hx
    exact analyticAt_const.mul (c.hol S (p.loop i) j l d s hd x hx)
  · intro w hw i' hi' good x
    rw [c.act, c.run_congr S (k w hw i' hi' good).2]
    rfl

variable {n₀ : ℕ} (F : Fund P n₀ n m) (σ : Bool)

open Classical in
@[instance_reducible] def panel : Panel (bridge S.B n m) σ B where
  lam i j := c.val (S.pair i j)
  tag := letI := Fintype.ofFinite (S.Tag m); .of (S.Tag m)
  Z := h.colors

lemma fits : (h.panel σ).Fits n H := by
  classical
  exact ⟨(Finset.card_filter_le ..).trans (Finset.card_image_le.trans h.card),
    fun z hz => (Finset.mem_filter.mp hz).2⟩

def face : Face (h.panel σ) M where
  tagA i := p.tag i
  tagB j := p.tag j
  label i j := c.val (p.path i j)
  init i := c.input (p.pose i.1 a)
  final j := c.out (p.pose j b)
  toLong t := c.deck (S.deck L t)⁻¹
  toShort t := c.deck (S.deck L t)
  fA i := h.flare p i
  fB j := h.flare p j
  read j := (h.amp:ℂ) • c.read (p.pose j b)

lemma fine : (h.face p σ).Fine n m H c.r := by
  refine ⟨fun t => c.undo _, fun _ _ => c.factor ..,
    ?_, ?_, fun i => h.input p i.val, fun j => h.out p j, ?_,
    h.deckInv, h.deck,
    fun _ => h.flare_mem p _, fun _ => h.flare_mem p _⟩
  · intro i
    dsimp only [face]
    rw [h.flare_pose p _ a (S.at_first _ _ i.2), Matrix.smul_mulVec, c.kill, smul_zero]
  · intro j
    dsimp only [face]
    have ne : (h.amp:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
    rw [h.flare_pose p _ b (S.at_last _), Matrix.smul_vecMul, Matrix.vecMul_smul,
      smul_inv_smul₀ ne]
    exact c.recover _
  · intro j u
    dsimp only [face]
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
    exact h.read p j u

variable (γ : ArchSector) (p : Patch S L P γ.emb.toRingHom n m)

include F in
lemma matches_face {q : Set (B.ι → ℤ)} (hq : Writer c q) :
    (h.face p σ).Matches n₀ n m H c.r γ :=
  ⟨h.fine p σ,
    fun i j => hq.gal γ m _ _ (p.path_move i j),
    fun s => F.couple σ _ p.light (p.probe s) (p.probe s),
    fun u v => F.move σ γ p.light (h.probe p u v) (h.probe p u v)⟩

end Light

theorem Writer.prints {q : Set (B.ι → ℤ)} (hq : Writer c q)
    (x : RatArc X a b) : Prints B q c.r (c.val x) := by
  obtain ⟨S,S_congr⟩ := Slice.prescribed X d a b x 2
  obtain ⟨L⟩ : Nonempty (Gauge (Loop (cx X a))) := inferInstance
  obtain ⟨P⟩ : Nonempty (Rig S) := exists_package _ _ S.proj
  obtain ⟨H,h⟩ := light S L P c
  obtain ⟨F,fee⟩ := S.B.fee_le_gate 2
  obtain ⟨k,hk⟩ := exists_patch S L P
  refine ⟨M,H,F,k,?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr
    ((((h.and fee).and hk).and (charged S.B)).and (eventually_ge_atTop 1)),
    fund P] with n₀ resource bank n le m hm deep
  obtain ⟨⟨⟨⟨h,fee⟩,patch⟩,charge⟩,hn⟩ := resource n le
  obtain ⟨h⟩ := h m hm
  -- Work per place at a sufficiently large finite level.
  let ok (σ : Bool) : Sec (Face (h.panel σ) M → Prop) :=
    ⟨fun γ v => v.Matches n₀ n m H c.r γ, lc_matches⟩
  obtain ⟨K, hk⟩ := (eventually_all.mpr fun σ => ArchSector.eventually_factors (ok σ)).exists
  let p (γ : ArchSector) := (patch m hm deep γ.emb.toRingHom).some
  let v (σ : Bool) := (ArchSector.place K).map (fun w =>
    h.face (p (ArchSector.extend w)) σ)
  have hv (σ : Bool) (γ : ArchSector) : ok σ γ (v σ γ) := by
    let δ := ArchSector.extend (ArchSector.place K γ)
    rw [hk σ γ δ (ArchSector.place_extend _).symm]
    exact h.matches_face (bank n le m) σ δ (p δ) hq
  refine ⟨⟨_, h.panel, v⟩, ⟨charge m hm, h.fits, hv⟩, fun _ _ _ => hq.mem _, ?_⟩
  rintro rfl
  refine ⟨fee, fun σ i j u => ?_⟩
  have hd : 2 ∣ (dyad n).val := dvd_pow_self _ (by positivity)
  have hc := congrFun (congrArg (c.L.read _) (S_congr σ _ hd i j)) u
  rw [Label.read_cls, Label.read_cls] at hc
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by simp, ← ZMod.intCast_eq_intCast_iff]
  exact hc

end BSD.P4.Proxy

end

/-!
# Press — Pressing rolls from vouchers
-/

noncomputable section

namespace BSD
open P4 P4.Proxy Common TruncPath CategoryTheory
open scoped _root_.Matrix Analytic

private lemma extend_move {X : Sch ℚ} [X.IsAffineCurve] {d : ℕ} {a b : X.pts ℚ}
    {m : ℕ} [NeZero m] (k : ℕ) [NeZero k] [Algebra (ZMod m) (ZMod k)]
    (e f : Ω →+* ℂ) (x : RatP X (ZMod m) d a b) :
    RatFinite.move X d k a b e f (extend (ZMod k) x) =
      extend (ZMod k) (RatFinite.move X d m a b e f x) := by
  apply (ratSect X _ d a b f).injective
  rw [RatFinite.sect_move, ← extend_ratSect, ← extend_ratSect, RatFinite.sect_move,
    galM.extend_eq]

namespace P4.Coeff

namespace Parcel

variable {A : Coeff} (v : Parcel A)
variable (ℓ : Nat.Primes)

open Spool

lemma gal_mod (γ : ArchSector) (m : ℕ+) (x y : RatArc v.X v.a v.b)
    (h : RatFinite.move v.X v.d m v.a v.b baseEmb γ.emb.toRingHom
      (cls _ v.d x) = cls _ v.d y)
    (e : ℕ) (he : ℓ.val ^ e ∣ m.val) :
    (fun i => (v.value y i : ZMod (ℓ.val ^ e))) =
      action A ℓ e γ *ᵥ (fun i => v.value x i) := by
  let : Algebra (ZMod m) (ZMod (ℓ.val ^ e)) := (ZMod.castHom he _).toAlgebra
  have t := extend_move (ℓ.val ^ e) baseEmb γ.emb.toRingHom (cls (ZMod m) v.d x)
  rw [h, extend_cls, extend_cls] at t
  have u := v.gal_per ℓ γ e (cls _ _ x)
  rw [t,funext (v.label.read_cls _ x),funext (v.label.read_cls _ y)] at u
  exact u

public theorem prints (s : Set (A.ι → ℤ)) (mem : ∀ x, v.value x ∈ s)
    (r : A.ι → ℂ)
    (test : ∀ x, x ∈ v.F (cx v.X v.b) → r ⬝ᵥ v.label.read ℂ x = 0) :
    Prints A s r (v.value v.arc) := by
  obtain ⟨T,hT⟩ := Test.exists_eq v.good
  rw [← hT] at test
  let M : Log.Shape := .of (Fin (Module.finrank ℤ (RatP v.X ℤ v.d v.a v.a)))
  let c : TruncPath.Chart v.X v.d v.a v.b A.ι M :=
    ⟨v.label, Module.finBasis _ _, T, r, test⟩
  exact Writer.prints (B := A) c ⟨mem, fun γ m x y h ℓ => v.gal_mod ℓ γ m x y h⟩ v.arc

end Parcel


namespace Coupon

variable {A B C : Coeff} {i : A ⟶ B} {q : B ⟶ C} (v : Coupon i q)

public theorem prints (j : C.ι) :
    Prints B (lifts q (Pi.single j 1)) 0 ((v.parcel j).value (v.parcel j).arc) := by
  refine (v.parcel j).prints _ ?_ 0 (by simp)
  intro x
  change q.matrix *ᵥ (v.parcel j).label.z (cls _ _ x) = _
  rw [v.lift, aug_cls]

end BSD.P4.Coeff.Coupon

end
end OAI.NumberTheory.BirchSwinnertonDyer
